From Candidate Require Import ProofBatch0132 ProofBatch0096 ProofBatch0044 ProofBatch0062 ProofBatch0006 ProofBatch0000 ProofBatch0002 ProofBatch0053 ProofBatch0012 ProofBatch0070 ProofBatch0117 ProofBatch0066 ProofBatch0021 ProofBatch0127 ProofBatch0051 ProofBatch0040 ProofBatch0010 ProofBatch0004 ProofBatch0054 ProofBatch0126 ProofBatch0042 ProofBatch0007 ProofBatch0038 ProofBatch0011 ProofBatch0058 ProofBatch0014 ProofBatch0071 ProofBatch0034 ProofBatch0118 ProofBatch0025 ProofBatch0001 ProofBatch0024 ProofBatch0043 ProofBatch0086 ProofBatch0060 ProofBatch0039 ProofBatch0097 ProofBatch0064 ProofBatch0059 ProofBatch0027 ProofBatch0063 ProofBatch0029 ProofBatch0055 ProofBatch0076 ProofBatch0067 ProofBatch0075 ProofBatch0028 ProofBatch0085 ProofBatch0050 ProofBatch0057 ProofBatch0056 ProofBatch0023 ProofBatch0036 ProofBatch0082 ProofBatch0003 ProofBatch0072 ProofBatch0087 ProofBatch0052 ProofBatch0035 ProofBatch0088 ProofBatch0077 ProofBatch0095 ProofBatch0073 ProofBatch0119 ProofBatch0112 ProofBatch0089 ProofBatch0078 ProofBatch0080 ProofBatch0045 ProofBatch0074 ProofBatch0122 ProofBatch0083 ProofBatch0049 ProofBatch0104 ProofBatch0107 ProofBatch0048 ProofBatch0065 ProofBatch0090 ProofBatch0061 ProofBatch0092 ProofBatch0128 ProofBatch0106 ProofBatch0113 ProofBatch0111 ProofBatch0115 ProofBatch0105 ProofBatch0131 ProofBatch0094 ProofBatch0120 ProofBatch0116 ProofBatch0129 ProofBatch0022 ProofBatch0041 ProofBatch0030 ProofBatch0031 ProofBatch0037 ProofBatch0046 ProofBatch0101 ProofBatch0091 ProofBatch0114 ProofBatch0013 ProofBatch0093 ProofBatch0124 ProofBatch0069 ProofBatch0123 ProofBatch0009 ProofBatch0032 ProofBatch0005 ProofBatch0008 ProofBatch0016 ProofBatch0026 ProofBatch0103 ProofBatch0100 ProofBatch0130 ProofBatch0081 ProofBatch0121 ProofBatch0084.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.InitE Require Parameters SourceSemantics SubmissionModel NatE Challenge Observations SourceAllocation.
From InitE.Guest Require Ast GasLimit HostMemory.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.pancake Require panLang.
From Stdlib Require List Relations ZArith.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.

Module Qz3500.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qz34e7 Qz22e9 Qz8b7 Qz118b Qzd4 Qz3 Qz1 Qz4a Qzd52 Qz184 Qz18 Qz15c7 Qz2d7d Qz13a0 Qz2ac Qz34f2 Qz3212 Qz34f7 Qz34f5 Qz34f6 Qz34ff Qzc08 Qz8f2 Qz6a5 Qz159 Qzd60 Qz8c5 Qz8f Qzdd7.
Open Scope N_scope.
Import Parameters.

Import Ast.
Theorem sender_jset_history {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra tab key value ret:
mapped s ->ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
leaf_table_slot s tx 16 tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
query_owned extra key ->evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->

fee_links tx log s ->owner_journal t tx log.
Proof.
intros M Layout Scan Low Past Tx Floor Cell Buf Code J Cap Slot T K V (Fit & Cover) Run (Links & Old).
pose proof Layout as((hp & old & fresh & H & A & Limit & BsFit & TxFit & Bs & Ts & Bl & Tr & _) & Bounds & _).
destruct(sender_jset_writer s t hp tx log tab key value ret M H Limit
ltac:(pose proof(w2n_lt hp);lia) J Cap T K V A ltac:(lia) TxFit Slot Old Run)
as(en & fin & rv & next & count & At & Body & Frame & _ & Te & Ke & Ve & Al & Span & _ & Gl & Dom & Byte & Write & Je).
assert(Hn:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
destruct(ordinary_journal_frame s en bs pl rows n bo arr tx log hp next buf cell dir floor extra
M Layout Scan H Hn Al Span Low Past Tx Floor Dom Byte Write
ltac:(intros nm [<-|[<-|[<-|[<-|[]]]]];rewrite Gl,!FLOOKUP_UPDATE;reflexivity))as(Le & Ce).
set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
assert(Se:gas_cell en tx(record_offset row)=Word tab).
{ change(memory en(tx+n2w 16)%w=Word tab);rewrite Write;[exact(proj2 Slot)| |];
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }

apply(admission_journal_frame fin t tx log Frame).
refine(admission_set_history bs pl rows n bo arr tx log buf extra en fin false row tab key value rv Le _
ltac:(intro E;discriminate E) Member Se (path_mapped _ _ _ _ M At) Te Ke Ve Fit Cover Body Je).
refine(journal_caller_links s en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) (proj1 Layout) Low ltac:(lia)
(ex_intro _ hp(ex_intro _ next(conj H(conj Hn(proj1 Span))))) Dom Byte _ _ _ Links).
- rewrite Gl,!FLOOKUP_UPDATE;reflexivity.
- rewrite Gl,!FLOOKUP_UPDATE;reflexivity.
- intros h x Ph _ End Away;unfold heap_ptr_at in Ph;rewrite H in Ph;injection Ph as <-.
apply Write;lia.
Qed.
Import extra.
Theorem sender_write_history {F}:admission_write_history (F:=F).
Proof.
intros s t bs pl rows n bo arr tx log buf cell dir floor extra expr out key value
M Layout Scan Low Past Tx Floor Cell Buf Code J Cap K V Q Run (Links & Old).
pose proof Layout as((hp & old & fresh & H & A & Limit & BsFit & TxFit & Bs & Ts & Bl & Tr & _) & _).
set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member _ _ _ _ _ Tr Member)as(xs & item & ys & Eq & Slot & _).
set(tab:=table_address item)in *.
assert(Dst:eval s(writer_field TransactionWrite)=Some(ValWord tab))
by(exact(withdrawal_field_value s "ts" tx 16 tab Ts Slot)).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[writer_field TransactionWrite;expr;out]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup TransactionWrite)in Look;
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)
by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).

apply(admission_journal_frame z (set_locals(locals s)z) tx log eq_refl).
exact(sender_jset_history en z bs pl rows n bo arr tx log buf cell dir floor extra tab key value rv
M Layout Ce Low Past Tx Floor Cell Buf Code J Cap Slot eq_refl eq_refl eq_refl Q Body
(conj(caller_table_links_frame s en eq_refl Links)(admission_journal_frame s en tx log eq_refl Old))).
Qed.
End Qz3500.

Module Qz3501.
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
Import Qz31fa Qz784 Qze0 Qz5d5 Qz13a3 Qz81 Qz34f2 Qz34f4 Qz34fc Qz3500 Qz5 Qz1e Qz173 Qz22e7.
Open Scope N_scope.
Local Opaque guestAst guest_table.

(* transaction_sender_before_nonce without the current transaction's return. *)

Theorem environment_owner_history input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p bound:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
admission_index_path start pre m e first lower bs pl rows n bo arr ws cells ->
caller_path(binding_name "price")admission_binding p(transaction_after_fresh false)m ->
caller_path environment_mark environment_allocation e admission_binding p ->

child_run admission_binding p after_check bound ->
caller_table_links bound ->

forall tx log,
FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->fee_links tx log e.
Proof.
intros D start U P Path Head Tail Edge Links.
exact(admission_to_environment_journal input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p bound
D U P Path Head Tail Edge Links (sender_edits_from_writes input ctxt s0 k lower D U P sender_write_history)).
Qed.
End Qz3501.

Module Qz3502.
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
Import Qz34e1 Qz31fa Qz34e2 Qzfda Qz1c3 Qzd54 Qz1623 Qz118b Qz3 Qz17c Qz1 Qz450 Qz784 Qz44f Qz2d9a Qz32a Qz23 Qz31b Qz6ad Qzd52 Qz876 Qze0 Qz18 Qz8e9 Qz15c7 Qz2d90 Qz2d9b Qz1dde Qz15e6 Qz2d7a Qz1de9 Qz1de1 Qz10aa Qz13a0 Qz5d5 Qz2da1 Qz13a3 Qze1 Qz8c7 Qz81 Qz34f2 Qz34f3 Qze3 Qz5 Qz670 Qz2310 Qz2325 Qz1e Qz8f2 Qz173 Qz22e7.
Import Qz3214.
Open Scope N_scope.
Definition indexed_admission (start site e:state 64 HostMemory.HostMemory) lower :=
admission_route start site e lower /\
exists pre mid first bs pl rows n bo arr ws cells,
admission_index_path start pre mid e first lower bs pl rows n bo arr ws cells.

Local Opaque guestAst guest_table.

(* transaction_sender_before_nonce without the current transaction's return. *)

Import Qz3212 Qz3501 Qz34d7 Qz34de Qz1281.
Theorem indexed_environment_owner input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
admission_index_path start pre m e first lower bs pl rows n bo arr ws cells ->
linked_block_index pre bs ->
forall tx log,FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->owner_journal e tx log.
Proof.
intros D start U P Path Index tx log Ts J.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(admission_fresh_index start pre m e first lower bs pl rows n bo arr ws cells M
(declaration_base _ _ _ D) U P Path Index)as Fresh.
destruct(admission_price_links input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells D U P Path Fresh)
as(p & Head & Tail & Time & Live).
destruct(admission_after_price input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p D U P Path Head Tail Live)
as(bound & Edge & Post & Links).
exact(proj2(environment_owner_history input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p bound
D U P Path Head Tail Edge Links tx log Ts J)).
Qed.
End Qz3502.

Module Qz3503.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz105f Qzc5b Qzd54 Qz3204 Qz450 Qz23 Qz378 Qzd52 Qz18 Qz1255 Qz320c Qz2ac Qz5d5 Qz81 Qz2313 Qz64f Qze3 Qz5 Qz1010 Qz1e Qz159 Qz3206 Qz3202 Qz173 Qz4f.
Import Qz11e1 Qz13a3 Qz876 Qz44a Qz330 Qz3ad Qz600 Qz5bf Qz15f6 Qz104d Qz17c Qz318 Qze78 Qze1 Qz31e.
Open Scope N_scope.
Local Abbreviation fresh := Qz11e1.fresh_tx_call.
Local Abbreviation rest := (transaction_after_fresh false).
Definition ordinary_ts_allow:=outside_names(map strlit
["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"main";
"process_checked_system_transaction";"process_general_purpose_requests";"process_transaction";
"process_unchecked_system_transaction";"process_withdrawals";"run_attempt";"state_fresh_tx";"state_init";
"verify_stateless_new_payload"]).

Definition fresh_children:=Eval vm_compute in call_closure 5000 [](Qze78.callees fresh).
Definition fresh_member f:=existsb(fun k=>bool_decide(k=f))fresh_children.
Example edit_room_checks:
forallb(Qz17c.entry_ok(strlit "ts")ordinary_ts_allow)(functions guestAst)=true /\
keeps_key(strlit "ts")ordinary_ts_allow rest=true /\
output_tail_floor_check rest=true /\
forallb(excluded_entry receipt_writer_observer fresh_member)(functions guestAst)=true /\
excludes_site receipt_writer_observer fresh_member fresh=true /\
receipt_writer_observer tx_body=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guestAst guest_table.
End Qz3503.

Module Qz3504.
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
Import Qzd65 Qz105f Qz18b6 Qz8b7 Qz32a Qz378 Qz1454 Qz18 Qz186f Qz3b3 Qz3b7 Qz382 Qz2ac Qze1 Qz31e Qz81 Qz1620 Qz1d2a Qzf7 Qze3 Qz5 Qz1010 Qz1e Qzbb4 Qz173.
Open Scope N_scope.




Local Example wrapper_lookup:FLOOKUP guest_table(strlit "process_message_call")=Some([(strlit "msg",One)],(message_wrapper,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate guest_table guestAst message_wrapper descriptor_tail.







Import Qz55 Qz1659 Qzf0d Qze97 Qz12a3.
Import Qzd54 Qz17c Qz6ad.
Lemma journal_return {F}(s t:state 64 F) p r log:
code s=guest_table ->keeps_key(strlit "journal")after_init_name p=true ->
evaluate(p,s)=(r,t) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals t)(strlit "journal")=Some(ValWord log).
Proof.
intros C Check Run J.
rewrite(run_keeps_key _ _ (proj2(proj1 journal_globals_fixed)) (p,s) C Check _ _ Run);exact J.
Qed.

Definition settlement_group {F}(s:state 64 F)bo:=
exists bs pl rows n arr tx log buf msg fence first,
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
runtime_message_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first.

Lemma settlement_group_same {F}(s t:state 64 F)bo:
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
settlement_group s bo ->settlement_group t bo.
Proof.
intros G D E (bs & pl & rows & n & arr & tx & log & buf & msg & fence & first & J & Tables).
exists bs,pl,rows,n,arr,tx,log,buf,msg,fence,first.
split;[rewrite (f_equal snd G : globals t=globals s);exact J|].
exact(runtime_message_tables_same_data s t _ _ _ _ _ _ _ _ _ _ _ _ G D E Tables).
Qed.
End Qz3504.

Module Qz3505.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2ef Qz4f5 Qz3 Qz1 Qz1bd0 Qzbf1 Qz32a Qz3b7 Qz67 Qz1011 Qz31e Qz81 Qz55 Qz3504 Qz56 Qzf7 Qz5 Qz1010 Qz3201.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import List.
Import ListNotations.
Definition ether_call(args:list(exp 64)):=panLang.Call(Some(None,None))(strlit "create_ether")args:prog 64.
Definition ether_mark:=Qz3b7.invokes_name(strlit "create_ether").
Definition is_credit (p:prog 64):=match p with
|panLang.Call(Some(None,None))f _=>bool_decide(f=strlit "create_ether")
|_=>false end.


Import extra.
Lemma division_data {F}(s t:state 64 F)x ret:code s=guest_table ->has_word s(strlit "x")x ->
evaluate(function_body guestFn_udiv_small5,s)=(Some(panSem.Return ret),t) ->memory_globals t=memory_globals s.
Proof.
intros C X E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & v & z & last & Args & L & Call & Tail & ->).
cbn [extra.OPT_MMAP eval]in Args;rewrite X in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "udiv")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_udiv,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as PC LS RT;subst pc ls rt|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(udiv_nonzero_frame en z v x (n2w 5) C eq_refl eq_refl ltac:(discriminate) Call)as D end.
lazymatch type of Tail with evaluate(_,?en)=_=>pose proof(read_only_sound no_reads no_reads_sound small_division_tail eq_refl en last _ (eq_trans(evaluate_code_invariant _ _ _ _ Call) C) Tail)as R end.
exact(eq_trans R D).
Qed.

Definition credit_reader f:=bool_decide(f=strlit "udiv_small5") || arithmetic_reader 5 f.


Fixpoint credit_path (p:prog 64):bool:=match p with
|Dec _ _ _ q=>credit_path q
|DecCall _ _ f _ q=>negb(bool_decide(f=strlit "create_ether")) && credit_reader f &&credit_path q
|Seq a (Seq b rest)=>is_credit a && is_credit b &&
match collect_sites ether_mark rest with nil=>true|_=>false end
|_=>false end.
End Qz3505.

Module Qz3506.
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
Import Qz10a4 Qz1c6 Qzd4 Qz3 Qzdd1 Qz15f2 Qz4a Qz18 Qz2ac Qze1 Qz81 Qz54 Qz55 Qz3504 Qzbfc Qz679 Qze99 Qz5 Qz159 Qzddd Qz173 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation lookup_body:=(function_body guestFn_get_account).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).

Definition joint_credit {F} bo (word:word_lab 64)(s:state 64 F):=
settlement_group s bo /\gas_cell s bo 32=word.

Lemma joint_credit_frame {F} bo word (s t:state 64 F):
state_frame t=state_frame s ->joint_credit bo word s ->joint_credit bo word t.
Proof.
intros E (Group & Slot);split.
- exact(settlement_group_same s t bo (f_equal (@memory_globals F) E)
(f_equal (@memaddrs 64 F) E)(f_equal (@be 64 F) E) Group).
- unfold gas_cell in *;rewrite (f_equal (@memory 64 F) E : memory t=memory s);exact Slot.
Qed.

Lemma settlement_floor {F}(s:state 64 F)bo hp:
settlement_group s bo ->heap_ptr_at s hp ->w2n bo+72<=w2n hp.
Proof.
intros(bs & pl & rows & n & arr & tx & log & buf & msg & fence & first & _ &
h & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds) Hp.
unfold heap_ptr_at in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-.
exact(proj2(proj2(Bounds bo 72 ltac:(left;left;right;right;right;left;left;right;left;auto)))).
Qed.






Import Qz1 Qz2ef.
End Qz3506.

Module Qz3507.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz8b7 Qzd4 Qz3 Qz1 Qz15f2 Qz4a Qzd52 Qzdcd Qz18 Qz2ac Qz81 Qz3506 Qz3504 Qzdd3 Qz16de Qz1382 Qze97 Qz5 Qz159.
Import Qzd54 Qz17c.
Import Qze1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.







Section Journal.
Context {F:Type}(root:panLang.prog 64)(start:state 64 F)(bo:word 64)(saved:word_lab 64).
Local Abbreviation P:=(joint_credit bo saved).
Hypothesis Map:mapped start.






End Journal.
End Qz3507.

Module Qz3508.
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
Import Qz1e51 Qz10d5 Qzd54 Qz17c Qz450 Qz32a Qz23 Qz876 Qz18 Qz1255 Qzfe0 Qz5d5 Qze1 Qz81 Qz3507 Qz3506 Qze3 Qz5 Qz1e Qz3202 Qz173.
Import Qz8eb Qz6ad Qzcca Qz16a Qzdf7 Qz8f2 Qz6ac Qz8b7 Qze97 Qzd52.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import SourceSemantics Parameters.
Definition credit_clear_journal {F}(s:state 64 F) bo:=
exists bs pl rows n arr tx log buf msg fence first,
runtime_message_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
w2n bs+80<=w2n log /\w2n log+journal_bytes<=w2n tx /\ w2n log+journal_bytes<=w2n bo /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\
storage_key_order bs tx /\FLOOKUP(globals s)sk_key=Some(ValWord(block_key_address bs)) /\
w2n(block_key_address bs)+64<=w2n bo.

Theorem settlement_journal input ctxt s0 k en bo lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start tx_body en ->lower<=clock en ->
FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->
forall p u word,reached tx_body en p u ->joint_credit bo word u ->
credit_clear_journal u bo.
Proof.
intros D start U P Root Time Bo p u word Visit (Group & Slot).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain _ _ _ D)).
pose proof(declaration_base _ _ _ D)as B.
destruct(observed_block_allocation _ _ start en lower ProofBatch0127.Qz3202.transaction_output_observer M B U P
Root Time)as(other & init & Name & Init & Ptr & To);rewrite Bo in Name;injection Name as <-.
destruct(journal_before_block_output start init bo M B Init Ptr)as(key & j & KeyLo & Below & Stable).
destruct(Stable _ _ (reached_trans _ _ _ _ _ _ To Visit))as(J & Capacity & _).
destruct Group as(bs & pl & rows & n & arr & tx & log & buf & msg & fence & first & Journal & Tables).
pose proof Tables as(hp & old & fresh & warm & H & A & Cap & Pos & X & Y & Z & Top & Bs & Ts & _).
rewrite Journal in J;injection J as <-.
destruct output_workspace_checks as(_ & _ & _ & Closed & Good & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good Bad Init)as(q & st & K & Reach & Sub).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Reach K)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ Sub (reached_trans _ _ _ _ _ _ To Visit))as Full.
destruct(tail_transaction_floor input ctxt s0 k st p u bs tx D Reach Full Bs Ts Pos)as(otherlog & Lo & Hi & Entry).
pose proof(path_code _ _ (proj1 M) _ _ Reach)as Cs.
pose proof(proj2(reached_keeps_key _ _ (proj2(proj1 journal_globals_fixed)) _ _ _ _ Cs
(proj1(proj1 journal_globals_fixed)) Full))as StableJ.
rewrite Journal,Entry in StableJ;injection StableJ as <-.
pose proof(block_key_above_record bs ltac:(lia))as StartKey.
destruct(initialized_block_key_address input ctxt s0 k st D Reach)as(base & BG & Sk).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) Full)),BG in Bs;injection Bs as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & StableKey & Keeps & _).
exists base,pl,rows,n,arr,tx,log,buf,msg,fence,first.
refine(conj Tables(conj _(conj Hi(conj Below(conj Journal(conj Capacity(conj (conj StartKey _) (conj _ _))))))));try lia.
rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ Cs StableKey Full));exact Sk.
Qed.
End Qz3508.

Module Qz3509.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzd65 Qz4f5 Qzd4 Qz3 Qz16e2 Qz16e8 Qz1 Qz318 Qz16a Qz4a Qz18 Qze78 Qz9d Qze89 Qz2ac Qz123e Qz54 Qz55 Qze1 Qz31e Qze38 Qz81 Qz479 Qze97 Qz129c Qz5 Qz670 Qzc08 Qz8f2 Qz6ac Qz6a5 Qz159 Qz173 Qz8c5 Qz4f.

Import Qz320b Qz3209 Qz320a Qz17c Qzefe Qze9b Qz378.
Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Abbreviation journal_del := (function_body guestFn_jdel).
Local Abbreviation sk_make := (function_body guestFn_sk_make).

Example clear_record_checks:
forallb(entry_ok(strlit "ts")edit_child)(functions guestAst)=true /\
keeps_key(strlit "ts")edit_child clear_storage=true /\
forallb(entry_ok(strlit "sk_buf")edit_child)(functions guestAst)=true /\
keeps_key(strlit "sk_buf")edit_child clear_storage=true.
Proof. vm_compute;repeat split;reflexivity. Qed.




Local Definition clear_callees:=Eval vm_compute in call_closure 5000 [](Qze78.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_callees.
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Local Definition clear_prefix_call f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition clear_prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.

Local Example clear_prefix_checked:
forallb(excluded_entry delete_site in_clear)(functions guestAst)=true /\
reached_prefix_check delete_site in_clear clear_prefix_leaf clear_prefix_call clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example clear_prefix_decls:
FLOOKUP guest_table(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(sk_make,One)) /\
evm_quiet_fn(strlit "htab_set")=true /\evm_quiet_fn(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader arithmetic_read_only.
End Qz3509.

Module Qz350a.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qzd65 Qzd4 Qz3 Qz16e2 Qz16e8 Qz1 Qzd52 Qz18 Qz2ac Qz54 Qz81 Qze9a Qzefe Qz16de Qze97 Qze9b Qz129c Qz670 Qzc08 Qz6a5 Qz159 Qz8c5.

Open Scope N_scope.

Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation table_set:=(function_body guestFn_htab_set).
Local Abbreviation journal_del:=(function_body guestFn_jdel).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.

Theorem credit_mark_output {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
mapped en ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
reached clear_storage en table_set s ->evaluate(table_set,s)=(Some(panSem.Return ret),t) ->
contained_word bo 72 a ->memory t a=memory s a.
Proof.
intros Map Layout Visit Run Cell.
pose proof Layout as(h & past & fresh & warm & Ptr & Al & Fit & Bs & Tx & Fence & Msg & First & Block & Ts & BlockRows & TxRows & WarmRows & Group & Distinct & Bounds).
destruct(clear_storage_set_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Field & T & K & V).
destruct(runtime_transaction_field_row s bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Layout ltac:(unfold storage_mark_row;cbn[tx_rows List.In];tauto)Field)
as(hp & row & Hp & Hi & Address & _ & Ready & Apart).
unfold heap_ptr_at in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-;subst tab.
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first bo 72)
by(left;left;right;right;right;left;left;right;left;auto).
destruct(Bounds _ _ Own)as(Low & Len & Top).
exact(reusable_set_segment s t h row key(n2w 1)ret Ready Ptr Hi
(path_mapped _ _ _ _ Map Visit)T K V Run bo 72 a
Low ltac:(lia)ltac:(lia)((proj1(apart_as_segments _ _))Apart _ _ Own)
Cell).
Qed.

Theorem credit_delete_output {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
mapped en ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->
gas_cell s tx 32=gas_cell en tx 32 ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
w2n log+journal_bytes<=w2n bo ->
reached clear_storage en journal_del s ->
evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->
contained_word bo 72 a ->memory t a=memory s a.
Proof.
intros Map Layout Ts Outer Before After Log Cap Below Visit Run Cell.
pose proof Layout as(h & past & fresh & warm & Ptr & Al & Fit & Bs & Tx & Fence & Msg & First & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(clear_storage_delete_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Slot & T & K).
destruct(runtime_jdel_prepares_table_delete_frame clear_storage en s t bs pl rows n bo arr tx log builder
msg fence first tab key ret Map Layout Before After Log Cap T K Visit Run)
as[Early|(inside & last & v & Seen & Eval & End & Live & Table & Key & Fields & Keep &
hp & stop & Heap & Stop & Align & Span & BsG & TxG & Domain & Byte & Writes)].
- exact(f_equal(fun data=>fst data a)Early).
- unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
assert(AtField:gas_cell inside tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Slot).
destruct(runtime_transaction_field_row inside bs pl rows n bo arr tx log builder msg fence first
storage_outer_row tab Live ltac:(unfold storage_outer_row;cbn[tx_rows List.In];tauto)AtField)
as(next & row & Next & Hi & Address & _ & Ready & Apart).
subst tab.
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first bo 72)
by(left;left;right;right;right;left;left;right;left;auto).
destruct(Bounds _ _ Own)as(Low & Len & Top).
assert(Disjoint:apart_from(fun b len=>b=bo /\len=72)row).
{ intros b len b' len' [-> ->] Segment;exact(Apart _ _ _ _ Own Segment). }
change(memory(state_frame t)a=memory s a);rewrite End.
change(memory last a=memory s a).
rewrite(runtime_delete_writes inside last row next v Ready (proj1(path_mapped _ _ _ _ Map Seen))Table Eval a
(apart_cell row bo 72 a Disjoint Cell)).
unfold contained_word in Cell;apply Writes;[left;lia|lia].
Qed.
End Qz350a.

Module Qz350b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz4f5 Qzd4 Qz3 Qz17c Qz16e2 Qz1ead Qz3509 Qz318 Qz16a Qzd52 Qz18 Qzdf7 Qze78 Qze89 Qz123e Qz12a3 Qze1 Qz31e Qze38 Qz81 Qz129a Qz54 Qz55 Qz350a Qze97 Qz5 Qz670 Qz8f2 Qz1eb3 Qz6ac Qz129f Qz173 Qz129d Qz8c5 Qz1e69.
Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Abbreviation journal_del := (function_body guestFn_jdel).
Local Abbreviation sk_make := (function_body guestFn_sk_make).

Local Definition clear_callees:=Eval vm_compute in call_closure 5000 [](Qze78.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_callees.
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Local Definition clear_prefix_call f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition clear_prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.

Local Example clear_prefix_checked:
forallb(excluded_entry delete_site in_clear)(functions guestAst)=true /\
reached_prefix_check delete_site in_clear clear_prefix_leaf clear_prefix_call clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example clear_prefix_decls:
FLOOKUP guest_table(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(sk_make,One)) /\
evm_quiet_fn(strlit "htab_set")=true /\evm_quiet_fn(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader arithmetic_read_only.

Theorem credit_clear_output {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
w2n(block_key_address bs)+64<=w2n bo ->w2n log+journal_bytes<=w2n bo ->
evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->
forall a,contained_word bo 72 a ->memory t a=memory en a.
Proof.
intros R Map Ready Reads Floor Links Order Sk Before After Log Cap Buffer Below Run0 a Cell.
set(buf:=block_key_address bs)in *.
destruct(returning_storage_clear_cut en t ret (proj1 Map)Run0)
as[Early|(caller & z0 & last & value & At & Seen0 & Entry & Eval & Exit)].
- exact(f_equal(fun d=>fst d a)Early).
- assert(Key:forall z,reached clear_storage en sk_make z ->FLOOKUP(globals z)sk_key=Some(ValWord buf)).
{ intros z Rz;destruct clear_record_checks as(_ & _ & ClosedSk & RootSk).
exact(eq_trans(proj2(reached_keeps_key _ _ ClosedSk _ _ _ _ (proj1 Map)RootSk Rz))Sk). }
set(P:=fun z:state 64 F=>memory z a=memory en a).
assert(Same:forall u v,memory_globals v=memory_globals u ->P u ->P v).
{ intros u v Data Old;unfold P in *;rewrite(f_equal fst Data:memory v=memory u);exact Old. }
destruct clear_prefix_checked as(Closed & Check).
assert(Prefix:P caller).
{ refine(reached_prefix_sound delete_site in_clear clear_prefix_leaf clear_prefix_call clear_storage en P
Same _ _ Closed clear_storage Check en storage_clear_delete_call caller (proj1 Map)(reached_root _ _)eq_refl At eq_refl).
- intros p Good u out v Seen Live Run _;refine(Same u v _ Live).
exact(arithmetic_read_only_sound _ (@arithmetic_reader_sound F 10) p Good u v out
(path_code _ _ (proj1 Map) _ _ Seen)Run).
- intros p f args Allowed Here u body ls rt out v Seen Live Call Run Flow.
unfold clear_prefix_call in Allowed;repeat rewrite orb_true_iff in Allowed.
pose proof(path_code _ _ (proj1 Map) _ _ Seen)as Code.
set(z:=set_locals ls(dec_clock u))in *.
assert(AtBody:reached clear_storage en body z).
{ refine(reached_child _ _ _ _ _ _ Seen _).
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Call).
- exact(bound_run _ _ _ _ _ _ _ _ _ Call). }
pose proof Call as(vs & Args & Lookup & Tick).
destruct clear_prefix_decls as(SetDecl & KeyDecl & SetQuiet & KeyQuiet).
destruct Allowed as[[Pure|Write]|Make].
+ rewrite Code in Lookup;refine(Same u v _ Live).
exact(@arithmetic_reader_sound F 10 f Pure vs body ls rt Lookup z v out Code Run).
+ unfold mark_call in Write;apply bool_decide_spec in Write;subst f.
destruct(quiet_call_finishes_as_return u v(strlit "htab_set")args body ls rt out
Code SetQuiet Call Run Flow)as(rv & ->).
pose proof(mapped_body u _ _ _ _ _ _ _ _ Code SetDecl Lookup)as ->.
pose proof(proj1(indexed_storage_clear_reached_call en u p (strlit "htab_set") args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Sk Links Seen Here eq_refl))as Tables.
assert(Rz:R z)by exact(runtime_message_tables_same_data u z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables).
unfold P;rewrite(credit_mark_output en z v bs pl rows n bo arr tx log builder msg fence first rv a Map Rz AtBody Run Cell);exact Live.
+ unfold key_call in Make;apply bool_decide_spec in Make;subst f.
destruct(quiet_call_finishes_as_return u v(strlit "sk_make")args body ls rt out
Code KeyQuiet Call Run Flow)as(rv & ->).
pose proof(mapped_body u _ _ _ _ _ _ _ _ Code KeyDecl Lookup)as ->.
destruct(storage_key_range z v buf rv Code (Key z AtBody)
ltac:(pose proof(w2n_lt bo);lia)Run)as(_ & Words).
unfold P;rewrite Words.
* exact Live.
* right;unfold contained_word in Cell;lia. }
destruct(indexed_storage_clear_reached_call en caller storage_clear_delete_call (strlit "jdel") storage_clear_delete_args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Sk Links At
ltac:(split;reflexivity) eq_refl)as(Tables & _ & _ & _ & Whole & _).
assert(TablesZ:R z0)by exact(runtime_message_tables_same_data caller z0 bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals F) Entry)(f_equal (@memaddrs 64 F) Entry)(f_equal (@be 64 F) Entry) Tables).
assert(Outer:gas_cell z0 tx 32=gas_cell en tx 32).
{ change(gas_cell(state_frame z0)tx 32=gas_cell en tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof Ready as(hp & old & fresh & warm & Ptr & Align & Hi & BsTx & TxFence & Fence & Msg & First & Bs & Ts & _).
pose proof(transfer_table_bindings_at_reached en z0 clear_storage journal_del
(or_intror(or_introl eq_refl))(proj1 Map)Seen0)as Binding.
assert(J:FLOOKUP(globals z0)(strlit "journal")=Some(ValWord log))
by(rewrite Binding;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z0)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Binding;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
change(memory(state_frame t)a=memory en a);rewrite Exit.
change(memory last a=memory en a).
rewrite(credit_delete_output en z0 last bs pl rows n bo arr tx log builder msg fence first value a
Map TablesZ Ts Outer Before After J C Below Seen0 Eval Cell).
change(memory(state_frame z0)a=memory en a);rewrite Entry;exact Prefix.
Qed.
End Qz350b.

Module Qz350c.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzd4 Qz3 Qz1eb2 Qz1ea6 Qz1ea7 Qz1ead Qzd52 Qz18 Qzdf7 Qz12a3 Qz129a Qz54 Qz55 Qze97 Qz5 Qz670 Qz8f2 Qz1eb3 Qz6ac Qz6a5 Qz129f Qz129d Qz8c5 Qz1e69.

Import Qz3508 Qz3504 Qz350b Qz3506 Qz4a Qz8b7 Qz2ac Qz1eb4 Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation journal_del := (function_body guestFn_jdel).


Definition credit_clear_fields {F}(s:state 64 F):=
forall bs tx,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
read_indexes s bs tx /\transaction_fields_after_record s tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec).

Theorem credit_clear {F}(s t:state 64 F)bo saved ret:
mapped s ->credit_clear_journal s bo ->credit_clear_fields s ->
evaluate(clear_storage,s)=(Some(panSem.Return ret),t) ->
joint_credit bo saved s ->joint_credit bo saved t.
Proof.
intros M (bs & pl & rows & n & arr & tx & log & buf & msg & fence & first & Tables & Before & After & Gap & J & Cap & Order & Key & Buffer)
Fields Run (Group & Slot).
pose proof Tables as(hp & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct(Fields bs tx Bs Ts)as(Reads & Floor & Links).
pose proof(settlement_floor s bo hp Group Ptr)as Fit.
split.
- exists bs,pl,rows,n,arr,tx,log,buf,msg,fence,first;split.
+ exact(journal_return s t clear_storage _ log (proj1 M) eq_refl Run J).
+ exact(proj1(returning_indexed_storage_clear s t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ret
M Tables Reads Floor Links Order Key Before After J Cap Run)).
- unfold gas_cell;rewrite(credit_clear_output s t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ret
M Tables Reads Floor Links Order Key Before After J Cap Buffer Gap Run);[exact Slot|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz350c.

Module Qz350d.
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
Import Qz105f Qzd4 Qz3 Qz15f2 Qz18 Qz2ac Qze1 Qz31e Qz81 Qz3505 Qz3506 Qz3504 Qz679 Qzf7 Qz5 Qz1010 Qz173.
Import Qz350c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation lookup_body:=(function_body guestFn_get_account).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).

Definition credit_live {F} bo (s:state 64 F):=settlement_group s bo /\credit_clear_fields s.
End Qz350d.

Module Qz350e.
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
Import Qz1c6 Qzc5b Qzd4 Qz144e Qze0 Qz18 Qz186f Qz382 Qz2ac Qz190a Qz81 Qz18dd Qz3504 Qzbfc Qzf7 Qz5 Qz1e Qzbb4 Qz38a Qz173 Qzfe5 Qz1908.
Open Scope N_scope.

Local Example receipt_invoke_path:
prefix_target process_message_binding [] descriptor_tail=Some invoke_message.
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate guest_table guestAst message_wrapper descriptor_tail.
End Qz350e.

Module Qz350f.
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
Import Qz1c6 Qzd4 Qz17c Qz1 Qz232d Qz190e Qz32a Qz1628 Qz8ea Qz230d Qz6ad Qz18f9 Qzd2c Qz876 Qz3b8 Qz787 Qz2308 Qz362 Qz1011 Qze1 Qzd3b Qz81 Qze3 Qz5 Qz162b Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* The beneficiary points into the input, before the state tables. The
   payload header object itself is built after those tables. *)
Theorem raw_beneficiary_below_block input ctxt s0 k before st raw q t bs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start exec_call before ->
reached Qz1e.entry_call start header_address_site st ->has_word st(strlit "raw")raw ->
reached exec_call before q t ->FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->
w2n(raw+n2w 32)%w+27<=w2n bs.
Proof.
intros D start At Rst Raw To Name.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0077.Qz190e.header_before_execute as(Unique & Closed & Good & Bad & Outside & Safe).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Good Bad At)as(p & h2 & Mark & To2 & Path).
pose proof(reached_selected header_bind_mark _ _ _ _ C To2 Mark)as Member.
rewrite Unique in Member;destruct Member as[<-|[]].
pose proof(path_code _ _ C _ _ To2)as Ch.
destruct location_keys_checked as(_ & _ & Names & _).
rewrite (proj2(reached_keeps_key _ _ Names _ _ _ _ Ch
(eq_refl:keeps_key(strlit "bs")after_init_name header_binding=true)
(reached_trans _ _ _ _ _ _ Path To)))in Name.
destruct(recover_route _ _ _ _ _ _ (proj1 header_scan_checked) C To2)as(u & Site & Route).
destruct(setup_transaction_spans_before_block input ctxt s0 k u D Site)as(si & pl & block & Si0 & O & P & B & Fl0 & Rows).
pose proof Rows as(_ & arr & n & Arr & Count & Bound & _).
destruct(header_binding_scan_data u h2 pl arr n (path_code _ _ C _ _ Site) P Arr Count ltac:(lia) Route)as(_ & Mem & G & _ & _ & Loc).
destruct(initialized_setup_withdrawal_workspace input ctxt s0 k u D Site)
as(i & payload & fin & b & _ & Si1 & Pl1 & _ & _ & Room & Gap & _ & _ & Bg & Limit).
unfold has_word in Si1,Pl1;rewrite Si0 in Si1;injection Si1 as <-;rewrite P in Pl1;injection Pl1 as <-.
rewrite G,Bg in Name;injection Name as <-.
assert(Si:has_word h2(strlit "si")si)by(unfold has_word;rewrite Loc;exact Si0).
assert(Obj:memory h2 si=Word pl)by(rewrite Mem;exact O).
assert(Fn:FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
assert(Ar:extra.OPT_MMAP(eval h2)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct(raw_header_source start st C Rst)as(en3 & si3 & pl3 & raw3 & En3 & Si3 & P3 & R3 & Raw3).
unfold has_word in Raw3;rewrite Raw in Raw3;injection Raw3 as E3;subst raw3.
destruct(payload_header_binding_entry start en3 C En3)as(h3 & ls3 & rt3 & To3 & Act3 & Eq3).
pose proof(unique_header_binding_state start h3 h2 C To3 To2)as ->.
destruct(entry_locals h2 _ _ _ _ _ _ _ _ [ValWord si] (path_code _ _ C _ _ To2) Fn Act3 Ar)as(_ & Bd3);subst en3;subst ls3.
unfold has_word in Si3;cbn[set_locals locals]in Si3;injection Si3 as E3;subst si3.
unfold gas_cell in P3,R3;rewrite(proj1 WORD_ADD_0)in P3,R3.
change(memory h2 si=Word pl3)in P3;rewrite Obj in P3;injection P3 as E3;subst pl3.
change(memory h2 pl=Word raw)in R3.
destruct(header_binding_raw input ctxt s0 k h2 D To2 si pl Si Obj)as(raw' & R' & FrontRaw & G').
rewrite R' in R3;injection R3 as ->.
clear - G' Room Gap Limit;lia.
Qed.
End Qz350f.

Module Qz3510.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz1 Qz1bd0 Qz32a Qz31e Qz81 Qz3505 Qzf7 Qz5 Qz1010.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import List.
Import ListNotations.
Import extra.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Definition sender_operand:exp 64:=Var Local(strlit "sender").
Definition fee_operand:exp 64:=panLang.Load One(Op asm.Add[Var Global(strlit "be");panLang.Const(n2w 32)]).
Definition credit_amount name:exp 64:=
panLang.RStruct[RField 1(Var Local(strlit name));RField 2(Var Local(strlit name));
RField 3(Var Local(strlit name));RField 4(Var Local(strlit name))].
Local Example credit_sites:
collect_sites ether_mark message_continuation=
[ether_call[sender_operand;credit_amount "gra"];ether_call[fee_operand;credit_amount "tf"]].
Proof. vm_compute;reflexivity. Qed.

Lemma credit_operand {F}(s:state 64 F) e amt ps sh (P:word 64->Prop):
code s=guest_table ->
Qz81.entry_call s(strlit "create_ether")[e;amt]credit_body ps sh ->
(forall key,eval s e=Some(ValWord key) ->P key) ->
exists key,has_word (set_locals ps(dec_clock s))(strlit "addr")key /\P key.
Proof.
intros C (vs & Args & L & _) Provide.
cbn[extra.OPT_MMAP]in Args.
destruct(eval s e)as[v|]eqn:V;[|discriminate Args].
destruct(eval s amt)as[w|]eqn:W;[|discriminate Args].
injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool eqn:Test in L;[injection L as Eps Er;subst ps sh|discriminate L].
apply Bool.andb_true_iff in Test as[_ Shapes];apply bool_decide_spec in Shapes.
inversion Shapes as[|x y xs ys Shape Tail];subst x y xs ys.
destruct v as[[key]|fs|ty fs];try discriminate Shape.
exists key;exact(conj eq_refl (Provide key eq_refl)).
Qed.
End Qz3510.

Module Qz3511.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz1 Qz1bd0 Qz32a Qz31e Qz81 Qz3505 Qzf7 Qz5 Qz1010.
Import Qz3510 Qzc14 Qz101e Qz55.
Import Qz233a Qz220d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import List.
Import ListNotations.
Import extra.

Local Definition sender_site:=ether_call[sender_operand;credit_amount "gra"].

Local Definition second_sender(p:prog 64):bool:=
match p with
|Seq _ (Seq (Call _ f (Var Local k::_)) _)=>bool_decide(f=strlit "create_ether") &&bool_decide(k=strlit "sender")
|_=>false end.

Local Example sender_order:collect_sites second_sender message_continuation=[].
Proof. vm_compute;reflexivity. Qed.

Lemma sender_first {F}(s v:state 64 F)args next rest:
lreach message_continuation s(Seq (ether_call args)(Seq (ether_call next)rest))v ->
sender_site<>ether_call next.
Proof.
intros Site Eq;unfold sender_site,ether_call in Eq;injection Eq as <-.
pose proof(Qz1bd0.selected_lexical_site _ _ _ _ _ Site
(eq_refl:second_sender(Seq(ether_call args)(Seq sender_site rest))=true))as InSite.
rewrite sender_order in InSite;contradiction.
Qed.




Definition credit_address {F}(s:state 64 F)(key:word 64):=
forall bs tx,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
w2n key+27<=w2n bs+80 \/exists msg fence first,reserved_address_key s bs tx msg fence first key.
End Qz3511.

Module Qz3512.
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
Import Qz874 Qz1c6 Qz2329 Qzfda Qzd4 Qz17c Qz4ff Qz450 Qz1776 Qz230e Qz23 Qz31b Qz2328 Qz18 Qz5d5 Qze1 Qz81 Qzc5c Qz350f Qz1050 Qz3510 Qz3511 Qze3 Qz5 Qz1e Qz173.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz2e60 Qz232d Qz2ac.
Definition fee_history {F}(start:state 64 F) lower:=
kloop_word start lower /\ returning_environment_word start lower.

Definition fee_word_from_entry {F}(en u:state 64 F):=
forall env,FLOOKUP(globals en)(strlit "be")=Some(ValWord env) ->
gas_cell u env 32=gas_cell en env 32.
End Qz3512.

Module Qz3513.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3b8 Qz4f9 Qz18 Qz2df9 Qz382 Qze1 Qz81 Qz2e3f Qz3512 Qz13ae Qzf7 Qze3 Qz5 Qz1e Qz176f Qz173 Qz1615.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import List.
Import ListNotations.

Local Example settled_scope:route_root_checks [binding_tail](decl_name "used_before_refund")tx_body=true.
Proof. vm_compute;reflexivity. Qed.

Definition fee_at_message {F}(start en site:state 64 F) bo arr pl rows n bs ws:=
transaction_request_invariant bo arr pl rows n bs (fun c=>c=ws)site /\
ordinary_environment_at_message start site bo arr pl rows n bs ws /\
block_environment_rows site bs bo /\fee_word_from_entry en site.

Lemma fee_origin {F}(start en s:state 64 F)lower:
mapped start ->reached Qz1e.entry_call start tx_body en ->
reached tx_body en message_continuation s ->lower<=clock s ->
exists site ls ret val,
reached tx_body en invoke_message site /\lower+1<=clock site /\
Qz81.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]message_wrapper ls One /\
evaluate(message_wrapper,set_locals ls(dec_clock site))=(Some(panSem.Return val),ret) /\
lower<=clock ret /\s=set_var(strlit "out")val(set_locals(locals site)ret).
Proof.
intros M R Site Time.
destruct(recover_relative_route _ _ _ _ _ _ _ _ settled_output_route settled_scope (proj1 M) R Site)
as(c & At & q & u & [= <-] & Edge & _ & <-).
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ R At))as C.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ c u settled_output_route C Edge)
as(pc & ls & rt & val & z & Entry & Returned & ->).
pose proof Entry as(vs & Args & Look & Tick).
assert(Fn:FLOOKUP guest_table(strlit "process_message_call")=Some([(strlit "msg",One)],(message_wrapper,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ <-|discriminate Look].
pose proof(evaluate_clock _ _ _ _ Returned)as T;change(clock z<=clock c-1)in T;change(lower<=clock z)in Time.
exists c,ls,z,val;split;[exact At|split;[lia|exact(conj Entry(conj Returned(conj Time eq_refl)))]].
Qed.
End Qz3513.

Module Qz3514.
Import Qz3502.
Import Qz3214.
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

Import Qzc5b Qzd4 Qz1 Qz34c0 Qz44f Qz4a Qz23 Qz378 Qz18 Qz2ac Qz5d5 Qz81 Qz3503 Qz350d Qz350e Qz18dd Qz193c Qzf7 Qze3 Qz5 Qz1e Qz159 Qz3206 Qz173 Qz1631 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.







Import Qz3512 Qz3513.
End Qz3514.

Module Qz3515.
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
Import Qzcc1 Qzcb8 Qzfda Qzd4 Qz3 Qz17c Qz34c0 Qz1393 Qzcc3 Qzd57 Qz4a Qz23 Qz31b Qz2aaf Qz1775 Qz18 Qz2e63 Qz2ac Qz5d5 Qze1 Qz81 Qz54 Qz1050 Qze3 Qz5 Qz1e Qz2a8a Qz2a92 Qz5ff Qz2dfc Qz2e64.
Import Qz1f4c Qzcc2.
Open Scope N_scope.
Local Opaque guestAst guest_table evaluate.

Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

Definition receipt_system_writers(start:state 64 HostMemory.HostMemory)lower bo:=
forall call u ls fin rv args,let sys:=set_locals ls(dec_clock u) in
((call=beacon_call /\reached Qz1e.entry_call start beacon_call_site u) \/
(call=history_call /\ exists b z,reached Qz1e.entry_call start beacon_call_site b /\
evaluate(beacon_call,b)=(None,z) /\reached first_system_site b history_call_site u /\
state_frame u=state_frame z /\clock u<=clock z)) ->
call=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args ->
system_call_entry args u sys ->
reached Qz1e.entry_call start call u ->reached call u body sys ->
state_frame sys=state_frame u ->FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) ->
evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
pm_callbacks start sys lower(bo+n2w 32)%w /\
forall v w,reached body sys system_incorporate_then_mark v ->
evaluate(system_incorporate_call,v)=(None,w) ->gas_cell w bo 32=gas_cell v bo 32.
End Qz3515.

Module Qz3516.
Import Base Classical.
Import words alignment.
Import finite_map.
Import alist.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Qz1649 Qz2e9 Qz1c3 Qz118b Qzd4 Qz17c Qz1 Qz784 Qz19cc Qz44f Qzfc Qz23 Qz1ae7 Qzd52 Qz927 Qze0 Qz18 Qz8e9 Qze78 Qz15c7 Qz1dde Qz15e6 Qz1df9 Qz1de1 Qz17ec Qz13a0 Qz5d5 Qz1390 Qze1 Qz81 Qz11c8 Qz321a Qz34f2 Qz321c Qz34f4 Qze3 Qz5 Qz670 Qzd2a Qz1e Qz8f2 Qz159 Qz173.
Open Scope N_scope.
Local Definition edit_cut:=before_mark environment_mark second_account_tail.
Local Definition edit_calls:=Eval vm_compute in fwd_iter 22(Qze78.callees edit_cut).
Local Definition edit_member f:=List.existsb(fun g=>bool_decide(f=g))edit_calls.
Lemma edit_world_check:
List.forallb(Qz17c.entry_ok (strlit "ws") edit_member)(functions guestAst)=true /\
keeps_key (strlit "ws") edit_member edit_cut=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guestAst guest_table.
Lemma edit_world_count {F}(e site:state 64 F):
code e=guest_table ->caller_path environment_mark environment_allocation site second_account_tail e ->
FLOOKUP(globals site)(strlit "ws")=FLOOKUP(globals e)(strlit "ws").
Proof.
intros C Path;destruct(before_mark_state _ _ _ _ _ Path)as(t & Run & E).
rewrite <-(f_equal snd E:globals t=globals site).
exact(run_keeps_key _ _ (proj1 edit_world_check)(edit_cut,e) C (proj2 edit_world_check) _ t Run).
Qed.

Theorem admission_edit_cache input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage:
let base:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start output_init out ->reached output_init out admission_binding price ->
reached admission_binding price second_account_tail s ->caller_path environment_mark environment_allocation e second_account_tail s ->
lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned base key ->has_word s(strlit "sender")key ->w2n tx+72<=w2n storage ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
sender_edits_journal start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf base s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
storage_root_cells tx storage s ->fee_links tx log s ->
(forall world,FLOOKUP(globals s)(strlit "ws")=Some(ValWord world) ->witness_cache_after_workspaces start world) ->
admission_cache s bs pl rows n bo arr tx log buf ->
admission_cache e bs pl rows n bo arr tx log buf /\fee_links tx log e.
Proof.
intros base D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above
LowJ EndJ Edits Layout Scan Root Links Work (world & item & Low & Cache & Place & Gap & Lc).
destruct(Work world(proj1 Cache))as(_ & _ & (digits & Hp & Dig) & nib & K & Nib).
assert(Digits:digit_workspace_before start world).
{ intros w Hw;unfold heap_ptr_at in Hp,Hw;rewrite Hp in Hw;injection Hw as <-;exact Dig. }
set(regions:=admission_regions bs world item base).
assert(Cover:forall b len,regions b len ->w2n world<=w2n b).
{ pose proof Cache as(_ & (_ & Slot) & _ & Room & Ready).
pose proof Place as(_ & _ & _ & tab & _ & _ & _ & _ & Eq & Bound & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
intros b len [[[_ High]|[-> ->]]|[(-> & _)|(Seg & _)]];try lia.
pose proof(instance_segment_after_header _ _ _ Ready _ _ Seg);lia. }
assert(Query:query_owned regions key).
{ split;[exact(proj1 Q)|intros x X;destruct(proj2 Q x X)as(b & len & R & W);exists b,len;exact(conj(or_introl R)W)]. }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Price Site)))as Cs.
destruct(admission_edit_tracked input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage regions
D U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Query Sender Above
ltac:(intros en w At W NB b len O;rewrite(output_descendant_nibble_origin input ctxt s0 k out en _ D Out At)in W;change(FLOOKUP(globals(startup_mpt_state start))nibble_key=Some(ValWord w))in W;rewrite K in W;
injection W as <-;specialize(Cover b len O);lia)
ltac:(intros u v rv At _ _ Run _ b len x O InX;apply(initialized_blob_words input ctxt s0 k u v world rv D Digits
(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Price At))Run);specialize(Cover b len O);unfold contained_word in InX;lia)
ltac:(lia) EndJ
ltac:(intros balance u v r R JU Arg ((Active & Ext & Apart) & Su & Ru) Run Time LogEnd Words;
refine(Edits out price u v balance r bs pl rows n bo arr tx log buf cell dir floor key storage Out Price R Bo JU
_ SB Bs Arr Floor Tx Cell Buf Code Fit Q Arg _ Su Above Ru Run Time LowJ LogEnd);
[intros en w At W NB b len [[_ Hi]|[-> ->]];lia|
split;[exact Active|split;[intros h H b len O;exact(Ext h H b len (or_introl O))|
intros h old fresh H Bl Tr Gr q I b len x k0 O;exact(Apart h old fresh H Bl Tr Gr q I b len x k0(or_introl O))]]])
(conj(admission_region_layout s bs pl rows n bo arr tx log buf world item base Cache Place Lc Layout)(conj Scan Root)) Links)
as((Le & _) & Result & Keep).
split;[|exact Result].
destruct(before_mark_frame _ _ _ _ _ Path)as(last & Run & Fr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(admission_region_cache s e bs pl rows n bo arr tx log buf world item base Low ltac:(lia) Cache Place Gap
(edit_world_count s e Cs Path) _ _ Le Keep).
- rewrite <-(f_equal memaddrs Fr:memaddrs last=memaddrs e);exact Dom.
- rewrite <-(f_equal be Fr:be last=be e);exact Byte.
Qed.
End Qz3516.

Module Qz3517.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2fcf Qz22e9 Qz2fd0 Qz2ef Qz1c3 Qzd7f Qz118b Qz3 Qz1 Qz2d9f Qz44f Qze50 Qz23 Qz1c50 Qze0 Qz18 Qz15c7 Qz1ddc Qz1dde Qz15e6 Qz1de9 Qz13a0 Qz2ac Qz5d5 Qz81 Qz8b8 Qz54 Qz321d Qzbfc Qze3 Qz5 Qz1dec Qz1e Qz8f2 Qz173 Qz1c7 Qz1014 Qz22e7.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import panLang.
Local Abbreviation mark:=(binding_name "sender").
Import extra.
Local Abbreviation check := (function_body guestFn_check_transaction).
Local Abbreviation acct := (function_body guestFn_get_account).
Theorem admission_sender_cached_tail input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf c dir floor key h rv:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start output_init out ->reached output_init out check s ->evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->w2n bs<=floor ->w2n bs<=w2n key ->w2n c+8<=w2n bs ->
w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
has_word s(strlit "sender")key ->aligned 3 key ->w2n h<=w2n key ->sender_empty_rows s tx h ->
query_owned regions key ->ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->
caller_table_links s ->exists next last,reached check s checked_account_tail next /\
evaluate(checked_account_tail,next)=(Some(panSem.Return rv),last) /\state_frame t=state_frame last /\
has_word next(strlit "sender")key /\sender_read_before_edit next tx key /\
ordinary_mark_layout bs pl rows n bo arr tx log buf regions next /\
withdrawal_scan_catalog next bs pl rows n bo arr tx log buf c dir floor /\caller_table_links next /\
(w2n bs<=w2n log ->located_cache start s bs pl rows n bo arr tx log buf ->
located_cache start next bs pl rows n bo arr tx log buf).
Proof.
intros regions D start U P Out Site Run Cut SB Floor KeyLow Cell Buf KeyFit Sender AlignKey Low Empty Q Layout Scan Links.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct ProofBatch0122.Qz2fd0.account_prefix as(Prefix & Pure).
destruct(checked_prefix_path _ _ _ _ Prefix check s s t rv (reached_root _ _) Run)
as(seen & done_ & Path & Seen & Slots & Sub).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Sub)as(t' & Run' & Fm);rewrite Run in Run';injection Run' as <-.
pose proof(arithmetic_prefix_data _ _ _ _ _ Path Pure (proj1 Ms))as Data.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Rs.
pose proof(path_mapped _ _ _ _ M Rs)as Mseen.
assert(Send:has_word seen(strlit "sender")key)by(unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact Sender).
destruct(sender_read_nibble_order input ctxt s0 k seen D Rs)as(bs' & nib & B & Nib & Nlo).
rewrite ProofBatch0122.Qz2fd0.account_binding_shape in Sub,Seen.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Seen Sub)
as(vs & pc & ls & rt & value & mid & last & Args & Look & Enter & Get & Next & Rest & Exit & _).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(acct,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mseen)in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(value' & -> & Name & ->).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Send;rewrite Send in Args;injection Args as <-.
lazymatch type of Next with reached _ _ _ ?st=>set(q:=st)in * end.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
pose proof(reached_return_time _ _ _ _ Enter)as Time;rewrite Run,Get in Time.
destruct(ordinary_lookup_data s seen bs pl rows n bo arr tx log buf regions c dir floor Ms Data
ltac:(rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms)))
ltac:(rewrite(Qze50.reached_byte_order _ _ _ _ Rs);symmetry;exact(Qze50.reached_byte_order _ _ _ _ At))
Layout Scan)as(Ls & Cs).
pose proof Ls as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _);rewrite Bs in B;injection B as <-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame seen en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
assert(EmptyEn:sender_empty_rows en tx h).
{ apply(sender_empty_rows_frame s en tx h);[change(memaddrs seen=memaddrs s);rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms))|
intros;exact(f_equal(fun mem=>mem a)(f_equal fst Data))|exact Empty]. }
pose proof(first_account_marked_return input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key h value
D (reached_trans _ _ _ _ _ _ At Enter) Nib Nlo SB ltac:(lia) ltac:(lia)
ltac:(intros b len [[_ Hi]|[-> ->]];lia) Cell Buf KeyFit U P Ls Ce Q Name AlignKey Low EmptyEn Get ltac:(cbn in Time;lia))as Marked.
assert(Le:caller_table_links en).
{ apply(caller_table_links_frame seen en eq_refl).
exact(caller_table_links_data s seen Data (reached_domain _ _ _ _ Seen)
(Qze50.reached_byte_order _ _ _ _ Seen) Links). }
destruct(admission_account_links input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D (reached_trans _ _ _ _ _ _ At Enter) Nib Nlo SB ltac:(lia) ltac:(lia)
ltac:(intros b len [[_ Hi]|[-> ->]];lia) Cell Buf KeyFit U P Ls Ce Le Q Name Get ltac:(cbn in Time;lia))
as(Lm & Cm & Keep).
exists q,last;split;[exact Next|split;[exact Rest|split;[exact(eq_trans Fm Exit)|]]].
split;[exact Send|split;[exact Marked|split;[exact Lm|]]].
split;[|split;[exact(caller_table_links_frame mid q eq_refl Keep)|]].
2:{ intros Log Cache.
pose proof(located_cache_data start s seen bs pl rows n bo arr tx log buf c dir floor Ms Data
(reached_domain _ _ _ _ Seen)(Qze50.reached_byte_order _ _ _ _ Seen) Scan Cache)as Lc.
exact(account_located_cache input ctxt s0 k out en mid lower bs pl rows n bo arr tx log buf c dir floor key nib value regions
D U P Out (reached_trans _ _ _ _ _ _ Site Enter) Nib Nlo SB Floor Log Cell Buf KeyFit
ltac:(intros b len [[_ Hi]|[-> ->]];lia) Q Name Ls Ce Get ltac:(cbn in Time;lia) Lc). }
exact(withdrawal_scan_catalog_frame mid q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cm).
Qed.
End Qz3517.

Module Qz3518.
Import Base Classical.
Import words alignment.
Import finite_map.
Import alist.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Qzdef Qz121e Qz1c3 Qz118b Qz11e5 Qz3 Qz17c Qz19cc Qz1ae7 Qz18 Qze78 Qz15c7 Qz1dea Qz1df5 Qz1dde Qz15e6 Qz10aa Qz1390 Qze1 Qz81 Qz321c Qz321d Qze3 Qz5 Qz670 Qzd2a Qz1e Qz8f2 Qz159.
Open Scope N_scope.
Local Definition suffix_cut:=Qz1dea.checked_account_tail.
Local Definition suffix_calls:=Eval vm_compute in fwd_iter 22(Qze78.callees suffix_cut).
Local Definition suffix_member f:=List.existsb(fun g=>bool_decide(f=g))suffix_calls.
Lemma suffix_world_check:
List.forallb(Qz17c.entry_ok (strlit "ws") suffix_member)(functions guestAst)=true /\
keeps_key (strlit "ws") suffix_member suffix_cut=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guestAst guest_table.

Theorem suffix_located_cache input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor key:
let base:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out suffix_cut s ->
w2n bs<=floor ->w2n bs<=w2n log ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
ordinary_mark_layout bs pl rows n bo arr tx log buf base s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
evaluate(suffix_cut,s)=(Some(panSem.Return rv),t) ->
located_cache start s bs pl rows n bo arr tx log buf ->
located_cache start t bs pl rows n bo arr tx log buf.
Proof.
intros base D start Out Site Floor Log Cell Buf Early End Layout Scan Run
(Work & world & item & Low & Cache & Place & Gap & Lc).
destruct(Work world(proj1 Cache))as(_ & _ & (digits & Hp & Dig) & _).
assert(Digits:digit_workspace_before start world).
{ intros w Hw;unfold heap_ptr_at in Hp,Hw;rewrite Hp in Hw;injection Hw as <-;exact Dig. }
set(regions:=admission_regions bs world item base).
set(saved:=admission_regions bs world item(fun _ _=>False)).
set(watch:=fun u:state 64 HostMemory.HostMemory=>forall b len a,saved b len ->contained_word b len a ->memory u a=memory s a).
assert(Sub:forall b len,saved b len ->regions b len)by(intros b len [Bad|R];[contradiction|right;exact R]).
assert(Code:forall u v r,reached output_init out(function_body guestFn_get_code)u ->mapped u ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions u ->watch u ->
evaluate(function_body guestFn_get_code,u)=(Some(panSem.Return r),v) ->
(forall b len a,regions b len ->contained_word b len a ->
(w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n a) ->
memory v a=memory u a) ->watch v).
{ intros u v r Here _ L Prev _ Keep b len a R W.
rewrite(Keep b len a (Sub b len R)W);[exact(Prev b len a R W)|].
destruct(output_storage_key_binding input ctxt s0 k out _ u D Out Here)as(block & Name & Key).
destruct L as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _);rewrite Bs in Name;injection Name as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out _ u _ _ D Out Here Bs Key).
destruct R as[Bad|[(-> & ->)|(_ & Later)]];[contradiction| |];unfold contained_word in W;lia. }
assert(Price:forall u v r,reached suffix_cut s blob_price_body u ->
evaluate(blob_price_body,u)=(Some(panSem.Return r),v) ->ordinary_mark_layout bs pl rows n bo arr tx log buf regions u ->
(forall a,w2n bs<=w2n a ->memory v a=memory u a) ->watch u ->watch v).
{ intros u v r Here Exec _ _ Prev b len a R W.
rewrite(initialized_blob_words input ctxt s0 k u v world r D Digits
(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))Exec a);[exact(Prev b len a R W)|].
destruct Cache as(_ & _ & _ & Room & Ready).
destruct R as[Bad|[(-> & _)|(Seg & _)]];[contradiction|unfold contained_word in W;lia|].
pose proof(instance_segment_after_header _ _ _ Ready _ _ Seg);unfold contained_word in W;lia. }
destruct(ordinary_admission_suffix_regions watch input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor regions
D Out Site Floor Cell Buf Early End ltac:(intro H;left;left;split;[apply Qzdef.active_key_region|exact H])
ltac:(intros u v E Prev b len a R W;rewrite E;exact(Prev b len a R W)) Code Price Run
(conj(admission_region_layout s bs pl rows n bo arr tx log buf world item base Cache Place Lc Layout)
(conj Scan(fun _ _ _ _ _=>eq_refl))))as((Active & Ext & Apart) & _ & Keep).
pose proof(path_code _ _ (evaluate_decls_functions _ guestAst s0 D:code start=guest_table) _ _
(reached_trans _ _ _ _ _ _ Out Site))as Cs.
pose proof(run_keeps_key _ _ (proj1 suffix_world_check)(suffix_cut,s) Cs (proj2 suffix_world_check) _ t Run)as Gl.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split;[rewrite Gl;exact Work|].
refine(admission_region_cache s t bs pl rows n bo arr tx log buf world item (fun _ _=>False) Low Log Cache Place Gap Gl Dom Byte _
(fun b len a R W _=>Keep b len a R W)).
split;[exact Active|split].
- intros h H b len R;exact(Ext h H b len(Sub b len R)).
- intros h old fresh H Bl Tr Gr q I b len x k0 R;exact(Apart h old fresh H Bl Tr Gr q I b len x k0(Sub b len R)).
Qed.
End Qz3518.

Module Qz3519.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz22e9 Qz34dc Qz1c3 Qz1623 Qz118b Qz3 Qz1 Qz784 Qz44f Qz31b Qze0 Qz15c7 Qz1df6 Qz1dde Qz15e6 Qz1de9 Qz13a0 Qz5d5 Qze1 Qz81 Qz54 Qz3517 Qz321d Qz3518 Qze3 Qz5 Qz1e Qz161d Qz8f2 Qz173 Qz22e7.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import panLang.
Local Abbreviation mark:=(binding_name "sender").
Import extra.
Local Abbreviation check := (function_body guestFn_check_transaction).
Theorem price_binding_cache input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key h:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start output_init out ->reached output_init out admission_binding p ->
caller_path environment_mark environment_allocation e admission_binding p ->lower<=clock e ->
w2n sponge_frontier<=w2n bs ->w2n bs<=floor ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->
has_word p(strlit "sender")key ->aligned 3 key ->w2n h<=w2n key ->sender_empty_rows p tx h ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->
caller_table_links p ->exists bound,child_run admission_binding p after_check bound /\caller_path environment_mark environment_allocation e after_check bound /\

caller_table_links bound /\
(w2n bs<=w2n log ->located_cache start p bs pl rows n bo arr tx log buf ->
located_cache start bound bs pl rows n bo arr tx log buf).
Proof.
intros regions D start U P Out Site Path Cut SB Floor Code Tx Low Buf Fit Q Sender Al HKey Empty Lp Cp Links.
destruct(cut_binding_edge environment_mark environment_allocation e p (strlit "price")(Comb[One;One;One;One])
(strlit "check_transaction")tx_args after_check eq_refl Path)as(pc & ls & rt & value & z & Call & Run & Edge & Tail).
assert(C:code p=guest_table)by(exact(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _
(reached_trans _ _ _ _ _ _ Out Site))).
destruct Call as(vs & Args & Look & Tick).
pose proof(mapped_body p _ _ _ _ _ _ _ _ C ProofBatch0086.Qz1df6.check_decl Look)as ->.
set(en:=set_locals ls(dec_clock p))in *.
assert(Slot:FLOOKUP(locals en)(strlit "sender")=FLOOKUP(locals p)(strlit "sender"))by(exact(ProofBatch0086.Qz1df6.check_sender_argument p vs check ls rt C Args Look)).
assert(Here:reached output_init out check en).
{ eapply reached_child;[exact Site|];eapply bound_run with(rt:=rt);exists vs;exact(conj Args(conj Look Tick)). }
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Time.
change(clock e<=clock z)in Time.
assert(Se:has_word en(strlit "sender")key)by(unfold has_word;rewrite Slot;exact Sender).
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame p en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cp)).
destruct(admission_sender_cached_tail input ctxt s0 k out en z lower bs pl rows n bo arr tx log buf c dir floor key h value
D U P Out Here Run ltac:(lia) SB Floor ltac:(lia) Low Buf ltac:(lia) Se Al HKey Empty Q Lp Ce (caller_table_links_frame p en eq_refl Links))
as(next & last & Visit & End & Final & Send & Sm & Lm & Cm & Live & FirstCache).
pose proof Empty as(_ & Htx & _).
destruct(linked_admission_suffix input ctxt s0 k out next last value bs pl rows n bo arr tx log buf c dir floor key D
Out (reached_trans _ _ _ _ _ _ Here Visit) Floor Low Buf Code Tx Al ltac:(lia) End (conj Lm(conj Cm Live)))as(Lz & Cz & Sz).
set(bound:=set_var(strlit "price")value(set_locals(locals p)z))in *.
exists bound;split;[exact Edge|split;[exact Tail|]].

split;[exact(caller_table_links_frame last bound Final Sz)|].
intros Log Cache.
change(located_cache start(state_frame z)bs pl rows n bo arr tx log buf).
rewrite Final.
exact(suffix_located_cache input ctxt s0 k out next last value bs pl rows n bo arr tx log buf c dir floor key D
Out (reached_trans _ _ _ _ _ _ Here Visit) Floor Log Low Buf Code Tx Lm Cm End (FirstCache Log Cache)).
Qed.
End Qz3519.

Module Qz351a.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2fcf Qz22e9 Qz2fd0 Qz2ef Qz1c3 Qz1623 Qzb04 Qz118b Qzd4 Qz3 Qz1 Qz158 Qz784 Qz44f Qze50 Qz23 Qz31b Qze0 Qz18 Qz15c7 Qz1df8 Qz1ddc Qz1dde Qz15e6 Qz1df9 Qz1de1 Qz1099 Qz13a0 Qz2ac Qz5d5 Qz81 Qz321d Qze3 Qz5 Qz1e Qz161d Qz8f2 Qz173 Qz1014 Qz22e7.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import panLang.
Import extra.
Local Abbreviation mark:=(binding_name "acct").
Definition second_account_site:=match first_before mark environment_mark after_check with Some q=>q|None=>Skip end.
Theorem second_account_cached_return input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start output_init out ->reached output_init out after_check p ->
caller_path environment_mark environment_allocation e after_check p ->lower<=clock e ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n arr ->w2n(block_key_address bs)+52<=w2n arr+128 ->
w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word p(strlit "sender")key ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->
caller_table_links p ->
exists bound,reached after_check p second_account_tail bound /\
caller_path environment_mark environment_allocation e second_account_tail bound /\
has_word bound(strlit "sender")key /\ordinary_mark_layout bs pl rows n bo arr tx log buf regions bound /\
withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor /\caller_table_links bound /\
(w2n bs<=w2n log ->located_cache start p bs pl rows n bo arr tx log buf ->
located_cache start bound bs pl rows n bo arr tx log buf) /\
(forall storage,w2n tx+72<=w2n storage ->storage_root_cells tx storage p ->storage_root_cells tx storage bound).
Proof.
intros regions D start U P Out Site Path Cut SB Order Key Fl Tx Low Buf Fit Q Sender Layout Scan Links.
destruct ProofBatch0086.Qz1df9.shape_checks as(First & Pure & Slots & Shape).
destruct(split_caller_path mark environment_mark _ _ _ _ _ Path First)as(s & Head & Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as S.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Mp.
pose proof(path_mapped _ _ _ _ Mp Seen)as Ms.
pose proof(arithmetic_prefix_data _ _ _ _ _ Head Pure(proj1 Mp))as Data.
assert(Send:has_word s(strlit "sender")key)by(unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Head Slots);exact Sender).
rewrite Shape in Tail,Seen.
destruct(cut_binding_edge environment_mark environment_allocation e s (strlit "acct") One (strlit "get_account")
[Var Local(strlit "sender")] second_account_tail eq_refl Tail)as(pc & ls & rt & value & z & Call & Run & Edge & End).
set(en:=set_locals ls(dec_clock s)) in *.
destruct Call as(vs & Args & Look & Tick).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Ms) Fn Look)as ->.
assert(Here:reached output_init out(function_body guestFn_get_account) en).
{ eapply reached_child;[exact S|rewrite Shape;eapply bound_run with(rt:=rt);exists vs;auto]. }
rewrite(proj1 Ms)in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(arg & -> & Name & _).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Send;rewrite Send in Args;injection Args as <-.
destruct(output_nibble_order input ctxt s0 k out _ en D Out Here)as(owner & nib & B & Nib & Nlo).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ End))as Time;change(clock e<=clock z)in Time.
eexists;split;[exact(reached_child _ _ _ _ _ _ Seen Edge)|split;[exact End|]].
split;[exact Send|].
destruct(ordinary_lookup_data p s bs pl rows n bo arr tx log buf regions c dir floor Mp Data
ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp)))
(Qze50.reached_byte_order _ _ _ _ (cut_path_reaches _ _ _ _ _ Head)) Layout Scan)as(Ls & Cs).
pose proof Ls as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _).
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as <-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
pose proof(caller_table_links_data p s Data
ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp)))
(Qze50.reached_byte_order _ _ _ _ (cut_path_reaches _ _ _ _ _ Head)) Links)as Live.
destruct(admission_account_links input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D (reached_trans _ _ _ _ _ _ Out Here) Nib Nlo SB ltac:(lia) ltac:(lia) ltac:(intros b len [[_ Hi]|[-> ->]];lia)
Low Buf ltac:(lia) U P Ls Ce (caller_table_links_frame s en eq_refl Live) Q Name Run ltac:(lia))as(Lz & Cz & LinksZ).

split;[exact Lz|split;[exact(withdrawal_scan_catalog_frame z (set_var(strlit "acct")value(set_locals(locals s)z)) _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)|split;[exact(caller_table_links_frame z (set_var(strlit "acct")value(set_locals(locals s)z)) eq_refl LinksZ)|]]].
split.
- intros Log Cache.
pose proof(located_cache_data start p s bs pl rows n bo arr tx log buf c dir floor Mp Data
ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp)))
(Qze50.reached_byte_order _ _ _ _ (cut_path_reaches _ _ _ _ _ Head)) Scan Cache)as Lc.
exact(account_located_cache input ctxt s0 k out en z lower bs pl rows n bo arr tx log buf c dir floor key nib value regions
D U P Out Here Nib Nlo SB ltac:(lia) Log Low Buf ltac:(lia)
ltac:(intros b len [[_ Hi]|[-> ->]];lia) Q Name Ls Ce Run ltac:(lia) Lc).
- intros storage Above Empty.
assert(Ee:storage_root_cells tx storage en).
{ change(storage_root_cells tx storage s);unfold storage_root_cells,root_known_empty,gas_cell;rewrite(f_equal fst Data:memory s=memory p);exact Empty. }
exact(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key storage value
D (reached_trans _ _ _ _ _ _ Out Here) Nib Nlo SB ltac:(lia) ltac:(lia) ltac:(intros b len [[_ Hi]|[-> ->]];lia)
Low Buf ltac:(lia) U P Ls Ce Q Name Run ltac:(lia) ltac:(lia) Above Ee).
Qed.
End Qz351a.

Module Qz351b.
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
Import Qzd64 Qz34e1 Qz31fa Qzfda Qz1c3 Qzd54 Qz8b7 Qz1623 Qz17c Qz1 Qz450 Qz784 Qz2d9a Qz32a Qz23 Qz31b Qz6ad Qz876 Qze0 Qz18 Qz2d90 Qz2d9b Qz1dde Qz15e6 Qz2d7a Qz1de9 Qz10aa Qz5d5 Qz2da1 Qz13a3 Qze1 Qz8c7 Qz81 Qz321a Qz34f2 Qz34f3 Qz3516 Qz34f4 Qz321d Qz3519 Qz351a Qze3 Qz5 Qz2325 Qz1e Qz173 Qz22e7.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Theorem admission_to_environment_cache input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
admission_index_path start pre m e first lower bs pl rows n bo arr ws cells ->
caller_path(binding_name "price")admission_binding p(transaction_after_fresh false)m ->
caller_path environment_mark environment_allocation e admission_binding p ->

caller_table_links p ->sender_edits_journal start lower ->
(forall tx log buf,FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) ->
active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
located_cache start p bs pl rows n bo arr tx log buf) ->
exists tx log buf,FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) /\
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) /\
located_cache start e bs pl rows n bo arr tx log buf /\fee_links tx log e.
Proof.
intros D start U P (Root & Fresh & Path & Cut & Mf & Catalog & Receipt & Seed & Sp & Cells & Low & Initial & Ptr & Gap) Head Tail PriceLinks Edits SeedCache.
pose proof Cells as(c & InC).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
pose proof Initial as(OutPre & PreCats).
assert(Tm:lower<=clock m)by(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia).
destruct(fresh_transaction_catalog_with_journal start pre m false lower bo arr pl rows n bs c M B U P Root Fresh Tm
(PreCats c InC)(Low c InC))as(tx & log & buf & dir & floor & Journal & Step & Cm & Floor & BufLow & Al & Buf & Group & Scan & Name).
destruct(ordinary_fresh_invariant_reach start lower bo arr pl rows n bs cells pre m M B U P Root Fresh Tm Cells Low Initial)
as(Im & FreshTables).
pose proof(reached_trans _ _ _ _ _ _ Root Step)as At.
assert(FreshSite:reached Qz1e.entry_call start Qz8c7.fresh_tx_call pre)
by(eapply reached_child;[exact Root|apply seq_left_run]).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A;pose proof(reached_trans _ _ _ _ _ _ At A)as Rp.
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct Catalog as((_ & _ & Pl & _) & _ & _ & h & tab & parts & records & zones & kb & lo & _ & _ & _ & _ & _ & Code & _).
destruct Receipt as(pub & rcs & count & _ & _ & _ & Margin & Rc & End & _).
destruct(ordinary_admission_storage input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor
D U P At ltac:(lia) Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia) Margin Ptr Gap FreshSite Fresh)
as(key & storage & Sender & Fit & Q & L & Cs & Sl & Rt & Order).
destruct ProofBatch0117.Qz2d7a.admission_after_output as(Closed & Allowed & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Allowed Bad Rp)as(cmd & out & Marked & Ro & Site).
pose proof(reached_selected alloc_output_mark _ _ _ _ (proj1 M) Ro Marked)as I;destruct block_output_dominates_messages as(_ & _ & _ & Only & _).
rewrite Only in I;destruct I as[<-|[]].
destruct(admission_sender_empty_rows input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor
D U P At ltac:(lia) Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia) Margin Ptr Gap FreshSite Fresh)
as(key0 & hi & Sender0 & KeyAlign & Fit20 & HKey & Ts & Empty).
unfold has_word in Sender,Sender0;rewrite Sender in Sender0;injection Sender0 as <-.
destruct(price_binding_marked_sender input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key hi
D U P Ro Site Tail Cut ltac:(lia) ltac:(lia) Code ltac:(lia) (Low c InC) Buf Fit Q Sender KeyAlign HKey Empty L Cs)
as(bound0 & Edge & TailB & Sb & Mb & Lb & Cb & CheckStorage).
pose proof(reached_child _ _ _ _ _ _ Site Edge)as Rb.

destruct(price_binding_cache input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key hi
D U P Ro Site Tail Cut ltac:(lia) ltac:(lia) Code ltac:(lia) (Low c InC) Buf Fit Q Sender KeyAlign HKey Empty L Cs PriceLinks)
as(bound & Edge0 & _ & Links & PriceCache).
assert(E:bound0=bound)by exact(price_child_unique p bound0 bound (path_code _ _ (proj1 M) _ _ Rp) Edge Edge0).
subst bound0.
destruct(second_account_cached_return input ctxt s0 k out bound e lower bs pl rows n bo arr tx log buf c dir floor key
D U P Ro Rb TailB Cut ltac:(lia) ltac:(lia) ltac:(lia) Floor ltac:(lia) (Low c InC) Buf Fit Q Sb Lb Cb Links)
as(q & Qsite & Final & Sq & Lq & Cq & Mq & LookupCache & LookupStorage).
pose proof(reached_child _ _ _ _ _ _ (reached_root admission_binding p) Edge)as StepB.
pose proof Empty as(_ & Htx & _).
pose proof(reached_trans _ _ _ _ _ _ StepB Qsite)as Second.
pose proof(reached_trans _ _ _ _ _ _ Step A)as FromPre.
pose proof(path_code _ _ (proj1 M) _ _ Root)as PreCode.
destruct OutPre as(hp & sk & block & ref & _ & _ & _ & Arr & (Bo & _) & _).
assert(BoP:FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ PreCode
(eq_refl:keeps_key(strlit "bo")outside_block_callers tx_body=true) FromPre));exact Bo. }
assert(Jp:FLOOKUP(globals p)(strlit "journal")=Some(ValWord log)).
{ rewrite(proj2(reached_keeps_key _ _ (proj2(proj1 journal_globals_fixed)) _ _ _ _ PreCode
(eq_refl:keeps_key(strlit "journal")after_init_name tx_body=true) FromPre));exact Journal. }
destruct(price_journal_and_key start p lower bo M B U P Rp ltac:(lia) BoP)as(scratch & actual & ScratchEnd & LogEnd & Names).
destruct(Names _ _ (reached_root admission_binding p))as(J0 & _);rewrite Jp in J0;injection J0 as <-.
pose proof(CheckStorage storage ltac:(lia) Floor Order (conj Sl Rt))as Eb.
pose proof(LookupStorage storage Order Eb)as Eq.

set(regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key).
pose proof Lq as((_ & _ & _ & _ & _ & _ & _ & _ & Bq & Tq & _) & _).
pose proof(initialized_output_storage_order input ctxt s0 k out _ q bs scratch D Ro
(reached_trans _ _ _ _ _ _ Site Second) Bq (proj2(proj2(Names _ _ Second))))as StartJ.
pose proof(admission_owner_seed pre m q bs tx log PreCode Fresh
(reached_trans _ _ _ _ _ _ A Second) Bq Tq ltac:(lia) Mq)as Old.

destruct(LookupCache ltac:(lia) (PriceCache ltac:(lia) (SeedCache tx log buf Journal Name Group)))as(Work & Cache).
destruct(admission_edit_cache input ctxt s0 k out p q e lower bs pl rows n bo arr tx log buf c dir floor key storage
D U P Ro Site Second Final Cut BoP (proj1(Names _ _ Second)) ltac:(lia) ltac:(lia) ltac:(lia) Floor ltac:(lia)
(Low c InC) Buf ltac:(lia) Fit Q Sq Order ltac:(lia) ltac:(lia) Edits Lq Cq Eq (conj Mq Old) Work Cache)
as(Result & Live).
exists tx,log,buf;split.
- destruct Result as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & _ & _ & _ & Te & _) & _);exact Te.
- refine(conj(proj1(Names _ _ (cut_path_reaches _ _ _ _ _ Tail)))(conj (conj _ Result) Live)).
intros w W;apply Work;rewrite <- (edit_world_count q e (path_code _ _ (path_code _ _ (proj1 M) _ _ Rp) _ _ Second) Final);exact W.
Qed.
End Qz351b.

Module Qz351c.
Import Qz173 Qze3.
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
Import HostMemory.
Import Qzd65 Qzddb Qz1c09 Qz1f38 Qz26d6 Qz2e9 Qz8b7 Qz142c Qz1623 Qz17c Qz784 Qz19cc Qz44f Qzfc Qzd52 Qz281d Qze0 Qz18 Qze78 Qz15c7 Qz15c8 Qz1390 Qz13a3 Qze1 Qz81 Qz3214 Qz3218 Qz3219 Qzd66 Qzf7 Qz5 Qz670 Qzc08 Qz1e Qz161d Qz8f2 Qz159 Qz19d1 Qzc0d.
Open Scope N_scope.

Import Qz321a Qz3220 Qz1e07 Qzd64 Qz1767 Qz6aa Qzc09 Qzc0c Qz10e4 Qzd60 Qzd5b Qz10e0 Qz10e3 Qz378 Qz11c8 Qz54.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem warming_entry_cache (start e site:S)bs arr:
code e=guest_table ->caller_path process_message_binding invoke_message site environment_allocation e ->
(forall prop,represented_rows e bs prop ->represented_rows site bs prop) ->
warming_state_frame e site ->
(forall h x,heap_ptr_at e h ->w2n sponge_frontier<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x) ->
entry_cache start e bs arr ->entry_cache start site bs arr.
Proof.
intros Code Tail Rows ((h & top & H & Ptr & Grow) & _ & Dom & Byte & _) Keep
(hp & world & item & P & Work & Cache & Place & Gap).
unfold heap_ptr_at in P;rewrite H in P;injection P as <-.
pose proof Work as(Low & _).
pose proof(cache_regions_fit e h world item (N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Low) Cache)as Fit.
specialize Keep with (h:=h).
exists top,world,item;refine(conj Ptr(conj Work(conj _(conj _ _)))).
- refine(cache_regions_frame e site h top world item Cache (proj1 Grow) (warm_world_count e site Code Tail) Dom Byte _).
intros b len a Seg Cell;pose proof(Fit b len Seg)as(_ & _ & B).
apply(Keep a H);unfold contained_word in Cell;[|lia].
destruct Seg as[(-> & _)|Sg];[lia|].
destruct Cache as(_ & _ & _ & Room & Ready).
pose proof(instance_segment_after_header _ _ _ Ready _ _ Sg);lia.
- apply(placed_cache_frame e site h world bs item Cache Place).
intros a L U;apply(Keep a H);lia.
- intros b len Seg;destruct(Gap b len Seg)as[Old|[New Sep]];[now left|right;split;[exact New|]].
exact(Rows _ Sep).
Qed.

Import Qzbb4 Qzbb5 Qzfe5 Qzae5 Qz318 Qz3502 Qz3214.
End Qz351c.

Module Qz351d.
Import Qz2ac.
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
Import Qz34e1 Qz31fa Qz34e2 Qzfda Qz1c3 Qzd54 Qz1623 Qz118b Qz3 Qz17c Qz1 Qz450 Qz784 Qz44f Qz2d9a Qz32a Qz23 Qz31b Qz6ad Qzd52 Qz876 Qze0 Qz18 Qz8e9 Qz15c7 Qz2d90 Qz2d9b Qz1dde Qz15e6 Qz2d7a Qz1de9 Qz1de1 Qz10aa Qz13a0 Qz5d5 Qz2da1 Qz13a3 Qze1 Qz8c7 Qz81 Qz34f2 Qz34f3 Qze3 Qz5 Qz670 Qz2310 Qz2325 Qz1e Qz8f2 Qz173 Qz22e7.
Import Qz3214.
Open Scope N_scope.
Import Qz321d Qz351b Qz321a Qz3501 Qz34fc Qz3500 Qz34d7 Qz1281 Qzd64 Qz8b7.


Import Qz321e Qz321f Qz3220 Qz1c09 Qzc0d Qzc08 Qz10e4 Qz1255 Qz3202 Qzd5d.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma located_entry_cache (start e:S) bs pl rows n bo arr tx log buf:
located_cache start e bs pl rows n bo arr tx log buf ->entry_cache start e bs arr.
Proof.
intros (Work & world & item & Low & Cache & Place & Gap &
(hp & old & fresh & H & _ & _ & _ & Fit & _ & _ & Block & Tx & _ & Group & _) & _ & Apart).
exists hp,world,item;refine(conj H(conj (Work world(proj1 Cache))(conj _(conj Place _)))).
- exact(cache_regions_frame e e tx hp world item Cache ltac:(lia) eq_refl eq_refl eq_refl (fun _ _ _ _ _=>eq_refl)).
- intros b len Seg;destruct(proj2(proj2(Gap b len Seg)))as[Early|Late];[now left|right;split;[exact Late|]].
intros top xs Slots Ready r In c k Sg.
assert(Eq:xs=old).
{ apply(bound_instance_list_unique e top hp bs _ xs old Slots Block Ready).
intros q I;exact(proj1(proj1 Group q (in_or_app _ _ _ (or_introl I)))). }
subst xs;exact(Apart hp old fresh H Block Tx Group r (in_or_app _ _ _ (or_introl In)) b len c k (or_intror Seg) Sg).
Qed.

Theorem indexed_entry_to_environment input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
admission_index_path start pre m e first lower bs pl rows n bo arr ws cells ->
linked_block_index pre bs ->entry_cache start pre bs arr ->
entry_cache start e bs arr /\
exists tx log buf,FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) /\
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) /\
admission_cache e bs pl rows n bo arr tx log buf.
Proof.
intros D start U P Path Index Cache.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof Path as(Root & Fresh & Route & Cut & _ & _ & _ & _ & _ & (cell & InC) & _ & (_ & Cats) & _).
assert(At:reached Qz1e.entry_call start Qz8c7.fresh_tx_call pre)
by(eapply reached_child;[exact Root|apply seq_left_run]).
assert(Time:lower<=clock pre)by(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Route));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(observed_block_allocation _ _ start pre lower ProofBatch0127.Qz3202.transaction_output_observer M Base U P Root Time)
as(other & init & Bo & Init & Ptr0 & To).
pose proof(admission_fresh_index start pre m e first lower bs pl rows n bo arr ws cells M Base U P Path Index)as LiveIndex.
destruct(admission_price_links input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells D U P Path LiveIndex)
as(p & Head & Tail & Tp & Live).
pose proof(fresh_cache_price_at input ctxt s0 k e lower pre m first bs pl rows n bo arr ws cells p D U P Path
(fun tx log buf J Name Active=>prior_cache_allocate start pre m lower bs pl rows n bo arr tx log buf M Base U P At Time Fresh
(catalog_entry_prior input ctxt s0 k init _ pre bs bo arr pl rows n cell log D Init To (Cats cell InC) J Cache) Active)
Head Tail Tp Live)as Price.
destruct(admission_to_environment_cache input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p
D U P Path Head Tail Live (sender_edits_from_writes input ctxt s0 k lower D U P sender_write_history) Price)
as(tx & log & buf & Ts & J & Located & _).
split;[|exists tx,log,buf;exact(conj Ts(conj J(proj2 Located)))].
exact(located_entry_cache start e bs pl rows n bo arr tx log buf Located).
Qed.

Import Qz351c Qz3502 Qz1767 Qz161d Qz142c Qz1e07 Qzf7.

Definition admission_links (start:S) lower:=
forall pre m env first bs pl rows n bo arr ws cells,
admission_index_path start pre m env first lower bs pl rows n bo arr ws cells ->
linked_block_index pre bs.

Definition admission_packet (start site:S) lower bs :=
exists e pl rows n bo arr tx log buf,admission_route start site e lower /\
FLOOKUP(globals site)(strlit "ts")=Some(ValWord tx) /\
FLOOKUP(globals site)(strlit "journal")=Some(ValWord log) /\
admission_cache e bs pl rows n bo arr tx log buf.

Definition admitted_invocation (start en site:S)lower bs arr:=
(exists e,indexed_admission start site e lower) /\
(admission_links start lower ->entry_cache start en bs arr ->entry_cache start site bs arr /\admission_packet start site lower bs).

Theorem admission_cache_at_invocation input ctxt s0 k en m e site first lower bs pl rows n bo arr ws cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
admission_index_path start en m e first lower bs pl rows n bo arr ws cells ->
caller_path process_message_binding invoke_message site(transaction_after_fresh false)m ->
admission_route start site e lower ->
(forall prop,represented_rows e bs prop ->represented_rows site bs prop) ->
admitted_invocation start en site lower bs arr.
Proof.
intros D start U P Index Path Via Rows.
split.
{ exists e;split;[exact Via|exists en,m,first,bs,pl,rows,n,bo,arr,ws,cells;exact Index]. }
intros Links Cache.
destruct(indexed_entry_to_environment input ctxt s0 k en m e first lower bs pl rows n bo arr ws cells
D U P Index (Links en m e first bs pl rows n bo arr ws cells Index) Cache)as(Ready & tx & log & buf & Ts & J & Layout).
split.
2:{ exists e,pl,rows,n,bo,arr,tx,log,buf;split;[exact Via|].
destruct Via as(_ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & Keys) & _).
rewrite (Keys (strlit "ts")(or_introl eq_refl)),
(Keys (strlit "journal")(or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))).
exact(conj Ts(conj J Layout)). }
destruct Index as(R & Fresh & PathE & _).
assert(First:first_before environment_mark process_message_binding(transaction_after_fresh false)=Some environment_allocation)
by(vm_compute;reflexivity).
destruct(split_caller_path environment_mark process_message_binding _ _ _ _ _ Path First)as(other & Head & Tail).
pose proof(caller_path_deterministic _ _ _ _ _ _ Head PathE)as ->.
destruct Via as(_ & _ & _ & _ & _ & _ & _ & _ & Frame & Keep).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(mapped_preserved _ _ _ _ Fresh (path_mapped _ _ _ _ M R))as Mm.
exact(warming_entry_cache start e site bs arr (path_code _ _ (proj1 Mm) _ _ (cut_path_reaches _ _ _ _ _ PathE)) Tail Rows Frame Keep Ready).
Qed.
End Qz351d.

Module Qz351e.
Import Qz3502.
Import Qz3214.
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
Import Qz2ac Qz2de6 Qze3 Qz4a Qz4a6 Qz15eb Qz15ea Qzfdf Qz2320 Qzfda Qz17c Qzd4 Qz175.
Import Qzcb8 Qz1c2 Qz1623 Qz1 Qz1393 Qz450 Qz784 Qz1655 Qz19d2 Qz44f Qz2dfb Qz2db2 Qz2db1 Qz23 Qz31b Qzd52 Qz281d Qz174a Qz2df0 Qze0 Qz18 Qz2d9b Qz1768 Qz5d5 Qz13a3 Qz8c7 Qz81 Qz1652 Qzf7 Qz5 Qz1e Qz8f2 Qz159 Qz173 Qz1615 Qz1345 Qz1e06 Qz2d97 Qz2d96 Qz1fe3 Qz4f.
Import Qz3211 Qz1656 Qz1638.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import Qz3513 Qz2e5e Qz176f.
Import Qz351d.
Theorem receipt_invocation_catalog input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=transaction_request_invariant bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory) in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start beacon_call_site b ->lower<=clock b ->has_word b(strlit "pl")pl ->
mapped first ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->receipt_catalog_seed start first bs pl rows n bo arr ->
encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->w2n(block_key_address bs)+64<=w2n arr+128 ->
(forall init,reached Qz1e.entry_call start(Seq tx_loop tx_loop_tail)init ->guarded_transaction_state first bo arr pl rows n bs ws init) ->
(forall u v rv,reached Qz1e.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guarded_transaction_state first bo arr pl rows n bs ws u ->guarded_transaction_state first bo arr pl rows n bs ws v) ->
(forall iter,lower<=clock iter ->reached Qz1e.entry_call start tx_iteration iter ->iteration_input_bounded iter /\iteration_descriptor_ceiling iter) ->
(forall pre mid e a mv,reached Qz1e.entry_call start tx_body pre ->inv pre ->evaluate(Qz8c7.fresh_tx_call,pre)=(None,mid) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->lower<=clock e ->
caller_path mark_msg msg_node a environment_allocation e ->caller_path mark_msg msg_node a(transaction_after_fresh false)mid ->
lower<=clock a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->warming_anchor_inputs a /\environment_recipient_seed e) ->
forall en sc,reached Qz1e.entry_call start tx_body en ->reached tx_body en invoke_message sc ->lower<=clock sc ->
admitted_invocation start en sc lower bs arr /\
(88<=w2n bs ->w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+52<=w2n bo ->
block_environment_rows en bs bo ->fee_at_message start en sc bo arr pl rows n bs ws) /\
inv sc /\warmed_catalog_range start sc bo arr pl rows n bs ws bo /\
(FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->
w2n(block_key_address bs)+52<=w2n bo ->gas_cell sc bo 32=gas_cell en bo 32).
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Sponge BsBo Code Init Body Spans Warm.
assert(EnvS:forall pre mid e,reached Qz1e.entry_call start tx_body pre ->inv pre ->evaluate(Qz8c7.fresh_tx_call,pre)=(None,mid) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->lower<=clock e ->
environment_protects_interval e bs pl rows n bo arr bo /\environment_recipient_seed e /\environment_input_recipient e bs /\creation_count_source e lower).
{ intros pre mid e Rpre _ Fresh Path Time.
exact(guarded_environment_seeds input ctxt s0 k first lower bs pl rows n bo arr ws D U P Init
(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia) Gu)Spans Mf Seed Low Sponge BsBo BoArr Code pre mid e Rpre Fresh Path Time).
}
intros en sc Ren Visit TimeS.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
destruct receipt_index_checks as(Ex & Check & _).
pose proof(binding_spine_path _ _ Ex _ Check _ _ _ (proj1(path_mapped _ _ _ _ M Ren)) Visit eq_refl)as Way.
rewrite tx_body_split in Way.
destruct(caller_path_seq_inv _ _ _ _ _ _ Way route_mark_tx_body)as(mid & Fresh & Route).
pose proof(caller_path_retag transaction_route_mark process_message_binding _ _ _ _ Route binding_invoke retag_prop)as Path.
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path))as Tsm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tme.
destruct(guarded_transaction_entry start first lower bo arr pl rows n bs ws en M B U P Init Body Ren ltac:(lia))as(Men & Ien & Word & Rows).
destruct(ordinary_fresh_invariant_reach start lower bo arr pl rows n bs(fun c=>c=ws)en mid M B U P Ren Fresh ltac:(lia)
(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Ien)as(Im & Tables).
destruct(ordinary_prefix_layout_links_reach input ctxt s0 k b first lower bs pl rows n bo arr ws(fun c=>c=ws)D U P Beacon TimeB Name
Mf Catalog Receipt Seed(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Warm en mid sc Ren Ien(conj Word Rows)Fresh Path TimeS Im Tables)
as(_ & InvSite & _ & e & PathE & TimeE & FrameE & _ & Older & RowFrame & Cat).
destruct(EnvS en mid e Ren Ien Fresh PathE TimeE)as(Prot & RS & IR & Cnt).
split.
{ destruct(initialized_beacon_spans input ctxt s0 k b lower D U P TimeB Beacon)as(other & hdr & block & count & _ & _ & Sp & Pl & _).
unfold has_word in Name,Pl;rewrite Name in Pl;injection Pl as <-.
assert(Fsite:reached Qz1e.entry_call start Qz8c7.fresh_tx_call en)
by(eapply reached_child;[exact Ren|apply seq_left_run]).
destruct(ordinary_fresh_receipt_guards start en mid lower bs pl rows n bo arr ws M B U P
ltac:(lia) Fsite Fresh (proj2 Ien ws eq_refl) Rows)as(Keep & Gap).
refine(admission_cache_at_invocation input ctxt s0 k en mid e sc first lower bs pl rows n bo arr ws (fun c=>c=ws)
D U P _ Path _ RowFrame).
{
assert(LowCell:forall c,c=ws ->w2n c+8<=w2n bs)by(intros c ->;exact Low).
exact(conj Ren(conj Fresh(conj PathE(conj TimeE(conj Mf(conj Catalog(conj Receipt(conj Seed(conj Sp
(conj (ex_intro _ ws eq_refl)(conj LowCell(conj Ien(conj (eq_trans Keep Word) Gap))))))))))))). }
exists en,mid;refine(conj Ren(conj Fresh(conj PathE(conj Path(conj TimeE(conj _ (conj FrameE Older))))))).
exact(admission_heap_at_environment input ctxt s0 k first en mid e lower bs pl rows n bo arr ws
D U P Ren Fresh PathE TimeE Mf Catalog Receipt Seed Sp Low Ien (eq_trans Keep Word) Gap). }
split.
{ intros Bs88 KeyLo KeyBound Gap.
destruct(guarded_beneficiary_environment_reach input ctxt s0 k first en mid e lower bs pl rows n bo arr ws
D U P Init (fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia) Gu) (fun iter Ti Ri=>proj1(Spans iter Ti Ri))
Ren Fresh PathE TimeE Mf Seed Low Sponge Bs88 KeyLo KeyBound BoArr Gap)
as(GapE & Interval & env & hp & KeepE & Floor & Fit & Hp & _ & Loc).
split;[exact InvSite|split;[split|split]].
- exact(Cat (block_key_address bs) ltac:(lia) ltac:(lia)
(conj(lowered_interval_protected e bs pl rows n bo arr Interval)(conj RS IR))Cnt ws eq_refl).
- exact(proj2(proj2(Loc _ _ Visit))).
- exact(RowFrame _ GapE).
- intros other Named;rewrite(proj1(Loc _ _ (reached_root _ _)))in Named;injection Named as <-.
exact(eq_trans(Older _ _ Hp Floor Fit)KeepE). }
split;[exact InvSite|].
split;[exact(Cat bo BoLo BoArr(conj Prot(conj RS IR))Cnt ws eq_refl)|].
intros Bo Key.
destruct(guarded_environment_layout_reach input ctxt s0 k first en mid e lower bs pl rows n bo arr ws
D U P Init (fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia) Gu) (fun iter Ti Ri=>proj1(Spans iter Ti Ri))
Ren Fresh PathE TimeE Mf Seed Low Sponge BsBo BoArr Code)as(_ & _ & Kept & _).
assert(Re:reached tx_body en environment_allocation e).
{ rewrite tx_body_split;eapply reached_trans;[|exact(cut_path_reaches _ _ _ _ _ PathE)].
eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]. }
destruct(block_record_above_sponge _ _ start e lower environment_after_block M B U P
(reached_trans _ _ _ _ _ _ Ren Re) TimeE)as(out & hp & NameE & Hp & Front & Floor).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ (proj1 Men)
(eq_refl:keeps_key(strlit "bo")outside_block_callers tx_body=true) Re)),Bo in NameE;injection NameE as <-.
pose proof Receipt as(pub & rcs & count & _ & _ & _ & _ & Rcs & End & _).
assert(Offset:w2n(bo+n2w 32)%w=w2n bo+32)by(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);reflexivity).
unfold gas_cell;rewrite(Older hp (bo+n2w 32)%w Hp ltac:(lia) ltac:(lia));apply Kept;lia.
Qed.
End Qz351e.

Module Qz351f.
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
Import Qz1393 Qz1391 Qz1610 Qzd41 Qz1611 Qzd1d Qzd1b Qz1c2 Qz173 Qzc14 Qzd4 Qz159 Qz4a Qz1 Qz2ac Qz18 Qz1e Qz5 Qz3 Qze1 Qz81 Qze3 Qz31b Qz5d5 Qz8b8 Qz8f5 Qzd57 Qzd1f Qz3ab Qz1612 Qz116d Qz111f Qz1147 Qz54 Qzce3 Qz679 Qz8f Qz890 Qz44a Qzcc3 Qzcc2 Qzcc1 Qz8c7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).

Import Qz1656 Qz1391 Qz1767 Qz1620 Qz6aa Qzc09 Qz10e4 Qzc08 Qzd60 Qzd5b Qz10e0 Qz10e3 Qz670 Qz378.

Import Qzed2 Qz1409 Qz1281 Qzef0 Qzc06 Qze99 Qzeed Qz6a5 Qzefe Qzd5e Qz8c5 Qzc0c.
Import lemmas.
Lemma sparse_block_index {F}(s t:state 64 F)bs pl rows n bo arr c hp top:
prior_withdrawal_catalog s bo arr pl rows n bs c ->heap_ptr_at s hp ->heap_ptr_at t top ->
w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->block_words_frame s t hp bs ->
linked_block_index s bs ->linked_block_index t bs.
Proof.
intros((_ & PlLo & PlEnd & _) & _ & Ix & _) H T Grow Dom Byte Keep (h1 & item & P & (D & Cell) & R & W).
destruct Ix as(h & log & buf & items & r & Ptr & _ & _ & _ & _ & _ & Bind & Group & _ & Bounds & _).
unfold heap_ptr_at in H,Ptr,P;rewrite H in Ptr,P;injection Ptr as <-;injection P as <-.
pose proof(Bounds bs 80 (or_introl(conj eq_refl eq_refl)))as HB.
assert(In:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ _ Bind In)as(pre & q & post & ListEq & Sq & _).
assert(I:List.In q items)by(rewrite ListEq;apply in_elt).
destruct(proj1 Group q I)as(Fresh & Apart).
pose proof(fresh_instance_is_reusable s hp q Fresh)as Ready.
assert(E:item=q).
{ apply(reusable_address_unique s hp hp item q(proj1 R)Ready).
pose proof(proj2 Sq)as Q;cbn[account_index_table record_offset]in Q;congruence. }
subst item.
exists top,q;split;[exact T|split;[split;[now rewrite Dom|]|split;[|exact W]]].
- unfold gas_cell in *;rewrite Keep;[exact Cell| | |];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- apply(widen_truncate_row t hp top q Grow);apply(truncate_row_segments s t hp q R Dom Byte).
intros b len x Seg [L End].
pose proof(instance_span s hp q b len Fresh Seg)as(Lower & Roof).
pose proof(Apart bs 80 b len (or_introl(conj eq_refl eq_refl)) Seg)as A.
pose proof(proj1 Fresh);unfold segment_apart in A;unfold sourceBase in *;apply Keep;lia.
Qed.
End Qz351f.

Module Qz3520.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz1768 Qz383 Qz1769 Qz1767 Qz1766 Qz1393 Qz13a3 Qz670 Qzc08 Qzd4 Qz159 Qz81 Qze1 Qz1e Qz18 Qz2ac Qze3 Qz5d5 Qz173 Qzc57 Qz1c2 Qz54 Qz4f Qz1614 Qz1615 Qz164a.
Open Scope N_scope.

Import Qz176b Qz1050 Qz176c Qzd68 Qzce0 Qz8c7 Qz1613 Qzd1b Qz1617 Qz4fa Qz3b8 Qz1400 Qz890 Qz164a Qz1e Qzfc Qz31b Qz8f Qz679 Qz8f5.


Import Qzcb8 Qzcc1 Qz176e Qz176f Qz351f Qz1281 Qz8cb.
Import finite_map.

Import Qzcc3 Qzc5c Qz56 Qz1941 Qz2e62 Qzfc Qz55 Qzcb8 Qzcc2 Qz2dfd Qz1623 Qze0.
Import string.
Import mlstring.
Local Lemma open_declaration {F} mark target (u s:state 64 F)k sh e q:
mark(Dec k sh e q)=false ->caller_path mark target u (Dec k sh e q)s ->
exists v,eval s e=Some v /\sh=shape_of v /\caller_path mark target u q(set_var k v s).
Proof. intros No Path;inversion Path;subst;try congruence;eauto. Qed.

(* history_tail_effects with a state_frame-invariant predicate (as loop_prefix_frames). *)

Theorem catalog_prefix_actual (start b initial:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws (Q:state 64 HostMemory.HostMemory->Prop):
let J:=fun s=>mapped s /\prior_withdrawal_catalog s bo arr pl rows n bs ws /\Q s in
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
(forall u v,state_frame v=state_frame u ->Q u ->Q v) ->
(forall u v,reached Qz1e.entry_call start Qz8c7.fresh_tx_call u ->
lower<=clock u ->evaluate(Qz8c7.fresh_tx_call,u)=(None,v) ->
prior_withdrawal_catalog u bo arr pl rows n bs ws ->Q u ->Q v) ->
(forall u v,mapped u ->evaluate(history_ancestor_call,u)=(None,v) ->
prior_withdrawal_catalog u bo arr pl rows n bs ws ->Q u ->Q v) ->
reached Qz1e.entry_call start beacon_call_site b ->J b ->
(forall bret,evaluate(beacon_call,b)=(None,bret) ->lower<=clock bret ->J b ->J bret) ->
(forall h hret,reached first_system_site b history_call_site h ->
(exists z,evaluate(beacon_call,b)=(None,z) /\clock h<=clock z /\state_frame h=state_frame z) ->
evaluate(history_call,h)=(None,hret) ->lower<=clock hret ->J h ->J hret) ->
reached Qz1e.entry_call start(Seq tx_loop tx_loop_tail)initial ->lower<=clock initial ->J initial.
Proof.
intros J M B U P Frame Fresh Anc R Jb BeaconJ HistJ Site Time.
assert(Same:forall u v,state_frame v=state_frame u ->J u ->J v).
{ intros u v E (Mu & C & G);split;[change(mapped(state_frame v));now rewrite E|split].
- exact(prior_withdrawal_catalog_frame u v bo arr pl rows n bs ws Mu E C).
- exact(Frame u v E G). }
destruct(systems_before_loop start initial M Site)as(b0 & At & Path).
assert(E0:b0=b)by(exact(unique_beacon_call_state start b0 b(proj1 M)At R));subst b0.
pose proof(proj1(path_mapped _ _ _ _ M At))as CodeD.
pose proof(lexical_prefix _ _ _ _ _ b initial systems_loop_route(proj1 system_effects_checked)CodeD Path)as Way.
change(caller_path block_tx_spine(Seq tx_loop tx_loop_tail)initial(Seq beacon_call after_beacon)b)in Way.
destruct(after_seq_path block_tx_spine _ initial b beacon_call after_beacon eq_refl Way)as(bret & Beacon & NextB).
pose proof(proj1 history_prefix_shape)as Shape;rewrite Shape in NextB.
destruct(open_declaration block_tx_spine _ initial bret(strlit "lasth")One history_hash_init(Seq choose_history_hash history_call_site)eq_refl NextB)as(val & Arg & Valid & More).
destruct(after_seq_path block_tx_spine _ initial _ choose_history_hash history_call_site eq_refl More)as(h & Hash & History).
change(caller_path block_tx_spine(Seq tx_loop tx_loop_tail)initial(Seq history_call after_history)h)in History.
destruct(after_seq_path block_tx_spine _ initial h history_call after_history eq_refl History)as(hret & Run & Tail).
assert(Rb:reached first_system_site b after_beacon bret)by(eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Beacon)]).
assert(Rh:reached first_system_site b history_call_site h).
{ rewrite Shape in Rb;eapply reached_child;[eapply reached_child;[exact Rb|apply dec_run;eassumption]|apply seq_right_run;exact Hash]. }
assert(Rt:reached first_system_site b after_history hret)by(eapply reached_child;[exact Rh|apply seq_right_run;exact Run]).
pose proof(path_clock_bound _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Ti.
pose proof(evaluate_clock _ _ _ _ Run)as Th.
pose proof(evaluate_clock _ _ _ _ Hash)as Thash.
assert(Cset:clock(set_var(strlit "lasth")val bret)=clock bret)by reflexivity.
assert(SF:state_frame h=state_frame(set_var(strlit "lasth")val bret)).
{ exact(read_only_observation(fun x0:state 64 HostMemory.HostMemory=>x0)no_reads ltac:(intros f Bad;discriminate Bad)_(proj2(proj2 history_prefix_shape))
(set_var(strlit "lasth")val bret)h None(eq_trans(evaluate_code_invariant _ _ _ _ Beacon)CodeD)Hash). }
pose proof(BeaconJ bret Beacon ltac:(lia) Jb)as Jbret.
pose proof(Same _ h SF(Same bret(set_var(strlit "lasth")val bret)eq_refl Jbret))as Jh.
pose proof(HistJ h hret Rh (ex_intro _ bret (conj Beacon(conj (ltac:(lia):clock h<=clock bret) SF))) Run ltac:(lia) Jh)as Jhret.
refine(proj2(history_tail_effects_sf _ b initial _ _ _ J Same _ Tail history_tail_checked(path_code _ _ CodeD _ _ Rt)Rt)Jhret).
intros p u v Mark Reach Run0 Time0 Old.
apply andb_true_iff in Mark as[Class No];apply negb_true_iff in No.
pose proof(reached_trans _ _ _ _ _ _ At Reach)as Visit;pose proof(evaluate_clock _ _ _ _ Run0)as Step.
rename Run0 into Run1.
destruct(classify_loop_effect p Class)as[->|[->|Bad]];[| |congruence].
- destruct Old as(Mu & C & G);split;[exact(mapped_preserved _ _ _ _ Run1 Mu)|split].
+ exact(fresh_call_prior_withdrawal_catalog start u v lower bo arr pl rows n bs ws M B U P ltac:(lia) Visit Run1 C).
+ exact(Fresh u v Visit ltac:(lia) Run1 C G).
- destruct Old as(Mu & C & G);split;[exact(mapped_preserved _ _ _ _ Run1 Mu)|split].
+ exact(history_ancestor_preserves_catalog u v bo arr pl rows n bs ws Mu Run1 C).
+ exact(Anc u v Mu Run1 C G).
Qed.
End Qz3520.

Module Qz3521.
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
Import Qz26da Qzcb8 Qz3 Qz1393 Qz5d5 Qz81 Qz3220 Qze3 Qz5 Qz1e Qz1400.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem beacon_entry_cache input ctxt s0 k b sys lower bs arr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start beacon_call_site b ->
reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) ->entry_cache start b bs arr.
Proof.
intros D start U P At Site Time B.
destruct(placed_cache_at_beacon input ctxt s0 k sys lower D (reached_trans _ _ _ _ _ _ At Site) Time U P)
as(b0 & hp & world & base & bo & item & At0 & _ & H & _ & Name & Early & Work & Cache & _ & _ & Place & _).
pose proof(unique_beacon_call_state start b b0(evaluate_decls_functions _ guestAst s0 D)At At0)as <-.
rewrite B in Name;injection Name as <-.
exists hp,world,item;refine(conj H(conj Work(conj Cache(conj Place _)))).
intros c len Seg;left;exact(Early c len Seg).
Qed.

Lemma cache_catalog_identity {F}(s:state 64 F) bo arr pl rows n bs c bo0 arr0 pl0 rows0 n0 bs0 c0:
prior_withdrawal_catalog s bo arr pl rows n bs c ->prior_withdrawal_catalog s bo0 arr0 pl0 rows0 n0 bs0 c0 ->
bs=bs0 /\arr=arr0.
Proof.
intros ((B & _) & (idx & h & key & log & hdr & tab & _ & _ & _ & _ & _ & _ & _ & _ & (O & _ & _ & Fields) & _) & _)
((B0 & _) & (idx0 & h0 & key0 & log0 & hdr0 & tab0 & _ & _ & _ & _ & _ & _ & _ & _ & (O0 & _ & _ & Fields0) & _) & _).
rewrite B in B0;injection B0 as <-;rewrite O in O0;injection O0 as <-.
destruct(Fields 56 arr (or_introl eq_refl))as(_ & _ & A).
destruct(Fields0 56 arr0 (or_introl eq_refl))as(_ & _ & A0).
rewrite A in A0;injection A0 as <-;auto.
Qed.
End Qz3521.

Module Qz3522.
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
Import Qz1c09 Qz20d6 Qz1c2 Qzd4 Qz17c Qz1393 Qz1767 Qz1614 Qz383 Qz318 Qz44f Qz18 Qz1768 Qz5d5 Qze1 Qz81 Qz54 Qz3220 Qz1766 Qz5 Qzc08 Qz1e Qz889 Qz159 Qz173.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem decoder_entry_cache (start s t:state 64 HostMemory.HostMemory) lower bs pl rows n bo arr c rv:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->lower<=clock t ->
reached Qz1e.entry_call start tx_decoder_body s ->evaluate(tx_decoder_body,s)=(Some(panSem.Return rv),t) ->
prior_withdrawal_catalog s bo arr pl rows n bs c ->entry_cache start s bs arr ->entry_cache start t bs arr.
Proof.
intros M B U P Cut At Run C (hp & world & item & Ptr & Work & Cache & Place & Gap).
pose proof C as((_ & PlLo & PlEnd & _)&_ &(h & log & buf & items & r & H & _ & _ & _ & _ & _ & _ & _ & _ & Bounds & _) & _).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof(Bounds bs 80 (or_introl(conj eq_refl eq_refl)))as Bound.
destruct(decoder_catalog_older start s t lower rv h M B U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia) At H ltac:(lia) Run)
as(top & Top & Grow & Limit & Older & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof Work as(Low & _).
pose proof(cache_regions_fit s h world item (N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Low) Cache)as Fit.
exists top,world,item;refine(conj Top(conj Work(conj _(conj _ _)))).
- refine(cache_regions_frame s t h top world item Cache Grow _ Dom Byte _).
+ exact(run_keeps_key (strlit "ws")outside_state_init (proj1 decoder_keeps_ws)(tx_decoder_body,s)(path_code _ _ (proj1 M) _ _ At)ltac:(vm_compute;reflexivity)_ _ Run).
+ intros b len a Reg [L R];specialize(Fit b len Reg);apply Older;lia.
- destruct Cache as(_ & (_ & Slot) & _ & Room & _).
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & End & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Room).
specialize(Fit world 40(or_introl(conj eq_refl eq_refl))).
intros a L R;apply Older;lia.
- intros b len Seg;destruct(Gap b len Seg)as[Early|[Late Sep]];[now left|right;split;[exact Late|]].
exact(proj2(older_block_rows s t bs pl rows n bo arr c h _ C H Dom Byte Older Sep)).
Qed.

Definition guarded_cache (start first:state 64 HostMemory.HostMemory) bo arr pl rows n bs ws s :=
guarded_transaction_state first bo arr pl rows n bs ws s /\entry_cache start s bs arr.

Lemma guarded_cache_entry (start first:state 64 HostMemory.HostMemory) lower bo arr pl rows n bs ws en:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
(forall init,reached Qz1e.entry_call start (Seq tx_loop tx_loop_tail)init ->
guarded_cache start first bo arr pl rows n bs ws init) ->
(forall u v rv,reached Qz1e.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guarded_cache start first bo arr pl rows n bs ws u ->
guarded_cache start first bo arr pl rows n bs ws v) ->
reached Qz1e.entry_call start tx_body en ->lower<=clock en ->guarded_cache start first bo arr pl rows n bs ws en.
Proof.
intros M B U P Seed Body At Cut.
set(I:=guarded_cache start first bo arr pl rows n bs ws).
assert(Frame:forall u v,state_frame v=state_frame u ->I u ->I v).
{ intros u v E (G & Cache);split.
- exact(guarded_transaction_frame first bo arr pl rows n bs ws u v E G).
- change(entry_cache start (state_frame v) bs arr);rewrite E;exact Cache. }
refine(reached_transaction_entry_invariant start lower I Frame _ Body en M At Cut Seed).
intros u v rv Site Run T ((Mu & [Out Cat] & Word & Rows) & Cache).
split;[|exact(decoder_entry_cache start u v lower bs pl rows n bo arr ws rv M B U P T Site Run (Cat ws eq_refl) Cache)].
pose proof(evaluate_clock _ _ _ _ Run)as Time.
destruct(decoder_receipt_rows start u v lower bs pl rows n bo arr ws rv M B U P T Site Run (Cat ws eq_refl) Rows)as(E & End).
split;[exact(mapped_preserved _ _ _ _ Run Mu)|split;[split|exact(conj(eq_trans E Word)End)]].
- exact(decoder_preserves_output start u v lower rv bo arr (n2w 0) M B U P ltac:(lia) Site Run Out).
- intros c C;exact(decoder_prior_withdrawal_catalog start u v lower rv bo arr pl rows n bs c M B U P T Site Run (Cat c C)).
Qed.
End Qz3522.

Module Qz3523.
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
Import Qzcb8 Qz1c2 Qz1623 Qz3 Qz1393 Qz450 Qz176e Qz23 Qz31b Qz18 Qz1768 Qz5d5 Qz81 Qz3521 Qz3522 Qz3220 Qz5 Qz1e Qz173.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition cache_changes (start b:state 64 HostMemory.HostMemory) lower bo arr pl rows n bs ws :=
let guard:=guarded_transaction_state b bo arr pl rows n bs ws in
(forall init,reached Qz1e.entry_call start(Seq tx_loop tx_loop_tail)init ->lower<=clock init ->
guard init ->entry_cache start b bs arr ->entry_cache start init bs arr) /\
(forall u v rv,reached Qz1e.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guard u ->guard v ->entry_cache start u bs arr ->entry_cache start v bs arr).
End Qz3523.

Module Qz3524.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz3520 Qzcc1 Qzcb8 Qzcc3 Qzcc2 Qz18 Qz1768 Qz5d5 Qz81 Qz54 Qz1050 Qz3523 Qz3220 Qz32ff Qz1e Qz173.
Open Scope N_scope.

Import finite_map.

Import string.
Import mlstring.
Local Opaque evaluate guestAst.

Definition cache_system_returns (b:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws :=
let guard:=guarded_transaction_state b bo arr pl rows n bs ws in
(forall z,evaluate(beacon_call,b)=(None,z) ->lower<=clock z ->guard z) /\
(forall h v,reached first_system_site b history_call_site h ->
(exists z,evaluate(beacon_call,b)=(None,z) /\clock h<=clock z /\state_frame h=state_frame z) ->
evaluate(history_call,h)=(None,v) ->lower<=clock v ->guard h /\guard v).

Definition cache_calls (start b:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws :=
let guard:=guarded_transaction_state b bo arr pl rows n bs ws in
let Q:=fun s=>entry_cache start s bs arr in
(forall z,evaluate(beacon_call,b)=(None,z) ->lower<=clock z ->guard b ->guard z ->Q b ->Q z) /\
(forall h v,reached first_system_site b history_call_site h ->
(exists z,evaluate(beacon_call,b)=(None,z) /\clock h<=clock z /\state_frame h=state_frame z) ->
evaluate(history_call,h)=(None,v) ->lower<=clock v ->guard h ->guard v ->Q h ->Q v) /\
(forall u v rv,reached Qz1e.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guard u ->guard v ->Q u ->Q v).

Theorem cache_changes_from_calls (start b:state 64 HostMemory.HostMemory) lower bo arr pl rows n bs ws:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->reached Qz1e.entry_call start beacon_call_site b ->
w2n bs<=w2n arr ->guarded_transaction_state b bo arr pl rows n bs ws b ->
cache_system_returns b lower bo arr pl rows n bs ws ->
cache_calls start b lower bo arr pl rows n bs ws ->cache_changes start b lower bo arr pl rows n bs ws.
Proof.
intros M B U P R Before Gb (Beacon & Hist) (BeaconStep & HistoryStep & Tx).
split;[|exact Tx].
intros initial Site Time _ First.
refine(proj2(proj2(catalog_prefix_actual start b initial lower bo arr pl rows n bs ws
(fun s=>entry_cache start s bs arr) M B U P _ _ _ R
(conj(proj1 Gb)(conj(proj2(proj1(proj2 Gb))ws eq_refl)First)) _ _ Site Time))).
- intros u v E C;change(entry_cache start(state_frame v)bs arr);rewrite E;exact C.
- intros u v Visit T Run C;exact(fresh_entry_cache start u v lower bo arr pl rows n bs ws M B U P T Visit Run C Before).
- intros u v Mu Run C;exact(ancestor_entry_cache start u v bo arr pl rows n bs ws Mu Run C Before).
- intros z Run T (_ & _ & Cache);pose proof(Beacon z Run T)as G.
exact(conj(proj1 G)(conj(proj2(proj1(proj2 G))ws eq_refl)(BeaconStep z Run T Gb G Cache))).
- intros h v Rh Prior Run T (_ & _ & Cache).
destruct(Hist h v Rh Prior Run T)as(Gh & Gv).
exact(conj(proj1 Gv)(conj(proj2(proj1(proj2 Gv))ws eq_refl)(HistoryStep h v Rh Prior Run T Gh Gv Cache))).
Qed.
End Qz3524.

Module Qz3525.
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
Import Qz1c09 Qz20d6 Qz6aa Qz6a8 Qzd4 Qz3 Qz17c Qz1 Qz1767 Qz318 Qz44f Qz4a Qz197 Qz279c Qz2b40 Qz7 Qz1321 Qz18 Qzc0c Qz5d5 Qze1 Qz81 Qz8b8 Qz54 Qz3220 Qz1395 Qze3 Qze99 Qzf0d Qz670 Qz1396 Qzc08 Qz1e Qz889 Qz2a7c Qz5fe Qz5ff Qz159 Qzc06 Qzd60 Qz10e4 Qzc0d.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Base.
Import words alignment.
Import HostMemory.

Import Qz31f4 Qz2c05 Qzc09 Qz2ac Qz114a Qz107e.
Local Opaque evaluate guestAst.


Import Qz2753 Qz17fa Qz2c01 Qzc06 Qz670 Qzc08 Qz107e.

Import Qz2c02.
Theorem mark_account_origin (start s t:state 64 HostMemory.HostMemory)lower rv bs pl rows n bo arr tx log buf cell dir floor packet (stop:word 64) msg fence first (owns:word 64->N->Prop):
w2n sponge_frontier<=w2n bs ->mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start system_mark_dec s ->
has_word s(strlit "out")packet ->
evaluate(system_mark_dec,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
runtime_tables_owning s bs tx msg fence first owns ->
runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->owns packet(w2n stop-w2n packet) ->
builder_index_origin s t.
Proof.
intros Sponge M Base U P Site Out Done Cut Tables Catalog Msg Ext Own.
pose proof Tables as(hp & os & fs & ws & H & Al & Max & BH & TH & Fence & MH & First & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(proj2(proj2(Bounds packet _ Own)))as RoomEnd.
assert(Valid:valid_heap_mark hp).
{ unfold valid_heap_mark;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Max Al)]. }
destruct(system_mark_allocated_footprint start s t lower packet hp rv M Base U P Site Out H Valid Done Cut)as(top & Top & AlTop & Span & Dom & Byte & Names & Write).
destruct Catalog as(h & parts & records & zones & old & fresh & index & PH & Dir & _ & _ & _ & _ & _ &
Name & _ & _ & Ix & _ & _ & _ & _ & _ & _ & DirGap & IndexGap).
unfold heap_ptr_at in PH;rewrite H in PH;injection PH as <-.
refine(account_index_origin_step s t hp top index H Top (proj1 Span) Ix Name Dom Byte
(Names _ (or_intror(or_intror(or_intror(or_introl eq_refl))))) _).
intros b len a P0 Cell.
pose proof(proj2(instance_span s hp index b len Ix P0))as End.
specialize(IndexGap b len P0);unfold contained_word in Cell;unfold segment_apart in IndexGap.
apply Write;[lia|];intros ->;rewrite frame_slot_offset in Cell by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz3525.

Module Qz3526.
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
Import Qz1c09 Qz20d6 Qz6aa Qz6a8 Qzd4 Qz3 Qz17c Qz1 Qz1767 Qz318 Qz44f Qz4a Qz197 Qz279c Qz2b40 Qz7 Qz1321 Qz18 Qzc0c Qz5d5 Qze1 Qz81 Qz8b8 Qz54 Qz3220 Qz1395 Qze3 Qze99 Qzf0d Qz670 Qz1396 Qzc08 Qz1e Qz889 Qz2a7c Qz5fe Qz5ff Qz159 Qzc06 Qzd60 Qz10e4 Qzc0d.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Base.
Import words alignment.
Import HostMemory.

Import Qz31f4 Qz2c05 Qzc09 Qz2ac Qz114a Qz107e.
Local Opaque evaluate guestAst.

Theorem prior_mark_reads (start s t:state 64 HostMemory.HostMemory)lower rv bs pl rows n bo arr tx log buf cell dir floor packet (stop:word 64) msg fence first (owns:word 64->N->Prop):
w2n sponge_frontier<=w2n bs ->mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start system_mark_dec s ->
has_word s(strlit "out")packet ->
evaluate(system_mark_dec,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
runtime_tables_owning s bs tx msg fence first owns ->
runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->owns packet(w2n stop-w2n packet) ->
forall bound,history_reads_within s dir (heap_reads bound) ->
history_reads_within t dir (heap_reads bound).
Proof.
intros Sponge M Base U P Site Out Done Cut Tables Catalog Msg Ext Own bound Reads.
pose proof Tables as(hp & os & fs & ws & H & Al & Max & BH & TH & Fence & MH & First & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(proj2(proj2(Bounds packet _ Own)))as RoomEnd.
assert(Valid:valid_heap_mark hp).
{ unfold valid_heap_mark;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Max Al)]. }
destruct(system_mark_allocated_footprint start s t lower packet hp rv M Base U P Site Out H Valid Done Cut)as(top & Top & AlTop & Span & Dom & Byte & Names & Write).
destruct Catalog as(h & parts & records & zones & old & fresh & index & PH & Dir & _ & _ & _ & _ & _ &
Name & _ & _ & Ix & _ & _ & _ & _ & _ & _ & DirGap & IndexGap).
unfold heap_ptr_at in PH;rewrite H in PH;injection PH as <-.
refine(prior_reads_step s t dir bound hp top parts records zones index Reads Dir Name Ix
(path_mapped _ _ _ _ M Site) Top (proj1 Span) Dom Byte
(Names _ (or_intror(or_intror(or_introl eq_refl)))) (Names _ (or_intror(or_intror(or_intror(or_introl eq_refl))))) _).
- intros b len Piece a Cell.
assert(Space:w2n b+len<=w2n hp /\segment_apart b len packet (w2n stop-w2n packet)).
{ destruct Piece as[P0|P0].
- exact(conj(proj2(proj2(directory_piece_bounds _ _ _ _ _ _ Dir b len P0)))(DirGap b len P0)).
- exact(conj(proj2(instance_span s hp index b len Ix P0))(IndexGap b len P0)). }
unfold contained_word in Cell;unfold segment_apart in Space;apply Write;[lia|].
intros ->;rewrite frame_slot_offset in Cell by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz3526.

Module Qz3527.
Import Qz3525.
Import Qz2c23.
Import Qz3526.
Import Qz342c.
Import Qz2c25.
Import Qz2c22 Qz2c1e.
Import Qz2c29 Qz3225 Qz21ab Qzed2 Qz10e4.
Import Qz2c1c.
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
Import Qz1c09 Qz20d6 Qz6aa Qz6a8 Qzd4 Qz3 Qz17c Qz1 Qz1767 Qz318 Qz44f Qz4a Qz197 Qz279c Qz2b40 Qz7 Qz1321 Qz18 Qzc0c Qz5d5 Qze1 Qz81 Qz8b8 Qz54 Qz3220 Qz1395 Qze3 Qze99 Qzf0d Qz670 Qz1396 Qzc08 Qz1e Qz889 Qz2a7c Qz5fe Qz5ff Qz159 Qzc06 Qzd60 Qz10e4 Qzc0d.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Base.
Import words alignment.
Import HostMemory.

Import Qz3261 Qz3224 Qz3223 Qzc09 Qz2ac Qz114a Qz107e.
Local Opaque evaluate guestAst.

Theorem mark_read_layout (start s t:state 64 HostMemory.HostMemory)lower rv bs pl rows n bo arr tx log buf cell dir floor packet (stop:word 64) msg fence first (owns:word 64->N->Prop):
w2n sponge_frontier<=w2n bs ->mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start system_mark_dec s ->
has_word s(strlit "out")packet ->
evaluate(system_mark_dec,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
runtime_tables_owning s bs tx msg fence first owns ->
runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->owns packet(w2n stop-w2n packet) ->
entry_cache start s bs arr ->
(forall hp world item,heap_ptr_at s hp ->witness_storage_cache s hp world item ->
forall b len,instance_segments item b len ->~contained_word b len (packet+n2w 40)%w) ->
builder_cache_layout s dir ->storage_cache_header s bs ->packet_cache_registry s bs arr packet ->history_handoff t bs arr /\builder_cache_layout t dir /\
((forall tab,FLOOKUP(globals t)(builder_index_name true)=Some(ValWord tab) ->
w2n tab+88<=w2n packet) ->storage_cache_header t bs /\forall key,pending_archive s bs arr packet key ->current_archive t bs arr key) /\
(forall key,(forall w q,live_cache s w q ->cache_buffer_order bs key q) ->
forall h w q,heap_ptr_at t h ->witness_storage_cache t h w q ->cache_buffer_order bs key q).
Proof.
intros Sponge M Base U P Site Out Done Cut Tables Catalog Msg Ext Own (h & world & item & Ptr & Work & Cache & Place & Gap) Apart Seed Header Registry.
pose proof(mark_account_origin start s t lower rv bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns
Sponge M Base U P Site Out Done Cut Tables Catalog Msg Ext Own)as MarkIx.
pose proof Tables as(hp & os & fs & ws & H & Al & Max & BH & TH & Fence & MH & First & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(proj2(proj2(Bounds packet _ Own)))as RoomEnd.
assert(Valid:valid_heap_mark hp).
{ unfold valid_heap_mark;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Max Al)]. }
destruct(system_mark_allocated_footprint start s t lower packet hp rv M Base U P Site Out H Valid Done Cut)as(top & Top & AlTop & Span & Dom & Byte & Names & Write).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof Work as(Low & _).
pose proof(cache_regions_fit s hp world item (N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Low) Cache)as Fit.
pose proof Cache as(_ & (_ & Slot) & _ & Room & Ready).
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & End & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Early:forall a,w2n a+8<=w2n bs ->memory t a=memory s a).
{ intros a Small;apply Write;[lia|intros ->;rewrite frame_slot_offset in Small by(pose proof(w2n_lt hp);lia);lia]. }

assert(Initial:sourceBase<=w2n world).
{ refine(N.le_trans _ _ _ _ Low);vm_compute;discriminate. }
assert(After:witness_storage_cache t top world item).
{ refine(cache_regions_frame s t hp top world item Cache (proj1 Span) _ Dom Byte _).
- exact(run_keeps_key _ _ (proj1 decoder_keeps_ws)(system_mark_dec,s)
(path_code _ _ (proj1 M) _ _ Site)mark_world_keep _ t Done).
- intros b len a Reg Cell;specialize(Fit b len Reg).
destruct Reg as[(-> & ->)|Seg];[apply Early;unfold contained_word in Cell;lia|].
apply Write;[unfold contained_word in Cell;lia|intros E;subst a;exact(Apart hp world item H Cache b len Seg Cell)]. }
pose proof Catalog as FullCatalog.
destruct Catalog as(h & parts & records & zones & old & fresh & index & PH & Dir & _ & _ & _ & _ & _ &
Name & _ & _ & Ix & _ & _ & _ & _ & _ & _ & DirGap & IndexGap).
unfold heap_ptr_at in PH;rewrite H in PH;injection PH as <-.
assert(LiveS:live_cache s world item).
{ exists hp;exact(conj H(conj Al(conj Max(conj Initial Cache)))). }
split.
{ refine(mark_history_handoff start s t lower packet hp rv bs arr world item M Base U P Site Out H Valid Done Cut ltac:(lia) LiveS _ _ Registry).
- exists top;exact(conj Top(conj AlTop(conj(proj2 Span)(conj Initial After)))).
- intros other bound Reads.
pose proof Reads as(_ & _ & _ & _ & (_ & Tab & _) & _).
rewrite(proj1(proj2 Dir))in Tab;injection Tab as <-.
exact(prior_mark_reads start s t lower rv bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns
Sponge M Base U P Site Out Done Cut Tables FullCatalog Msg Ext Own bound Reads). }
split;[|split].
3:{ intros key Safe h w q _ (World & (_ & SlotQ) & _ & _ & Rq).
destruct After as(Wt & (_ & St) & _ & _ & R).
rewrite Wt in World;injection World as <-.
assert(q=item).
{ refine(reusable_address_unique t h top q item (fresh_instance_is_reusable _ _ _ Rq)
(fresh_instance_is_reusable _ _ _ R) _);rewrite St in SlotQ;now injection SlotQ. }
subst q;exact(Safe world item LiveS). }
2:{ intros EarlyIndex.
assert(New:live_cache t world item).
{ exists top;exact(conj Top(conj AlTop(conj(proj2 Span)(conj Initial After)))). }
split.
2:{ intros key Pending w q Q.
destruct(live_cache_unique t world item w q New Q)as(-> & ->).
refine(Pending t hp H (mark_storage_identity start s t lower packet hp rv M Base U P Site Out H Valid Done Cut ltac:(lia) EarlyIndex)
MarkIx (Names _ (or_intror(or_intror(or_introl eq_refl)))) _ Dom Byte Write world item LiveS).
intros p Hp;unfold heap_ptr_at in Hp,Top;rewrite Top in Hp;injection Hp as <-;exact(proj1 Span). }
refine(mark_storage_header start s t lower packet hp rv bs world item M Base U P Site Out H Valid Done Cut ltac:(lia) Header LiveS _ EarlyIndex).
exists top;exact(conj Top(conj AlTop(conj(proj2 Span)(conj Initial After)))). }
refine(builder_cache_layout_step s t dir hp top parts records zones index world item Seed _ _ Dir Name Ix
(path_mapped _ _ _ _ M Site) Top (proj1 Span) Dom Byte
(Names _ (or_intror(or_intror(or_introl eq_refl)))) (Names _ (or_intror(or_intror(or_intror(or_introl eq_refl))))) _).
- exists hp;exact(conj H(conj Al(conj Max(conj Initial Cache)))).
- exists top;exact(conj Top(conj AlTop(conj(proj2 Span)(conj Initial After)))).
- intros b len Piece a Cell.
assert(Space:w2n b+len<=w2n hp /\segment_apart b len packet (w2n stop-w2n packet)).
{ destruct Piece as[P0|P0].
- exact(conj(proj2(proj2(directory_piece_bounds _ _ _ _ _ _ Dir b len P0)))(DirGap b len P0)).
- exact(conj(proj2(instance_span s hp index b len Ix P0))(IndexGap b len P0)). }
unfold contained_word in Cell;unfold segment_apart in Space;apply Write;[lia|].
intros ->;rewrite frame_slot_offset in Cell by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz3527.

Module Qz3528.
Import Qz2c23.
Import Qz342c.
Import Qz2c25.
Import Qz2c1e Qz13ac.
Import Qz2c29 Qz1051 Qz1c09 Qzc0d.
Import Qz2c1c.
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
Import Qz1c09 Qz20d6 Qz6aa Qz6a8 Qzd4 Qz3 Qz17c Qz1 Qz1767 Qz318 Qz44f Qz4a Qz197 Qz279c Qz2b40 Qz7 Qz1321 Qz18 Qzc0c Qz5d5 Qze1 Qz81 Qz8b8 Qz54 Qz3220 Qz1395 Qze3 Qze99 Qzf0d Qz670 Qz1396 Qzc08 Qz1e Qz889 Qz2a7c Qz5fe Qz5ff Qz159 Qzc06 Qzd60 Qz10e4 Qzc0d.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Base.
Import words alignment.
Import HostMemory.

Import Qz3261 Qz3527 Qz3223 Qz31db Qz1144 Qz111f Qz107e Qz114a.
Local Opaque evaluate guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition marked_layout (start sys:S) bs arr :=
exists before mark packet dir,reached body sys system_incorporate_then_mark before /\
has_word before(strlit "out")packet /\evaluate(system_incorporate_call,before)=(None,mark) /\
entry_cache start mark bs arr /\builder_cache_layout mark dir /\storage_cache_header mark bs /\packet_cache_registry mark bs arr packet /\
(forall buf,FLOOKUP(globals sys)builder_key=Some(ValWord buf) ->
pending_archive mark bs arr packet buf /\forall w q,live_cache mark w q ->cache_buffer_order bs buf q) /\
forall hp world item,heap_ptr_at mark hp ->witness_storage_cache mark hp world item ->
forall b len,instance_segments item b len ->~contained_word b len (packet+n2w 40)%w.

Theorem joined_read_layout (start sys fin:state 64 HostMemory.HostMemory)rv lower bs pl rows n bo arr cell:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start body sys ->
evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
w2n sponge_frontier<=w2n bs ->joined_incorporation sys fin rv bs pl rows n bo arr cell ->
marked_layout start sys bs arr ->entry_cache start fin bs arr /\history_handoff fin bs arr /\exists dir,builder_cache_layout fin dir /\
((forall buf tab,FLOOKUP(globals sys)builder_key=Some(ValWord buf) ->
FLOOKUP(globals fin)(builder_index_name true)=Some(ValWord tab) ->w2n tab+88<=w2n buf) ->
archived_header sys fin bs arr) /\
(forall buf,FLOOKUP(globals sys)builder_key=Some(ValWord buf) ->
forall hp w q,heap_ptr_at fin hp ->witness_storage_cache fin hp w q ->cache_buffer_order bs buf q).
Proof.
intros M Base U P Root Run Cut Sponge Merge (u & v & out & dir & Ru & Out & Ev & Cache & Layout & Header & Registry & Order & Apart).
destruct Merge as(before & mark & last & packet & tx & log & buf & directory & floor & msg & fence & tab & stop &
At & Packet & Inc & Mark & RetFrame & Geo & J & Early & Room & Ext & Rows & Output & Keep & Gr & Safe).
assert(u=before)by exact(incorporate_site_unique sys u before(path_code _ _(proj1 M)_ _ Root)Ru At).
subst u;rewrite Inc in Ev;injection Ev as <-.
unfold has_word in Out;rewrite Packet in Out;injection Out as <-.
assert(Visit:reached body sys system_mark_dec mark)by(eapply reached_child;[exact At|rewrite system_incorporate_shape;apply seq_right_run;exact Inc]).
assert(OutM:has_word mark(strlit "out")packet)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Inc);exact Packet).
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,Mark in Time;cbn[snd]in Time.
assert(Ident:dir=directory).
{ destruct Layout as((_ & _ & _ & _ & _ & (_ & A & _) & _) & _).
destruct Safe as(_ & _ & _ & _ & _ & _ & _ & _ & (_ & B & _) & _).
rewrite A in B;now injection B. }
subst dir.
split.
- change(entry_cache start(state_frame fin)bs arr);rewrite RetFrame.
exact(mark_entry_cache start mark last lower rv bs pl rows n bo arr tx log buf cell directory floor packet stop msg fence tab _
Sponge M Base U P (reached_trans _ _ _ _ _ _ Root Visit) OutM Mark ltac:(lia) Gr Safe Room Ext
(or_intror(conj eq_refl eq_refl)) Cache Apart).
- destruct(mark_read_layout start mark last lower rv bs pl rows n bo arr tx log buf cell directory floor packet stop msg fence tab _
Sponge M Base U P (reached_trans _ _ _ _ _ _ Root Visit) OutM Mark ltac:(lia) Gr Safe Room Ext
(or_intror(conj eq_refl eq_refl)) Cache Apart Layout Header Registry)as(Saved & End & Storage & Key).
split;[exact(history_handoff_same last fin bs arr RetFrame Saved)|].
exists directory.
split;[exact(builder_layout_same last fin directory RetFrame End)|split].
{ intros Bound;apply(archived_header_frame last fin sys sys bs arr RetFrame eq_refl).
assert(Low:forall ix,FLOOKUP(globals last)(builder_index_name true)=Some(ValWord ix) ->
w2n ix+88<=w2n packet).
{
intros ix Name;destruct Geo as[BufKey _ _ _ _ BufEnd _].
specialize(Bound buf ix BufKey).
rewrite(f_equal (@globals 64 HostMemory.HostMemory)RetFrame:globals fin=globals last)in Bound.
specialize(Bound Name).
destruct Gr as(_ & _ & _ & _ & _ & _ & _ & _ & Tx & Fence & _);lia. }
destruct(Storage Low)as(Stored & Archive);split;[exact Stored|].
intros key Name;exact(Archive key(proj1(Order key Name))). }
intros key Name hp w q.
change(heap_ptr_at(state_frame fin)hp ->witness_storage_cache(state_frame fin)hp w q ->cache_buffer_order bs key q).
rewrite RetFrame;exact(Key key (proj2(Order key Name)) hp w q).
Qed.
End Qz3528.

Module Qz3529.
Import Qz2c23.
Import Qz342c.
Import Qz2c25.
Import Qz2c1e.
Import Qz2c29 Qz1051 Qzc0d Qz159.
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
Import Qzcc1 Qzcb8 Qz3 Qzcc3 Qz44f Qzcc2 Qz2b40 Qz18 Qz1768 Qz5d5 Qze1 Qz81 Qz54 Qz1050 Qz3220 Qz3261 Qz3524 Qze3 Qz5 Qz1e Qz1f4c Qz2e64 Qz2e91 Qz176f Qz173.
Open Scope N_scope.
Local Opaque guestAst guest_table evaluate.

Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

Definition history_cache_origin (b u:state 64 HostMemory.HostMemory) args :=
(reached first_system_site b history_call_site u /\
history_call=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args /\
exists z,evaluate(beacon_call,b)=(None,z) /\clock u<=clock z /\state_frame u=state_frame z).

Definition system_cache_origin (b u:state 64 HostMemory.HostMemory) args :=
(u=b /\args=beacon_args) \/history_cache_origin b u args.

Definition cache_body_steps_for (origin:state 64 HostMemory.HostMemory ->state 64 HostMemory.HostMemory ->list (exp 64) ->Prop) (start b:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws :=
let guard:=guarded_transaction_state b bo arr pl rows n bs ws in
(forall u args ls rv fin,let sys:=set_locals ls(dec_clock u) in
origin b u args ->system_call_entry args u sys ->reached Qz1e.entry_call start body sys ->
evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
guard sys ->guard fin ->joined_incorporation sys fin rv bs pl rows n bo arr ws ->
entry_cache start sys bs arr ->incorporated_cache start sys bs arr) /\
(forall u v rv,reached Qz1e.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guard u ->guard v ->entry_cache start u bs arr ->entry_cache start v bs arr).

Definition cache_body_steps :=cache_body_steps_for system_cache_origin.
Import Qz2c1c.
Import Qz3463.
Definition later_cache_steps (start b:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws :=
cache_body_steps_for (fun b u args=>history_cache_origin b u args /\history_entry_reservations u bs arr)
start b lower bo arr pl rows n bs ws.

Import Qz2cfc Qz17c Qz26dd Qz889 Qz5fe Qz5ff.

Import Qz3528 Qz11c8.
Lemma first_layout_from_mark (start sys:state 64 HostMemory.HostMemory) bs arr:
code sys=guest_table ->beacon_mark_cache start sys bs arr ->
entry_cache start sys bs arr ->marked_layout start sys bs arr.
Proof.
intros M (before & mark & packet & At & Packet & Inc & Cache)
(_ & world & item & _ & Work & (Name & _) & _).
assert(Workspace:forall ws,FLOOKUP(globals mark)(strlit "ws")=Some(ValWord ws) ->witness_cache_after_workspaces start ws).
{
assert(Visit:reached body sys system_mark_dec mark)by(eapply reached_child;[exact At|rewrite system_incorporate_shape;apply seq_right_run;exact Inc]).
intros ws W;rewrite(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) body sys _ _ M system_keeps_cache_pointer Visit)),Name in W.
injection W as <-;exact Work. }
destruct(Cache Workspace)as((CacheAt & Gap) & dir & Layout & Header & Registry & Order).
exists before,mark,packet,dir;exact(conj At(conj Packet(conj Inc(conj CacheAt(conj Layout(conj Header(conj Registry(conj Order Gap)))))))).
Qed.

Lemma first_cache_from_mark (start sys:state 64 HostMemory.HostMemory) bs arr:
code sys=guest_table ->beacon_mark_cache start sys bs arr ->
entry_cache start sys bs arr ->incorporated_cache start sys bs arr.
Proof.
intros M Mark Cache.
destruct(first_layout_from_mark start sys bs arr M Mark Cache)as(before & mark & packet & dir & At & Packet & Inc & Cached & _ & _ & _ & _ & Gap).
exists before,mark,packet;exact(conj At(conj Packet(conj Inc(conj Cached Gap)))).
Qed.

(* The second system call observes the same memory and globals as the
   beacon return. Its local variables and clock may already have changed. *)
Lemma history_entry_layout (start b:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start beacon_call_site b ->w2n sponge_frontier<=w2n bs ->
entry_cache start b bs arr ->
(forall ls rv z,let sys:=set_locals ls(dec_clock b)in
system_call_entry beacon_args b sys ->reached Qz1e.entry_call start body sys ->
evaluate(body,sys)=(Some(panSem.Return rv),z) ->lower<=clock z ->
beacon_mark_cache start sys bs arr /\joined_incorporation sys z rv bs pl rows n bo arr ws) ->
forall u args,history_cache_origin b u args ->lower<=clock u ->history_entry_reservations u bs arr.
Proof.
intros M B U P Site Sponge Cache First u args (_ & _ & z & Run & Time & Frame) Cut.
destruct beacon_call_shape as(Sb & Ab).
assert(At:reached beacon_call_site b beacon_call b)by(rewrite Sb;eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite Ab in Run,At.
destruct(open_system_call2 b z beacon_args (path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Site At)) Run)
as(ls & rv & fin & Done & -> & Reach & Ent).
set(sys:=set_locals ls(dec_clock b))in *.
pose proof(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Reach))as Root.
assert(T:lower<=clock fin)by exact(N.le_trans _ _ _ Cut Time).
destruct(First ls rv fin Ent Root Done T)as(Mark & Join).
destruct(joined_read_layout start sys fin rv lower bs pl rows n bo arr ws M B U P Root Done T Sponge Join
(first_layout_from_mark start sys bs arr (path_code _ _ (proj1 M) _ _ Root) Mark Cache))
as(_ & Saved & dir & Layout & Header & Order).
split;[exact(history_handoff_same fin u bs arr Frame Saved)|].
assert(Key:FLOOKUP(globals fin)builder_key=FLOOKUP(globals sys)builder_key).
{ exact(run_keeps_key _ _ (proj1 builder_key_checks)(body,sys)
(path_code _ _(proj1 M)_ _ Root) ltac:(vm_compute;reflexivity) _ _ Done). }
exists dir;split;[exact(builder_layout_same fin u dir Frame Layout)|split].
{ intros Bound;refine(archived_header_frame fin u sys u bs arr Frame _ _).
- rewrite(f_equal (@globals 64 HostMemory.HostMemory)Frame:globals u=globals fin);exact Key.
- apply Header.
intros buf tab K I;apply(Bound buf tab);
rewrite(f_equal (@globals 64 HostMemory.HostMemory)Frame:globals u=globals fin);[now rewrite Key|exact I]. }
intros key Name hp w q.
change(heap_ptr_at(state_frame u)hp ->witness_storage_cache(state_frame u)hp w q ->cache_buffer_order bs key q).
rewrite Frame.
refine(Order key _ hp w q).
rewrite <-Key,<- (f_equal (@globals 64 HostMemory.HostMemory)Frame:globals u=globals fin);exact Name.
Qed.

Lemma cache_steps_after_beacon (start b:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws:
code start=guest_table ->
(forall ls rv z,let sys:=set_locals ls(dec_clock b)in
system_call_entry beacon_args b sys ->reached Qz1e.entry_call start body sys ->
evaluate(body,sys)=(Some(panSem.Return rv),z) ->lower<=clock z ->
beacon_mark_cache start sys bs arr) ->
(forall u args,history_cache_origin b u args ->lower<=clock u ->history_entry_reservations u bs arr) ->
later_cache_steps start b lower bo arr pl rows n bs ws ->
cache_body_steps start b lower bo arr pl rows n bs ws.
Proof.
intros M First Layout (Later & Tx);split;[|exact Tx].
intros u args ls rv fin sys Origin Entry Root Run Time G G' Joined.
destruct Origin as[(-> & ->)|History].
- exact(first_cache_from_mark start sys bs arr (path_code _ _ M _ _ Root)(First ls rv fin Entry Root Run Time)).
- pose proof(evaluate_clock _ _ _ _ Run)as Ct;change(clock fin<=clock u-1)in Ct.
exact(Later u args ls rv fin (conj History(Layout u args History ltac:(lia))) Entry Root Run Time G G' Joined).
Qed.

Theorem system_call_cache (start b u v:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws x args:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->w2n sponge_frontier<=w2n bs ->
cache_body_steps start b lower bo arr pl rows n bs ws ->
system_cache_origin b u args ->
reached Qz1e.entry_call start(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)u ->
evaluate(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args,u)=(None,v) ->
lower<=clock v ->guarded_transaction_state b bo arr pl rows n bs ws u ->
guarded_transaction_state b bo arr pl rows n bs ws v ->
block_environment_rows u bs bo ->memory u x=memory b x ->
call_writers5 start lower bo arr pl rows n bs ws x b u args ->
entry_cache start u bs arr ->entry_cache start v bs arr.
Proof.
intros M Base U P Sponge (Steps & _) Origin Site Run T Gu Gv Eu W Writers Cache.
destruct(open_system_call2 u v args (path_code _ _ (proj1 M) _ _ Site) Run)as(ls & rv & fin & Done & -> & Reach & Ent).
set(sys:=set_locals ls(dec_clock u))in *.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as Root.
pose proof(guarded_transaction_frame b bo arr pl rows n bs ws u sys eq_refl Gu)as Gs.
pose proof(guarded_transaction_frame b bo arr pl rows n bs ws (set_locals(locals u)fin) fin eq_refl Gv)as Gf.
destruct(Writers ls rv fin Ent Root Gs Eu W Done T)as(_ & Join & _).
change(entry_cache start(state_frame u)bs arr)in Cache.
pose proof(Steps u args ls rv fin Origin Ent Root Done T Gs Gf Join Cache)as Inc.
change(entry_cache start(state_frame fin)bs arr).
exact(joined_entry_cache start sys fin rv lower bs pl rows n bo arr ws M Base U P Root Done T Sponge Join Inc).
Qed.

Theorem cache_calls_from_bodies (start b:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws x hargs:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->w2n sponge_frontier<=w2n bs ->
reached Qz1e.entry_call start beacon_call_site b ->
block_environment_rows b bs bo ->
call_writers5 start lower bo arr pl rows n bs ws x b b beacon_args ->
history_call=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")hargs ->
(forall h,reached first_system_site b history_call_site h ->call_writers5 start lower bo arr pl rows n bs ws x b h hargs) ->
(forall z,evaluate(beacon_call,b)=(None,z) ->lower<=clock z ->block_environment_rows z bs bo /\memory z x=memory b x) ->
cache_body_steps start b lower bo arr pl rows n bs ws ->cache_calls start b lower bo arr pl rows n bs ws.
Proof.
intros M Base U P Sponge R Eb Beacon Ah Hist Return Steps.
split;[|split;[|exact(proj2 Steps)]].
- intros z Run T Gb Gz.
destruct beacon_call_shape as(Sb & Ab).
assert(At:reached beacon_call_site b beacon_call b)by(rewrite Sb;eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite Ab in Run,At.
exact(system_call_cache start b b z lower bo arr pl rows n bs ws x beacon_args M Base U P Sponge Steps
(or_introl(conj eq_refl eq_refl))(reached_trans _ _ _ _ _ _ R At) Run T Gb Gz Eb eq_refl Beacon).
- intros h v Rh Prior Run Tv Gh Gv.
pose proof Prior as(z & Bz & Tz & Eq).
pose proof(evaluate_clock _ _ _ _ Run).
destruct(Return z Bz ltac:(lia))as(Ez & Wz).
assert(Eh:block_environment_rows h bs bo)by(change(block_environment_rows(state_frame h)bs bo);rewrite Eq;exact Ez).
assert(Wh:memory h x=memory b x)by(change(memory(state_frame h)x=memory b x);rewrite Eq;exact Wz).
assert(At:reached history_call_site h history_call h).
{ change(reached(Seq history_call after_history)h history_call h);eapply reached_child;[apply reached_root|apply seq_left_run]. }
rewrite Ah in At,Run.
exact(system_call_cache start b h v lower bo arr pl rows n bs ws x hargs M Base U P Sponge Steps
(or_intror(conj Rh(conj Ah Prior)))(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ R Rh) At)
Run Tv Gh Gv Eh Wh (Hist h Rh)).
Qed.
End Qz3529.

Module Qz352a.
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
Import Qz34e1 Qz31fa Qz34e2 Qzfda Qz1c3 Qzd54 Qz1623 Qz118b Qz3 Qz17c Qz1 Qz450 Qz784 Qz44f Qz2d9a Qz32a Qz23 Qz31b Qz6ad Qzd52 Qz876 Qze0 Qz18 Qz8e9 Qz15c7 Qz2d90 Qz2d9b Qz1dde Qz15e6 Qz2d7a Qz1de9 Qz1de1 Qz10aa Qz13a0 Qz5d5 Qz2da1 Qz13a3 Qze1 Qz8c7 Qz81 Qz34f2 Qz34f3 Qze3 Qz5 Qz670 Qz2310 Qz2325 Qz1e Qz8f2 Qz173 Qz22e7.
Import Qz3214.
Open Scope N_scope.

Import Qz3502 Qz351d Qz3211 Qz3212 Qz3214 Qz1e6f.

Definition invocation_fee_links (site:state 64 HostMemory.HostMemory):=
forall bs tx log,FLOOKUP(globals site)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals site)(strlit "ts")=Some(ValWord tx) ->
FLOOKUP(globals site)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n log ->w2n log+journal_bytes<=w2n tx ->
fee_links tx log site.

Theorem indexed_fee_links input ctxt s0 k site lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
admission_links start lower ->(exists e,indexed_admission start site e lower) ->
caller_table_links site ->invocation_fee_links site.
Proof.
intros D start U P Index (e & Via & pre & mid & first & b & pl & rs & n & bo & arr & ws & cells & Path)
SiteLinks bs tx log Bs Ts J Low Before.
split;[exact SiteLinks|].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(indexed_environment_owner input ctxt s0 k pre mid e first lower b pl rs n bo arr ws cells D U P Path
(Index pre mid e first b pl rs n bo arr ws cells Path))as Owner.
refine(admission_journal_ready start site e lower tx log M Via Low Before _).
destruct Via as(_pre & _mid & _ & _ & _ & _ & _ & Heap & Frame & Older).
destruct(admission_fields_from_site e site bs tx Frame Heap Older ltac:(lia) Bs Ts SiteLinks)as(Fields & Bound).
refine(conj Fields(conj Bound(Owner tx log _ _))).
- destruct Frame as(_ & _ & _ & _ & WarmKeys).
rewrite <-(WarmKeys (strlit "ts") (or_introl eq_refl));exact Ts.
- destruct Frame as(_ & _ & _ & _ & WarmKeys).
rewrite <-(WarmKeys (strlit "journal") (or_intror(or_intror(or_intror(or_intror(or_introl eq_refl))))));exact J.
Qed.
End Qz352a.

Module Qz352b.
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
Import Qz1 Qz3510 Qz3511 Qz1432 Qzd66 Qze97 Qz5 Qz233a Qz16da Qz159.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import alignment.

Theorem attach_sender_region {F}(s:state 64 F)bs tx msg fence first fence' first' left key:
message_tables_owning s bs tx msg fence first left ->
reserved_address_key s bs tx msg fence' first' key ->
message_tables_owning s bs tx msg fence first(fun b len=>left b len \/(b=key /\len=24)).
Proof.
intros(h & os & fs & ws & H & A & Max & Bs & Tx & Fence & Msg & Top & B & T & O & R & W & Active & Unique & Bounds)
(_ & right & (h' & os' & fs' & ws' & H' & _ & _ & _ & _ & _ & _ & _ & _ & _ & O' & R' & W' & Group' & _ & Bounds') & Own).
pose proof(seed_runtime_group s h _ _ Active)as Group.
unfold heap_ptr_at in H';rewrite H in H';injection H' as <-.
assert(Os:os=os').
{ apply(bound_reusable_rows_unique s h h bs _ os os' O O');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I)))))). }
assert(Fs:fs=fs').
{ apply(bound_reusable_rows_unique s h h tx _ fs fs' R R');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I)))))). }
assert(Ws:ws=ws').
{ apply(bound_reusable_rows_unique s h h msg _ ws ws' W W');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _ (or_intror I)))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _ (or_intror I)))). }
subst os' fs' ws';exists h,os,fs,ws;do 13(split;[assumption|]).
split;[|split;[exact Unique|intros b len [I|[-> ->]];[exact(Bounds b len I)|exact(Bounds' key 24 Own)]]].
split;[|exact(proj2 Active)];intros item I;split;[exact(proj1(proj1 Active item I))|].
intros b len d size [L|[-> ->]] Seg;[exact(proj2(proj1 Group item I)b len d size L Seg)|exact(proj2(proj1 Group' item I)key 24 d size Own Seg)].
Qed.
End Qz352b.

Module Qz352c.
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
Import Qzd65 Qz8b7 Qzd52 Qz15b0 Qz55 Qz1620 Qzf0d Qz5 Qz8f2 Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition with_sender (base:word 64->N->Prop)(key b:word 64) n:=
base b n \/ (b=key /\n=24).
End Qz352c.

Module Qz352d.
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
Import Qzd65 Qz8b7 Qzd4 Qz1 Qz1e6f Qzd62 Qz19d2 Qz2df7 Qz23 Qz18 Qz3b3 Qz1fe2 Qzdbd Qz2df9 Qz382 Qz164a Qz1e08 Qz2e5c Qz2e5b Qz2ac Qz5d5 Qz81 Qz3510 Qz3512 Qz352b Qz3511 Qz348c Qz1620 Qz1d2a Qzd66 Qzf7 Qz5 Qz1e Qz8f2 Qz159 Qz1615 Qz19d1 Qz1e5d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz352c Qz1659 Qz17c Qz6ad Qzfda Qzd54 Qz1776 Qzf0d.

Import alignment.
Definition payment_children_for {F}(start:state 64 F) (lower:N)(bo arr pl rows n bs ws:word 64)
(sc:state 64 F) (sc_ls:fmap mlstring (panSem.v 64)) (result:state 64 F) (value:panSem.v 64)
(obligation:state 64 F->word 64->word 64->word 64->word 64->word 64->word 64->N->word 64->word 64->(word 64->N->Prop)->(word 64->Prop)->Prop):=
let site:=sc in let ls:=sc_ls in let ret:=result in let val:=value in
forall key msg ptr tx log buf dir floor fence first,
let entry:=set_locals ls(dec_clock site)in
let owns:=with_sender (with_receipt_region(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)(block_key_address bs)arr) key in
has_word site(strlit "sender")key ->gas_cell site msg 16=Word key ->aligned 3 key ->
reached Qz1e.entry_call start invoke_message site ->
Qz81.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]message_wrapper ls One ->
evaluate(message_wrapper,entry)=(Some(panSem.Return val),ret) ->lower<=clock ret ->
wrapper_entry_layout bo arr pl rows n bs ws entry msg ptr tx log buf dir floor fence first ->
creation_journal_names site log /\creation_journal_bounds bs tx log bo arr floor ->
message_tables_owning entry bs tx msg fence first owns ->cold_message_rows site bs tx fence ->storage_before site tx fence ->beneficiary_position site bs bo ->
wrapper_scan_seed site bs pl rows n bo arr tx log buf ws dir floor fence ->
warmed_message_tables site msg fence first ->Qz1fe2.message_sender_region site bs tx msg fence first ->(gas_cell site msg 24=Word(n2w 0) ->empty_message site msg fence) ->
((ptr<>n2w 0 ->gas_cell site msg 32=Word ptr) /\(ptr=n2w 0 ->created_warm_key_range site msg msg)) ->
(ptr=n2w 0 \/sourceBase<=w2n ptr /\w2n ptr+20<=w2n bs) ->
obligation entry ptr msg tx log buf dir floor fence first owns (beneficiary_watch site).

Import Qz3326 Qz22e7 Qz22e9.
End Qz352d.

Module Qz352e.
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
Import Qzd65 Qz8b7 Qzd4 Qz1 Qz1e6f Qzd62 Qz19d2 Qz2df7 Qz23 Qz18 Qz3b3 Qz1fe2 Qzdbd Qz2df9 Qz382 Qz164a Qz1e08 Qz2e5c Qz2e5b Qz2ac Qz5d5 Qz81 Qz3510 Qz3512 Qz352b Qz3511 Qz348c Qz1620 Qz1d2a Qzd66 Qzf7 Qz5 Qz1e Qz8f2 Qz159 Qz1615 Qz19d1 Qz1e5d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz352c Qz1659 Qz17c Qz6ad Qzfda Qzd54 Qz1776 Qzf0d.

Import alignment.

Import HostMemory.
Import Qz352d Qz3220 Qz3513 Qz351d Qz3218 Qz321a Qz44f.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition wrapper_cache_cases (start:S) lower bo arr pl rows n bs ws site ls ret val:=
payment_children_for start lower bo arr pl rows n bs ws site ls ret val
(fun entry ptr msg tx log buf dir floor fence first owns watch=>
creation_cache site bs pl rows n bo arr tx log buf msg fence first ->
entry_cache start entry bs arr ->entry_cache start ret bs arr).
End Qz352e.

Module Qz352f.
Import Qze3.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qzfe4 Qz631 Qz630 Qz628 Qz317.
Import Qzd4 Qz6f9 Qz6f8 Qzfe3 Qz42 Qz316 Qz323 Qz2e0.
Import alignment.
Import Qz318 Qzfe5 Qzf7 Qzae5 Qze0 Qz2e9 Qz4f5 Qz55 Qz479 Qz60c Qz31e Qz477 Qz17b Qz17a.
Import Qz2ac Qzfe6 Qzfe7 Qz600 Qz5bf Qz333 Qz5be Qz3ae Qz3ac Qz3ab Qz631.
Import Qz31f Qz327 Qzfe8.
Import Qzfea Qz895 Qz382 Qz173.
Import Qzfda Qz8c Qz9e Qz17c Qz3b3 Qz5fa.
Import Qze6.
Import Qz68 Qzfed Qz1644 Qz615.
Import Qz2a85 Qz1114 Qz628 Qz630 Qzfe4.
Import Qz3b7 Qz4ff Qzdeb Qz8cc Qzde8 Qz4a6 Qz3b8 Qz4f9 Qz1c3 Qz876 Qz3ad Qz2321.
Import Qz175 Qz8c4 Qzbfc Qz8b8 Qz2a86 Qz1940 Qz1255 Qz679 Qz1c6 Qz320 Qzfc.
Import Qz2a7b Qz5ff Qz5fe Qz54 Qz8f.
Theorem system_route_earlier_word {F}(start w t:state 64 F) lower bo cell rv:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->w2n cell+8<=w2n bo+88 ->
reached Qz1e.entry_call start system_route w ->FLOOKUP(globals w)(strlit "bo")=Some(ValWord bo) ->
evaluate(system_route,w)=(Some(panSem.Return rv),t) ->lower<=clock t ->
(forall en z out,(forall msg,has_word w(strlit "m")msg ->has_word en(strlit "msg")msg) ->state_frame en=state_frame w ->reached system_route w message_wrapper en ->reached Qz1e.entry_call start message_wrapper en ->evaluate(message_wrapper,en)=(Some(panSem.Return(ValWord out)),z) ->
lower<=clock z ->FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->
memory z cell=memory en cell) ->
(forall en z out u v,reached system_route w system_incorporate_then_mark u ->reached Qz1e.entry_call start message_wrapper en ->evaluate(message_wrapper,en)=(Some(panSem.Return(ValWord out)),z) ->
reached Qz1e.entry_call start system_incorporate_then_mark u ->memory u=memory z ->globals u=globals z ->clock u=clock z ->
has_word u(strlit "out")out ->w2n cell+8<=w2n out ->evaluate(system_incorporate_call,u)=(None,v) ->lower<=clock v ->
memory v cell=memory u cell) ->
memory t cell=memory w cell.
Proof.
intros M B U P Small Root Name Run Time Wrapper Merge.
pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
assert(Self:reached system_route w system_out_bind w)by(apply reached_root).
change(evaluate(system_out_bind,w)=(Some(panSem.Return rv),t))in Run.
assert(Binding:system_out_bind=DecCall(strlit "out")One(strlit "process_message_call")[Var Local(strlit "m")]system_out_tail)by reflexivity;rewrite Binding in Self,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Self Run)as(vs & body & ls & rt & val & z & last & Args & Look & En & Call & Post & Tail & Frame & Clock).
destruct route_callers as(_ & _ & _ & _ & Fn & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
set(en:=set_locals ls(dec_clock w))in *.
destruct(message_buffer_allocated en z val C Call)as(out & -> & Heap & _).
set(u:=set_var(strlit "out")(ValWord out)(set_locals(locals w)z))in *.
rewrite system_tail_shape in Post,Tail.
destruct(returning_sequence panLang.Skip _ _ _ _ eq_refl Tail)as(pre & Skip & Suffix).
rewrite evaluate_eqn in Skip;injection Skip as <-.
assert(Local:reached system_route w system_incorporate_then_mark u)by(eapply reached_child;[exact Post|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
assert(Here:reached Qz1e.entry_call start system_incorporate_then_mark u)by(exact(reached_trans _ _ _ _ _ _ Root Local)).
rewrite system_incorporate_shape in Suffix.
destruct(returning_sequence system_incorporate_call _ _ _ _ eq_refl Suffix)as(v & Inc & Mark).
assert(AtMark:reached Qz1e.entry_call start system_mark_dec v)by(rewrite system_incorporate_shape in Here;eapply reached_child;[exact Here|eapply seq_right_run;exact Inc]).
pose proof(evaluate_clock _ _ _ _ Mark)as Cm;pose proof(evaluate_clock _ _ _ _ Inc)as Ci.
assert(Tz:lower<=clock z)by(change(clock v<=clock z)in Ci;lia).
destruct(block_record_before_message start en lower M B U P (reached_trans _ _ _ _ _ _ Root En) ltac:(pose proof(evaluate_clock _ _ _ _ Call);lia))as(b & h & Bo & Hp & Room).
change(FLOOKUP(globals w)(strlit "bo")=Some(ValWord b))in Bo;rewrite Name in Bo;injection Bo as <-.
rewrite Heap in Hp;injection Hp as <-.
assert(O:has_word u(strlit "out")out)by(unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ov:has_word v(strlit "out")out).
{ destruct(ordinary_call_exit _ _ _ _ _ Inc Logic.I)as(x & q & l & sh & value & end_ & _ & _ & _ & _ & ->);exact O. }
assert(Older:w2n cell+8<=w2n out).
{ lia. }
pose proof(system_mark_return_preserves_earlier start v last lower out _ rv M B U P AtMark Ov Older ltac:(lia) Mark)as Clean.
change(memory t cell=memory w cell).
rewrite(f_equal (fun s=>memory s cell) Frame : memory t cell=memory last cell),Clean.
rewrite(Merge en z out u v Local (reached_trans _ _ _ _ _ _ Root En) Call Here eq_refl eq_refl eq_refl O Older Inc ltac:(lia)).
assert(Arg:forall msg,has_word w(strlit "m")msg ->has_word en(strlit "msg")msg).
{ intros msg LocalMsg;cbn [extra.OPT_MMAP eval]in Args;rewrite LocalMsg in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- _;reflexivity|discriminate Look]. }
exact(Wrapper en z out Arg eq_refl En (reached_trans _ _ _ _ _ _ Root En) Call Tz Name).
Qed.
End Qz352f.

Module Qz3530.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz44f Qz8eb.
Import Qz8f3 Qzc84 Qz625 Qz624 Qz8ec Qz32a Qz8e6 Qz32b Qz1c6.
Import Qzcc7 Qzcc6 Qz8be Qz8bc Qz5bd Qz8b9 Qz876 Qzc74.
Local Opaque functions keeps_key Qz17c.entry_ok after_fork_routine forallb.
Import Qzce6 Qz13a9 Qzcc1 Qzcc3 Qz54 Qzcc6.
Theorem installed_system_target_before_block input ctxt s0 k sys ptr key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->List.In key system_target_globals ->FLOOKUP(globals sys)key=Some(ValWord ptr) ->
exists bs,FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) /\w2n ptr+24<=w2n bs.
Proof.
intros D start Root Member Target;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed & Safe & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_target input ctxt s0 k st key D Visit Member)as(bs & p & B & P & Fit).
pose proof(path_code _ _ C _ _ Visit)as Cs;destruct(system_target_frames key Member)as(Stable & _ & Kept & _).
rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ Cs Kept From)),P in Target;injection Target as <-.
exists bs;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) From));exact B|exact Fit].
Qed.
Definition previous_system_target_checked key:=
keeps_key key after_fork_routine(function_body guestFn_process_unchecked_system_transaction) &&
keeps_key key after_fork_routine after_beacon && keeps_key key after_fork_routine after_history.
Example previous_system_target_checks:forallb previous_system_target_checked system_target_globals=true.
Proof. vm_compute;reflexivity. Qed.
End Qz3530.

Module Qz3531.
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
Import Qz1e Qz5 Qz3 Qz81 Qz18 Qz2ac Qz4f Qz159 Qz6a8 Qz6a4 Qz6a6 Qz6a5 Qz8c5 Qz8c6 Qz8c7 Qz8c9 Qz8ca Qz8f Qz184 Qz679 Qz8c4 Qz8c3 Qz54 Qz1 Qz67 Qz64a Qz890 Qz1c6.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8cb Qz66f Qz5ad.
Import Qze1 Qze3 Qz158 Qz676 Qza9d Qz8cc Qz3b7.
Import Qza9e.
Import Qza9f Qzaa0 Qz8d7.
Import Qz3ba Qz3b8 Qz8d8 Qz17c Qz8d6.
Import Qz776 Qz330 Qz5d5 Qz31b Qzcd8 Qz8de Qzcd9 Qzcda Qzcdb Qzcdc Qz3ab Qzcdd Qz8dd Qz895 Qz8e9.
Import Qzccc Qzcdf Qzaa1 Qz6ac.
Import Qzacb Qz8ce.
Import Qzccb.
Import Qzbfd Qzcbc.

Import Qzce0 Qz8f3 Qz44f.
Theorem system_marks_earlier_word {F}(start sys mid mark after second done_:state 64 F)target cell lower owner hp:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
evaluate(Qz8c7.fresh_tx_call,sys)=(None,mid) ->state_frame mark=state_frame mid ->
has_word mark(strlit "addr")target ->evaluate(mark_read_call 8 "addr",mark)=(None,after) ->
state_frame second=state_frame after ->has_word second(strlit "addr")target ->evaluate(mark_read_call 8 "addr",second)=(None,done_) ->
FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner) ->heap_ptr_at second hp ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock sys ->
112<=w2n owner ->88<=w2n cell ->w2n cell+8<=w2n owner ->memory done_ cell=memory sys cell.
Proof.
intros M B Root New E Addr First Frame K Run Ts H U P Time Floor Above Below.
assert(At:reached Qz1e.entry_call start Qz8c7.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(fresh_call_block_frame start sys mid lower M B At U P Time New)as(base & Ptr & Tx & FreshKeep).
pose proof(first_account_mark_globals start sys mid mark after target M B Root New E Addr First)as Gl.
assert(TsA:FLOOKUP(globals after)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(state_frame second))(strlit "ts")=Some(ValWord owner))in Ts;rewrite Frame in Ts;exact Ts).
rewrite Gl,Tx in TsA;injection TsA as <-.
pose proof(first_account_mark_block_frame start sys mid mark after target base M B Root New E Addr First Tx Floor)as F1.
destruct(ProofBatch0048.Qza9f.confined_first_rows start sys mid mark after target M B Root New E Addr First)as(o & bound & src & frontier & Map & Lo & Before & Space & Lim & G & Hp & Slot & Live & Rows).
rewrite Gl,Tx in G;injection G as <-.
change(heap_ptr_at(state_frame second)hp)in H;rewrite Frame in H;change(heap_ptr_at after hp)in H;unfold heap_ptr_at in H,Hp;rewrite H in Hp;injection Hp as <-.
assert(Me:mapped second)by(change(mapped(state_frame second));rewrite Frame;exact Map).
assert(Fit:w2n frontier<=w2n hp).
{ set(w:=Build_record_table 16 20 24 32);destruct(Rows w ltac:(unfold w;cbn[tx_rows List.tl List.In];tauto) ltac:(cbv[w record_offset];lia))as(q & u & (_ & Fit0 & _) & Gap0 & End);lia. }
assert(F2:older_words second done_ base).
{ apply(live_account_mark_older_words second done_ base hp src frontier target Me Ts);try assumption;try lia.
all:first[change(heap_ptr_at(state_frame second)hp);rewrite Frame;exact H|change(leaf_table_slot(state_frame second)base 8 src);rewrite Frame;exact Slot|change(live_heap_table(state_frame second)frontier src 20 24);rewrite Frame;exact Live]. }
destruct FreshKeep as(_ & _ & _ & K0);destruct F1 as(_ & _ & _ & K1).
rewrite(F2 cell Above Below);change(memory(state_frame second)cell=memory sys cell);rewrite Frame;change(memory after cell=memory sys cell).
rewrite(K1 cell Above Below);change(memory(state_frame mark)cell=memory sys cell);rewrite E;exact(K0 cell Above Below).
Qed.
End Qz3531.

Module Qz3532.
Import Qz8f2.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qz906 Qzef Qzddf Qz8c4 Qz8cc Qz8db Qz8be Qzce6 Qz679.
Import Qzde0 Qza9f Qzcda Qz8d7 Qz8cb.
Import Qz1760.
Import Qz3531.
Theorem returning_system_lookup_earlier_word input ctxt s0 k sys fin lower bs pl rows n bo arr ret cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables sys bs pl rows n bo arr ->88<=w2n cell ->w2n cell+8<=w2n bs ->
exists st last rv target tx log builder,has_word sys(strlit "target")target /\memory st cell=memory sys cell /\reached (function_body guestFn_process_unchecked_system_transaction)sys block_lookup_tail st /\
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) /\lower<=clock last /\
has_word st(strlit "addr")target /\w2n(block_key_address bs)+64<=w2n tx /\96<=w2n target /\w2n target+24<=w2n bs /\active_block_transaction_tables st bs pl rows n bo arr tx log builder /\exists result,state_frame result=state_frame last /\system_code_continuation sys result fin target ret.
Proof.
intros D start At U P Cut Run Base Bs Init CellLo CellOld;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(returning_system_first_group input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia) Run Base Bs Init)
as(mid & mark & after & target & tx & log & builder & Fresh & Target & Frame & Addr & Mark & Group & _ & KeyEnd & Low & High & AfterAt & result & value & Tail & Cont).
destruct(ProofBatch0048.Qza9f.confined_first_rows start sys mid mark after target M (declaration_base _ _ _ D) At Fresh Frame Addr Mark)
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
pose proof Gs as(h & old & fresh & Hp & Al & FitHeap & TxGap & _ & _ & Tx & _).
assert(KeepWord:memory st cell=memory sys cell)by(exact(system_marks_earlier_word start sys mid mark after second st target cell lower tx h M (declaration_base _ _ _ D) At Fresh Frame Addr Mark Entry SecondAddr Second Tx Hp U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia) ltac:(lia) ltac:(lia) ltac:(lia))).
exists st,last,rv,target,tx,log,builder;split;[exact Target|split;[exact KeepWord|]];exact(conj St(conj Read(conj Enough(conj AddrS(conj KeyEnd(conj Low(conj High (conj Post (ex_intro _ result (conj Final Cont)))))))))).
Qed.
End Qz3532.

Module Qz3533.
Import Qz8b7.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import alignment.
Import Qzddb.
Import Qzde3 Qzde4 Qzcdb.
Import Qz13a9 Qzab6 Qz5bd Qzf7.
Import Qz8db Qz8bc.
Theorem active_block_lookup_installed_word input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv key cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
active_block_transaction_tables st bs pl rows n bo arr tx log builder ->w2n sponge_frontier<=w2n bs ->
has_word st(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
List.In key system_target_globals ->FLOOKUP(globals sys)key=Some(ValWord cell) ->w2n cell+8<=w2n bs ->memory last cell=memory st cell.
Proof.
intros D start Sys Site U P G Floor Addr Low High Run Time Member Bound CellOld.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(block_lookup_frame_reached_read _ _ st last target rv Site (proj1 Ms) Addr Run)as[Eq|(en & fin & before & done_ & v & AtMark & Entry & Key & Mark & Next & _ & AtW & Read & Exit)].
- change(memory(state_frame last)cell=memory st cell);now rewrite Eq.
- assert(MarkG:active_block_transaction_tables en bs pl rows n bo arr tx log builder)by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
destruct(mark_active_block_read en fin bs pl rows n bo arr tx log builder target v Me MarkG Low High Key Mark)as(Fin & Kept).
assert(Gw:active_block_transaction_tables before bs pl rows n bo arr tx log builder)by(change(active_block_transaction_tables(state_frame before)bs pl rows n bo arr tx log builder);rewrite Next;exact Fin).
pose proof(reached_return_time _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
destruct(allocated_system_lookup_word start sys key M (declaration_base _ _ _ D) Sys Member)as(p & post & nib & _ & Nib & Nlo & Sp & _ & Post & Look & _);rewrite Bound in Look;injection Look as <-.
assert(88<=w2n cell)by(assert(88<=w2n sponge_frontier)by(vm_compute;discriminate);lia).
pose proof(path_code _ _ (proj1 M) _ _ Sys)as Cs.
assert(Cp:code post=guest_table)by(rewrite <-(reached_code _ _ _ _ Post);exact Cs).
assert(N:FLOOKUP(globals before)nibble_key=Some(ValWord nib)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) (function_body guestFn_process_unchecked_system_transaction) sys after_block_read before Cs ltac:(vm_compute;reflexivity) AtW)),
(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) post_fork post _ _ Cp ltac:(vm_compute;reflexivity) Post));exact Nib. }
destruct Gw as(hp & old & fresh & Hp & _ & Hi & BsFit & TxFit & _).
pose proof(reached_trans _ _ _ _ _ _ Sys AtW)as Root.
assert(W:memory done_ cell=memory before cell).
{ apply(witness_word_kept before done_ cell rv (path_code _ _ (proj1 M) _ _ Root));[|exact Read].
apply(initialized_witness_word input ctxt s0 k before done_ hp nib cell lower rv D Root Hp Hi ltac:(lia) N Nlo Sp U P Read ltac:(lia)). }
change(memory(state_frame last)cell=memory st cell);rewrite Exit;change(memory done_ cell=memory st cell);rewrite W.
change(memory(state_frame before)cell=memory st cell);rewrite Next;change(memory fin cell=memory st cell).
rewrite(Kept (n2w 88)(w2n bs+80-88)cell);[change(memory(state_frame en)cell=memory st cell);now rewrite Entry|left;unfold withdrawal_block_regions;right;right;right;right;right;auto|unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia].
Qed.
End Qz3533.

Module Qz3534.
Import Qz8f2.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qz906 Qzef Qzddf Qz8c4 Qz8cc Qz8db Qz8be Qzce6 Qz679.
Import Qzde0 Qza9f Qzcda Qz8d7 Qz8cb.
Import Qzde1 Qzde5 Qzddb Qzde6.
Import Qz1761 Qz13bf Qz1196 Qzcca.
Import Qz3532 Qz3533 Qz8bc.
Theorem returning_system_code_installed_word input ctxt s0 k sys fin lower bs pl rows n bo arr ret key cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables sys bs pl rows n bo arr ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n(block_key_address bs) ->
List.In key system_target_globals ->FLOOKUP(globals sys)key=Some(ValWord cell) ->88<=w2n cell ->w2n cell+8<=w2n bs ->
exists lookup codefin cv target tx log builder,has_word sys(strlit "target")target /\memory codefin cell=memory sys cell /\reached (function_body guestFn_process_unchecked_system_transaction)sys (function_body guestFn_get_code)lookup /\
evaluate(function_body guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\has_word lookup(strlit "addr")target /\
w2n(block_key_address bs)+64<=w2n tx /\96<=w2n target /\w2n target+24<=w2n bs /\active_block_transaction_tables lookup bs pl rows n bo arr tx log builder /\after_code_constructor sys codefin fin ret.
Proof.
intros D start At U P Cut Run Base Bs Init Floor BlockOrder Member Bind Small CellOld.
destruct(returning_system_lookup_earlier_word input ctxt s0 k sys fin lower bs pl rows n bo arr ret cell D At U P Cut Run Base Bs Init Small CellOld)
as(st & last & rv & target & tx & log & builder & Target & Word & Site & Read & Enough & Addr & KeyEnd & Low & High & G & result & Final & lookup & codefin & cv & CodeAt & Code & Key & Done & Memory).
assert(End:lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))))by(rewrite Run;exact Cut).
pose proof(active_block_lookup_return input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv D At Site U P G Floor Addr Low ltac:(lia) Read End)as After.
assert(Gr:active_block_transaction_tables result bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame result)bs pl rows n bo arr tx log builder);rewrite Final;exact After).
pose proof Gr as(hp & old & fresh & Ptr & Al & Hi & Fit & TFit & B & _).
destruct(Memory hp Ptr Hi)as(next & Hn & Span & Ts & Dom & Byte & Keep).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Aln:aligned 3 next)by(exact(reached_code_heap_alignment start lookup next M (declaration_base _ _ _ D) (reached_trans _ _ _ _ _ _ At CodeAt) Hn)).
assert(Bn:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals result)(strlit "bs")).
{ rewrite B,<-Bs;exact(proj2(reached_keeps_key _ _ (proj1 Qz8eb.block_pointer_after_init) (function_body guestFn_process_unchecked_system_transaction) sys _ lookup (proj1(path_mapped _ _ _ _ M At)) eq_refl CodeAt)). }
assert(Gl:active_block_transaction_tables lookup bs pl rows n bo arr tx log builder).
{ apply(active_table_frame result lookup bs pl rows n bo arr tx log builder hp next);try assumption;intros a _ Bound;exact(Keep a Bound). }
destruct(initialized_system_key_address input ctxt s0 k sys _ lookup D At CodeAt)as(owner & Bval & Buf).
rewrite Bn,B in Bval;injection Bval as <-.
assert(Back:memory codefin cell=memory sys cell).
{ rewrite(active_code_operand lookup codefin bs pl rows n bo arr tx log builder cv cell (path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ At CodeAt)) Gl Buf BlockOrder KeyEnd Code ltac:(lia) ltac:(lia)),(Keep cell ltac:(lia));change(memory(state_frame result)cell=memory sys cell);rewrite Final;change(memory last cell=memory sys cell).
rewrite(active_block_lookup_installed_word input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv key cell D At Site U P G Floor Addr Low ltac:(lia) Read End Member Bind CellOld);exact Word. }
exists lookup,codefin,cv,target,tx,log,builder;split;[exact Target|split;[exact Back|]];split;[exact CodeAt|split;[exact Code|split;[exact Key|split;[exact KeyEnd|split;[exact Low|split;[exact High|]]]]]].
exact(conj Gl Done).
Qed.
End Qz3534.

Module Qz3535.
Import Qzd65 Qzd61 Qzddd.
Import Qz8f2.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qz906 Qzef Qzddf Qz8c4 Qz8db Qz8be Qzce6 Qz679.
Import Qza9f Qzcda Qz8d7 Qz8cb.
Import Qzde1 Qzde5 Qzddb Qzde6.
Import Qzde7 Qzde0 Qzde8 Qzde9 Qzdeb Qzdec Qzdf1 Qzcca Qz3b7 Qz4a6.
Import Qzdf7.
Import Qz1762 Qz13ae Qz13af Qzcc1 Qz8cc.
Import Qz3534 Qz8bc.
Theorem returning_system_wrapper_installed_word input ctxt s0 k sys fin lower bs pl rows n bo arr ret key cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables sys bs pl rows n bo arr ->
w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n(block_key_address bs) ->
List.In key system_target_globals ->FLOOKUP(globals sys)key=Some(ValWord cell) ->88<=w2n cell ->w2n cell+8<=w2n bs ->
exists wrapper last msg tx log builder target,has_word sys(strlit "target")target /\memory wrapper cell=memory sys cell /\gas_cell wrapper msg 24=Word target /\reached (function_body guestFn_process_unchecked_system_transaction)sys system_route wrapper /\
evaluate(system_route,wrapper)=(Some(panSem.Return ret),last) /\state_frame fin=state_frame last /\clock fin=clock last /\
has_word wrapper(strlit "m")msg /\(storage_key_order bs tx /\w2n sponge_frontier<=w2n bs) /\active_block_transaction_tables wrapper bs pl rows n bo arr tx log builder /\exists fence first,active_message_tables wrapper bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Cut Run Base Bs Init Floor Lo Member Bind CellLo CellOld.
destruct(returning_system_code_installed_word input ctxt s0 k sys fin lower bs pl rows n bo arr ret key cell D At U P Cut Run Base Bs Init Floor Lo Member Bind CellLo CellOld)
as(lookup & codefin & cv & target & tx & log & builder & Target & Word & CodeAt & Code & Key & End & Low & High & Group & ready & extlast & Ready & Frame & Ext & Exit & Time).
destruct(initialized_system_key_address input ctxt s0 k sys _ lookup D At CodeAt)as(owner & B & Buf).
pose proof Group as(h & old & fresh & _ & _ & _ & _ & _ & BG & _);rewrite BG in B;injection B as <-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
pose proof(active_code_return lookup codefin bs pl rows n bo arr tx log builder cv (path_mapped _ _ _ _ Ms CodeAt) Group Buf Lo End Code)as Fin.
assert(Gr:active_block_transaction_tables ready bs pl rows n bo arr tx log builder)by(change(active_block_transaction_tables(state_frame ready)bs pl rows n bo arr tx log builder);rewrite Frame;exact Fin).
destruct(follow_returning_tail path_after_ext system_ext_tail system_route ready extlast ret returning_system_constructor_path Ext)
as(wrapper & last & Route & Wrap & Frames & Times).
pose proof(route_reaches _ _ _ _ _ Route)as From.
pose proof(reached_trans _ _ _ _ _ _ Ready From)as W;pose proof(path_mapped _ _ _ _ Ms W)as Mw.
pose proof Gr as(hp & o & f & Ptr & Al & Hi & _).
destruct(environment_memory_at_wrapper sys ready wrapper hp Ms Mr Ptr Hi Ready Route)
as(msg & Name & LowMsg & (next & Hn & Span) & Keep).
pose proof(system_wrapper_heap_alignment start wrapper next M (declaration_base _ _ _ D) (reached_trans _ _ _ _ _ _ At W) Hn)as Aln.
pose proof(reached_return_time _ _ _ _ W)as T;rewrite Run,Wrap in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Wrap)as Tw.
destruct(initialized_warm_pair input ctxt s0 k wrapper msg lower D (reached_trans _ _ _ _ _ _ At W) U P ltac:(lia) Name)
as(first & ak & stop & P1 & P2 & BaseF & BeforeF & GapF & Cold & Storage).
pose proof(proj1 Storage)as Hs;unfold heap_ptr_at in Hs;rewrite Hn in Hs;injection Hs as <-.
assert(Fr:table_heap_frame ready wrapper hp next).
{ constructor;try assumption;try lia.
- exact(tail_key_check_sound _ _ _ _ _ _ _ (proj1 Mr)(proj1 system_constructor_keys)Route).
- exact(tail_key_check_sound _ _ _ _ _ _ _ (proj1 Mr)(proj2 system_constructor_keys)Route).
- now rewrite(proj2 Mw),(proj2 Mr).
- clear -From;induction From;[reflexivity|];rewrite <-IHFrom;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
}

destruct(recover_relative_route _ _ _ _ (function_body guestFn_process_unchecked_system_transaction) start sys wrapper system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 M) At W)as(par & Self & Path).
pose proof(system_body_same_entry sys par (proj1 Ms) Self)as <-.
assert(Twarg:has_word wrapper(strlit "target")target)by(unfold has_word;rewrite(lexical_slot _ _ _ _ (strlit "target") _ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 Ms) Path);exact Target).
pose proof(system_message_target_binding start wrapper msg target lower M (declaration_base _ _ _ D) (reached_trans _ _ _ _ _ _ At W) U P ltac:(lia) Name Twarg)as To.
pose proof Gr as(h0 & o0 & f0 & Ptr0 & _ & _ & BsFit & TxFit & _);unfold heap_ptr_at in Ptr,Ptr0;rewrite Ptr in Ptr0;injection Ptr0 as <-.
exists wrapper,last,msg,tx,log,builder,target;split;[exact Target|split;[rewrite(Keep cell ltac:(lia));change(memory(state_frame ready)cell=memory sys cell);rewrite Frame;exact Word|split;[exact To|]]];split;[exact W|split;[exact Wrap|split;[now rewrite Exit|split;[lia|split;[exact Name|]]]]].
split;[exact(conj (conj Lo End) Floor)|].
split;[exact(frame_block_tables ready wrapper bs pl rows n bo arr tx log builder hp next Gr Fr)|].
exists hp,first;destruct Fr as[_ _ _ _ Bsg Tsg Dom Byte _].
exact(install_message_tables ready wrapper bs pl rows n bo arr tx log builder msg hp first ak next Gr Ptr LowMsg Dom Byte Keep Bsg Tsg P1 P2 BaseF BeforeF GapF Cold Storage).
Qed.
End Qz3535.

Module Qz3536.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd58 Qz54.
Import Qz8f2.
Import Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzd5c.

Import Qzd5d Qzd59 Qzd57 Qzc0b Qze97 Qzc0c Qz8d4 Qz6a6 Qz8b7 Qzcc1 Qzcc3 Qzcc2 Qz6f8 Qz8ad Qz5d5 Qze9c Qzefe Qz670 Qzc06 Qz378.

Import alignment.
Import Qzd63 Qze99 Qzd5e Qzce0 Qz8cb Qz8c7 Qz8c5 Qzd5c.
Import Qzc09.



Import Qz2a83 Qz8d7 Qz2a82 Qzcc0 Qzcdb Qzde0.

Import Qzd14 Qzcee Qzcdc Qz2a84 Qzfda Qz2a73.



Import Qzdeb Qz8cc Qzde8 Qz3b7 Qz8c4.

Import Qz6fe Qz5ff Qz5fe Qz382.
Import Qzfef.
Import Qz1400 Qz890 Qz1050 Qz175 Qz1c6 Qz67 Qz679 Qz8f Qz176b.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Definition after_code:=match body with Seq _(DecCall _ _ _ _ tail)=>tail|_=>panLang.Skip end.
Local Lemma system_two_ticks {F}(en z:state 64 F)rv:
evaluate(body,en)=(Some(panSem.Return rv),z) ->clock z+2<=clock en.
Proof.
intros Run.
change(evaluate(Seq early_fresh (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]after_code),en)=(Some(panSem.Return rv),z))in Run.
destruct(returning_sequence early_fresh _ en z rv eq_refl Run)as(mid & Fresh & Rest).
pose proof(returned_discard_has_clock _ _ _ _ Fresh)as Nz.
destruct(ordinary_call_exit _ _ _ _ _ Fresh Logic.I)as(vs & pc & ls & sh & v & last & _ & _ & Call & _ & Eq).
pose proof(evaluate_clock _ _ _ _ Call)as T;change(clock last<=clock en-1)in T.
assert(Tm:clock mid=clock last)by(rewrite Eq;reflexivity).
pose proof(returned_bind_has_clock _ _ _ _ _ _ _ _ Rest)as Tick.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Rest)as(args & p & locals0 & shape & val & result & finish & _ & _ & Code & End & ->).
pose proof(evaluate_clock _ _ _ _ Code)as Tc;change(clock result<=clock mid-1)in Tc.
pose proof(evaluate_clock _ _ _ _ End)as Te;change(clock finish<=clock result)in Te.
change(clock finish+2<=clock en);lia.
Qed.
End Qz3536.

Module Qz3537.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qzcc1 Qzcb8.
Local Definition beacon_invocation_mark(p:prog 64):=match p with
|panLang.Call _ f (Var Global k::_)=>bool_decide(f=strlit "process_unchecked_system_transaction") && bool_decide(k=strlit "beacon_roots_address")
|_=>false end.
Local Example beacon_invocation_parent:unique_route[seq_first]beacon_invocation_mark beacon_call_site beacon_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem direct_beacon_call_origin {F}(start b:state 64 F):
code start=guest_table ->reached Qz1e.entry_call start beacon_call b ->reached Qz1e.entry_call start beacon_call_site b.
Proof.
intros C At;destruct(recover_route _ _ _ _ _ _ beacon_invocation_parent C At)as(s & P & q & u & [= <-] & E & _ & <-).
rewrite(proj1 beacon_call_shape)in E.
destruct(seq_child_cases _ _ _ _ _ E)as[(_ & ->)|(Bad & _)];[exact P|discriminate Bad].
Qed.
End Qz3537.

Module Qz3538.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzd5d.
Import Qz19b5 Qzdff.
Import Qz19b6 Qz3536 Qz1400.
Theorem prepared_at_direct_beacon input ctxt s0 k b en lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start beacon_call_site b ->
reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)en ->
clock en=clock b-1 ->lower<=clock en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
exists bo,FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) /\prepared_system_entry en bo.
Proof.
intros D start Visit At Tick Cut Prior Saved.
destruct(initialized_first_system_tables input ctxt s0 k en lower D (reached_trans _ _ _ _ _ _ Visit At) Cut Prior Saved)
as(b' & first & bo & B & F & Bo & Tables & [Same|Later]).
- subst first;exists bo;auto.
- assert(b'=b)by(exact(unique_beacon_call_state start b' b (evaluate_decls_functions _ guestAst s0 D) B Visit));subst b'.
destruct Later as(v & mid & tail & Call & Frame & Ct & R & Path).
pose proof(Qz3536.system_two_ticks first mid v Call).
pose proof(path_clock_bound _ _ _ _ F);pose proof(path_clock_bound _ _ _ _ Path);lia.
Qed.
Import Qz3537.
End Qz3538.

Module Qz3539.
Import Qz13ff Qz1400.
Import Qzd65 Qzd61 Qzddd.
Import Qz8f2.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qz906 Qzef Qzddf Qz8c4 Qz8cc Qz8db Qzce6 Qz679.
Import Qza9f Qzcda Qz8d7 Qz8cb.
Import Qzde1 Qzde5 Qzddb Qzde6.
Import Qzde7 Qzde0 Qzde8 Qzde9 Qzdeb Qzdec Qzdf1 Qzcca Qz3b7 Qz4a6.
Import Qzdf7.
Import Qz4a Qzd4f Qzd57.
Import Qze97 Qzf19 Qz6fe Qz5ff Qz628 Qzcfc Qz3de.
Import Qz352f Qz3530 Qz8bc Qz13a9 Qz19b5 Qz3535.

Import Qz629.

Import Qz8be Qzcc6 Qz3538 Qz3529.
Import Qzcc1 Qzcb8 Qz3 Qzcc3 Qz44f Qzcc2 Qz2b40 Qz18 Qz1768 Qz5d5 Qze1 Qz81 Qz54 Qz1050 Qz3220 Qz3261 Qz3524 Qze3 Qz5 Qz1e Qz1f4c Qz2e64 Qz2e91 Qz176f Qz173.
Open Scope N_scope.
Local Opaque guestAst guest_table evaluate.

Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).


Import Qz4a6 Qz3b7 Qz4a5 Qz11eb Qz11ec Qz1001 Qz1003 Qz1007 Qz1004 Qz1006 Qzd75 Qz4a1 Qz4a2 Qz3b3 Qz31e.
Import Qz2aaf.
(* Both writes are scoped to this particular completed beacon call. *)
Definition beacon_target_writers (start b:state 64 HostMemory.HostMemory) lower :=
forall ls rv fin,let sys:=set_locals ls(dec_clock b) in
system_call_entry beacon_args b sys ->reached Qz1e.entry_call start body sys ->
evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
forall bo key cell,FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) ->
prepared_system_entry sys bo ->List.In key system_target_globals ->
FLOOKUP(globals sys)key=Some(ValWord cell) ->
(forall pl,has_word b(strlit "pl")pl ->w2n cell+16<=w2n pl) ->
pm_callbacks start sys lower cell /\
(forall u v,reached body sys system_incorporate_then_mark u ->
evaluate(system_incorporate_call,u)=(None,v) ->memory v cell=memory u cell).
End Qz3539.

Module Qz353a.
Import Base Classical.
Import words.
Import finite_map.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import SourceSemantics Parameters.
Import Qz13a9 Qzab6 Qz5bd Qzf7 Qz8e9 Qzcee Qzd14 Qz159 Qz4f Qzcdb Qz8d7 Qz17c ProtectedGlobal Qz1 Qz5d5 Qz23 Qz450 Qz54 Qze3 Qz1e Qz18 Qz5 Qz3 Qze1 Qz81.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

Import Qz13ff Qz1400 Qzcb8 Qzd41 Qz44f.
Import Qz8bc Qz3530.

(* The installed slot can belong to a later call. Its name is already
   bound at the earlier system entry. *)
Theorem installed_word_floor input ctxt s0 k sys key cell p s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start body sys ->
List.In key system_target_globals ->FLOOKUP(globals sys)key=Some(ValWord cell) ->
reached body sys p s ->exists nib,FLOOKUP(globals s)nibble_key=Some(ValWord nib) /\
w2n nib+64<=w2n cell /\w2n sponge_frontier<=w2n cell.
Proof.
intros D start Root K Bind At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(allocated_system_lookup_word start sys key M (declaration_base _ _ _ D) Root K)
as(x & post & nib & _ & Nib & Nlo & Sp & _ & Post & Lookup & _).
rewrite Bind in Lookup;injection Lookup as <-.
pose proof(path_code _ _ (proj1 M) _ _ Root)as Cs.
assert(Cp:code post=guest_table)by(rewrite <-(reached_code _ _ _ _ Post);exact Cs).
exists nib;split;[|tauto].
rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) body sys p s Cs ltac:(vm_compute;reflexivity) At)),
(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) post_fork post _ _ Cp ltac:(vm_compute;reflexivity) Post)).
exact Nib.
Qed.

Theorem installed_word_witness input ctxt s0 k sys key cell lower en last hp rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start body sys ->
List.In key system_target_globals ->FLOOKUP(globals sys)key=Some(ValWord cell) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached body sys after_block_read en ->heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->w2n cell+8<=w2n hp ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
memory last cell=memory en cell.
Proof.
intros D start Root K Bind U P At Hp Top Room Run Time.
destruct(installed_word_floor input ctxt s0 k sys key cell _ en D Root K Bind At)
as(nib & Nib & Lo & Sp).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ Site)as C.
apply(witness_word_kept en last cell rv C);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib cell lower rv D Site Hp Top Room Nib Lo Sp U P Run Time).
Qed.
End Qz353a.

Module Qz353b.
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
Import Qz13a3 Qz11e5 Qz1191 Qz1393 Qz118b Qzd64 Qz8b7 Qz13a9 Qzce6 Qz8cc Qz8c7 Qzde0 Qzbfc Qz13aa Qz13ab Qz7 Qz44f Qz1c3 Qz1e Qz5 Qz3 Qz81 Qze1 Qz18 Qz2ac Qze3 Qz1c6 Qz5d5 Qz1 Qz8f2 Qz54 Qz23 Qz450 Qz10aa Qzdf7 Qz6ad Qz8d7.
Import Qz13ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body := (function_body guestFn_ext_code_of).
Local Abbreviation ext_site := (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]system_ext_tail).

Import Qz1401 Qz140e Qz140f Qz11e6 Qzd57 Qzd41 Qz670 Qzd5e Qz8f2 Qz6ac Qz159 Qz4a Qzcb8 Qzd14 Qzcee Qz8e9.
Import Qz31b.
Import Qz353a Qz8bc Qzd5d.
Theorem ext_code_keeps_installed input ctxt s0 k b out sys en last lower bs pl rows n bo arr tx log buf cell directory floor target rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start beacon_call_site b ->has_word b(strlit "pl")pl ->
reached Qz1e.entry_call start output_init out ->reached output_init out body sys ->
reached body sys ext_body en ->has_word sys(strlit "target")target ->has_word en(strlit "addr")target ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->
active_block_transaction_tables en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n arr+128<=w2n tx ->w2n bs<=floor ->
sourceBase<=w2n target ->w2n target+20<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(ext_body,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
forall name,List.In name system_target_globals ->FLOOKUP(globals sys)name=Some(ValWord cell) ->memory last cell=memory en cell.
Proof.
intros D start Beacon Local Out Site Visit T Addr Prior Tables Cat Cell Buf Arr Floor Low Near U P Run Cut name Member Bind.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as Root.
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Ext.
assert(Time:lower<=clock sys)by(pose proof(path_clock_bound _ _ _ _ Visit);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(installed_word_floor input ctxt s0 k sys name cell ext_body en D Root Member Bind Visit)
as(nib0 & N0 & Nlow & Sponge).
destruct Prior as((Bs & _ & PlEnd & _) & (index & previous_heap & key & j & owner & tab & _ & Key & _ & _ & _ & LogStart & LogEnd & BoEnd & _) & _ &
hp0 & parts0 & records0 & zones0 & keybuf & front & top & _ & _ & _ & _ & _ & KeyEnd & _).
destruct(output_storage_key_binding input ctxt s0 k out body sys D Out Site)as(owner' & B & Sk).
rewrite Bs in B;injection B as <-;rewrite Sk in Key;injection Key as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out body sys _ _ D Out Site Bs Sk)as KeyLow.
pose proof(w2n_lt arr);pose proof(w2n_lt bs).
set(base:=n2w 88:word 64).
set(len:=w2n bs+80-88).
assert(R:withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf) tx base len).
{ right;right;right;right;right;split;reflexivity. }
assert(W:contained_word base len cell).
{ unfold contained_word,len,base;change(w2n(n2w 88:word 64))with 88.
assert(88<=w2n sponge_frontier)by(vm_compute;discriminate);lia. }
assert(Apart:w2n cell+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+52<=w2n cell)by(left;lia).
refine(proj2(output_active_catalog_ext_code_regions bs pl rows n bo arr tx log buf cell directory floor Cell Buf KeyEnd Arr
input ctxt s0 k out en last target lower rv (fun st=>memory st cell=memory en cell) D Out Ext (conj Tables Cat)
Floor ltac:(lia) Low Near Addr U P (fun x y Keep Seen=>eq_trans(Keep base len cell R W Apart)Seen) eq_refl _ Run Cut)).
intros v z ret AtV (Group & _) TimeZ Witness Seen.
destruct Group as(h & os & fs & Hp & _ & High & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds base len (or_introl R))as(_ & _ & Top).
pose proof(reached_trans _ _ _ _ _ _ Visit AtV)as AtW.
refine(eq_trans _ Seen).
exact(installed_word_witness input ctxt s0 k sys name cell lower v z h ret
D Root Member Bind U P AtW Hp High ltac:(unfold contained_word in W;lia) Witness TimeZ).
Qed.
End Qz353b.

Module Qz353c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz11e5 Qz1191 Qz118b Qzd64 Qz8b7 Qzdfe Qze18 Qz621 Qze01 Qzdc8 Qze05 Qz8cc Qzde Qz184 Qz3d2 Qz1c3 Qz44f Qz8f2 Qzd4 Qz54 Qz1c6 Qz5d5 Qz8b8 Qz23 Qz1 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz2ac Qze3 Qzd65 Qze31 Qz13bd Qz13a0 Qze40 Qz118e Qz4a Qze77 Qze11 Qzd0e Qz870 Qz3e4 Qz17c Qzd66 Qzdf7 Qzd5e Qz1c7 Qzd6f Qz662 Qz670 Qzd60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation ext := (function_body guestFn_ext_code_of).
Import Qz13be Qz1410 Qz140e Qzcb8 Qz1393.

Import Qz353b Qz8bc.
Theorem dispatch_installed_prefix input ctxt s0 k b out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first target owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start beacon_call_site b ->has_word b(strlit "pl")pl ->has_word sys(strlit "target")target ->
gas_cell s msg 24=Word target ->prior_withdrawal_catalog sys bo arr pl rows n bs cell ->
reached Qz1e.entry_call start output_init out ->reached output_init out dispatch_body s ->
reached output_init out (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body s ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
frame_record child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->gas_cell s child 112=Word msg ->
system_recipient_inputs s msg bs ->message_warm_handle s child msg ->dispatch_order s(child+n2w 168)%w ->
storage_key_order bs tx ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
leaf_table_slot s msg 152 first ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(dispatch_body,s)=(preparation_outcome raised rv,t) ->lower<=clock t ->
exists post last code_value,
reached dispatch_body s after_dispatch_recipient_code post /\
evaluate(after_dispatch_recipient_code,post)=(preparation_outcome raised rv,last) /\state_frame t=state_frame last /\
has_word post(strlit "msg")msg /\FLOOKUP(locals post)(strlit "rcode")=Some code_value /\
active_block_transaction_tables post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(leaf_table_slot post msg 152 first /\message_warm_handle post child msg) /\
message_tables_owning post bs tx msg fence first owns /\
forall name,List.In name system_target_globals ->FLOOKUP(globals sys)name=Some(ValWord cell) ->memory post cell=memory s cell.
Proof.
intros D start Beacon PlLocal TargetName TargetWord Prior Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
assert(Slot:leaf_table_slot s child 112 msg)by(split;[apply(scalar_frame_access s child 112 Ms Fr);[lia|reflexivity]|exact Link]).
destruct(finished_system_recipient_site raised _ _ s t child msg rv (reached_root _ _) (proj1 Ms)
Ev Slot (system_recipient_dispatch_inputs s msg bs Inputs) Run)
as(call & end_ & recipient & Here & Same & Key & Match & Msg & Exit & R).
pose proof Inputs as(ptr & Lo & Hi & Word & _);rewrite Word in Match;injection Match as <-.
rewrite TargetWord in Word;injection Word as <-.
pose proof(path_mapped _ _ _ _ Ms Here)as Mc.
assert(Fn:FLOOKUP(code call)(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(rewrite(proj1 Mc);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")]
after_dispatch_recipient_code,call)=(preparation_outcome raised rv,end_))in R.
destruct(unary_finished_with_continuation raised dispatch_body s call end_ _ _ _ _ _ _ _ target rv
(proj1 Mc) (no_dispatch_nonfee_error (strlit "ext_code_of") eq_refl) Here Fn Key R)
as(ent & ef & val & post & last & Visit & Addr & En & Call & Next & Tail & Frame & End & Code & Names).
assert(Cut:lower<=clock ef).
{ pose proof(reached_return_time _ _ _ _ Visit)as H;rewrite Run,Call in H;cbn[snd]in H;lia. }
assert(Message:has_word post(strlit "msg")msg)by(unfold has_word;rewrite Names;[exact Msg|discriminate]).
exists post,last,val;split;[exact Next|split;[exact Tail|split;[now rewrite Exit|split;[exact Message|split;[exact Code|]]]]].
assert(Operand:message_tables_owning ent bs tx msg fence first owns).
{ change(message_tables_owning(state_frame ent)bs tx msg fence first owns);rewrite En,Same;exact Warm. }
pose proof Warm as(hp & old & fresh & warm & _ & _ & _ & BsFit & _).
assert(Query:forall a,query_words target 20 a ->exists b len,owns b len /\contained_word b len a).
{ intros a A;destruct(preblock_query_covered bs pl rows n log bo arr (BuilderKeyBuffer buf)tx target 20
ltac:(unfold sourceBase in Lo;lia) ltac:(lia) ltac:(pose proof(w2n_lt tx);lia) a A)as(base & len & Region & W).
exists base,len;exact(conj(Cover base len(or_introl Region))W). }
assert(Before:withdrawal_catalog_before ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ exact(withdrawal_catalog_before_same_frame s ent bs pl rows n bo arr tx log buf cell directory floor (w2n fence)
(eq_trans En Same) C). }
assert(CopyFit:w2n target+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(system_owned_catalog_ext_code_before input ctxt s0 k out sys s ent ef target lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns (w2n fence)
Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime
(conj Operand Before) Base Front (conj CopyFit Query) Addr U P Call Cut)
as((WarmEnd & Catalog) & Keep).
assert(FinalTables:message_tables_owning post bs tx msg fence first owns).
{ change(message_tables_owning(state_frame post)bs tx msg fence first owns);now rewrite Frame. }
split;[exact(message_group_block_rows post bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover FinalTables)|].
split;[exact(withdrawal_catalog_before_same_frame ef post bs pl rows n bo arr tx log buf cell directory floor (w2n fence) Frame Catalog)|].
assert(Handles:leaf_table_slot post msg 152 first /\message_warm_handle post child msg).
{ assert(Observed:forall a,dispatch_recipient_word s msg a ->memory post a=memory s a).
{ intros a A;change(memory(state_frame post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
rewrite(Keep a A);change(memory(state_frame ent)a=memory s a);now rewrite En,Same. }
split.
- destruct First as[Domain Value];split.
+ now rewrite(reached_domain _ _ _ _ Next).
+ unfold gas_cell in *;rewrite Observed;[exact Value|left;unfold contained_word].
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia.
-
destruct Handle as(tab & _ & WarmChild & WarmMessage).
exists tab;split.
+ rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ s _ _ (proj1 Ms) dispatch_keeps_ev Next));exact Ev.
+ split;unfold gas_cell in *;rewrite Observed;try assumption.
* right;split;[|exact SlotOrder].
destruct(frame_record_room child Fr)as(High & Low);change scratchEnd with 2965299200 in High.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* left;unfold contained_word.
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia.
}
split;[exact Handles|split;[exact FinalTables|]].
intros keyName Member BindCell.
pose proof(message_group_block_rows ent bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Operand)as Group.
pose proof(withdrawal_catalog_before_forget ent bs pl rows n bo arr tx log buf cell directory floor (w2n fence) Before)as Scans.
pose proof(ext_code_keeps_installed input ctxt s0 k b out sys ent ef lower bs pl rows n bo arr tx log buf cell directory floor target val
D Beacon PlLocal Out Sys (reached_trans _ _ _ _ _ _ Dispatch Visit) TargetName Addr Prior Group Scans CellFit BufFit ArrEnd Base Lo ltac:(lia) U P Call Cut keyName Member BindCell)as Saved.
change(memory(state_frame post)cell=memory s cell);rewrite Frame;change(memory ef cell=memory s cell);rewrite Saved.
change(memory(state_frame ent)cell=memory s cell);now rewrite En,Same.
Qed.
End Qz353c.

Module Qz353d.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz13ba Qz13bc Qz118e Qze31 Qzdf7 Qze41 Qz621.
Import Qz1416 Qz1196 Qz11e5 Qz10aa Qz6ac.
Import Qz13b9 Qz1194 Qzab5 Qzbfc Qz109b Qz450 Qzddc Qzddd Qz64 Qz906.
Import Qz1415.
Import Qz13a0 Qz13b7 Qz13b8 Qzd65 Qze40 Qze19 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qzd64 Qz1157 Qz114e Qz8f2 Qz8d7 Qz1099 Qz1c3 Qz23 Qz44f Qz8e9 Qz5d5 Qz1c6 Qze1 Qz2ac Qze3.
Import Qzcb8 Qz1414 Qz1401 Qzcee Qzd14 Qz31b Qzd5d Qzd5e Qz7.
Import Qz8b7.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Import Qz8dd Qz670 Qz66f.
Import Qz150 Qz173 Qzcde Qzaa1 Qz4f5 Qz55 Qze1 Qz2ac Qz16a Qza9f Qz3b5 Qzef Qz906.
Import Qzcdf Qzc01 Qz9d.
Import Qzceb Qzce5.
Import Qzded Qzad2.
Import Qzdee.
Import Qzddb Qzdef Qzdf0 Qzd64 Qz8f2.
Import Qzdf1.
Import Qz1417 Qz1416 Qz1415 Qz1196 Qzd5e Qzd5d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(function_body guestFn_ext_code_of).
Local Abbreviation code_body:=(function_body guestFn_get_code).
Local Abbreviation getcode:=(function_body guestFn_get_code).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
(* P5 (A): the owned-word lookup lemmas with the region widened to plus_tx_record, which covers (tx,72). *)
Import Qz277e Qz353a Qz8bc.

Theorem installed_optional_word input ctxt s0 k out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling base len a:
(forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
owns base len ->plus_tx_record(withdrawal_block_regions bs pl rows count log bo arr(BuilderKeyBuffer buf)tx)tx base len ->contained_word base len a ->(exists name,List.In name system_target_globals /\FLOOKUP(globals sys)name=Some(ValWord a)) ->
reached Qz1e.entry_call start output_init out ->reached output_init out opt s ->
reached Qz1e.entry_call start sys_body sys ->reached sys_body sys opt s ->
catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
query_owned owns addr ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t /\memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyFit D start Owned Region Word Low Out Site Sys Path St CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
refine(owned_optional_catalog_word bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling
s t addr rv base len a Owned Word (path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site)) St Query A _ Run).
intros en last v Here (Warm & Catalog) End Ct.
pose proof(message_group_block_rows en bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))as Visit.
destruct(output_nibble_order input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Here))as(owner & nib & B & Nib & Above).
pose proof Group as(h & old & fresh & H & Al & Size & _ & _ & Bs & _);rewrite Bs in B;injection B as <-.
assert(Ct':lower<=clock last)by(lia).
split.
2:{ pose proof(reached_trans _ _ _ _ _ _ Path Here)as AtW.
assert(Tsys:lower<=clock sys)by(pose proof(path_clock_bound _ _ _ _ AtW);pose proof(evaluate_clock _ _ _ _ End);lia).
pose proof Group as(h0 & os & fs & Hp & _ & Hi & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds base len Region)as(_ & _ & Top).
destruct Low as(name & Member & Bind).
exact(installed_word_witness input ctxt s0 k sys name a lower en last h0 v
D Sys Member Bind U P AtW Hp Hi ltac:(destruct Word;lia) End Ct'). }
split.
- exact(owned_message_witness_return input ctxt s0 k sys en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)
msg fence first owns Cover v D Sys (reached_trans _ _ _ _ _ _ Path Here) U P Warm Front End Ct').
- exact(returning_catalog_witness_before input ctxt s0 k en last lower bs pl rows count bo arr tx log buf cell directory floor
ceiling nib v D Visit Nib Above U P Group Front CatalogFloor Catalog End Ct').
Qed.
Theorem installed_account_word input ctxt s0 k out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling base len a:
(forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
owns base len ->plus_tx_record(withdrawal_block_regions bs pl rows count log bo arr(BuilderKeyBuffer buf)tx)tx base len ->contained_word base len a ->(exists name,List.In name system_target_globals /\FLOOKUP(globals sys)name=Some(ValWord a)) ->
reached Qz1e.entry_call start output_init out ->reached output_init out sys_body sys ->
reached sys_body sys (function_body guestFn_get_account)s ->
catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
query_owned owns addr ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t /\memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyFit D start Owned Region Word Low Out Sys Site W CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ SysRoot Site))as Ms.
set(Catalog:=catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in *.
pose proof(@catalog_message_before_at_frame HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
rewrite get_account_shape in Run,Site.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in A;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Zw:Catalog z /\memory z a=memory s a).
{ apply(installed_optional_word input ctxt s0 k out sys en z addr lower v bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling base len a
Cover CellFit BufFit KeyFit D Owned Region Word Low Out (reached_trans _ _ _ _ _ _ Sys Here) SysRoot Here (AtFrame s en eq_refl W)
CatalogFloor Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
destruct Zw as(Z & Saved).
pose proof(AtFrame z b eq_refl Z)as B.
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
pose proof(eq_trans Exit(direct_return_frame _ _ _ _ End))as Result.
assert(Lift:Catalog mid /\memory mid a=memory b a ->Catalog t /\memory t a=memory s a).
{ intros [Cm Keep];split;[exact(AtFrame mid t Result Cm)|].
change(memory(state_frame t)a=memory s a);rewrite Result;change(memory mid a=memory s a);rewrite Keep;exact Saved. }
apply Lift.
destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact(conj B eq_refl)].
assert(E:reached sys_body sys empty_sender_call b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ empty_sender_call Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(proj1 B)as Warm.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ SysRoot E))as Mb.
pose proof(message_group_block_rows b bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof Group as(hp & old & fresh & Ptr & Align & Hi & BsFit & TxFit & _).
destruct(returning_empty_account_heap_frame start b mid hp M (declaration_base _ _ _ D)
(reached_trans _ _ _ _ _ _ SysRoot E) Ptr Align Hi ltac:(lia) Call)
as(top & [Hp Top AlignStop Span Bg Tg Dom Byte Keep] & Keys).
split.
2:{ pose proof Group as(h0 & os & fs & Hp0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in Ptr,Hp0;rewrite Ptr in Hp0;injection Hp0 as <-.
destruct(Bounds base len Region)as(_ & _ & Limit);apply Keep;destruct Word;lia. }
split.
- exact(owned_message_tables_frame b mid bs tx msg fence first owns hp top Warm Hp Top AlignStop Span Bg Tg Dom Byte Keep).
- exact(proj2(active_catalog_older_frame_before b mid hp top bs pl rows count bo arr tx log buf cell directory floor ceiling
Mb Group (proj2 B) Hp Top AlignStop Span Dom Byte (fun a _ H=>Keep a H) Keys)).
Qed.
Theorem installed_ext_code_word input ctxt s0 k out sys dispatch s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling base len a0:
(forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
storage_key_order bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
owns base len ->plus_tx_record(withdrawal_block_regions bs pl rows count log bo arr(BuilderKeyBuffer buf)tx)tx base len ->contained_word base len a0 ->(exists name,List.In name system_target_globals /\FLOOKUP(globals sys)name=Some(ValWord a0)) ->
(w2n a0+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+52<=w2n a0) ->
reached Qz1e.entry_call start output_init out ->reached output_init out sys_body sys ->
reached sys_body sys dispatch_body dispatch ->reached dispatch_body dispatch ext s ->
lower<=clock(snd(evaluate(sys_body,sys))) ->
catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
query_owned owns addr ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->memory t a0=memory s a0.
Proof.
intros Cover CellFit BufFit KeyEarly ArrEnd Order D start Owned Region Word Low Apart Out Sys Scope Site SysTime C Bound Front Query Addr U P Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys Scope)as DispatchOut.
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(reached_trans _ _ _ _ _ _ Scope Site)as Entry.
set(Catalog:=catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in *.
pose proof(@catalog_message_before_at_frame HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo (reached_trans _ _ _ _ _ _ DispatchOut Site))as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Entry Run)
as(vs & pc & ls & rt & a & mid & last & Args & Look & Account & Get & Next & Rest & Exit & Cl).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(MidWord:Catalog mid /\memory mid a0=memory s a0).
{ apply(installed_account_word input ctxt s0 k out sys account_entry mid addr lower a
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling base len a0
Cover CellFit BufFit ltac:(lia) D Owned Region Word Low Out Sys Account (AtFrame s account_entry eq_refl C)
Bound Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct MidWord as(Mid & Saved).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(code_body,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mo (reached_trans _ _ _ _ _ _ Sys Next))as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
pose proof(AtFrame mid code_entry eq_refl Mid)as(Warm & Cc).
pose proof(message_group_block_rows code_entry bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Active.
pose proof(reached_trans _ _ _ _ _ _ Sys CodeSite)as Full.
destruct(output_storage_key_binding input ctxt s0 k out _ code_entry D Out Full)as(owner & Bs & Sk).
pose proof Active as(hp & os & fs & Ptr & A1 & Max & BsEnd & TxEnd & B & _).
rewrite B in Bs;injection Bs as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out _ code_entry _ _ D Out Full B Sk)as KeyLow.
pose proof(active_code_region_operand_tx code_entry post bs pl rows count bo arr tx log (BuilderKeyBuffer buf) v a0
(path_mapped _ _ _ _ Mo Full) Active Sk ltac:(lia) ltac:(lia) CodeRun base len Region Word Apart)as Post.
pose proof(eq_trans Exit(eq_trans Exit'(direct_return_frame _ _ _ _ Ret)))as Result.
change(memory(state_frame t)a0=memory s a0);rewrite Result;change(memory post a0=memory s a0).
rewrite Post;exact Saved.
Qed.
End Qz353d.

Module Qz353e.
Import Qzdf5 Qze19 Qzd65.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import alignment.
Import Qzddb.
Import Qzde3 Qzde4 Qzcdb.
Import Qze1a Qze1b Qzddc Qzdf7 Qze1c Qzcda Qzcbf Qzcca Qzde6 Qzdef.
Import Qz679.
Import Qzd66 Qzd62 Qze1d Qze0b Qze1e Qz9a6 Qzdf2 Qze22 Qze10.
Import Qze2a Qze41 Qze31.
Import Qze30.
Import Qz8b7 Qz3d2 Qzaa3 Qz4e8 Qz1417 Qz1418 Qz118e Qz13a0 Qz8b1 Qz621 Qze11 Qze51 Qzcb8 Qzd5d Qzde Qze27 Qzd4.
Import Qz353d Qz8bc.
Theorem delegated_return_installed input ctxt s0 k b0 out sys dispatch copied last key stop lower child bs pl rows n bo arr tx log buf cell directory floor msg fence first parent target base len a:
let owns:=add_interval parent key stop in
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->parent b len) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start beacon_call_site b0 ->has_word b0(strlit "pl")pl ->has_word sys(strlit "target")target ->
reached Qz1e.entry_call start output_init out ->reached output_init out (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->reached dispatch_body dispatch dispatch_copy_rest copied ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
active_child dispatch child ->handler_frame_cells child ->frame_record child ->gas_cell dispatch child 112=Word msg ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
storage_key_order bs tx ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
has_word copied(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->
leaf_table_slot copied msg 152 first ->message_warm_handle copied child msg ->
message_tables_owning copied bs tx msg fence first owns ->withdrawal_catalog_before copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx base len ->contained_word base len a ->
(exists name,List.In name system_target_globals /\FLOOKUP(globals sys)name=Some(ValWord a)) ->(w2n a+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+52<=w2n a) ->
88<=w2n a ->w2n a+8<=w2n msg ->
evaluate(dispatch_copy_rest,copied)=(None,last) ->memory last a=memory copied a.
Proof.
intros owns Cover D start Beacon Pl Target Out Sys Scope Site U P Time Ev Cells Fr Link Cell Buf Early Arr Order Floor Front K Al Gap First Handle Group Catalog Region Word Above Apart Bottom Low Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys Scope)))as Me.
pose proof(path_mapped _ _ _ _ Me Site)as Mc.
destruct Handle as(tab & Ec & Wc & Fd);rewrite(proj2 First)in Fd;injection Fd as <-.
assert(Slot:leaf_table_slot copied child 168 first)by(split;[exact(scalar_frame_access copied child 168 Mc Fr ltac:(lia) eq_refl)|exact Wc]).
pose proof Group as(h & old & fresh & warm & Hp & _ & Max & BsEnd & TxEnd & GapF & MsgEnd & FEnd & _).
change(w2n h<=scratchStart)in Max.
assert(Obs:forall (b:word 64) len,b=n2w 88 /\len=w2n msg-88 ->88<=w2n b /\24<=len /\w2n b+len<=w2n first /\w2n b+len<=scratchStart).
{ intros b len0 [-> ->];change(w2n(n2w 88:word 64))with 88.
assert(112<=w2n sponge_frontier)by(vm_compute;discriminate);repeat split;lia. }
assert(Query:query_owned owns key)by(split;[pose proof(w2n_lt stop);lia|exact(allocated_message_query key stop parent Al Gap)]).
destruct(finished_warming_catalog_words copied last child key bs pl rows n bo arr tx log buf cell directory floor msg fence first owns _
(fun b len Own=>or_introl(Cover b len Own)) Mc Fr K Ec Slot First Group Catalog (proj1 Query)(proj2 Query) Obs Run)
as(warmed & fin & Warm & TailRun & Back & Kw & Gw & Cw & WarmKeep).
pose proof(path_mapped _ _ _ _ Mc Warm)as Mw.
pose proof(reached_trans _ _ _ _ _ _ Site Warm)as At.
rename Run into CopyRun,TailRun into Run,K into CopyKey,Kw into K.
pose proof(reached_root after_warming warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ Self Run)as(vs & b & ls & sh & val & ef & last0 & Args & Look & Entry & Call & Shape & Resume & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>set(entry_state:=ex)in * end.
assert(Tm:lower<=clock ef).
{ pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ Scope(reached_trans _ _ _ _ _ _ At Entry)))as Bound;rewrite Call in Bound;cbn[snd]in Bound;lia. }
assert(Ce:catalog_message_before bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence) entry_state)
by(exact(catalog_message_before_at_frame bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence) warmed entry_state eq_refl(conj Gw Cw))).
pose proof(installed_ext_code_word input ctxt s0 k out sys dispatch entry_state ef key lower val bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)base len a
(fun b len Own=>or_introl(Cover b len Own)) Cell Buf Early Arr Order D (or_introl(Cover base len(or_introl(or_introl Region)))) (or_introl Region) Word Above Apart Out Sys Scope
(reached_trans _ _ _ _ _ _ At Entry) Time Ce Floor Front Query eq_refl U P Call Tm)as Keep.
lazymatch type of Tail with evaluate(_,?post)=_=>set(post_state:=post)in * end.
assert(Stores:memory last0 a=memory post_state a).
{ refine(delegated_result_away dispatch child msg a (memory post_state a) Me Ev Cells Link _ _ post_state _ last0 (reached_trans _ _ _ _ _ _ At Resume) eq_refl Tail Logic.I).
- intros i I Eq;apply(f_equal w2n)in Eq;cbn[List.In]in I;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt h);lia);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
change(memory(state_frame last)a=memory copied a);rewrite Back;change(memory last0 a=memory copied a).
rewrite Stores;change(memory ef a=memory copied a);rewrite Keep.
apply(WarmKeep (n2w 88)(w2n msg-88)a(conj eq_refl eq_refl));unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qz353e.

Module Qz353f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz11e5 Qz1191 Qz118b Qzd64 Qz8b7 Qzdfe Qze18 Qz621 Qze01 Qzdc8 Qze05 Qz8cc Qzde Qz184 Qz3d2 Qz1c3 Qz44f Qz8f2 Qzd4 Qz54 Qz1c6 Qz5d5 Qz8b8 Qz23 Qz1 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz2ac Qze3 Qzd65 Qze31 Qz13bd Qz13a0 Qze40 Qz118e Qz4a Qze77 Qze11 Qzd0e Qz870 Qz3e4 Qz17c Qzd66 Qzdf7 Qzd5e Qz1c7 Qzd6f Qz662 Qz670 Qzd60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation ext := (function_body guestFn_ext_code_of).
Import Qz13be Qz1410 Qz140e Qzcb8 Qz1393.

Import Qz1411 Qz1412 Qz1419 Qz140f Qz11e5 Qz10aa Qz8b1 Qz4e8 Qz450.
Import Qz353c Qz353e Qz8bc Qzd5d.
Theorem dispatch_keeps_installed input ctxt s0 k b out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first target owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start beacon_call_site b ->has_word b(strlit "pl")pl ->has_word sys(strlit "target")target ->
gas_cell s msg 24=Word target ->prior_withdrawal_catalog sys bo arr pl rows n bs cell ->
reached Qz1e.entry_call start output_init out ->reached output_init out dispatch_body s ->
reached output_init out (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body s ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
frame_record child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->gas_cell s child 112=Word msg ->
system_recipient_inputs s msg bs ->message_warm_handle s child msg ->dispatch_order s(child+n2w 168)%w ->
storage_key_order bs tx ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
leaf_table_slot s msg 152 first ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(dispatch_body,s)=(preparation_outcome raised rv,t) ->lower<=clock t ->
forall name,List.In name system_target_globals ->FLOOKUP(globals sys)name=Some(ValWord cell) ->w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n msg ->memory t cell=memory s cell.
Proof.
intros D start Beacon Pl Target Tgt Prior Out Site Sys Path SystemTime Fr Ev Link Inputs Handle SlotOrder Order Bound Front Cell Buf KeyEarly Arr Cover Warm C First U P Run Time name Member Bind Sp Low.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Out Site)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Cells:handler_frame_cells child).
{ apply constructor_cells;rewrite <-(proj2 Ms);apply(scalar_frame_access s child _ Ms Fr);[lia|reflexivity|lia|reflexivity]. }
destruct(dispatch_installed_prefix input ctxt s0 k b out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first target owns
D Beacon Pl Target Tgt Prior Out Site Sys Path SystemTime Fr Ev Link Inputs Handle SlotOrder Order Bound Front Cell Buf KeyEarly Arr Cover Warm C First U P Run Time)
as(post & last & val & Next & Tail & End & Msg & Code & Gr & Cat & (Slot & Wh) & Ready & Prefix).
pose proof(reached_return_time _ _ _ _ Next)as Tpost;rewrite Run,Tail in Tpost;cbn[snd]in Tpost.
change(memory(state_frame t)cell=memory s cell);rewrite End;change(memory last cell=memory s cell).
rewrite <-(Prefix name Member Bind).
refine(catalog_words_through_delegation start s post last lower raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns
(fun x=>x=cell) M (declaration_base _ _ _ D) Root Next U P Ev Cells Fr Link Msg Slot Wh Gr Cat Ready Tail ltac:(lia) _ cell eq_refl Low).
intros copied ending key stop At Copy Key Al Gap Gc Ac Cc Fc Hc x F L;subst x.
pose proof Prior as((Bs & PlLow & PlEnd & _) & (index & previous_heap & key0 & j & owner & tab & _ & Key0 & _ & _ & _ & LogStart & LogEnd & BoEnd & _) & _ & _).
destruct(output_storage_key_binding input ctxt s0 k out _ sys D Out Sys)as(owner1 & B & Sk).
rewrite Bs in B;injection B as <-;rewrite Sk in Key0;injection Key0 as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out _ sys _ _ D Out Sys Bs Sk)as KeyLow.
pose proof(w2n_lt arr);pose proof(w2n_lt bs).
set(base:=n2w 88:word 64).
set(len:=w2n bs+80-88).
assert(R:withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf) tx base len).
{ right;right;right;right;right;split;reflexivity. }
assert(Above:88<=w2n cell)by(assert(88<=w2n sponge_frontier)by(vm_compute;discriminate);lia).
assert(W:contained_word base len cell).
{ unfold contained_word,len,base;change(w2n(n2w 88:word 64))with 88;lia. }
assert(Apart:w2n cell+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+52<=w2n cell)by(left;lia).
exact(delegated_return_installed input ctxt s0 k b out sys s copied ending key stop lower child bs pl rows n bo arr tx log buf cell directory floor msg fence first owns target base len cell
Cover D Beacon Pl Target Out Sys Path At U P SystemTime Ev Cells Fr Link Cell Buf KeyEarly Arr Order Bound Front Key Al Gap Fc Hc Gc Cc R W (ex_intro _ name(conj Member Bind)) Apart Above L Copy).
Qed.
End Qz353f.

Module Qz3540.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz13b1 Qz13b4 Qz13b6 Qz13be Qz1393 Qz118b Qzd64 Qz8b7 Qzdfe Qz8af Qz3b4 Qz621 Qze01 Qze47 Qze5a Qze59 Qz13c1 Qzd4 Qz3d2 Qz4e8 Qz5ff Qz382 Qz1da Qzdf7 Qz1c3 Qz5d5 Qz1c6 Qz54 Qz8b8 Qz23 Qz1 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz2ac Qze3 Qz13c9 Qz13ca Qz13cb Qz13cf Qz8b1 Qz450 Qz1c7 Qz7ca Qzd65 Qzd66 Qzd62 Qz13a0 Qze25 Qz13c6 Qz118e Qz184 Qze11 Qze44 Qzd0e Qze77 Qz4a.
Import Qz13ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Import Qz13d5 Qzdbd Qz44f Qzdf7 Qz8b8.
Import Qz13d6 Qzde Qz13ce Qz8b1 Qze45 Qz36d Qz4f.
Import Qz13d7 Qz31b Qz141a Qz140e Qzcb8 Qz11e5 Qz10aa Qz1401.
Import Qz353f Qz8bc.
Theorem child_installed_from_execution input ctxt s0 k b out sys lower bs pl rows n bo arr cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start beacon_call_site b ->has_word b(strlit "pl")pl ->
reached Qz1e.entry_call start output_init out ->reached output_init out body sys ->
lower<=clock(snd(evaluate(body,sys))) ->prior_withdrawal_catalog sys bo arr pl rows n bs cell ->
w2n cell+8<=w2n bs ->w2n sponge_frontier<=w2n cell ->
(exists name,List.In name system_target_globals /\FLOOKUP(globals sys)name=Some(ValWord cell)) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(forall s t child,reached body sys prepared s ->active_child s child ->
evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->
memory t cell=memory s cell) ->
system_child_keeps_words sys lower bs pl rows n bo arr cell(fun a=>a=cell).
Proof.
intros D start Beacon Pl Out Sys Time Prior Cell Sp (name & Mem & Bind) U P Prepared.
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as Root.
refine(system_child_catalog_words_from_dispatch input ctxt s0 k sys lower bs pl rows n bo arr cell (fun a=>a=cell)
D Root U P _ _).
{ intros s t ch A E R C a Eq;cbn in Eq;subst a;exact(Prepared s t ch A E R C). }
intros raised s t val child msg tx log buf dir floor fence first target owns Cover Path Run Cut Target Tgt Fr Ev Leaf Slot Link Inputs Handle Order Floor BufLo BufFit Warm Catalog.
pose proof Prior as((Bs & _ & PlEnd & _) & (index & previous_heap & key & j & owner & tab & _ & Key & _ & _ & _ & LogStart & LogEnd & BoEnd & _) & _ &
hp0 & parts0 & records0 & zones0 & keybuf & front & top & _ & _ & _ & _ & _ & KeyEnd & _).
destruct(output_storage_key_binding input ctxt s0 k out body sys D Out Sys)as(owner1 & B & Sk).
rewrite Bs in B;injection B as <-;rewrite Sk in Key;injection Key as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out body sys _ _ D Out Sys Bs Sk)as KeyLow.
assert(Tsys:lower<=clock sys)by(pose proof(path_clock_bound _ _ _ _ Path);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(system_payload_witness_geometry input ctxt s0 k b sys _ s pl target lower D Beacon Pl Root Target Tsys U P Path)
as(nib & Nib & Nlow & Sponge & PlLow).
intros a Eq Low;cbn in Eq;subst a.
exact(dispatch_keeps_installed input ctxt s0 k b out sys s t raised val child msg lower bs pl rows n bo arr tx log buf cell dir floor fence first target owns
D Beacon Pl Target Tgt Prior Out (reached_trans _ _ _ _ _ _ Sys Path) Sys Path Time Fr Ev Link Inputs Handle Slot Order ltac:(lia) ltac:(lia) Cell BufFit KeyEnd ltac:(lia)
Cover Warm Catalog Leaf U P Run Cut name Mem Bind Sp Low).
Qed.
End Qz3540.

Module Qz3541.
Import Qz31b Qz2ac Qz2329 Qz232d Qz1393.
Import Qz23 Qz450.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd65 Qzd62 Qz8b7 Qz5d5 Qz1c3 Qz3b4 Qz1da Qz1 Qze3 Qz54 Qz5 Qz3 Qze1 Qz81 Qz18 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).


(* Pair (account + storage index) version of ReturningSystemCatalogDriver. *)

(* Re-exports the transaction-record keep of the Publish step. *)
Import Qz1da.
Import Qz16a0.
Import Qzcb8.
(* Extract the pre-start journal seed from the prepared path and carry it
   through the actual frame_start.  Keep the resulting obligations local
   to the one run_frames invocation chosen by this beacon. *)
Import Qz2794 Qz2796 Qz2aaf Qz13d5 Qz13d3 Qz26ea.
Import Qzd4 Qz13d6 Qz8b8.
Theorem system_pm_preserved input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv actual final frame message:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog_pair sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys process_child_tail actual ->has_word actual(strlit "msg")message ->
evaluate(process_child_tail,actual)=(Some(panSem.Return(ValWord frame)),final) ->
w2n cell+8<=w2n message ->system_child_keeps_words sys lower bs pl rows n bo arr cell (fun a=>a=cell) ->pm_callbacks start sys lower cell.
Proof.
intros D start Out Site U P Cut Run S Cell Here Message Exec.
pose proof(returning_system_catalog_at_reserved_process_txh_rollback input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S Cell)as ProcessData.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct ProcessData as(process & mid & child & msg & te & wrapper & returned & before & last & packet & tx & log & buf & directory & floor & fence & first
& (address & PFields) & JournalName & TxP & HdMsg & WSite & Wrap & PSite & Process & Before & Remain & WrapperFrame & Exit & Cl & Time & WarmProcess & Result & Name & Empty
& Order & Front & Floor & ArrBuf & Align & BufFit & G & Warm & Inputs & C & First & Builder & (target & Target & TargetWord & TargetRead) & stop & Reservation & Results).
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
assert(Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len H;now left).
pose proof(reached_trans _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached output_init out process_body process)by(exact(reached_trans _ _ _ _ _ _ Site Body)).
assert(Un:unpaired_releases_from Qz1e.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia) Arenas)).
assert(Pn:saved_pair_words Qz1e.entry_call start(lower+1))
by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(process_open_preserves_owned_tx_rollback input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first (w2n fence) owns address
D Un Pn Cover (reached_trans _ _ _ _ _ _ Out At) Name Empty Reservation Inputs C PFields Process Time)
as(after & tailfin & AFields & TailAt & Tail & MidFrame & _ & Child & Msg & Layout & _ & Link & Env & Handle & Recipient & Ga & Wa & Ca & FirstChild & MessageFields & BeforeBlock & BelowMsg).
assert(Cs:code sys=guest_table)by exact(path_code _ _ (proj1 Mo) _ _ Site).
assert(actual=after)by(eapply unique_system_preparation;[exact Cs|eapply reached_trans;[exact Here|apply child_tail_preparation_site]|exact(reached_trans _ _ _ _ _ _ Body(reached_trans _ _ _ _ _ _ TailAt(child_tail_preparation_site after)))]).
subst actual;rewrite Tail in Exec;injection Exec as _ <-.
unfold has_word in Message,Msg;rewrite Msg in Message;injection Message as <-.
intros Low Preserve en z v Entry Eval Clock.
assert(CutTail:lower<=clock tailfin).
{ pose proof(reached_return_time _ _ _ _ TailAt)as ClockBound;rewrite Process,Tail in ClockBound;cbn[snd]in ClockBound;lia. }
assert(ActualTarget:gas_cell after msg 24=panSem.Word target)by(rewrite MessageFields by lia;exact TargetWord).
pose proof(Preserve after tailfin child msg te tx log buf directory floor fence first target owns Cover
(reached_trans _ _ _ _ _ _ Body TailAt) Tail CutTail Target ActualTarget Front Order Floor ArrBuf BufFit Child Msg Layout Link Env (FirstChild First) Handle Recipient Ga Wa ltac:(destruct Ca as(hp & parts & records & zones & CD & CT & CI & CF & Bound & Regions & Reads);exists hp,parts,records,zones;exact(conj CD(conj CT(conj (proj1 CI)(conj CF(conj Bound(conj Regions(proj1 Reads)))))))) cell eq_refl Low)as Keep.
assert(en=process)by exact(system_process_unique sys en process Cs Entry Body);subst en.
rewrite Process in Eval;injection Eval as _ <-.
change(memory(state_frame mid)cell=memory process cell);rewrite MidFrame.
exact(eq_trans Keep(BelowMsg cell Low)).
Qed.
End Qz3541.

Module Qz3542.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1402 Qz1393 Qzd57 Qzd41 Qz1e Qzcc1 Qzcb8 Qzf7 Qzcc3 Qz13a9 Qz8bc Qz8be Qzce6 Qzcca Qzccc Qz6ad Qz17c Qz18 Qz23 Qze1 Qz81 Qz5 Qz3 Qz2ac Qz54 Qze3 Qz1 Qz450 Qz5d5 Qz44f Qz8f2 Qzd52 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1400 Qz140b Qz140a Qze2f.

Import Qz13a9 Qz8bc Qz3530 Qz450.
Theorem beacon_target_catalog input ctxt s0 k b sys lower key addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start beacon_call_site b ->reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
state_frame sys=state_frame b ->lower<=clock sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
List.In key system_target_globals ->FLOOKUP(globals sys)key=Some(ValWord addr) ->
exists bo arr pl rows n bs,has_word b(strlit "pl")pl /\
w2n sponge_frontier<=w2n addr /\w2n addr+24<=w2n bs /\prior_withdrawal_catalog b bo arr pl rows n bs addr.
Proof.
intros D start At Sys Back Time U P Member Bind.
destruct(first_beacon_catalog input ctxt s0 k sys lower D Sys Time U P)
as(b' & first & bo & arr & pl & rows & n & bs & At' & FirstBody & Same & Which & J & W & Index &
hp & directory & parts & keybuf & Dir & Floor & Range & Key & Views & Block & Buffer & KeyReg & Cell).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(unique_beacon_call_state start b b'(proj1 M)At At')as <-.
destruct W as(Pl & B & Lo & PlEnd & Rlo & Rend & Row & Count).
destruct(allocated_system_lookup_word start sys key M (declaration_base _ _ _ D) Sys Member)
as(x & post & nib & _ & _ & _ & Above & _ & _ & Lookup & _).
rewrite Bind in Lookup;injection Lookup as <-.
destruct(installed_system_target_before_block input ctxt s0 k sys addr key D Sys Member Bind)as(b0 & B0 & High).
change(FLOOKUP(globals(state_frame sys))(strlit "bs")=Some(ValWord b0))in B0.
rewrite Back in B0;change(FLOOKUP(globals b)(strlit "bs")=Some(ValWord b0))in B0.
rewrite B in B0;injection B0 as <-.
pose proof(reached_trans _ _ _ _ _ _ At FirstBody)as First.
assert(Bfirst:FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs))
by(change(FLOOKUP(globals(state_frame first))(strlit "bs")=Some(ValWord bs));rewrite Same;exact B).
destruct(initialized_system_key_address input ctxt s0 k first _ first D First(reached_root _ _))as(owner & Owner & Sk).
rewrite Bfirst in Owner;injection Owner as <-.
assert(KeyEnd:w2n(block_key_address bs)+64<=w2n arr+128).
{ pose proof J as(h0 & key0 & log & _ & tab & _ & K & _ & _ & _ & LoLog & JEnd & OEnd & _).
rewrite Sk in K;injection K as <-;lia. }
exists bo,arr,pl,rows,n,bs;split;[exact Pl|split;[exact Above|split;[exact High|]]].
apply(prior_withdrawal_catalog_frame first b bo arr pl rows n bs addr (path_mapped _ _ _ _ M First)(eq_sym Same)).
split.
- split;[exact Bfirst|split;[exact Lo|split;[exact PlEnd|split;[exact Rlo|split;[exact Rend|]]]]].
change(gas_cell(state_frame first)pl 48=Word rows /\gas_cell(state_frame first)pl 56=Word n).
rewrite Same;exact(conj Row Count).
- split;[exists(n2w 0);exact J|split;[exact Index|]].
exists hp,directory,parts,(fun _=>False),(fun _ _ _ _=>False),keybuf,(w2n arr+128).
split;[exact Dir|split;[exact Views|split;[exact Floor|split;[lia|split;[exact Key|]]]]].
exact(conj KeyEnd(conj Block(conj(Cell addr Above ltac:(lia))(conj Buffer KeyReg)))).
Qed.
End Qz3542.

Module Qz3543.
Import Qz1824 Qz1823.
Import Qz2cfc Qz273d Qz2510 Qz2cef Qz2329 Qz232d Qz353a Qze2e Qz927 Qz8e9.
Import Qz2758 Qz26ec.
Import Qz2757 Qz273e Qz2697 Qz4a Qz11bd.
Import Qz2740 Qz17d3 Qz17d6.
Import Qz2704 Qz1.
Import Qz273a Qz27a4 Qz1765.
Import Qzfb0.
Import Qz1f4f.
Import Qz1898.
Import Qz127b.
Import Qz1739.
Import Qz205c Qz200f.
Import Qz1736 Qz2a72.
Import Qz181c Qz180d Qz11df Qz17c Qz1051 Qz107e.
Import Qz181f.
Import Qz2bf1.
Import Qz181e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd65 Qzd62 Qzd66 Qz8b7 Qzd78 Qz321 Qz5d5 Qz1c3 Qz5ff Qz3b4 Qzd4 Qz1da Qz1 Qz8b1 Qz54 Qz5 Qz3 Qz81 Qz1e.
Import Qz13ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1691.
Import Qz278d Qz1da Qz321.
Import Qz1700 Qz16b3.
Import Qz2a72 Qz1684 Qz1b3 Qz1a9 Qz1bc Qz46c Qz1726.
Import Qz5.
Import Qz16a0 Qz3b4.
Import Qzcb8.
Import Qz2acf.
Import Qz17e7.
Import Qz17d6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzf0d Qz1e Qz54 Qz3 Qz81 Qz1c3.
Open Scope N_scope.
Import Qzd65 Qzd4 Qz8b7 Qzd62 Qz1 Qz5ff Qz1094 Qz628 Qz140e Qz81.
Import alignment.
Import Qz178e Qz170b Qz5d5.
Import panLang.
Import Qz178e.
Import Qz1032.
Import Qz159.

Import Qz181a Qz1812 Qz17e7 Qzf0d.
(* The builder account handoff with S1-S3 carried to the storage-tail entry (P2). *)

Import Qz271a.
Import Qz2763.
Import Qz13ac Qz5d5.
Import Qz1819.
Import list.
Import pan_commonProps.

Import Qz159.
Import Qz1394 Qzd65.
Import Qz1 Qz3 Qz81 Qzd4.
Import Qzf0d.
Import Qz8b7.
Import Base.
Import words alignment.
Import Qz3 Qz1 Qz54 Qz81 Qz159.


Import Qzd62 Qzd65.
Import Qz1e.
Import Qz170b Qz1094 Qz8b7.
Import Qz17e7.
Import Qz271f.


Import Qz181a Qzf0d.
Import Qz1778.
Import Qz1819 Qz178e.
Import Qz2763 Qz2766 Qz2114.
Import Qz271a Qzd4.
Import Qz2ab2 Qz1684 Qz1bc Qz1765 Qz17d6 Qz1394 Qz129f.
Import Qz1466.
Import Qz2b40 Qz5fe Qz5ff Qz13ac.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).


Import Qz1c6 Qz2b51 Qz2b55.
(* The exact first system call chooses the builder input and the actual
   exit branch. In the raised arm no storage writer premise is required. *)
Import Qz173d Qz2ab5 Qze1 Qz1f4c Qzcc1 Qz1423 Qz2b56 Qz1393 Qz44f Qz1e Qze3 Qz2ac.
Import Qz23 Qz1751 Qz15af Qz1742 Qz181b Qz8b8.
Import Qz2b59 Qz450 Qz11de Qz2b54 Qz279b Qz279d Qz177b Qz8c5 Qz6a5 Qz4a Qz670.
Import Qz2b5a Qz11df Qz180b.
Import Qz2b4c.
Import Qz2bf2 Qz2bf7 Qz276a Qz2769.
Import Qzc08 Qz2c41 Qz1bc Qz18 Qz54.

Import Qz3540 Qz3541 Qz142f Qz142d Qz16a0 Qz4f Qz31b Qz2c42 Qz3542 Qz3539 Qz20f4 Qz2cdb Qz2ab0 Qz279c Qz1da Qz8bc.

Theorem installed_beacon_target_writers input ctxt s0 k beacon lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start beacon_call_site beacon ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
beacon_target_writers start beacon lower.
Proof.
intros D start Beacon U P ls rv fin sys Entry Root Run Time bo0 key cell _ _ Member Bind Payload.
assert(Cut:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(beacon_target_catalog input ctxt s0 k beacon sys lower key cell D Beacon Root eq_refl Cut U P Member Bind)
as(bo & arr & pl & rows & n & bs & Local & Sp & High & Prior).
assert(Cell:w2n cell+8<=w2n bs)by lia.
destruct(protected_beacon_cases input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell rv
D Beacon Local Entry Root U P Time Run Prior Sp Cell)
as(after & tailfin & child & msg & before & mark & last & packet & tx & log & buf & dir & floor & fence & first & target & stop & address &
AF & TA & Msg & Warm & Journal & At & Child & Tail & Name & Inc & Mark & End & Clock & Target & Geo & Fit & Len & Cases).

destruct(beacon_caller_pair input ctxt s0 k beacon sys lower bo arr pl rows n bs cell D Beacon Local Root Entry Cut U P Prior Sp Cell)
as(First & EntryFrame & Pair).
destruct Cases as
(launch & launched & head & endrun & ret & Visit & Call & Quiet & Active & Group & Head & Drive & E & Seed & HeadGroup & Joint & (Placed & BufHead & Place & (Aligned & RootFields) & SlotHead) & Orders & Marks & TimeH & Packets & Restore & Build).

assert(Watched:driver_input_word head bs pl bo cell).
{ destruct(installed_word_floor input ctxt s0 k sys key cell driver head D Root Member Bind
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)))as(nib & Ni & Gap & Frontier).
right;split;[exact(Payload pl Local)|split;[exact Cell|split;[exact Frontier|]]].
split;[exact(installed_target_workspaces input ctxt s0 k sys driver head key cell D Root
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) Member Bind)|].
intros x X;rewrite Ni in X;injection X as <-;exact Gap. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(Tb:lower<=clock beacon)by(pose proof(path_clock_bound _ _ _ _ First);lia).
destruct(block_entry_word start beacon lower M (declaration_base _ _ _ D) U P Beacon Tb)
as(pre & Rpre & ToB & BeB & _).
destruct(environment_locations_cut input ctxt s0 k lower D U P pre Rpre
ltac:(pose proof(path_clock_bound _ _ _ _ ToB);lia))as(be & hp & Be & _).
rewrite Be in BeB.
pose proof(beacon_env_room input ctxt s0 k beacon lower bo arr pl rows n bs cell be D U P Beacon Tb Prior BeB)as Room.
pose proof(beacon_env_band beacon_args sys input ctxt s0 k beacon lower bo arr pl rows n bs cell be
D U P Beacon Tb Prior BeB Entry Root)as Band.
destruct(beacon_join_from_storage_words input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell (be+n2w 32)%w rv
D Beacon Local Entry Root U P Time Run Prior Sp Cell Band Room
(fun j=>beacon_journal_band beacon_args sys j input ctxt s0 k beacon lower bo arr pl rows n bs cell be
D U P Beacon Tb Prior BeB Entry Root))as(_ & Driver & (_ & _ & _ & en & done & IncSite & Ev1 & Keep) & _).
pose proof(Driver head endrun ret (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))
Drive cell Watched)as DriveCell.
split.
- destruct(system_output_ancestor start sys sys_body (evaluate_decls_functions _ guestAst s0 D) eq_refl eq_refl Root)as(out & Out & Site).
pose proof HeadGroup as(h & _ & _ & _ & _ & _ & Hi & Tx & Fe & Fm & Mf & Top & _).
change(w2n heap_limit)with scratchStart in Hi.
apply(system_pm_preserved input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after tailfin child msg
D Out Site U P Time Run Pair Cell At Msg Child ltac:(lia)).
pose proof(prior_withdrawal_catalog_pair_base sys bo arr pl rows n bs cell Pair)as S.
refine(child_installed_from_execution input ctxt s0 k beacon out sys lower bs pl rows n bo arr cell
D Beacon Local Out Site ltac:(rewrite Run;exact Time) S Cell Sp (ex_intro _ key(conj Member Bind)) U P _).
intros ready t frame Scope Ev Call0 Cut0.
destruct(actual_beacon_prepared_driver_words input ctxt s0 k beacon out sys fin lower bs pl rows n bo arr cell rv ready t frame
D Beacon First EntryFrame Out Site U P Time Run S Cell Scope Ev Call0 Cut0)
as(x & y & r & SiteX & Ex & Back & _ & Words).
assert(x=head)by(exact(unique_system_driver sys x head
(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ Root)
(reached_trans _ _ _ _ _ _ Scope SiteX)
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)))).
subst x;rewrite Drive in Ex;injection Ex as _ <-.
change(memory(state_frame t)cell=memory ready cell);rewrite Back.
exact(eq_trans DriveCell(Words cell ltac:(lia))).
- intros u v Here Ev.
assert(u=before)by exact(incorporate_site_unique sys u before
(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ Root) Here Tail).
assert(u=en)by exact(incorporate_site_unique sys u en (path_code _ start (proj1 M) _ _ Root) Here IncSite).
subst en;rewrite Ev in Ev1;injection Ev1 as <-.
apply Keep;right;split;[specialize(Payload pl Local);lia|split;[exact Sp|]].
intros nib Nib.
destruct(installed_word_floor input ctxt s0 k sys key cell sys_body sys D Root Member Bind (reached_root _ _))
as(nib0 & Ni & Gap & _).
rewrite(initialized_system_nibble_origin input ctxt s0 k sys sys_body sys D Root (reached_root _ _))in Ni.
rewrite Nib in Ni;injection Ni as <-;exact Gap.
Qed.
End Qz3543.

Module Qz3544.
Import Qz2c20.
Import Qz2c09 Qz11ab.
Import Qz344e Qz1856 Qz68b Qz184 Qz1edc Qz10e4 Qz670.
Import Qz2c04 Qz2756.
Import Qz342b.
Import Qz2c0f.
Import Qz3419.
Import Qzc09 Qz2b35.
Import Qz3418 Qz30c9 Qz4a.
Import Qz342c.
Import Qz30c1.
Import Qz30bf.
Import Qz30c0 Qz2ab1.
Import Qz30be.
Import Qzc06.
Import Qz2c35 Qz1094.
Import Qz31dc Qz170a Qzf0d.
Import HostMemory.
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
Import lemmas.
Import Parameters.

Import Qzd65 Qz1c09 Qz273e Qz2697 Qz1c3 Qz107e Qz1051 Qz8b7 Qz271a Qz1094 Qz3 Qz1 Qz11b7 Qzd62 Qz1569 Qz44f Qz2b0c Qz1281 Qz170b Qz178e Qz1812 Qz1819 Qz1321 Qzdf7 Qz1765 Qz8e9 Qz5d5 Qz11b3 Qz81 Qz11c8 Qz54 Qz2c29 Qz22f1 Qz3221 Qz3444 Qz3449 Qz3226 Qz3262 Qz344a Qz322d Qz341a Qz3229 Qz2c35 Qz322a Qz341d Qz306c Qz30c7 Qz1783 Qz5 Qz670 Qzc08 Qz1e Qz8f2 Qz17e7 Qz17a4 Qz1803 Qz181a Qz2766 Qz2114 Qz2763 Qz140e Qz1778 Qz628 Qz5ff Qz180d Qz159 Qz129f Qz1631 Qz17ff.
Import Qz344b Qz344c Qz2c1f Qz3412 Qz3417 Qz1ef9 Qz17c Qze1 Qze3 Qz23 Qz18 Qzc0c Qzd4 Qz177b Qz11bd Qz6a5 Qz6aa.
Import Qz344d Qz3261 Qz3220.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* The lower bound is an assertion about just one directory at system
   entry. Transport it back through the protected outer row to cover any
   compatible earlier witness, including a different choice of peers. *)
Lemma directory_floor_prior (sys:S) bs tx arr low:
directory_floor sys bs low ->
prior_targets_via sys bs tx arr (fun q=>forall c len,instance_segments q c len ->w2n low<=w2n c).
Proof.
intros(bw & Name & Term) z h0 previous prior oldTx oldOwn Top Limit Inners Slot Dom Byte Keep q I Width Ready Hit Clear c len Seg.
destruct Top as(_ & _ & _ & _ & _ & Rows & _ & Good & _).
destruct(source_forall2_left _ _ _ Rows (Build_record_table 32 20 24 32)
ltac:(cbn;tauto))as(br & Ib & (_ & Field) & _).
change(gas_cell z bs 32=panSem.Word(table_address br))in Field.
rewrite Slot,Field in Name;injection Name as <-.
pose proof(Keep br(in_or_app _ _ _(or_introl Ib))(Good br Ib))as Same.
assert(Live:instance_ready sys h0 br).
{ destruct(Good br Ib)as(Base & Key & Stride & Contents).
refine(conj Base(conj Key(conj Stride _))).
exact(table_contents_frame z sys h0 h0 _ _ _ (table_lanes br) _ Contents
(N.le_refl _) Key eq_refl Dom Byte Same). }
destruct(owned_terminal_segment_frame sys z h0 br _ _ Live Term (eq_sym Dom)
(fun b n a Sg InCell=>eq_sym(Same b n a Sg InCell)))
as(ns & nx & (_ & Nodes) & (_ & Next) & Values).
destruct Hit as(tab & ns0 & nx0 & i & Row & (_ & Nodes0) & (_ & Next0) & It & Leaf & Value).
rewrite Field in Row;injection Row as <-.
rewrite Nodes in Nodes0;injection Nodes0 as <-.
rewrite Next in Next0;injection Next0 as <-.
exact(N.le_trans _ _ _ (Values i _ It Leaf Value)
(reusable_segment_above_address z h0 q c len (fresh_instance_is_reusable z h0 q Ready) Seg)).
Qed.
End Qz3544.

Module Qz3545.
Import Qz2c20 Qz2c21.
Import Qz3544.
Import Qz344e.
Import Qz2c04 Qz2756.
Import Qz342b.
Import Qz2c0f.
Import Qz3419.
Import Qzc09 Qz2b35.
Import Qz3418 Qz30c9 Qz4a.
Import Qz342c.
Import Qz30c1.
Import Qz30bf.
Import Qz30c0 Qz2ab1.
Import Qz30be.
Import Qzc06.
Import Qz2c35 Qz1094.
Import Qz31dc Qz170a Qzf0d.
Import HostMemory.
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
Import lemmas.
Import Parameters.

Import Qzd65 Qz1c09 Qz273e Qz2697 Qz1c3 Qz107e Qz1051 Qz8b7 Qz271a Qz1094 Qz3 Qz1 Qz11b7 Qzd62 Qz1569 Qz44f Qz2b0c Qz1281 Qz170b Qz178e Qz1812 Qz1819 Qz1321 Qzdf7 Qz1765 Qz8e9 Qz5d5 Qz11b3 Qz81 Qz11c8 Qz54 Qz2c29 Qz22f1 Qz3221 Qz3444 Qz3449 Qz3226 Qz3262 Qz344a Qz322d Qz341a Qz3229 Qz2c35 Qz322a Qz341d Qz306c Qz30c7 Qz1783 Qz5 Qz670 Qzc08 Qz1e Qz8f2 Qz17e7 Qz17a4 Qz1803 Qz181a Qz2766 Qz2114 Qz2763 Qz140e Qz1778 Qz628 Qz5ff Qz180d Qz159 Qz129f Qz1631 Qz17ff.
Import Qz344b Qz344c Qz2c1f Qz3412 Qz3417 Qz1ef9 Qz17c Qze1 Qze3 Qz23 Qz18 Qzc0c Qzd4 Qz177b Qz11bd Qz6a5 Qz6aa.
Import Qz344d Qz3261 Qz3220.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* The caller only needs to attach the new builder to an earlier
   registry below a directory bound. Index and key-buffer ordering
   are supplied independently by the beacon archive. *)
End Qz3545.

Module Qz3546.
Import Qz159.
Import Base Classical.
Import words.
Import panSem.
Import HostMemory.
Import Qz342c Qz3412 Qz1edc Qz10e4 Qzc08 Qzd4 Qz184 Qz2c05 Qz2c39 Qz31f4 Qz11bd Qz4a.
Open Scope N_scope.

(* The frontier is chosen by the actual previous merge. Every target
   selected later in the history call shares that one frontier. *)
Lemma select_prior_boundary (s sys:state 64 HostMemory.HostMemory)bs hp tx:
prior_boundary s sys bs hp ->heap_ptr_at sys tx ->w2n hp<=w2n tx ->
exists bound,history_read_seed sys (bounded_reads (heap_reads bound)) /\
forall q,block_target s bs (table_address q) ->instance_ready s hp q ->
forall c len,instance_segments q c len ->w2n bound<=w2n c.
Proof.
intros(bound & dir & (_ & bw & Slot & ns & nx & (_ & Nodes) & (_ & Next) & Values) & Low & Reads) H Le.
exists bound;split.
- refine(prior_reads_seed sys dir bound Reads _).
intros p P;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-;lia.
- intros q (tab & ns0 & nx0 & i & Row & (_ & Nodes0) & (_ & Next0) & It & Leaf & Value) Ready c len Seg.
rewrite Slot in Row;injection Row as <-.
rewrite Nodes in Nodes0;injection Nodes0 as <-.
rewrite Next in Next0;injection Next0 as <-.
exact(N.le_trans _ _ _ (Values i _ It Leaf Value)
(reusable_segment_above_address s hp q c len (fresh_instance_is_reusable s hp q Ready) Seg)).
Qed.
End Qz3546.

Module Qz3547.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import HostMemory.
Import Qzd65 Qz182f Qz8b7 Qzd62 Qz2753 Qz2756 Qz275a Qz139d Qz54 Qz1783 Qz116d Qz1659 Qzf0d Qzc08.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* Freeze one old inner segment for the account scan. Publication changes
   the packet, but the live table group already reserves the entire packet
   and every old segment at the final driver head. *)
Theorem prior_builder_tables (x tailfin before b:S) bs pl rows n bo arr tx log buf msg fence first packet stop (extra:word 64->N->Prop) c len:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
runtime_tables_owning x bs tx msg fence first(fun p k=>owns p k \/extra p k) ->
preserves_reservations x tailfin bs tx msg fence first ->
memaddrs before=memaddrs tailfin ->be before=be tailfin ->
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) ->
(forall k,List.In k startup_catalog_keys ->FLOOKUP(globals before)k=FLOOKUP(globals tailfin)k) ->
state_frame b=state_frame before ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
extra c len ->
runtime_tables_owning b bs tx msg fence first(fun p k=>owns p k \/(p=c /\k=len)).
Proof.
intros owns Live Pass Db Bb Keep Keys Frame Room Size Seg.
set(ext:=fun p k=>owns p k \/extra p k).
pose proof(Pass ext Live)as T.
pose proof T as(h & os & fs & ws & H & A & Max & BL & TL & MF & _).
assert(Own:ext packet (w2n stop-w2n packet))by(left;right;auto).
pose proof(publish_runtime_tables tailfin before bs tx msg fence first ext packet _ T Own
ltac:(lia) ltac:(lia) ltac:(lia) Room ltac:(pose proof(w2n_lt stop);lia)
(Keys (strlit "heap_ptr") ltac:(cbn;tauto)) (Keys (strlit "bs") ltac:(cbn;tauto))
(Keys (strlit "ts") ltac:(cbn;tauto)) Db Bb Keep)as Pub.
refine(runtime_table_restriction b bs tx msg fence first ext _ _
(preserve_reservations_frame before b bs tx msg fence first Frame ext Pub)).
intros p k [O|[-> ->]];[now left|now right].
Qed.
End Qz3547.

Module Qz3548.
Import HostMemory.
Import Base Classical.
Import words.
Import panSem.
Import Qz342c Qz3418 Qz30c9 Qz177b Qz1778 Qz8f2 Qz1620 Qzc09 Qz670 Qzc08 Qzd4 Qz4a Qz11bd.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* A relocated read mark is above tx. Older segments can be recovered
   from the exact previous merge, including its reservation for arr. *)
End Qz3548.

Module Qz3549.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import Qz8c3 Qz118b Qz3 Qz1edc Qz1 Qz18 Qz15c7 Qz13a0 Qz3419 Qz30c9 Qz5 Qz2ab1 Qzc08 Qz8f2 Qz11bd Qz159 Qz129f Qz10e4.
Import Qzd66 Qz1765 Qz170a Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition prior_reservation (sys:S) bs tx arr (owns:word 64->N->Prop) b len :=
owns b len \/exists q,target_clear sys bs tx arr q /\instance_segments q b len.

Theorem reserve_prior_targets (sys head:S) bs tx arr msg fence first owns:
88<=w2n bs ->account_snapshot sys head bs tx ->caller_table_links head ->
message_warm_order head msg ->message_tables_owning head bs tx msg fence first owns ->
message_tables_owning head bs tx msg fence first (prior_reservation sys bs tx arr owns).
Proof.
intros Low Snap Links (Aa & Ak)
(hp & old & fresh & warm & Ptr & Al & Max & BT & TF & FM & MF & FH & B & T & Bl & Tr & W & Group & ND & Bounds).
pose proof(proj1(Links bs tx B T))as Floor.
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Group)]|split;[exact ND|]].
- intros r I;destruct(proj1 Group r I)as(R & Away);split;[exact R|].
intros b len c k [Owner|(q & Clear & Seg)] Piece;[exact(Away b len c k Owner Piece)|].
pose proof(proj1 Clear b len Seg)as(_ & _ & End).
pose proof(reusable_segment_above_address head hp r c k
(fresh_instance_is_reusable head hp r R) Piece)as Above.
apply in_app_or in I as[Peer|Hot].
+ apply in_app_or in Peer as[J|J].
* assert(Ready:forall z,List.In z old ->instance_ready head hp z).
{ intros z Z;exact(proj1(proj1 Group z(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl Z)))))). }
destruct(proj2(proj2(proj2 Clear)) head Snap hp old Bl Ready r J c k b len Piece Seg)as[A|A];[now right|now left].
* destruct(forall2_in_right _ _ _ _ Tr J)as(spec & Member & (_ & Slot) & _).
pose proof(Floor spec (table_address r) Member Slot);left;lia.
+ pose proof(warm_header_after_message head msg warm W Aa Ak r Hot);left;lia.
- intros b len [Owner|(q & Clear & Seg)];[exact(Bounds b len Owner)|].
destruct(proj1 Clear b len Seg)as(L & Size & End);lia.
Qed.
End Qz3549.

Module Qz354a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz1399 Qz381 Qzdf6 Qz139a Qz670 Qzd66 Qzd65 Qz118e Qz8b7 Qz139d ProtectedGlobal Qz17c Qz2b5 Qz159 Qz4f Qz1 Qz4a Qz18 Qz1e Qz5 Qz3 Qz81 Qze1.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz2a7e Qz1395 Qzf0d Qz1394 Qz139e.
Theorem wrapper_results_keep_runtime_catalog {F}(s t:state 64 F) packet rv bs pl rows n bo arr tx log buf cell directory floor msg fence first owns bytes:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
owns packet bytes ->96<=bytes ->
mapped s ->has_word s(strlit "out")packet ->
w2n msg+176<=w2n packet ->
runtime_tables_owning s bs tx msg fence first owns ->
runtime_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(frame_results,s)=(Some(panSem.Return rv),t) ->
runtime_tables_owning t bs tx msg fence first owns /\
runtime_catalog_before t bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\forall a,w2n a+8<=w2n packet ->memory t a=memory s a.
Proof.
intros Cover Owned End M Out AfterMsg Tables Catalog Run.
pose proof Tables as(hp & os & fs & ws & Ptr & Align & High & BsEnd & TxEnd & Fence & _ & FirstEnd & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Keys:forall k,List.In k startup_catalog_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof result_catalog_keys as Check;rewrite forallb_forall in Check.
exact(full_globals_sound k _ (preserves_key_sound k 5) frame_results (Check k K) s t _ (proj1 M) Run). }
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
pose proof(proj2(proj2(Bounds packet bytes Owned)))as Region.
assert(Keep:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+96<=w2n a) ->
memory t a=memory s a).
{ intros a Bound Apart;refine(frame_results_avoid s t packet a rv (proj1 M) Out _ Run).
intros i I E;subst a;rewrite frame_slot_offset in * by(pose proof(w2n_lt hp);lia);lia. }
assert(Same:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a).
{ intros a Fit Apart;apply Keep;[exact Fit|destruct Apart;[left|right];lia]. }
split.
- refine(reserved_tables_across_packet s t bs tx msg fence first hp hp owns packet bytes Tables Ptr Top Align (conj(N.le_refl _)High) AfterMsg Owned _ _ Domain Byte Same);apply Keys;cbn;tauto.
- split.
+ refine(packet_frame_keeps_runtime_catalog s t bs pl rows n bo arr tx log buf cell directory floor(w2n fence)hp hp msg fence first owns packet bytes M Catalog Ptr Top (N.le_refl _)Tables Owned AfterMsg ltac:(lia) _ _ Domain Byte Same);apply Keys;cbn;tauto.
+ intros a Small;apply Keep;[lia|now left].
Qed.
End Qz354a.

Module Qz354b.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qz1398 Qz139e Qz3ba Qz3b8 Qz1da Qz382 Qz4a2 Qz8b7 Qzddd Qzd66 Qzd62 Qze40 Qzd65 Qz1194 Qz118e Qz13a0 Qz107e Qzd4 Qz1 Qz54 Qz2ac Qz4a Qz18 Qz1e Qze1 Qz81.
Open Scope N_scope.

Import Qz1431 Qz354a.
Theorem ordinary_wrapper_runtime_packet_bounds {F}(s t:state 64 F)
msg ptr packet bs pl rows n bo arr tx log buf cell directory floor fence first owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->has_word s(strlit "msg")msg ->allocated_region s msg ->
gas_cell s msg 24=Word ptr ->sourceBase<=w2n ptr ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(message_wrapper,s)=(Some(panSem.Return(ValWord packet)),t) ->
exists en mid frame stop,
reached message_wrapper s process_body en /\evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),mid) /\
has_word en(strlit "msg")msg /\table_heap_frame s en packet stop /\
message_tables_owning en bs tx msg fence first(add_interval owns packet stop) /\
withdrawal_catalog_before en bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop /\(let Inv:=runtime_catalog_message bs pl rows n bo arr tx log buf cell directory msg fence first floor(add_interval owns packet stop) in
Inv mid ->Inv t /\forall a,w2n a+8<=w2n packet ->memory t a=memory mid a).
Proof.
intros Cover M Msg Region Cell Low Tables Catalog Run.
destruct(ordinary_wrapper_result_path s t msg ptr packet (proj1 M) Msg Region Cell Low Run)
as(en & mid & frame & post & last & stop & At & Body & ResultAt & Post & Out & Result & Final & Message & Room
& Layout & Span96 & Keys).
pose proof Layout as[Heap Top Align Span Bs Ts Dom Byte Keep].
pose proof(message_group_block_rows s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(proj2(active_catalog_older_frame_before s en packet stop bs pl rows n bo arr tx log buf cell directory floor
(w2n fence) M Group Catalog Heap Top Align Span Dom Byte (fun a _=>Keep a) Keys))as Retained.
pose proof(reserve_message_buffer s en bs tx msg fence first packet stop owns Tables Heap Top Align
ltac:(lia) Bs Ts Dom Byte Keep)as Reservation.
exists en,mid,frame,stop;split;[exact At|split;[exact Body|split;[exact Message|split;[exact Layout|split;[exact Reservation|split;[exact Retained|]]]]]].
split;[exact Room|split;[exact Span96|]]. intros Inv Mid.
destruct(runtime_catalog_message_frame mid post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Post Mid)as(Pt & Pc).
destruct(wrapper_results_keep_runtime_catalog post last packet (ValWord packet) bs pl rows n bo arr tx log buf cell directory floor
msg fence first (add_interval owns packet stop) (w2n stop-w2n packet)(fun b len Own=>or_introl(Cover b len Own))
(or_intror(conj eq_refl eq_refl))ltac:(lia)(path_mapped _ _ _ _ M ResultAt) Out Room Pt Pc Result)as(Lt & Lc & Words).
split;[exact(runtime_catalog_message_frame last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Final(conj Lt Lc))|].
intros a Small;rewrite(f_equal(fun x=>memory x a)Final:memory t a=memory last a),(Words a Small).
exact(f_equal(fun x=>memory x a)Post).
Qed.
End Qz354b.

Module Qz354c.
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
Import Qz13a1 Qzd66 Qzd62 Qz13b0 Qz1397 Qz1393 Qz118b Qzd65 Qzd64 Qz8b7 Qzd75 Qzdbf Qzdbd Qzdfe Qzdf7 Qzdfc Qz5ff Qz3b7 Qz382 Qz1da Qz4a2 Qz5c0 Qz3b5 Qzbfc Qz150 Qz44f Qz1c3 Qz5d5 Qz1c6 Qz54 Qz1 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz2ac Qze3 Qz23 Qz450 Qzd4 Qzddd Qz4a Qzef Qz8b8 Qz118e Qz184.
Import Qz13ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Import Qz354b Qz1431.
Theorem returning_system_runtime_result_path input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first,
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys message_wrapper wrapper /\
evaluate(message_wrapper,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\
reached message_wrapper wrapper process_body process /\
evaluate(process_body,process)=(Some(panSem.Return(ValWord frame)),mid) /\
reached body sys system_incorporate_then_mark before /\
evaluate(system_incorporate_then_mark,before)=(Some(panSem.Return rv),last) /\
state_frame before=state_frame returned /\state_frame fin=state_frame last /\clock fin=clock last /\
lower<=clock mid /\
has_word before(strlit "out")packet /\has_word process(strlit "msg")msg /\empty_message process msg te /\
storage_key_order bs tx /\w2n sponge_frontier<=w2n bs /\
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
active_block_transaction_tables process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
active_message_tables process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) msg fence first /\
system_recipient_inputs process msg bs /\
withdrawal_catalog_before process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
leaf_table_slot process msg 152 first /\
system_builder_geometry sys bs tx arr buf floor /\
(exists target,has_word sys(strlit "target")target /\gas_cell process msg 24=Word target /\memory process target=memory sys target) /\
exists stop,
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
message_tables_owning process bs tx msg fence first owns /\
w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop /\(let Inv:=runtime_catalog_message bs pl rows n bo arr tx log buf cell directory msg fence first floor owns in
Inv mid ->Inv returned /\forall a,w2n a+8<=w2n packet ->memory returned a=memory mid a).
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(returning_system_catalog_at_wrapper_before_with_journal input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)
as(call & end_ & msg & tx & log & buf & directory & floor & fence & first & JournalName &
CallSite & Wrap & Frame & Clock & Time & Msg & Front & Order & Floor & ArrBuf & Align & BufFit & G & Warm & C & First & Builder & target & Target & TargetLow & TargetNear & TargetWord & TargetRead).
pose proof(reached_trans _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
destruct(system_message_target start call msg lower M Base Full U P Time Msg)as(ptr & Lo & Region & Field).
destruct(system_message_authorization input ctxt s0 k call msg lower D Full U P Time Msg)
as(te & _ & Gap & Sized & Link & Zero).
pose proof G as(h & old & fresh & _ & _ & _ & _ & _ & Bs & _).
pose proof(initialized_system_recipient_inputs input ctxt s0 k call msg lower bs D Full U P Time Msg Bs)as Inputs.
rewrite <-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ CallSite Wrap)
as(vs & pc & ls & rt & val & returned & last & Args & Lookup & E & R & Post & Tail & Exit & Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])
by(cbn[extra.OPT_MMAP eval];unfold has_word in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as <-.
pose proof(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
destruct(shaped_one val Shape)as(packet & ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in * end.
assert(Message:has_word wrapper(strlit "msg")msg)by reflexivity.
set(owns:=message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
destruct(ordinary_wrapper_runtime_packet_bounds wrapper returned msg ptr packet bs pl rows n bo arr tx log buf cell directory floor
fence first owns (fun _ _ Own=>Own) Mw Message Region Field Lo Warm
(withdrawal_catalog_before_same_frame call wrapper bs pl rows n bo arr tx log buf cell directory floor _ eq_refl C) R)
as(process & mid & frame & top & Process & Body & Name & Prefix & Reservation & Pc & Finish).
pose proof(frame_block_tables wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet top G Prefix)as Pg.
pose proof(frame_message_tables wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as W.
pose proof(message_before_frame wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as Fit.
pose proof(system_recipient_inputs_frame wrapper process msg bs packet top Inputs Prefix Fit)as Recipients.
assert(FirstAtProcess:leaf_table_slot process msg 152 first).
{ destruct Prefix as [_ _ _ _ _ _ Domain _ Keep].
destruct First as [DomainOld CellOld];split;[now rewrite Domain|].
unfold gas_cell in *;rewrite Keep;[exact CellOld|].
rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTarget:gas_cell process msg 24=Word target).
{ destruct Prefix as [_ _ _ _ _ _ _ _ Keep].
unfold gas_cell in *;rewrite Keep;[exact TargetWord|].
rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTargetRead:memory process target=memory sys target).
{ destruct Prefix as [_ _ _ _ _ _ _ _ Keep].
pose proof Warm as(hp & os & fs & ws & _ & _ & _ & BsFit & TxFit & Fence & _).
now rewrite Keep by lia. }
assert(Empty:empty_message process msg te).
{ destruct Prefix as [_ _ _ _ _ _ _ _ Keep].
split;[exact Sized|split;[exact Gap|]].
split;unfold gas_cell in *;rewrite Keep;first[assumption|rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia]. }
rewrite system_tail_shape in Post,Tail.
destruct(returning_sequence panLang.Skip _ _ _ _ eq_refl Tail)as(before & Skip & Remaining).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as Next.
rewrite evaluate_eqn in Skip;injection Skip as <-.
assert(BodyTime:lower<=clock mid).
{ pose proof(reached_return_time _ _ _ _ Process)as T;rewrite R,Body in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Tail)as L;change(clock last<=clock returned)in L;lia. }
exists process,mid,frame,msg,te,wrapper,returned,
(set_var(strlit "out")(ValWord packet)(set_locals(locals call)returned)),last,packet,tx,log,buf,directory,floor,fence,first;split;[exact JournalName|].
assert(ExitFrame:state_frame fin=state_frame last)by(now rewrite Frame).
assert(ExitClock:clock fin=clock last)by lia.
split;[exact E|].
split;[exact R|].
split;[exact Process|].
split;[exact Body|].
split;[exact Next|].
split;[exact Remaining|].
split;[reflexivity|].
split;[exact ExitFrame|].
split;[exact ExitClock|].
split;[exact BodyTime|].
assert(TargetData:exists target,has_word sys(strlit "target")target /\gas_cell process msg 24=Word target /\
memory process target=memory sys target)by(exists target;exact(conj Target(conj AtTarget AtTargetRead))).
exact(conj(bind_same _ _ _)(conj Name(conj Empty(conj Order(conj Front(conj Floor
(conj ArrBuf(conj Align(conj BufFit(conj Pg(conj W(conj Recipients(conj Pc(conj FirstAtProcess
(conj Builder(conj TargetData(ex_intro _ top(conj Reservation Finish)))))))))))))))))).
Qed.
End Qz354c.

Module Qz354d.
Import Qz3419 Qz11bd Qzc08.
Import Qz31f6 Qz30c9.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2fce Qzcb8 Qz1c3 Qz8b7 Qz3 Qz1 Qz1393 Qzcc2 Qz5d5 Qz13b3 Qze1 Qz26ea Qz81 Qz1050 Qz1dc1 Qz3b4 Qze3 Qz5 Qz1e Qz1f4c Qz354c Qz159 Qz13d3 Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation builder:=Qz8b7.BuilderKeyBuffer.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
End Qz354d.

Module Qz354e.
Import Qz30ca.
Import Qze98.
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
Import Qz6aa Qzd4 Qz2b35 Qzc0c Qz30be Qz2c35 Qz17e4 Qz5 Qz2ab1 Qzc08 Qz271e Qz6a5 Qz10e4.
Import Qz30bf Qz30c9 Qz3229 Qz11bd Qz4a Qzc06 Qzf0d Qz670 Qze97 Qzed2 Qz159 Qzc09.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* Publication writes only the reserved output. Its runtime group
   separates that interval from all of the block rows. *)
Lemma publication_account_snapshot t before bs pl rows n bo arr tx log buf msg fence first packet stop:
history_source_publication t before bs pl rows n bo arr tx log buf msg fence first packet stop ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
account_snapshot t before bs tx.
Proof.
intros((h & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Bl & _ & _ & (Gr & _) & _) &
Dom & Byte & Write & _) Low Size.
pose proof(w2n_lt stop).
assert(Slots:forall i,i<=72 ->gas_cell before bs i=gas_cell t bs i).
{ intros i Bound;unfold gas_cell;apply Write.
intros j J Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
assert(Keep:forall q,List.In q os ->reusable_instance_ready t h q /\owns_kept(instance_segments q)t before).
{ intros q I.
destruct(Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))as(R & Apart).
split;[exact R|];intros b k a Seg Cell.
pose proof(Apart packet (w2n stop-w2n packet) b k (or_intror(conj eq_refl eq_refl))Seg)as Away.
apply Write;intros i Bound Eq;subst a.
unfold contained_word in Cell;unfold segment_apart in Away;rewrite frame_slot_offset in Cell by lia;lia. }
exact(kept_account_snapshot t before bs tx h os Dom Byte Bl Slots Keep).
Qed.
End Qz354e.

Module Qz354f.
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
Import Qz662 Qzd4 Qz8b1 Qz2e5 Qz673 Qz2fab Qz2faa Qz2fac Qz2e2c Qz60b Qz5 Qz670 Qz3b9.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma history_target_seed {F}(s:state 64 F) bs msg (owns:word 64->N->Prop):
(forall ev,active_child s ev ->gas_cell s ev 112=Word msg) ->
(exists ptr,sourceBase<=w2n ptr /\w2n ptr+24<=w2n bs /\gas_cell s msg 32=Word ptr) ->
w2n msg+40<=scratchStart ->
owns (n2w 88:word 64)(w2n bs+80-88) ->
receipt_root_query s msg owns /\
(root_structure (initial_frames s) ->target_stack s bs msg (initial_frames s)) /\
balance_target_owned owns s.
Proof.
intros Ptr (key & Low & High & Name) Fit Area.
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
End Qz354f.

Module Qz3550.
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
Import Qzcb8 Qz1101 Qz1051 Qz3 Qz17c Qzcb7 Qz107e Qzd59 Qzcc2 Qz5d5 Qze1 Qz81 Qz54 Qz1050 Qz5 Qz1e Qz1f4c Qz1400.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).
Local Example directory_checks:
keeps_key(strlit "bal_accounts") after_builder_name first_system_site=true /\
keeps_key builder_key after_builder_name first_system_site=true /\
keeps_key(strlit "bal_accounts") after_builder_name body=true /\
keeps_key(builder_index_name true) after_builder_name first_system_site=true /\
forallb(Qz17c.entry_ok(builder_index_name true)after_builder_name)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst.

Lemma history_directory_order input ctxt s0 k beacon u sys args lower p head dir buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start beacon_call_site beacon ->
reached first_system_site beacon history_call_site u ->system_call_entry args u sys ->
reached Qz1e.entry_call start body sys ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached body sys p head ->
FLOOKUP(globals head)(strlit "bal_accounts")=Some(ValWord dir) ->
FLOOKUP(globals sys)builder_key=Some(ValWord buf) ->w2n dir<=w2n buf /\
(forall ix,FLOOKUP(globals sys)(builder_index_name true)=Some(ValWord ix) ->
w2n dir+176<=w2n ix /\w2n ix+88<=w2n buf).
Proof.
intros D start Beacon Hist Ent Root Cut U P Path Name Buf.
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=guest_table)as C.
destruct(first_beacon_table_groups input ctxt s0 k sys lower D Root Cut U P)
as(b & first & hdr & bo & arr & pl & rows & n & bs & Visit & Site & Frame & _ & _ & _ & _ & _ & _ &
tab & key & hp & _ & _ & _ & _ & Key & Init).
cbn[initialized_builder_tables builder_rows builder_name builder_size builder_stride]in Init.
destruct Init as(next & Tab & T & _ & stor & _ & Nxt & _ & last & Stor & Len & _ & High).
assert(b=beacon)by exact(unique_beacon_call_state start b beacon C Visit Beacon);subst b.
change(FLOOKUP(globals(state_frame first))(strlit "bal_accounts")=Some(ValWord tab))in Tab.
change(FLOOKUP(globals(state_frame first))builder_key=Some(ValWord key))in Key.
change(FLOOKUP(globals(state_frame first))(builder_index_name true)=Some(ValWord stor))in Stor.
rewrite Frame in Tab,Key,Stor.
destruct directory_checks as(A & B & S & K & Closed).
rewrite(proj2(reached_keeps_key _ _ (proj1 accounts_key_preserved) _ _ _ _ (path_code _ _ C _ _ Root) S Path))in Name.
destruct Ent as(vs & fn & ls & rt & _ & _ & ->).
change(FLOOKUP(globals u)(strlit "bal_accounts")=Some(ValWord dir))in Name.
change(FLOOKUP(globals u)builder_key=Some(ValWord buf))in Buf.
pose proof(path_code _ _ C _ _ Beacon)as CB.
rewrite(proj2(reached_keeps_key _ _ (proj1 accounts_key_preserved) _ _ _ _ CB A Hist))in Name.
rewrite(proj2(reached_keeps_key _ _ (proj1 builder_key_checks) _ _ _ _ CB B Hist))in Buf.
change(FLOOKUP(globals beacon)(strlit "bal_accounts")=Some(ValWord tab))in Tab.
change(FLOOKUP(globals beacon)builder_key=Some(ValWord key))in Key.
rewrite Name in Tab;injection Tab as <-;rewrite Buf in Key;injection Key as <-.
split;[lia|intros ix Ix].
change(FLOOKUP(globals u)(builder_index_name true)=Some(ValWord ix))in Ix.
rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ CB K Hist))in Ix.
change(FLOOKUP(globals beacon)(builder_index_name true)=Some(ValWord stor))in Stor.
rewrite Ix in Stor;injection Stor as <-;lia.
Qed.
End Qz3550.

Module Qz3551.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import Qz8c3 Qz118b Qz3 Qz1edc Qz1 Qz18 Qz15c7 Qz13a0 Qz3419 Qz30c9 Qz5 Qz2ab1 Qzc08 Qz8f2 Qz11bd Qz159 Qz129f Qz10e4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section PriorInner.
Context (sys:S)(bs pl rows count bo arr tx log buf:word 64)(extra:word 64->N->Prop)(q:table_instance).
Local Abbreviation extended := (fun b len=>extra b len \/instance_segments q b len).

Lemma target_mark_layout (s:S):
target_clear sys bs tx arr q ->account_snapshot sys s bs tx ->
transaction_fields_after_record s tx ->
ordinary_mark_layout bs pl rows count bo arr tx log buf extra s ->
ordinary_mark_layout bs pl rows count bo arr tx log buf extended s.
Proof.
intros (Span & _ & _ & Block) Snap Tx (Active & Bounds & Apart).
split;[exact Active|split].
- intros hp Ptr b len [E|Seg];[exact(Bounds hp Ptr b len E)|].
pose proof Active as(h0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Range).
destruct Active as(h & old & fresh & H & _ & _ & _ & Fit & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(proj1(Range bs 80 (or_introl(or_introl(conj eq_refl eq_refl)))))as Low.
destruct(Span b len Seg)as(L & K & F);lia.
- intros hp old fresh Ptr Rows Fresh Group item I b len c k [E|Seg] Piece.
+ exact(Apart hp old fresh Ptr Rows Fresh Group item I b len c k E Piece).
+ apply in_app_or in I as[J|J].
* assert(Ready:forall r,List.In r old ->instance_ready s hp r)
by(intros r R;exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl R))))).
destruct(Block s Snap hp old Rows Ready item J c k b len Piece Seg)as[A|A];[now right|now left].
* destruct(forall2_in_right _ _ _ _ Fresh J)as(spec & Member & (_ & Slot) & _).
pose proof(Tx spec (table_address item) Member Slot)as Low.
pose proof(proj1(proj1 Group item(in_or_app _ _ _(or_intror J))))as Ready.
pose proof(reusable_segment_above_address s hp item c k
(fresh_instance_is_reusable s hp item Ready) Piece)as Above.
left;pose proof(Span b len Seg);lia.
Qed.


Context (cell directory:word 64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.
Local Abbreviation scan s := (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).






End PriorInner.
End Qz3551.

Module Qz3552.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import Qzdef Qz1c3 Qz118b Qz11e5 Qz3 Qz1 Qz44f Qz23 Qz18 Qz8e9 Qz15c7 Qz1ddd Qz1ddf Qz1dde Qz15e6 Qz10aa Qz13a0 Qz2ac Qz5d5 Qz81 Qz54 Qz3419 Qz1620 Qz3551 Qz30c9 Qzbfc Qz906 Qze3 Qz5 Qz670 Qzc08 Qz1e Qz8f2 Qz11bd Qz129f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import alignment.
Import lemmas.

Local Abbreviation code_body := (function_body guestFn_get_code).

Theorem target_ext_code sys q input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out (function_body guestFn_ext_code_of)s ->
ordinary_mark_layout bs pl rows n bo arr tx log buf
(sender_regions(high_account_regions bs pl rows n bo arr tx log buf)addr)s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs<=floor ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->
w2n nib+64<=w2n addr ->w2n sponge_frontier<=w2n addr ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
aligned 3 addr ->w2n addr+24<=dimword 64 ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
target_clear sys bs tx arr q ->account_snapshot sys s bs tx ->transaction_fields_after_record s tx ->evaluate(function_body guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
owns_kept(instance_segments q)s t.
Proof.
intros D start Out Site Tables Scan Bound Name BN BS Nib Sponge Cell Buf Key Arr Al Fit Addr U P Clear Snap Floor Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root _ s) Run)
as(vs & pc & ls & rt & a & mid & last & Args & Look & Account & Get & Next & Rest & Exit & Cl).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
set(extra:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)addr).
set(wide:=fun b len=>extra b len \/instance_segments q b len).
pose proof(target_mark_layout sys bs pl rows n bo arr tx log buf extra q s Clear Snap Floor Tables)as Full.
pose proof Clear as(Span & Gap & _).
assert(Q:query_owned wide addr).
{ destruct(allocated_sender_query (high_account_regions bs pl rows n bo arr tx log buf) addr Al Fit)as(F & Covered).
split;[exact F|]. intros x X;destruct(Covered x X)as(b0 & len & R & C).
exists b0,len;exact(conj(or_introl R)C). }
destruct(ordinary_account_return input ctxt s0 k account_entry mid lower bs pl rows n bo arr tx log buf cell dir floor
wide nib addr a D (reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Out Site) Account)
Name ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
ltac:(intros b0 len [[[_ Hi]|[-> ->]]|Seg];try pose proof(Span b0 len Seg);split;lia) Cell Buf ltac:(lia) U P
Full
(withdrawal_scan_catalog_frame s account_entry bs pl rows n bo arr tx log buf cell dir floor eq_refl Scan) Q eq_refl Get TimeMid)as(Layout & Catalog & Keep).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(code_body,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
pose proof(eq_trans Exit(eq_trans Exit'(direct_return_frame _ _ _ _ Ret)))as Final.
pose proof(reached_trans _ _ _ _ _ _ Site CodeSite)as Hit.
destruct(output_storage_key_binding input ctxt s0 k out code_body code_entry D Out Hit)as(block & NameB & KeyB).
pose proof Layout as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _);change(FLOOKUP(globals code_entry)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in NameB;injection NameB as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out code_body code_entry _ _ D Out Hit Bs KeyB)as Ord.
assert(Own:wide (block_key_address bs) 64)by(left;left;split;[apply active_key_region|lia]).
destruct(ordinary_code_lookup bs pl rows n bo arr tx log buf wide code_entry post v
(path_mapped _ _ _ _ Mo Hit) Layout Own KeyB ltac:(lia) ltac:(lia) CodeRun)as(_ & Words).
intros c len x Seg CellX.
change(memory(state_frame t)x=memory s x);rewrite Final.
refine(eq_trans (Words c len x (or_intror Seg) CellX _) (Keep c len x (or_intror Seg) CellX)).
destruct(Gap (block_key_address bs) (receipt_region_size (block_key_address bs) arr) c len
(conj eq_refl eq_refl) Seg);unfold receipt_region_size in *;unfold contained_word in CellX;lia.
Qed.
End Qz3552.

Module Qz3553.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz662 Qz6aa Qz8b7 Qz118b Qzd4 Qz3 Qz1 Qz4a Qzd5e Qz1842 Qz18 Qzc0c Qz15c7 Qzd5d Qzed2 Qz30be Qz30ca Qz30bf Qz30c9 Qze97 Qz5 Qz670 Qzc08 Qz6a5 Qz159 Qzd60 Qz8c5 Qzebc Qz10e4 Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section OrdinaryMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory:word 64)(floor:N).
Variable extra:word 64->N->Prop.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Abbreviation regular := (plus_tx_record(withdrawal_block_regions bs pl rows count log bo arr builder tx)tx).
Local Abbreviation scan s := (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).
Lemma admission_set_snapshot (s t:state 64 F) (in_block:bool) row tab key value ret:
ordinary_mark_layout bs pl rows count bo arr tx log buf extra s ->caller_table_links s ->
(in_block=true ->row=account_index_table) ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,query_words key(record_key_size row)a ->exists b len,extra b len /\contained_word b len a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
account_snapshot s t bs tx.
Proof.
intros ((hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Group & Bounds) & Ext & Apart)
Links BlockOnly Member Slot M T K V Fit Covered Run.
set(combined:=fun b len=>regular b len \/extra b len).
assert(Full:reusable_instance_group s hp combined(old++fresh)).
{ split;[|exact(proj2 Group)];intros r I;destruct(proj1 Group r I)as(R & A).
split;[exact(fresh_instance_is_reusable s hp r R)|intros b len c k [O|E] Seg;[exact(A b len c k O Seg)|exact(Apart hp old fresh H Block Tx Group r I b len c k E Seg)]]. }
assert(Range:forall b len,combined b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp)
by(intros b len [B|E];[apply Bounds|apply(Ext hp H)];assumption).
assert(Query:forall a,query_words key(record_key_size row)a ->exists b len,combined b len /\contained_word b len a)
by(intros a Q;destruct(Covered a Q)as(b & len & E & C);exists b,len;exact(conj(or_intror E)C)).
set(specs:=if in_block then block_rows++[account_index_table] else tx_rows)in *.
set(owner:=if in_block then bs else tx)in *.
assert(Sel:exists pre item post,old++fresh=pre++item::post /\represents_block_row s owner row item).
{ unfold specs in Member;unfold owner;destruct in_block.
- destruct(row_binding_member _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++fresh);split;[rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,post;split;[rewrite app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & item & post & ListEq & ((_ & Field) & Size & Str)).
rewrite Slot in Field;injection Field as Addr. pose proof Unique as ND;rewrite ListEq in Unique,Full.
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
destruct(linked_ordered_insertion s t hp combined pre item post key value ret M Arg K V Unique Range
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b & len & O & C);exists b,len;split;[left;exact O|exact C])
ltac:(rewrite Size;exact Fit) H Al Limit Live Full Run)as(stop & a & P & Align & Span & Origin & New & Kept & Keep).
assert(W:forall b len x,combined b len ->contained_word b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;assumption|assumption]).
assert(Peer:forall q,List.In q(old++fresh) ->q<>item ->
forall b len x,instance_segments q b len ->contained_word b len x ->memory t x=memory s x).
{ intros q I NE b len x Seg C;apply(Keep b len x);[|exact C]. right;exists q;split;[|exact Seg].
rewrite ListEq,in_app_iff in I;apply in_or_app;destruct I as[I|[Eq|I]];congruence ||auto. }
assert(Ready:forall q,List.In q(old++fresh) ->reusable_instance_ready s hp q).
{ intros q I;rewrite ListEq in I;exact(proj1(proj1 Full q I)). }
assert(End:w2n bs+80<dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Slots:forall i,i<=72 ->gas_cell t bs i=gas_cell s bs i).
{ intros i Low;unfold gas_cell;apply(W bs 80);[left;left;left;auto|].
unfold contained_word;rewrite frame_slot_offset by lia;lia. }
destruct in_block.
- specialize(BlockOnly eq_refl);subst row;unfold owner in Slot.
change(gas_cell s bs 72=Word tab)in Slot.
assert(SlotI:gas_cell s bs 72=Word(table_address item))by congruence.
split.
+ refine(block_snapshot_kept s t bs tx hp old fresh [] Block Tx Ready _ End _).
* now rewrite app_nil_r.
* intros b len x [(-> & ->)|[(-> & ->)|(q & I & Ne & _ & Seg)]] Cell.
-- exact(W bs 80 x (or_introl(or_introl(or_introl(conj eq_refl eq_refl))))Cell).
-- exact(W tx 72 x (or_introl(or_intror(conj eq_refl eq_refl)))Cell).
-- refine(Peer q I _ b len x Seg Cell).
intro Eq;subst q;apply Ne;change(table_address item=theWord(gas_cell s bs 72));now rewrite SlotI.
+ refine(mark_step_growth s t bs tx hp stop item (replace_arrays item a) (proj1 Live) SlotI (proj1 New) _ ltac:(lia) eq_refl Origin).
rewrite Slots by lia;exact SlotI.
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(kept_account_snapshot s t bs tx hp old D B Block Slots _).
intros q I;assert(J:List.In q(old++fresh))by(apply in_or_app;auto).
split;[exact(Ready q J)|];refine(Peer q J _).
intro Eq;subst q.
unfold specs in Member.
destruct(row_binding_member _ _ _ _ _ Tx Member)as(xs & r & ys & EF & ((_ & Sl) & _)).
assert(Ir:List.In r fresh)by(rewrite EF;apply in_elt).
assert(E:item=r)by(apply(reusable_address_unique s hp hp item r (proj1 Live)(Ready r(in_or_app _ _ _(or_intror Ir))));unfold owner in Slot;congruence).
subst r;rewrite map_app,EF,map_app in ND;cbn[map]in ND.
rewrite app_assoc in ND;apply(List.NoDup_remove_2 _ _ _ ND);apply in_or_app;left;apply in_or_app;left;apply in_map;exact I.
Qed.
End OrdinaryMarks.
End Qz3553.

Module Qz3554.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz8c3 Qzdef Qz22e9 Qz34d9 Qz662 Qz1c3 Qz8b7 Qz118b Qz11e5 Qz1148 Qzd4 Qz3 Qz1 Qz4a Qz23 Qz18 Qz9d Qz15c7 Qz1ddf Qz1dde Qz15e6 Qz10aa Qz2ac Qz81 Qz54 Qz3553 Qz30ca Qz30c9 Qze3 Qz5 Qz670 Qzc08 Qz1e Qz8f2 Qz6a5 Qz159 Qzd60 Qz8c5 Qz10e4 Qz22e7.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import panLang.
Local Abbreviation body:=(function_body guestFn_get_code).

Section Code.
Context {F:Type}(bs pl rows n bo arr tx log buf:word 64)(extra:word 64->N->Prop).
Local Abbreviation layout:= (ordinary_mark_layout bs pl rows n bo arr tx log buf extra (F:=F)).
Local Abbreviation addr:=(block_key_address bs).
Lemma code_mark_snapshot (s t:state 64 F):
mapped s ->layout s ->extra addr 64 ->w2n addr+64<=w2n tx ->
has_word s(strlit "k")addr ->evaluate(mark_read_call 40 "k",s)=(None,t) ->
caller_table_links s ->account_snapshot s t bs tx.
Proof.
intros M Layout Own Bound Addr Run Links.
pose proof Layout as((hp & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & _) & _).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx tx_rows fresh row Tr Member)as(pre & item & post & Cut & (Slot & _)).
destruct(returning_mark_read s t 40 "k" tx (table_address item) addr (proj1 M) Ts Slot Addr Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Le:layout en)by(change(layout(state_frame en));rewrite Entry;exact Layout).
assert(Se:gas_cell en tx(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Fit:w2n addr+record_key_size row<=dimword 64).
{ change(w2n addr+52<=dimword 64);pose proof(w2n_lt tx);lia. }
assert(Query:forall a,query_words addr(record_key_size row)a ->exists b len,extra b len /\contained_word b len a).
{ intros a(j & J & ->);change(j<52)in J;exists addr,64;split;[exact Own|].
unfold contained_word;rewrite(query_cell_address addr 52 j ltac:(pose proof(w2n_lt tx);lia) J).
assert(Al:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in Al;change(w2n addr mod 8=0)in Al.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }

refine(account_snapshot_frame s fin t bs tx Exit
(account_snapshot_trans s en fin bs tx (account_snapshot_frame s s en bs tx Entry(account_snapshot_start s bs tx)) _)).
exact(admission_set_snapshot bs pl rows n bo arr tx log buf extra en fin false row (table_address item) addr (n2w 1) rv
Le (caller_table_links_frame s en Entry Links) ltac:(intro E;discriminate E) Member Se Me T K V Fit Query Body).
Qed.

Lemma scratch_account_snapshot (s t:state 64 F):
layout s ->w2n bs+80<=w2n addr ->w2n addr+64<=w2n tx ->
memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t(w2n addr)52 ->
account_snapshot s t bs tx.
Proof.
intros((hp & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & _ & Gr & _) & _) Low Bound D B Around.
refine(kept_account_snapshot s t bs tx hp old D B Bl _ _).
- intros i J;unfold gas_cell;apply Around;left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros r I;destruct(proj1 Gr r(in_or_app _ _ _(or_introl I)))as(Fresh & Away).
split;[exact(fresh_instance_is_reusable s hp r Fresh)|].
intros b len x Seg Cell;apply Around.
destruct(Away addr 64 b len (Qzdef.active_key_region _ _ _ _ _ _ _ _ _) Seg)as[L|R];unfold contained_word in Cell;lia.
Qed.

Theorem code_lookup_snapshot (s t:state 64 F)rv:
mapped s ->layout s ->extra addr 64 ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord addr) ->
w2n bs+80<=w2n addr ->w2n addr+64<=w2n tx ->evaluate(body,s)=(Some(panSem.Return rv),t) ->

caller_table_links s ->account_snapshot s t bs tx.
Proof.
intros M Layout Own Key Low Bound Run Links.
destruct(get_code_storage_key_transition s t addr rv M Key ltac:(pose proof(w2n_lt tx);lia) Run)
as[(Data & Dom & Byte)|(u & mid & At & K & Gl & Dom & Byte & Around & Mark & Final & Df & Bf)].
- exact(scratch_account_snapshot s t Layout Low Bound Dom Byte (fun a _=>f_equal(fun m=>m a)(f_equal fst Data))).
- pose proof(ordinary_key_scratch_layout s u bs pl rows n bo arr tx log buf extra Layout Low Bound Gl Dom Byte Around)as Lu.
destruct(ordinary_code_mark bs pl rows n bo arr tx log buf extra u mid (path_mapped _ _ _ _ M At) Lu Own Bound K Mark)as(Lm & _).
refine(account_snapshot_trans s u t bs tx (scratch_account_snapshot s u Layout Low Bound Dom Byte Around)
(account_snapshot_trans u mid t bs tx _
(scratch_account_snapshot mid t Lm Low Bound Df Bf (fun a _=>f_equal(fun m=>m a)(f_equal fst Final))))).
apply(code_mark_snapshot u mid (path_mapped _ _ _ _ M At) Lu Own Bound K Mark).
pose proof Layout as((h & _ & _ & H & _) & _).
assert(Hu:heap_ptr_at u h)by(unfold heap_ptr_at;now rewrite Gl).
refine(scratch_caller_links s u bs pl rows n bo arr tx log (BuilderKeyBuffer buf) (proj1 Layout) Low Bound
(ex_intro _ h(ex_intro _ h(conj H(conj Hu(N.le_refl _))))) Dom Byte _ _ (fun h0 x _ _ _=>Around x) Links);now rewrite Gl.
Qed.
End Code.
Theorem admission_get_code_snapshot input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor sender:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)sender in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out body s ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->

caller_table_links s ->account_snapshot s t bs tx.
Proof.
intros regions D start Out Site Cell Buf Early End Layout Scan Run Links.
destruct(output_storage_key_binding input ctxt s0 k out body s D Out Site)as(block & Name & Key).
pose proof Layout as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _);rewrite Bs in Name;injection Name as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out body s _ _ D Out Site Bs Key)as Ord.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
refine(code_lookup_snapshot bs pl rows n bo arr tx log buf regions s t rv
(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site)) Layout _ Key ltac:(lia) ltac:(lia) Run Links).
left;split;[apply active_key_region|lia].
Qed.
End Qz3554.

Module Qz3555.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz139f Qz118b Qz8b7 Qz118e Qzd65 Qzd66 Qzc08 Qz8c3 Qz8d5 Qzd60 Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a5 Qz6aa Qz8f2 Qzd4 Qz1 Qz54 Qz184 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz159 Qz662 Qz670.

Local Opaque evaluate guest_table guestAst.

Import Qz13b7 Qz8d7 Qzcdb Qz1c6 Qz6a8 Qz8c2 Qz6a6 Qzd70 Qz10e4 Qzd5f Qzd6f Qzd71 Qz8c5 Qz378 Qz13a0 Qz118f Qzd64 Qzd5b Qzc06 Qzc09 Qz4f Qz4a.


Import Qz15c7 Qz22e8 Qz22e7.

Import Qz129f Qz129d Qz1281 Qzebc.
Import Qz22e9 Qz3553 Qz30c9.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import ListNotations.
Section OrdinaryMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory:word 64)(floor:N).
Variable extra:word 64->N->Prop.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Abbreviation regular := (plus_tx_record(withdrawal_block_regions bs pl rows count log bo arr builder tx)tx).
Local Abbreviation scan s := (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).

Local Abbreviation Lyt := (ordinary_mark_layout bs pl rows count bo arr tx log buf extra).
Lemma snapshot_record_mark (s t:state 64 F) addr ret :
mapped s ->Lyt s ->caller_table_links s ->
has_word s(strlit "addr")addr ->query_owned extra addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
account_snapshot s t bs tx.
Proof.
intros M Layout Links Addr [Fit Query] Run.
pose proof Layout as((hp & old & fresh & _ & _ & _ & _ & _ & Bs & _ & Block & _) & _).
assert(In:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old account_index_table Block In)as(pre & item & post & _ & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) Bs Slot Run)
as(ent & fin & v & key & En & Exit & Bind & T & K & V & Body).
unfold has_word in Bind,Addr;rewrite Addr in Bind;injection Bind as <-.
assert(L:Lyt ent)by(change(Lyt(state_frame ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(state_frame ent));rewrite En;exact M).
assert(SlotE:gas_cell ent bs 72=Word(table_address item))
by(change(gas_cell(state_frame ent)bs 72=Word(table_address item));rewrite En;exact(proj2 Slot)).

assert(Le:caller_table_links ent)by exact(caller_table_links_frame s ent En Links).
refine(account_snapshot_frame s fin t bs tx Exit
(account_snapshot_trans s ent fin bs tx (account_snapshot_frame s s ent bs tx En (account_snapshot_start s bs tx)) _)).
exact(admission_set_snapshot bs pl rows count bo arr tx log buf extra ent fin true account_index_table (table_address item) addr (n2w 1) v
L Le (fun _=>eq_refl) In SlotE Me T K V Fit Query Body).
Qed.
Lemma snapshot_transaction_mark (s t:state 64 F) addr :
mapped s ->Lyt s ->caller_table_links s ->
has_word s(strlit "addr")addr ->query_owned extra addr ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->
account_snapshot s t bs tx.
Proof.
intros M Layout Links Addr [Fit Query] Run.
pose proof Layout as((hp & old & fresh & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _) & _).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(row_binding_member s tx _ fresh row Tx In)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t 8 "addr" tx (table_address item) addr (proj1 M) Ts Slot Addr Run)
as(ent & fin & v & T & K & V & En & Body & Exit).
assert(L:Lyt ent)by(change(Lyt(state_frame ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(state_frame ent));rewrite En;exact M).
assert(SlotE:gas_cell ent tx 8=Word(table_address item))
by(change(gas_cell(state_frame ent)tx 8=Word(table_address item));rewrite En;exact(proj2 Slot)).

assert(Le:caller_table_links ent)by exact(caller_table_links_frame s ent En Links).
refine(account_snapshot_frame s fin t bs tx Exit
(account_snapshot_trans s ent fin bs tx (account_snapshot_frame s s ent bs tx En (account_snapshot_start s bs tx)) _)).
exact(admission_set_snapshot bs pl rows count bo arr tx log buf extra ent fin false row (table_address item) addr (n2w 1) v
L Le (ltac:(intro E;discriminate E)) In SlotE Me T K V Fit Query Body).
Qed.
End OrdinaryMarks.
End Qz3555.

Module Qz3556.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters SourceSemantics.
Import alignment.
Import Qz22e9 Qz2fce Qz8b7 Qz118b Qz3 Qz17c Qz1 Qz44f Qz23 Qz18 Qz8e9 Qz15c7 Qz15c8 Qz13a0 Qz13b7 Qz2ac Qz5d5 Qze1 Qz81 Qz54 Qz3555 Qz31f6 Qz30c9 Qze3 Qz5 Qz1e Qz8f2 Qz22e7 Qzcee Qzd14 Qzab6.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation optional := (function_body guestFn_get_account_optional).
Theorem admission_optional_snapshot input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop) nib addr rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start optional s ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
caller_table_links s ->query_owned extra addr ->has_word s(strlit "addr")addr ->
evaluate(optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor /\
caller_table_links t /\account_snapshot s t bs tx.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P L C Links Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Lyt:=ordinary_mark_layout bs pl rows n bo arr tx log buf extra).
set(scan:=fun x:state 64 HostMemory.HostMemory=>withdrawal_scan_catalog x bs pl rows n bo arr tx log buf cell directory floor).
refine(owned_catalog_optional_observer extra (fun u=>Lyt u /\scan u /\caller_table_links u /\account_snapshot s u bs tx)
_ _ _ s t addr rv Ms (conj L(conj C(conj Links(account_snapshot_start s bs tx)))) Q Addr _ Run).
- intros u v Frame (Lu & Cu & W & Snap);split.
+ change(Lyt(state_frame v));rewrite Frame;exact Lu.
+ split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)|].
exact(conj(caller_table_links_frame u v Frame W)(account_snapshot_frame s u v bs tx Frame Snap)).
- intros u v key Mu (Lu & Cu & W & Snap) Covered K Mark.
destruct(ordinary_transaction_mark bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key u v key Mu Lu Cu K Covered Mark)as(Lv & Cv & Keep).
exact(conj Lv(conj Cv(conj(admission_transaction_mark bs pl rows n bo arr tx log buf extra u v key Mu Lu W K Covered Mark)
(account_snapshot_trans s u v bs tx Snap(snapshot_transaction_mark bs pl rows n bo arr tx log buf extra u v key Mu Lu W K Covered Mark))))).
- intros u v key r Mu (Lu & Cu & W & Snap) Covered K Mark.
destruct(ordinary_record_mark bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key u v key r Mu Lu Cu K Covered Mark)as(Lv & Cv & Keep).
exact(conj Lv(conj Cv(conj(admission_record_mark bs pl rows n bo arr tx log buf extra u v key r Mu Lu W K Covered Mark)
(account_snapshot_trans s u v bs tx Snap(snapshot_record_mark bs pl rows n bo arr tx log buf extra u v key r Mu Lu W K Covered Mark))))).
- intros u v r Here (Lu & Cu & Live & Snap) Body Time.
assert(Nu:FLOOKUP(globals u)nibble_key=Some(ValWord nib)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ (proj1 Ms) optional_nibble_stable Here));exact Nib. }
destruct(admission_witness_links input ctxt s0 k u v lower bs pl rows n bo arr tx log buf cell directory floor extra nib r
D (reached_trans _ _ _ _ _ _ At Here) Nu NB SB NF SF EF U P Lu Cu Body ltac:(lia))as(Lv & Cv & W).
refine(conj Lv(conj Cv(conj(W Live)(account_snapshot_trans s u v bs tx Snap _)))).
pose proof(proj1 Lu)as(hp & old & fresh & Ptr & _ & Hi & _).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
refine(active_account_band u v bs pl rows n bo arr tx log (BuilderKeyBuffer buf) hp (proj1 Lu) Ptr
ltac:(change(2701132496<=w2n bs)in SB;lia) Dom Byte _).
intros x Low End;apply(witness_word_kept u v x r (path_code _ _ (proj1 Ms) _ _ Here));[|exact Body].
exact(initialized_witness_word input ctxt s0 k u v hp nib x lower r D (reached_trans _ _ _ _ _ _ At Here)
Ptr Hi End Nu ltac:(lia) ltac:(lia) U P Body ltac:(lia)).
Qed.
End Qz3556.

Module Qz3557.
Import Qz31f6 Qz3556 Qz30c9.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import extra.
Import panLang.
Import Qz15c8 Qz1194 Qzab5 Qzbfc Qzddd Qz109b Qz450 Qz3 Qz906 Qz1c6 Qz1c3 Qz64.
Local Abbreviation account := (function_body guestFn_get_account).

Import Qz2fce Qz22e9 Qz22e7.
Theorem admission_account_snapshot input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop) nib addr rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start account s ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
caller_table_links s ->query_owned extra addr ->has_word s(strlit "addr")addr ->
evaluate(account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor /\
caller_table_links t /\account_snapshot s t bs tx.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Links Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Layout:=ordinary_mark_layout bs pl rows n bo arr tx log buf extra).
set(Catalog:=withdrawal_scan_catalog (F:=HostMemory.HostMemory)).
assert(Frame:forall u v:state 64 HostMemory.HostMemory,state_frame v=state_frame u ->
Layout u /\ Catalog u bs pl rows n bo arr tx log buf cell directory floor ->
Layout v /\ Catalog v bs pl rows n bo arr tx log buf cell directory floor).
{ intros u v E [W S];split;[change(Layout(state_frame v));rewrite E;exact W|exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E S)]. }
rewrite get_account_shape in Run,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(Frame s en eq_refl (conj LayoutS C))as(Le & Ce).
destruct(admission_optional_snapshot input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr v
D Here Nib NB SB NF SF EF Cell Buf Key U P Le Ce (caller_table_links_frame s en eq_refl Links) Q eq_refl Get
ltac:(pose proof(evaluate_clock _ _ _ _ Rest)as Bound;change(clock fin<=clock z)in Bound;lia))as(Lz & Cz & Saved & Snap).
pose proof(caller_table_links_frame z b eq_refl Saved)as LbLinks.
destruct(Frame z b eq_refl(conj Lz Cz))as(Lb & Cb).
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
pose proof(eq_trans Exit(direct_return_frame _ _ _ _ End))as Result.
assert(Transition: Layout mid /\Catalog mid bs pl rows n bo arr tx log buf cell directory floor /\
caller_table_links mid /\account_snapshot b mid bs tx).
{ destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact(conj Lb(conj Cb(conj LbLinks(account_snapshot_start b bs tx))))].
assert(E:reached Qz1e.entry_call start empty_sender_call b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ empty_sender_call Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof Lb as(Group & Ext & _).
pose proof Group as(hp & old & fresh & Ptr & Align & Hi & BsFit & TxFit & _).
destruct(returning_empty_account_heap_frame start b mid hp M (declaration_base _ _ _ D)
E Ptr Align Hi ltac:(lia) Call)as(top & [Hp Top AlignStop Span Bg Tg Dom Byte Keep] & Keys).
destruct(active_catalog_older_frame b mid hp top bs pl rows n bo arr tx log buf cell directory floor
(path_mapped _ _ _ _ M E) Group Cb Hp Top AlignStop Span Dom Byte (fun a _ H=>Keep a H) Keys)as(Gm & Cm).
split;[exact(ordinary_mark_layout_older b mid bs pl rows n bo arr tx log buf extra hp top
Lb Gm Hp Top (proj1 Span) Dom Byte (fun a _ H=>Keep a H))|split;[exact Cm|]].

split.
2:{ exact(active_account_rows b mid bs pl rows n bo arr tx log (BuilderKeyBuffer buf) hp Group Hp
ltac:(change(2701132496<=w2n bs)in SB;lia) Dom Byte (fun a _=>Keep a)). }
refine(older_caller_links b mid bs pl rows n bo arr tx log (BuilderKeyBuffer buf) Group Gm hp top Hp Top
(proj1 Span) Dom Byte _ LbLinks).
intros h x Hh _ Hx;unfold heap_ptr_at in Hh;rewrite Hp in Hh;injection Hh as <-;exact(Keep x Hx). }
destruct Transition as(Lm & Cm & W & More);destruct(Frame mid t Result(conj Lm Cm))as(Lt & Ct).
refine(conj Lt(conj Ct(conj(caller_table_links_frame mid t Result W)_))).
exact(account_snapshot_frame s mid t bs tx Result
(account_snapshot_trans s b mid bs tx
(account_snapshot_frame s z b bs tx eq_refl
(account_snapshot_trans s en z bs tx (account_snapshot_frame s s en bs tx eq_refl(account_snapshot_start s bs tx)) Snap)) More)).
Qed.
End Qz3557.

Module Qz3558.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import Qzd64 Qz2fcf Qz34da Qz22e9 Qz1c3 Qz8b7 Qz118b Qz3 Qz1 Qz44f Qz23 Qz18 Qz8e9 Qz15c7 Qz1dde Qz15e6 Qz2ac Qz5d5 Qz81 Qzbfc Qz906 Qze3 Qz5 Qz670 Qz1e Qz8f2 Qz159 Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import alignment.
Import lemmas.

Local Abbreviation code_body := (function_body guestFn_get_code).

(* An aligned system address lies in the block prefix. The ordinary
   sender proof only needs its 24-byte region and the upper table rows. *)
Lemma history_recipient_layout {F}(s:state 64 F)bs pl rows n bo arr tx log buf addr:
active_block_transaction_tables s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) ->
sourceBase<=w2n addr ->w2n addr+24<=w2n bs ->
ordinary_mark_layout bs pl rows n bo arr tx log buf
(sender_regions(high_account_regions bs pl rows n bo arr tx log buf)addr)s.
Proof.
intros Group Low Bound.
destruct(high_account_layout s bs pl rows n bo arr tx log buf Group)as(_ & Size & Apart).
pose proof Group as(h & old & fresh & Ptr & _ & _ & BT & Th & _).
assert(Lo:88<=w2n addr)by(unfold sourceBase in Low;lia).
split;[exact Group|split].
- intros hp H b len [Owned|[-> ->]];[exact(Size hp H b len Owned)|].
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-;lia.
- intros hp os fs H Bl Tr G q I b len c k [Owned|[-> ->]] Seg.
+ exact(Apart hp os fs H Bl Tr G q I b len c k Owned Seg).
+ destruct(proj2(proj1 G q I)(n2w 88)(w2n bs+80-88)c k
ltac:(left;do 5 right;split;reflexivity) Seg)as[L|R];change(w2n(n2w 88:word 64))with 88 in *;unfold segment_apart;lia.
Qed.

Theorem history_layout_ext_links input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out (function_body guestFn_ext_code_of)s ->
ordinary_mark_layout bs pl rows n bo arr tx log buf
(sender_regions(high_account_regions bs pl rows n bo arr tx log buf)addr)s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs<=floor ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->
w2n nib+64<=w2n addr ->w2n sponge_frontier<=w2n addr ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
aligned 3 addr ->w2n addr+24<=dimword 64 ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
caller_table_links s ->evaluate(function_body guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
caller_table_links t.
Proof.
intros D start Out Site Tables Scan Bound Name BN BS Nib Sponge Cell Buf Key Arr Al Fit Addr U P Seen Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root _ s) Run)
as(vs & pc & ls & rt & a & mid & last & Args & Look & Account & Get & Next & Rest & Exit & Cl).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
set(extra:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)addr).
destruct(admission_account_links input ctxt s0 k account_entry mid lower bs pl rows n bo arr tx log buf cell dir floor
extra nib addr a D (reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Out Site) Account)
Name ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
ltac:(intros b0 len [[_ Hi]|[-> ->]];split;lia) Cell Buf ltac:(lia) U P
Tables
(withdrawal_scan_catalog_frame s account_entry bs pl rows n bo arr tx log buf cell dir floor eq_refl Scan) (caller_table_links_frame s account_entry eq_refl Seen)
(allocated_sender_query _ addr Al Fit) eq_refl Get TimeMid)as(Layout & Catalog & Links).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(code_body,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
pose proof(eq_trans Exit(eq_trans Exit'(direct_return_frame _ _ _ _ Ret)))as Final.
apply(caller_table_links_frame post t Final).
exact(admission_get_code_links input ctxt s0 k out code_entry post v bs pl rows n bo arr tx log buf cell dir floor addr
D Out (reached_trans _ _ _ _ _ _ Site CodeSite) Cell Buf Key Arr Layout (withdrawal_scan_catalog_frame mid code_entry bs pl rows n bo arr tx log buf cell dir floor eq_refl Catalog) CodeRun
(caller_table_links_frame mid code_entry eq_refl Links)).
Qed.

Theorem history_ext_links input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out (function_body guestFn_ext_code_of)s ->
active_block_transaction_tables s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs<=floor ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n addr ->w2n sponge_frontier<=w2n addr ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
aligned 3 addr ->sourceBase<=w2n addr ->w2n addr+24<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
caller_table_links s ->evaluate(function_body guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
caller_table_links t.
Proof.
intros D start Out Site Tables Scan Bound Name Nib Sponge Cell Buf Key Arr Al Lo Near Addr U P Seen Run Time.
exact(history_layout_ext_links input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib
D Out Site (history_recipient_layout s bs pl rows n bo arr tx log buf addr Tables Lo Near)
Scan Bound Name ltac:(lia) ltac:(lia) Nib Sponge Cell Buf Key Arr Al ltac:(pose proof(w2n_lt bs);lia) Addr U P Seen Run Time).
Qed.
End Qz3558.

Module Qz3559.
Import Qz3554 Qz3557 Qz3558 Qz30c9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import Qzd64 Qz2fcf Qz34da Qz22e9 Qz1c3 Qz8b7 Qz118b Qz3 Qz1 Qz44f Qz23 Qz18 Qz8e9 Qz15c7 Qz1dde Qz15e6 Qz2ac Qz5d5 Qz81 Qzbfc Qz906 Qze3 Qz5 Qz670 Qz1e Qz8f2 Qz159 Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import alignment.
Import lemmas.

Local Abbreviation code_body := (function_body guestFn_get_code).

Theorem history_layout_ext_snapshot input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out (function_body guestFn_ext_code_of)s ->
ordinary_mark_layout bs pl rows n bo arr tx log buf
(sender_regions(high_account_regions bs pl rows n bo arr tx log buf)addr)s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs<=floor ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->
w2n nib+64<=w2n addr ->w2n sponge_frontier<=w2n addr ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
aligned 3 addr ->w2n addr+24<=dimword 64 ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
caller_table_links s ->evaluate(function_body guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
account_snapshot s t bs tx.
Proof.
intros D start Out Site Tables Scan Bound Name BN BS Nib Sponge Cell Buf Key Arr Al Fit Addr U P Seen Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root _ s) Run)
as(vs & pc & ls & rt & a & mid & last & Args & Look & Account & Get & Next & Rest & Exit & Cl).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
set(extra:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)addr).
destruct(admission_account_snapshot input ctxt s0 k account_entry mid lower bs pl rows n bo arr tx log buf cell dir floor
extra nib addr a D (reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Out Site) Account)
Name ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
ltac:(intros b0 len [[_ Hi]|[-> ->]];split;lia) Cell Buf ltac:(lia) U P
Tables
(withdrawal_scan_catalog_frame s account_entry bs pl rows n bo arr tx log buf cell dir floor eq_refl Scan) (caller_table_links_frame s account_entry eq_refl Seen)
(allocated_sender_query _ addr Al Fit) eq_refl Get TimeMid)as(Layout & Catalog & Links & Snap).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(code_body,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
pose proof(eq_trans Exit(eq_trans Exit'(direct_return_frame _ _ _ _ Ret)))as Final.
refine(account_snapshot_frame s post t bs tx Final
(account_snapshot_trans s code_entry post bs tx
(account_snapshot_frame s mid code_entry bs tx eq_refl
(account_snapshot_trans s account_entry mid bs tx
(account_snapshot_frame s s account_entry bs tx eq_refl(account_snapshot_start s bs tx)) Snap)) _)).
exact(admission_get_code_snapshot input ctxt s0 k out code_entry post v bs pl rows n bo arr tx log buf cell dir floor addr
D Out (reached_trans _ _ _ _ _ _ Site CodeSite) Cell Buf Key Arr Layout (withdrawal_scan_catalog_frame mid code_entry bs pl rows n bo arr tx log buf cell dir floor eq_refl Catalog) CodeRun
(caller_table_links_frame mid code_entry eq_refl Links)).
Qed.

Theorem history_ext_snapshot input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out (function_body guestFn_ext_code_of)s ->
active_block_transaction_tables s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs<=floor ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n addr ->w2n sponge_frontier<=w2n addr ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
aligned 3 addr ->sourceBase<=w2n addr ->w2n addr+24<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
caller_table_links s ->evaluate(function_body guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
account_snapshot s t bs tx.
Proof.
intros D start Out Site Tables Scan Bound Name Nib Sponge Cell Buf Key Arr Al Lo Near Addr U P Seen Run Time.
exact(history_layout_ext_snapshot input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib
D Out Site (history_recipient_layout s bs pl rows n bo arr tx log buf addr Tables Lo Near)
Scan Bound Name ltac:(lia) ltac:(lia) Nib Sponge Cell Buf Key Arr Al ltac:(pose proof(w2n_lt bs);lia) Addr U P Seen Run Time).
Qed.
End Qz3559.

Module Qz355a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import Qzd65 Qz8b7 Qze40 Qz15c7 Qz1dde Qz15e6 Qzd66 Qz670 Qz159 Qz10e4.
Open Scope N_scope.

(* The delegated recipient is copied to a fresh buffer. Use its reservation
   in the message group to frame both sets of rows during code lookup. *)
Lemma history_owned_recipient {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first owns addr:
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
(exists b len,owns b len /\w2n b<=w2n addr /\w2n addr+24<=w2n b+len) ->
ordinary_mark_layout bs pl rows n bo arr tx log buf
(sender_regions(high_account_regions bs pl rows n bo arr tx log buf)addr)s.
Proof.
intros Cover Group (b & len & Own & L & R).
pose proof(message_group_block_rows s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first owns Cover Group)as G.
destruct(high_account_layout s bs pl rows n bo arr tx log buf G)as(_ & Size & Apart).
destruct Group as(h & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & T & _ & Rows & _ & Bounds).
destruct(Bounds b len Own)as(Lo & _ & Hi).
split;[exact G|split].
- intros hp H c k [Owned|[-> ->]];[exact(Size hp H c k Owned)|].
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-;lia.
- intros hp os fs H Bl Tr Gr q I c k x y [Owned|[-> ->]] Seg.
+ exact(Apart hp os fs H Bl Tr Gr q I c k x y Owned Seg).
+ assert(E:old=os).
{ refine(bound_instance_list_unique s h hp bs _ old os B Bl _ _);intros r J.
- exact(proj1(proj1 Rows r (in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl J)))))).
- exact(proj1(proj1 Gr r (in_or_app _ _ _ (or_introl J)))). }
assert(Fs:fresh=fs).
{ refine(bound_instance_list_unique s h hp tx _ fresh fs T Tr _ _);intros r J.
- exact(proj1(proj1 Rows r (in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror J)))))).
- exact(proj1(proj1 Gr r (in_or_app _ _ _ (or_intror J)))). }
subst os fs.
destruct(proj2(proj1 Rows q (in_or_app _ _ _ (or_introl I))) b len x y Own Seg)as[A|A];unfold segment_apart;lia.
Qed.
End Qz355a.

Module Qz355b.
Import HostMemory.
Import Qz3552 Qz3419 Qz11bd Qzc08 Qz31f8.
Import Qz30c9 Qz3559.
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
Import Qzd65 Qz22e9 Qz1c3 Qz8b7 Qz3 Qz1 Qze0b Qze2a Qzd62 Qz44f Qz23 Qz18 Qzdf7 Qz1099 Qz13a0 Qz2ac Qz5d5 Qz621 Qze1e Qz81 Qz8b8 Qz54 Qz3558 Qz355a Qze3 Qz5 Qz1e Qz9a6 Qz8f2 Qz13bd Qz22e7 Qz118e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(function_body guestFn_ext_code_of).

Definition target_step (sys s t:state 64 HostMemory.HostMemory) bs tx arr :=
account_snapshot s t bs tx /\
(account_snapshot sys s bs tx ->forall q,target_clear sys bs tx arr q ->owns_kept(instance_segments q)s t).

Lemma target_step_trans sys s u t bs tx arr:
target_step sys s u bs tx arr ->target_step sys u t bs tx arr ->target_step sys s t bs tx arr.
Proof.
intros (A & L)(B & R);split;[exact(account_snapshot_trans s u t bs tx A B)|].
intros Seed q Clear b len x Seg Cell.
exact(eq_trans(R (account_snapshot_trans sys s u bs tx Seed A) q Clear b len x Seg Cell)
(L Seed q Clear b len x Seg Cell)).
Qed.

Lemma target_step_frame sys s u t bs tx arr:
state_frame t=state_frame u ->target_step sys s u bs tx arr ->target_step sys s t bs tx arr.
Proof.
intros E (Snap & Carry);split;[exact(account_snapshot_frame s u t bs tx E Snap)|].
intros Seed q Clear b len x Seg Cell.
change(memory(state_frame t)x=memory s x);rewrite E;exact(Carry Seed q Clear b len x Seg Cell).
Qed.

Lemma target_step_earlier sys s t bs tx arr:
88<=w2n bs ->account_snapshot s t bs tx ->prior_segment_frame s t tx ->target_step sys s t bs tx arr.
Proof.
intros Low Snap Prior;split;[exact Snap|].
intros Seed q Clear b len x Seg Cell.
destruct(proj1 Clear b len Seg)as(L & Size & End).
exact(Prior b len x ltac:(lia) Size End Cell).
Qed.

Theorem history_delegated_links input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out body sys ->
reached body sys dispatch_body dispatch ->reached dispatch_body dispatch after_warming warmed ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(body,sys))) ->lower<=clock fin ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
let owns:=add_interval base key stop in
catalog_message_before bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)warmed ->
has_word warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->
w2n bs<=w2n key ->caller_table_links warmed ->evaluate(after_warming,warmed)=(None,fin) ->
exists post last,reached after_warming warmed delegated_result_tail post /\
evaluate(delegated_result_tail,post)=(None,last) /\state_frame fin=state_frame last /\clock fin=clock last /\
catalog_message_before bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)post /\
caller_table_links post /\target_step sys warmed post bs tx arr.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active At U P Time FinTime Cover owns Catalog Key Al Room Low Links Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active At)))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Mw.
pose proof(reached_root after_warming warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ Self Run)
as(vs & b & ls & sh & val & ef & last & Args & Look & Entry & Call & Shape & Resume & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(Query:query_owned owns key).
{ split;[pose proof(w2n_lt stop);lia|exact(allocated_message_query key stop base Al Room)]. }
assert(Cut:lower<=clock ef).
{ pose proof(reached_return_time _ _ _ _ Entry)as Cl;rewrite Run,Call in Cl;cbn[snd]in Cl;lia. }
lazymatch type of Call with evaluate(_,?st)=_=>set(ex:=st)in * end.
pose proof(catalog_message_before_at_frame bs pl rows n bo arr tx log buf cell directory msg fence first floor owns (w2n fence)
warmed ex eq_refl Catalog)as Before.
destruct(system_owned_catalog_ext_code_before input ctxt s0 k out sys dispatch ex ef key lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)
(fun b len Own=>or_introl(Cover b len Own)) Cell Buf KeyEarly ArrEnd Order D Out Sys Active
(reached_trans _ _ _ _ _ _ At Entry) Time Before Bound Front Query eq_refl U P Call Cut)
as(Done & _).
pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Active (reached_trans _ _ _ _ _ _ At Entry)))as Hit.
destruct(output_nibble_order input ctxt s0 k out ext ex D Out Hit)as(owner & nib & B & Nib & Above).
destruct Before as(Tables & Before).
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
rewrite Bs in B;injection B as <-.
assert(Area:exists b len,owns b len /\w2n b<=w2n key /\w2n key+24<=w2n b+len).
{ exists key,(w2n stop-w2n key);split;[right;auto|lia]. }
pose proof(history_owned_recipient ex bs pl rows n bo arr tx log buf msg fence first owns key
(fun b len Own=>or_introl(Cover b len Own)) Tables Area)as Layout.
pose proof(history_layout_ext_links input ctxt s0 k out ex ef key lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out Hit Layout (withdrawal_catalog_before_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before) Bound Nib Above Front
ltac:(lia) ltac:(lia) Cell Buf KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt stop);lia) eq_refl U P
(caller_table_links_frame warmed ex eq_refl Links) Call Cut)as Kept.
pose proof(history_layout_ext_snapshot input ctxt s0 k out ex ef key lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out Hit Layout (withdrawal_catalog_before_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before) Bound Nib Above Front
ltac:(lia) ltac:(lia) Cell Buf KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt stop);lia) eq_refl U P
(caller_table_links_frame warmed ex eq_refl Links) Call Cut)as Snap.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[reflexivity|]]]].
split;[|split].
3:{ split.
2:{ intros Seed q Clear.
exact(target_ext_code sys q input ctxt s0 k out ex ef key lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out Hit Layout (withdrawal_catalog_before_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before) Bound Nib Above Front
ltac:(lia) ltac:(lia) Cell Buf KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt stop);lia) eq_refl U P
Clear (account_snapshot_frame sys warmed ex bs tx eq_refl Seed)
(proj1(caller_table_links_frame warmed ex eq_refl Links bs tx Bs Ts)) Call Cut). }
exact(account_snapshot_frame warmed ef (set_var (strlit "dcode") val (set_locals (locals warmed) ef)) bs tx eq_refl
(account_snapshot_trans warmed ex ef bs tx
(account_snapshot_frame warmed warmed ex bs tx eq_refl(account_snapshot_start warmed bs tx)) Snap)). }
2:{ exact(caller_table_links_frame ef (set_var (strlit "dcode") val (set_locals (locals warmed) ef)) eq_refl Kept). }
exact(catalog_message_before_at_frame bs pl rows n bo arr tx log buf cell directory msg fence first floor owns (w2n fence)
ef (set_var (strlit "dcode") val (set_locals (locals warmed) ef)) eq_refl Done).
Qed.
End Qz355b.

Module Qz355c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.

Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1381 Qz1270.
Import Qz5 Qz18 Qz1010 Qz81 Qz31e Qz1 Qze97 Qzdcb Qzdcd Qzdca Qzd52 Qz4f Qz67 Qz414 Qz9d Qz7 Qz86 Qz16a Qzef Qz4f5 Qz55 Qz1382 Qzdd3 Qz11fb Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz137b Qz4a Qz49.
Import alignment.

Import Qz1321 Qz41a Qz41b Qz416 Qz378 Qz414 Qz44f.
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz4a Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1ba Qz1551 Qz11fb Qz1383 Qz1010 Qz40 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz11ab Qz2ac Qz1540 Qz1524 Qz1466.
Import Qz54.
Import Qz1321 Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d Qze99.
Import Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz145e Qz679 Qz6a3 Qze97.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzdcd Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79 Qz670.
Import Qz156f Qz154a.

Import Qz8c5 Qzc0c Qz184 Qzeed Qzef0 Qzdcb.
Import Qz1665 Qz156b Qz1569 Qz156c Qze9a Qz378.
Import Qz156e Qz1378 Qz153e Qzed5 Qz11b8.
Import Qze9f Qzeb3.
Import Qz1668.
Import Qz1669 Qz1667 Qzd60.
Import Qz166a.
Import Qz166b Qz1664 Qz1568 Qz1550.
Import Qz166c Qz1532 Qz1522 Qz155d Qz1556 Qz1566.
Import Qz166d Qz1671 Qz1672.
Import Qz1673 Qz1570 Qz1666 Qz66e.
Import Qz1674.
Import Qz16b8 Qz1675 Qz1677 Qz1533 Qz1531 Qz1663 Qz1382.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f Qze79 HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qzc14 Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz101f Qz16f6 Qz16f5 Qz16b4 Qz60c Qz4f5 Qze68 Qz479 Qz473 Qz18 Qz17a Qz1ba Qzd52 Qzddd Qz4f Qz100c Qze1 ProtectedGlobal Qz1386.
Import Qz1bff Qz1bfa Qz16fa Qz1bfe Qz16f9 Qz1bfb Qz1bfc Qz16f7 Qz1bfd Qz16f4 Qz150a Qze89.
Import Qz16b9 Qz16b6 Qz16b5 Qz167d Qz16f8 Qz154e.
Import Qz1c01.
Import Qz1c03 Qz1c02 Qz16fb Qz1c00 Qzea0 Qz150f Qz1c6 Qzfbb Qz17c Qz123d.
Import Qz1c04 Qz16fc Qz19a8 Qz1461.
Local Opaque guest_table guestAst evaluate.




Local Opaque arithmetic_reader arithmetic_read_only invariant_check ep_bodyof.






(* The key region of a pre-state read: aligned, below the heap, and apart from the bs+72 table. *)


(* A key region inside the low runtime prefix [88, bs+80) is apart from the bs+72 table. *)


(* htab_set on the bs+72 table keeps rollback_live and the linked slots. *)


Section RecordRead3.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qz8b7.builder_region)(msg fence first:word 64).
Let P3:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first /\linked_rows x bs tx msg.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
(* record_pre_state_read(addr) keeps P3, given that the address key region is aligned, below the heap and apart from the bs+72 table. *)


End RecordRead3.
End Qz355c.

Module Qz355d.
Import panProps.
Import Qz3b7 Qzd4 Qz31b.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qz8be Qzac8 Qz13a8 Qz8bc Qz8db Qz5bd Qz8e8 Qz8e9 Qzab6 Qz44f Qz54 Qz1051 Qzf7 Qzdf7 Qz8f2 Qz17c Qz1 Qz1e Qz18 Qz5 Qz3 Qze1 Qz81 Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst system_fork_return.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

Import SourceSemantics.
Import Qz8dc Qz8cc Qz4a8 Qz4f9 Qz5d5 Qz330 Qzce6 Qz23 Qz450.
Lemma system_target_aligned {F}(start owner:state 64 F)cell:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start body owner ->has_word owner(strlit "target")cell ->aligned 3 cell.
Proof.
intros M Base Owned Target.
destruct(system_target_origin start owner cell (proj1 M) Owned Target)as(name & Member & Bind).
destruct(system_fork_frame_with_prefix start owner (proj1 M) Owned)
as(entry & final & ret & last & At & Run & Frame & OwnerPath & Code & Prefix).
destruct(returned_fork_target_order start entry final name ret Member M Base At Run)
as(ptr & nib & Name & Nib & Al & Nlo & Sp).
assert(Key:keeps_key name after_fork_routine post_fork=true).
{ destruct sys_heap_checks as(_ & _ & _ & _ & Keys);exact((proj1(forallb_forall _ _))Keys name Member). }
assert(OwnerKey:FLOOKUP(globals last)name=FLOOKUP(globals owner)name).
{ pose proof((proj1(forallb_forall _ _))verify_system_target_allocations name Member)as Check.
unfold verify_target_init in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_ & _) & Closed) & _) & _) & _) & _).
symmetry;exact(proj2(reached_keeps_key _ _ Closed _ _ _ _ Code Key OwnerPath)). }
assert(GlobalEq:globals last=globals final)by exact(f_equal (@globals 64 F) Frame).
rewrite <-GlobalEq,OwnerKey,Bind in Name;injection Name as <-.
exact Al.
Qed.




Import Qz355c Qz167d.
End Qz355d.

Module Qz355e.
Import Qz670.
Import Qz31f6 Qz30c9.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qzd64 Qz1194 Qzd65 Qz22e9 Qz2fce Qz107e Qz8b7 Qzd4 Qze11 Qz1 Qze0b Qze2a Qzd62 Qze23 Qz4a Qzde Qz7ca Qz184 Qz18 Qz2ac Qz3d2 Qze01 Qz81 Qz54 Qz31f8 Qzd66 Qzdc9 Qze3 Qz13be Qz159 Qz1c7 Qz22e7 Qz118e.
Open Scope N_scope.
Local Opaque evaluate.

Theorem history_copy_links {F}(s t:state 64 F)rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->has_word s(strlit "msg")msg ->frame_record child ->message_warm_handle s child msg ->
active_block_transaction_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->leaf_table_slot s msg 152 first ->
message_tables_owning s bs tx msg fence first owns ->caller_table_links s ->
evaluate(after_dispatch_recipient_code,s)=(preparation_outcome false rv,t) ->
exists gate ended,
reached after_dispatch_recipient_code s delegation_guard_tail gate /\state_frame t=state_frame ended /\
evaluate(delegation_guard_tail,gate)=(preparation_outcome false rv,ended) /\
((delegation_exit gate ended gate false rv /\message_tables_owning gate bs tx msg fence first owns /\
withdrawal_catalog_before gate bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\caller_table_links gate /\account_snapshot s gate bs tx /\prior_segment_frame s gate tx)
\/ exists end_arm key stop warmed fin,
reached delegation_guard_tail gate after_warming warmed /\
evaluate(after_warming,warmed)=(None,fin) /\state_frame end_arm=state_frame fin /\
has_word warmed(strlit "daddr")key /\aligned 3 key /\w2n bs<=w2n key /\w2n key+24<=w2n stop /\
message_tables_owning warmed bs tx msg fence first(add_interval owns key stop) /\
withdrawal_catalog_before warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
caller_table_links warmed /\account_snapshot s warmed bs tx /\prior_segment_frame s warmed tx /\delegation_exit gate ended end_arm false rv).
Proof.
intros Cover M Msg Fr Handle G C First Warm Links Run.
destruct(returning_delegation_guard _ _ _ _ msg rv (proj1 M) (reached_root _ s) Msg Run)
as(gate & ended & Here & Name & Frame & Eval & Exit).
pose proof(caller_table_links_frame s gate Frame Links)as Live.
pose proof(path_mapped _ _ _ _ M Here)as Mg.
assert(Gate:active_block_transaction_tables gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ change(active_block_transaction_tables(state_frame gate)bs pl rows n bo arr tx log(BuilderKeyBuffer buf));now rewrite Frame. }
pose proof(withdrawal_catalog_before_same_frame s gate bs pl rows n bo arr tx log buf cell directory floor
(w2n fence) Frame C)as Catalog.
assert(FirstGate:leaf_table_slot gate msg 152 first).
{ change(leaf_table_slot(state_frame gate)msg 152 first);now rewrite Frame. }
assert(HandleGate:message_warm_handle gate child msg).
{ change(message_warm_handle(state_frame gate)child msg);now rewrite Frame. }
assert(WarmGate:message_tables_owning gate bs tx msg fence first owns)
by(change(message_tables_owning(state_frame gate)bs tx msg fence first owns);rewrite Frame;exact Warm).
exists gate,ended;split;[exact Here|split;[exact Exit|split;[exact Eval|]]].
destruct(finished_delegated_buffer gate ended false rv bs tx msg fence first owns Mg WarmGate Eval)
as[(_ & Skip)|(end_arm & hp & stop & copied & last & At & Tail & End & Key & (Al & Room & Ptr & Gl & Keep) & New & Back)].
{ left;refine(conj Skip(conj WarmGate(conj Catalog (conj Live(conj(account_snapshot_frame s s gate bs tx Frame(account_snapshot_start s bs tx)) _))))).
intros b len x _ _ _ _;change(memory(state_frame gate)x=memory s x);now rewrite Frame. }
right.
pose proof New as(h & old & fresh & warm & Ptr0 & Aa & Hi & _).
assert(Top:heap_ptr_at copied stop)by(unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
unfold heap_ptr_at in Ptr0;rewrite Top in Ptr0;injection Ptr0 as <-.
pose proof(reached_domain _ _ _ _ At)as Domain.
pose proof(Qz7ca.reached_byte_order _ _ _ _ At)as Byte.
assert(Keys:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals copied)k=FLOOKUP(globals gate)k).
{ intros k In;destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct(active_catalog_older_frame_before gate copied hp stop bs pl rows n bo arr tx log buf cell directory floor (w2n fence) Mg Gate Catalog
Ptr Top Aa ltac:(lia) Domain Byte (fun a _ H=>Keep a(or_introl H)) Keys)as(Gc & Cc).
assert(FirstCopied:leaf_table_slot copied msg 152 first).
{ destruct FirstGate as [D V];split;[now rewrite Domain|].
unfold gas_cell;rewrite Keep;[exact V|left].
pose proof WarmGate as(h0 & os & fs & ws & H & _ & _ & _ & _ & _ & Fit & End0 & _).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
pose proof(copied_warm_handle gate copied child bs tx msg fence first owns hp stop
Fr WarmGate HandleGate (conj Ptr(conj Gl Keep)))as WarmHandle.
assert(Low:w2n bs<=w2n hp).
{ pose proof Gate as(h0 & os & fs & H & _ & _ & A & B & _);unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-;lia. }
assert(Linked:caller_table_links copied).
{ refine(older_caller_links gate copied bs pl rows n bo arr tx log (BuilderKeyBuffer buf) Gate Gc hp stop Ptr Top ltac:(lia) Domain Byte _ Live).
intros x a X _ L;unfold heap_ptr_at in X;rewrite Ptr in X;injection X as <-;exact(Keep a(or_introl L)). }
destruct WarmHandle as(tab & Ev & WarmCell & MsgCell).
rewrite(proj2 FirstCopied)in MsgCell;injection MsgCell as <-.
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
assert(Slot:leaf_table_slot copied child 168 first).
{ split;[exact(scalar_frame_access copied child 168 Mc Fr ltac:(lia) eq_refl)|exact WarmCell]. }
destruct(history_warming_links copied last child hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first (add_interval owns hp stop) (fun b len Own=>or_introl(Cover b len Own))
Mc Fr Key Ev Slot FirstCopied New Cc ltac:(pose proof(w2n_lt stop);lia)
(allocated_message_query hp stop owns Al Room) Linked Tail)
as(warmed & fin & Site & Finish & Last & Addr & Tables & Before & Good & Snap & Hold).
assert(Pre:account_snapshot s copied bs tx).
{ refine(account_snapshot_trans s gate copied bs tx
(account_snapshot_frame s s gate bs tx Frame(account_snapshot_start s bs tx)) _).
refine(active_account_rows gate copied bs pl rows n bo arr tx log (BuilderKeyBuffer buf) hp Gate Ptr _
Domain Byte (fun a _ E=>Keep a(or_introl E))).
destruct Gate as(h0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
exact(proj1(Bounds bs 80 (or_introl(or_introl(conj eq_refl eq_refl))))). }
assert(Held:prior_segment_frame s warmed tx).
{ intros b len x L Size Fit0 Cell.
pose proof Gate as(h0 & os & fs & H & _ & _ & A & B & _);unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
assert(XEnd:w2n x+8<=w2n hp)by(unfold contained_word in Cell;lia). refine(eq_trans(Hold b len x L Size Fit0 Cell)(eq_trans(Keep x(or_introl XEnd)) _)).
change(memory(state_frame gate)x=memory s x);now rewrite Frame. }
exists end_arm,hp,stop,warmed,fin.
exact(conj(reached_trans _ _ _ _ _ _ At Site)(conj Finish(conj(eq_trans End Last)
(conj Addr(conj Al(conj Low(conj Room(conj Tables(conj Before(conj Good (conj(account_snapshot_trans s copied warmed bs tx Pre Snap)(conj Held Back)))))))))))).
Qed.
End Qz355e.

Module Qz355f.
Import panLang.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz6aa Qzd4 Qz4a Qzed2 Qzd66 Qz5 Qzc08 Qz6a5 Qz159 Qzc06 Qz129f Qzd60 Qz8c5 Qzeed Qzebc Qz10e4 Qz22e7.
Open Scope N_scope.

Import lemmas.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Import SourceSemantics Parameters.
Local Opaque evaluate guest_table.
Lemma history_outside_links {F}(s t:state 64 F)bs tx msg fence first owns:
message_tables_owning s bs tx msg fence first owns ->
message_tables_owning t bs tx msg fence first owns ->
owns fence(w2n first-w2n fence) ->
FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a<scratchStart ->w2n a+8<=w2n msg \/w2n msg+176<=w2n a ->memory t a=memory s a) ->
caller_table_links s ->caller_table_links t.
Proof.
intros (hp & old & fresh & warm & H & Al & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BG & TG & _) Area Same Dom Byte Keep Links b u B U.
change(w2n hp<=scratchStart)in Max.
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite Same).
pose proof H as Ptr;unfold heap_ptr_at in Ptr.
rewrite BG in B;injection B as <-;rewrite TG in U;injection U as <-.
destruct(Links bs tx Bs Ts)as(Order & Fields & hb & q & Pb & Sb & Rb & Wb).
assert(Row:forall base spec r,
(base=tx /\List.In spec tx_rows \/base=bs /\spec=account_index_table) ->
gas_cell s base(record_offset spec)=Word(table_address r) ->truncate_row s hp r ->
truncate_row t hp r).
{ intros base spec r Kind Slot Tr.
assert(Member:exists item,List.In item(old++fresh) /\
gas_cell s base(record_offset spec)=Word(table_address item)).
{ destruct Kind as[[-> I]|[-> ->]].
- destruct(row_binding_member s tx _ _ spec Tx I)as(pre & item & post & Eq & (_ & Sl) & _).
exists item;split;[apply in_or_app;right;rewrite Eq;apply in_elt|exact Sl].
- assert(I:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ _ Block I)as(pre & item & post & Eq & (_ & Sl) & _).
exists item;split;[apply in_or_app;left;rewrite Eq;apply in_elt|exact Sl]. }
destruct Member as(item & I & Cell).
destruct(proj1 Gr item (in_or_app _ _ _ (or_introl I)))as(Ready & Apart).
assert(Eq:item=r)by(apply(reusable_address_unique s hp hp item r (fresh_instance_is_reusable s hp item Ready)(proj1 Tr));congruence).
subst item;apply(truncate_row_segments s t hp r Tr Dom Byte).
intros x len a Seg (Lo & Hi).
destruct Ready as(Base & Width & Stride & Contents).
pose proof(table_contents_segments _ _ _ _ _ _ Contents Base Stride x len Seg)as(_ & _ & Cap).
destruct(Apart fence (w2n first-w2n fence) x len Area Seg);apply Keep;lia. }
assert(Cells:forall spec,List.In spec tx_rows ->
gas_cell t tx(record_offset spec)=gas_cell s tx(record_offset spec)).
{ intros spec I;pose proof(transaction_field_fits spec I).
unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split;[exact(transaction_field_floor_frame s t tx Order Cells)|split].
- intros spec I;destruct(Fields spec I)as(hr & r & Pr & Sr & Tr).
unfold heap_ptr_at in Pr;rewrite Ptr in Pr;injection Pr as <-.
exists hp,r;split;[exact Stop|split;[now rewrite Cells|exact(Row tx spec r (or_introl(conj eq_refl I))Sr Tr)]].
- unfold heap_ptr_at in Pb;rewrite Ptr in Pb;injection Pb as <-.
exists hp,q;split;[exact Stop|split].
+ destruct Sb as(D & Val);split;[now rewrite Dom|unfold gas_cell;rewrite Keep;[exact Val| |]].
all:rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ exact(conj(Row bs account_index_table q (or_intror(conj eq_refl eq_refl))(proj2 Sb)Rb) Wb).
Qed.
End Qz355f.

Module Qz3560.
Import Qz31f8.
Import Qz30c9 Qz30ca Qz4a Qze99 Qz10e4 Qz670.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzd65 Qz8b7 Qz13c8 Qzd4 Qz4e8 Qz2b5 Qze27 Qze09 Qze51 Qz4a Qzde Qz18 Qz5d5 Qz621 Qze1 Qze1e Qz81 Qz355f Qzd66 Qz5 Qz1e Qz22e7 Qz118e.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Section DispatchCatalog.
Context {F} (en:state 64 F) (child msg bs pl rows n bo arr tx log buf cell directory:word 64) (floor:N) (fence first:word 64).
Context (owns:word 64->N->Prop).
Hypothesis Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis M:mapped en.
Hypothesis Ev:FLOOKUP(globals en)(strlit "ev")=Some(ValWord child).
Hypothesis Cells:handler_frame_cells child.
Hypothesis Fr:frame_record child.
Hypothesis Link:gas_cell en child 112=Word msg.

Local Lemma dispatch_link_frame (s t:state 64 F) p res depth:
call_global_check (strlit "heap_ptr")(preserves_key (strlit "heap_ptr") depth)p=true ->
reached dispatch_body en p s ->
message_tables_owning s bs tx msg fence first owns ->
message_tables_owning t bs tx msg fence first owns ->
evaluate(p,s)=(res,t) ->
(forall a,w2n a<scratchStart ->(forall i,i<=168 ->a<>(msg+n2w i)%w) ->
(forall i,i<=192 ->a<>(child+n2w i)%w) ->memory t a=memory s a) ->
caller_table_links s ->caller_table_links t /\account_snapshot s t bs tx /\prior_segment_frame s t tx.
Proof.
intros Check At G New Run Keep.
pose proof G as(hp & old & fresh & warm & Ptr & A & Hi & _ & _ & _ & MsgEnd & End & _).
pose proof(full_globals_sound (strlit "heap_ptr") _ (preserves_key_sound (strlit "heap_ptr") depth) p Check s t _
(path_code _ _ (proj1 M) _ _ At) Run)as EqHeap.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
intro Links.
assert(OutsideWords:forall a,w2n a<scratchStart ->w2n a+8<=w2n msg \/w2n msg+176<=w2n a ->memory t a=memory s a).
{ intros a Old Outside.
apply Keep;[exact Old| |].
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia.
}
split.
- exact(history_outside_links s t bs tx msg fence first owns G New (Cover _ _ (or_intror(conj eq_refl eq_refl))) EqHeap Domain Byte OutsideWords Links).
- split.
2:{ intros b len x L Size Fit Cell.
pose proof G as(h & os & fs & ws & _ & _ & Max & BT & TF & FM & MF & FH & _).
change(w2n h<=scratchStart)in Max;unfold contained_word in Cell;apply OutsideWords;lia. }
pose proof G as(h & os & fs & ws & _ & _ & Max & BT & TF & FM & MF & FH & _ & _ & Bl & _ & _ & Gr & _).
change(w2n h<=scratchStart)in Max.
refine(kept_account_snapshot s t bs tx h os Domain Byte Bl _ _).
+ intros i J;unfold gas_cell;apply OutsideWords;rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia.
+ intros r I;assert(A0:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;auto).
destruct(proj1 Gr r A0)as(R & Away).
pose proof(fresh_instance_is_reusable s h r R)as Ready.
split;[exact Ready|].
intros b len x Seg Cell.
destruct Ready as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s h _ _ _ _ Rep Base Str b len Seg)as(_ & _ & End0).
destruct(Away fence (w2n first-w2n fence)b len (Cover _ _ (or_intror(conj eq_refl eq_refl))) Seg);
unfold contained_word in Cell;apply OutsideWords;lia.
Qed.
Theorem history_result_links (s t:state 64 F):
reached dispatch_body en delegated_result_tail s ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(delegated_result_tail,s)=(None,t) ->
caller_table_links s ->message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\caller_table_links t /\account_snapshot s t bs tx /\prior_segment_frame s t tx.
Proof.
intros At G Bound Run Links.
destruct(delegated_result_catalog_before en child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
Cover M Ev Cells Fr Link s t At G Bound Run)as(New & C).
split;[exact New|split;[exact C|]].
refine(dispatch_link_frame s t delegated_result_tail _ 0 ltac:(vm_compute;reflexivity) At G New Run _ Links).
intros a Below Outside Above;refine(delegated_result_away en child msg a (memory s a) M Ev Cells Link _ Above s _ t At eq_refl Run Logic.I).
intros i [<-|[<-|[<-|[<-|[]]]]];apply Outside;lia.
Qed.

Theorem history_final_links (start s t:state 64 F) lower rv:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start dispatch_body en ->
reached dispatch_body en after_delegation_test s ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(after_delegation_test,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
caller_table_links s ->message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\caller_table_links t /\account_snapshot s t bs tx /\prior_segment_frame s t tx.
Proof.
intros Mapped Base Un Saved AtDispatch At G Bound Run Time Links.
destruct(final_dispatch_catalog_before en child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
Cover M Ev Cells Fr Link start s t lower rv Mapped Base Un Saved AtDispatch At G Bound Run Time)as(New & C).
split;[exact New|split;[exact C|]].
refine(dispatch_link_frame s t after_delegation_test _ 6 ltac:(vm_compute;reflexivity) At G New Run _ Links).
intros a Low Outside _.
exact(final_dispatch_heap_word start en s t lower child msg rv a
Mapped Base Un Saved AtDispatch Ev Cells Fr Link At Low
(Outside 112 ltac:(lia)) (Outside 120 ltac:(lia)) Run Time).
Qed.
End DispatchCatalog.
End Qz3560.

Module Qz3561.
Import Qz30c9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd64 Qzd65 Qz22e9 Qz1c3 Qz8b7 Qzd4 Qz3 Qz4e8 Qze11 Qz1 Qze09 Qz450 Qzd62 Qz44f Qzde Qz23 Qz184 Qz18 Qzdf7 Qz2ac Qz5d5 Qz3d2 Qze01 Qz621 Qze25 Qz81 Qz8b8 Qz54 Qz355e Qz355b Qz3560 Qzd66 Qze3 Qz5 Qz1e Qz8f2 Qz13be Qz22e7 Qz118e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

Theorem history_suffix_links input ctxt s0 k out sys dispatch ended post resumed lower rv
child msg bs pl rows n bo arr tx log buf cell directory floor fence first base:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out body sys ->
reached body sys dispatch_body dispatch ->reached dispatch_body dispatch after_dispatch_recipient_code post ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(body,sys))) ->lower<=clock ended ->
frame_record child ->FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) ->
gas_cell dispatch child 112=Word msg ->
evaluate(dispatch_body,dispatch)=(Some(panSem.Return rv),ended) ->state_frame ended=state_frame resumed ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
has_word post(strlit "msg")msg ->message_warm_handle post child msg ->
active_block_transaction_tables post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_catalog_before post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
leaf_table_slot post msg 152 first ->message_tables_owning post bs tx msg fence first base ->caller_table_links post ->
evaluate(after_dispatch_recipient_code,post)=(preparation_outcome false rv,resumed) ->
caller_table_links ended /\target_step sys post ended bs tx arr.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active Post U P SysTime Time Fr Ev Link Run Return CoverBase Name Handle Group BoundPost First TablesPost Live TailPost.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys Active))as Dispatch.
pose proof(path_mapped _ _ _ _ M Dispatch)as Md.
assert(Cells:handler_frame_cells child).
{ apply constructor_cells;rewrite <-(proj2 Md);apply(scalar_frame_access dispatch child _ Md Fr);[lia|reflexivity|lia|reflexivity]. }
destruct(history_copy_links post resumed rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor base
CoverBase (path_mapped _ _ _ _ Md Post) Name Fr Handle Group BoundPost First TablesPost Live TailPost)
as(gate & last & Gate & Exit & Guard & Cases).
pose proof(reached_trans _ _ _ _ _ _ Post Gate)as AtGate.
assert(LastTime:lower<=clock last).
{ pose proof(reached_return_time _ _ _ _ AtGate)as Cl;rewrite Run,Guard in Cl;cbn[snd]in Cl;lia. }
assert(BsLow:88<=w2n bs)by(change(2701132496<=w2n bs)in Front;lia).
assert(Observe:forall s,reached dispatch_body dispatch after_delegation_test s ->
message_tables_owning s bs tx msg fence first base ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(after_delegation_test,s)=(Some(panSem.Return rv),last) ->
caller_table_links s ->target_step sys post s bs tx arr ->caller_table_links ended /\target_step sys post ended bs tx arr).
{ intros s At Tables Catalog Final Links Snap.
destruct(history_final_links dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first base
CoverBase Md Ev Cells Fr Link start s last lower rv M Base U P Dispatch At Tables Catalog Final LastTime Links)
as(_ & _ & Kept & Step & Saved).
split;[|exact(target_step_frame sys post last ended bs tx arr (eq_trans Return Exit)(target_step_trans sys post s last bs tx arr Snap (target_step_earlier sys s last bs tx arr BsLow Step Saved)))].
exact(caller_table_links_frame last ended (eq_trans Return Exit) Kept). }
destruct Cases as[((At & Eval) & WarmGate & Catalog & L & SkipSnap & SkipKeep)|
(end_arm & key & stop & warmed & fin & Warmed & WarmRun & ArmFrame & Address & Al & Low & Room & WarmTables & Before & Good & WarmSnap & WarmKeep & AfterArm & Eval)].
- exact(Observe gate (reached_trans _ _ _ _ _ _ AtGate At) WarmGate Catalog Eval L (target_step_earlier sys post gate bs tx arr BsLow SkipSnap SkipKeep)).
- pose proof(reached_trans _ _ _ _ _ _ AtGate Warmed)as AtWarm.
assert(FinTime:lower<=clock fin).
{ pose proof(reached_return_time _ _ _ _ AtWarm)as Cl;rewrite Run,WarmRun in Cl;cbn[snd]in Cl;lia. }
destruct(history_delegated_links input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base Cell Buf KeyEarly ArrEnd Bound Front Order D Out Sys
Active AtWarm U P SysTime FinTime CoverBase (conj WarmTables Before) Address Al Room Low Good WarmRun)
as(done_ & tail & At & Tail & TailFrame & _ & (Tables & Code) & Links & ExtSnap).
pose proof(reached_trans _ _ _ _ _ _ AtWarm At)as AtTail.
set(owns:=add_interval base key stop)in *.
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
destruct(history_result_links dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
(fun b len Own=>or_introl(CoverBase b len Own)) Md Ev Cells Fr Link done_ tail AtTail Tables Code Tail Links)as(AfterTables & AfterCatalog & Held & ResultSnap & ResultKeep).
pose proof(eq_trans ArmFrame TailFrame)as Frame.
assert(EndSnap:target_step sys post end_arm bs tx arr).
{ exact(target_step_frame sys post tail end_arm bs tx arr Frame
(target_step_trans sys post warmed tail bs tx arr (target_step_earlier sys post warmed bs tx arr BsLow WarmSnap WarmKeep)
(target_step_trans sys warmed done_ tail bs tx arr ExtSnap
(target_step_earlier sys done_ tail bs tx arr BsLow ResultSnap ResultKeep)))). }
apply(Observe end_arm (reached_trans _ _ _ _ _ _ AtGate AfterArm));[| |exact Eval|exact(caller_table_links_frame tail end_arm Frame Held)|exact EndSnap].
+ change(message_tables_owning(state_frame end_arm)bs tx msg fence first base);rewrite Frame.
exact(narrow_message_tables tail bs tx msg fence first owns base Cover AfterTables).
+ exact(withdrawal_catalog_before_same_frame tail end_arm bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame AfterCatalog).
Qed.
End Qz3561.

Module Qz3562.
Import Qz355b Qz3552 Qz3558.
Import Qz30c9 Qz3559.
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
Import Qzd65 Qz22e9 Qz662 Qz1c3 Qzdfe Qz8b7 Qzd4 Qz3 Qz17c Qze11 Qz1 Qze31 Qze05 Qz870 Qz3e4 Qze18 Qz44f Qz4a Qzde Qze77 Qz23 Qz184 Qz18 Qze40 Qzdf7 Qz8e9 Qz1099 Qz2ac Qz5d5 Qz3d2 Qze01 Qz621 Qz81 Qz8b8 Qz54 Qz3558 Qz3561 Qzd66 Qze3 Qz5 Qz670 Qzd0e Qz1e Qz8f2 Qz13be Qz13bd Qzd60 Qz1c7 Qz22e7 Qz118e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation ext := (function_body guestFn_ext_code_of).
Theorem history_dispatch_links input ctxt s0 k out sys s t rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out dispatch_body s ->
reached output_init out (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body s ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
frame_record child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->gas_cell s child 112=Word msg ->
system_recipient_inputs s msg bs ->message_warm_handle s child msg ->dispatch_order s(child+n2w 168)%w ->
storage_key_order bs tx ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->leaf_table_slot s msg 152 first ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(dispatch_body,s)=(preparation_outcome false rv,t) ->lower<=clock t ->
(forall ptr,gas_cell s msg 24=Word ptr ->aligned 3 ptr /\w2n sponge_frontier<=w2n ptr /\
forall nib,FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n ptr) ->
caller_table_links s ->caller_table_links t /\target_step sys s t bs tx arr.
Proof.
intros D start Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Time Geometry Live.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
assert(Slot:leaf_table_slot s child 112 msg)by(split;[apply(scalar_frame_access s child 112 Ms Fr);[lia|reflexivity]|exact Link]).
destruct(finished_system_recipient_site false _ _ s t child msg rv (reached_root _ _) (proj1 Ms)
Ev Slot (system_recipient_dispatch_inputs s msg bs Inputs) Run)
as(call & end_ & target & Here & Same & Key & Match & Msg & Exit & R).
pose proof Inputs as(ptr & Lo & Hi & Word & _);rewrite Word in Match;injection Match as <-.
pose proof(path_mapped _ _ _ _ Ms Here)as Mc.
assert(Fn:FLOOKUP(code call)(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(rewrite(proj1 Mc);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")]
after_dispatch_recipient_code,call)=(preparation_outcome false rv,end_))in R.
destruct(unary_finished_with_continuation false dispatch_body s call end_ _ _ _ _ _ _ _ ptr rv
(proj1 Mc) (no_dispatch_nonfee_error (strlit "ext_code_of") eq_refl) Here Fn Key R)
as(ent & ef & val & post & last & Visit & Addr & En & Call & Next & Tail & Frame & End & Code & Names).
assert(Cut:lower<=clock ef).
{ pose proof(reached_return_time _ _ _ _ Visit)as H;rewrite Run,Call in H;cbn[snd]in H;lia. }
assert(Message:has_word post(strlit "msg")msg)by(unfold has_word;rewrite Names;[exact Msg|discriminate]).
assert(Operand:message_tables_owning ent bs tx msg fence first owns).
{ change(message_tables_owning(state_frame ent)bs tx msg fence first owns);rewrite En,Same;exact Warm. }
pose proof Warm as(hp & old & fresh & warm & _ & _ & _ & BsFit & _).
assert(Before:withdrawal_catalog_before ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ exact(withdrawal_catalog_before_same_frame s ent bs pl rows n bo arr tx log buf cell directory floor (w2n fence)
(eq_trans En Same) C). }
destruct(Geometry ptr Word)as(Al & Sp & Low).
destruct(output_nibble_order input ctxt s0 k out dispatch_body s D Out Site)as(owner & nib & B & Nib & Above).
assert(NibE:FLOOKUP(globals ent)nibble_key=Some(ValWord nib)).
{ change(FLOOKUP(globals(state_frame ent))nibble_key=Some(ValWord nib));rewrite En,Same;exact Nib. }
pose proof(history_ext_links input ctxt s0 k out ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out (reached_trans _ _ _ _ _ _ Site Visit)
(message_group_block_rows ent bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first owns Cover Operand)
(withdrawal_catalog_before_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before) Base NibE (Low nib Nib) Sp CellFit BufFit KeyEarly ArrEnd
Al Lo Hi Addr U P (caller_table_links_frame s ent (eq_trans En Same) Live) Call Cut)as Held.
pose proof(history_ext_snapshot input ctxt s0 k out ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out (reached_trans _ _ _ _ _ _ Site Visit)
(message_group_block_rows ent bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first owns Cover Operand)
(withdrawal_catalog_before_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before) Base NibE (Low nib Nib) Sp CellFit BufFit KeyEarly ArrEnd
Al Lo Hi Addr U P (caller_table_links_frame s ent (eq_trans En Same) Live) Call Cut)as ReadSnap.
assert(Query:forall a,query_words ptr 20 a ->exists b len,owns b len /\contained_word b len a).
{ intros a A;destruct(preblock_query_covered bs pl rows n log bo arr (BuilderKeyBuffer buf)tx ptr 20
ltac:(unfold sourceBase in Lo;lia) ltac:(lia) ltac:(pose proof(w2n_lt tx);lia) a A)as(b & len & Region & W).
exists b,len;exact(conj(Cover b len(or_introl Region))W). }
assert(CopyFit:w2n ptr+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(system_owned_catalog_ext_code_before input ctxt s0 k out sys s ent ef ptr lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns (w2n fence)
Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime
(conj Operand Before) Base Front (conj CopyFit Query) Addr U P Call Cut)
as((WarmEnd & Catalog) & Keep).
assert(FinalTables:message_tables_owning post bs tx msg fence first owns).
{ change(message_tables_owning(state_frame post)bs tx msg fence first owns);now rewrite Frame. }
enough(Suffix:caller_table_links t /\target_step sys post t bs tx arr).
{ split;[exact(proj1 Suffix)|].
refine(target_step_trans sys s post t bs tx arr _ (proj2 Suffix)).
refine(target_step_frame sys s ef post bs tx arr Frame _).
split.
- exact(account_snapshot_trans s ent ef bs tx
(account_snapshot_frame s s ent bs tx (eq_trans En Same)(account_snapshot_start s bs tx)) ReadSnap).
- intros Seed q Clear b len x Seg Cell.
pose proof Operand as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BsE & TsE & _).
pose proof(target_ext_code sys q input ctxt s0 k out ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out (reached_trans _ _ _ _ _ _ Site Visit)
(history_recipient_layout ent bs pl rows n bo arr tx log buf ptr
(message_group_block_rows ent bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first owns Cover Operand) Lo Hi)
(withdrawal_catalog_before_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before) Base NibE ltac:(pose proof(Low nib Nib);lia) Front
(Low nib Nib) Sp CellFit BufFit KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt bs);lia) Addr U P Clear
(account_snapshot_frame sys s ent bs tx (eq_trans En Same) Seed)
(proj1(caller_table_links_frame s ent (eq_trans En Same) Live bs tx BsE TsE)) Call Cut b len x Seg Cell)as Hold.
rewrite Hold;change(memory(state_frame ent)x=memory s x);now rewrite En,Same. }
refine(history_suffix_links input ctxt s0 k out sys s t post last lower rv child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
CellFit BufFit KeyEarly ArrEnd Base Front Order D Out Sys Dispatch Next U P SystemTime Time Fr Ev Link Run
ltac:(now rewrite Exit) Cover Message _
(message_group_block_rows post bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first owns Cover FinalTables)
(withdrawal_catalog_before_same_frame ef post bs pl rows n bo arr tx log buf cell directory floor (w2n fence) Frame Catalog)
_ FinalTables (caller_table_links_frame ef post Frame Held) Tail).
all: assert(Observed:forall a,dispatch_recipient_word s msg a ->memory post a=memory s a)
by(intros a A;change(memory(state_frame post)a=memory s a);rewrite Frame;change(memory ef a=memory s a);
rewrite(Keep a A);change(memory(state_frame ent)a=memory s a);now rewrite En,Same).
2:{ destruct First as[Domain Value];split.
- now rewrite(reached_domain _ _ _ _ Next).
- unfold gas_cell in *;rewrite Observed;[exact Value|left;unfold contained_word].
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia. }
destruct Handle as(tab & _ & WarmChild & WarmMessage).
exists tab;split.
+ rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ s _ _ (proj1 Ms) dispatch_keeps_ev Next));exact Ev.
+ split;unfold gas_cell in *;rewrite Observed;try assumption.
* right;split;[|exact SlotOrder].
destruct(frame_record_room child Fr)as(High & FrameLow);change scratchEnd with 2965299200 in High.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* left;unfold contained_word.
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia.
Qed.
End Qz3562.

Module Qz3563.
Import Qz355b Qz3419 Qz11bd.
Import Qz30c9 Qz30be Qz30bf Qze98 Qzc08 Qz159.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd65 Qz22e9 Qz2fd0 Qzcb8 Qz1c3 Qz8b7 Qzd4 Qz3 Qz1 Qz1393 Qz450 Qzd62 Qz4a Qze77 Qz23 Qzcc2 Qz355d Qz7ca Qze47 Qz18 Qz1da Qze44 Qz2ac Qz5d5 Qz621 Qz13b4 Qze1 Qz26ea Qz81 Qz8b8 Qz1429 Qz54 Qz55 Qz1050 Qz354d Qz3562 Qz3b4 Qze3 Qz5 Qzd0e Qz1e Qz1f4c Qz1401 Qz13b5 Qz354c Qz1c7 Qz13d3 Qz22e7.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Lemma unchanged_account_snapshot {F}(x y:state 64 F)bs tx:
memory y=memory x ->memaddrs y=memaddrs x ->be y=be x ->account_snapshot x y bs tx.
Proof.
intros Mem D B;split.
- intros spec I z h br R Name Keep;split;[unfold gas_cell in *;now rewrite Mem|].
intros b len a Seg Cell;rewrite Mem;exact(Keep b len a Seg Cell).
- intros X Prev hp r (Base & Width & Wide & Live) Slot b len Seg Early.
refine(Prev hp r (conj Base(conj Width(conj Wide _))) _ b len Seg Early).
+ refine(reusable_contents_frame y x hp hp _ _ _ (table_lanes r) _ Live (N.le_refl _) Width eq_refl (eq_sym D)(eq_sym B) _).
intros;now rewrite Mem.
+ unfold gas_cell in *;now rewrite Mem in Slot.
Qed.
End Qz3563.

Module Qz3564.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd7f Qzf0c Qzd4 Qz1 Qze0 Qz3b5 Qz1da Qz381 Qzf54 Qz382 Qz5d5 Qz320 Qzef Qze1 Qz5fa Qz81 Qz6f5 Qz896 Qzbfc Qz3b4 Qze3 Qz5 Qz1e Qzdbe Qz173 Qz895.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Import Parameters SourceSemantics.
Lemma history_open_links input ctxt s0 k lower s t frame msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start process_body s ->has_word s(strlit "msg")msg ->w2n msg+176<=scratchStart ->

evaluate(process_body,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,reached process_body s process_child_tail after /\evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\
((forall i,i=152 \/ i=160 ->exists tab,gas_cell s msg i=Word tab /\w2n tab+88<=scratchStart) ->
child_message_links after frame msg).
Proof.
intros D start Prior Saved Site Msg Sized Run Time;rename frame into child.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(checked_prefix_path _ _ _ _ process_open_site _ _ _ _ _ (reached_root process_body s) Run)as(b & z & Path & At & _ & E).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ E)as(post & Same & Data);rewrite Run in Same;injection Same as <-.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & sh & v & mid & last & A & L & Reach & Body & TailSite & Exec & ReturnFrame & ReturnClock).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root;pose proof(path_code _ _ C _ _ Root)as Cb;pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cb open_decl L)as ->.
destruct(shaped_one v (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body))as(rv & ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Ptr:has_word after(strlit "child")rv)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(checked_return_sound 12(strlit "child") _ (proj2 child_return_checks) after last _ rv Ptr Exec)as Value;injection Value as <-.
assert(Tick:clock b<>0)by(pose proof(returning_binding_consumes_clock _ _ _ _ _ _ _ _ E);lia).
assert(Enter:Qz81.entry_call b(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)] frame_open_body ls sh)by(exists vs;auto).
pose proof(evaluate_clock _ _ _ _ Exec)as Tm.
pose proof(inner_exit_after_outer _ _ _ _ TailSite)as Clock;rewrite Run,Exec in Clock;cbn[snd]in Clock;assert(Tl:lower<=clock last)by lia.
destruct(process_message_open_prefix s b msg Path Msg)as(Bm & Mem).
exists after,last;split;[exact TailSite|split;[exact Exec|]].
intros Handles.
destruct(Handles 152(or_introl eq_refl))as(tab & Addr & FitTab).
assert(Tabs:forall i,i=152 \/i=160 ->w2n(load_table(memory b)msg i)+32<=scratchStart).
{ intros i I;destruct(Handles i I)as(q & Slot & Fit);unfold load_table;rewrite Mem;unfold gas_cell in Slot;rewrite Slot;change(w2n q+32<=scratchStart);lia. }
assert(Slot:gas_cell b msg 152=Word tab)by(unfold gas_cell;rewrite Mem;exact Addr).
destruct(opened_message_access_handles input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)) msg tab Sized Bm Slot Tabs)as((tb & _ & H168 & H152) & L176 & _).
split;[|exact L176].
unfold load_table;unfold gas_cell in H168,H152;change(memory after)with(memory mid);rewrite H168,H152;reflexivity.
Qed.
End Qz3564.

Module Qz3565.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd65 Qz662 Qz8d7 Qzdfe Qzd4 Qz3 Qz17c Qz4e8 Qze11 Qz1 Qze2a Qze57 Qze27 Qze31 Qze41 Qze09 Qze05 Qz1985 Qz870 Qz450 Qzd62 Qze51 Qz3e4 Qze23 Qze18 Qze56 Qz44f Qz4a Qzde Qz23 Qz184 Qz18 Qze1b Qzdf5 Qzdf7 Qz2ac Qz5d5 Qz3d2 Qze01 Qz621 Qze1 Qz81 Qz8b8 Qz54 Qzdc9 Qze3 Qz5 Qz670 Qzd0e Qz1e Qzdc8 Qz159 Qzd60 Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Import alignment.
Theorem history_guard_access_words input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
reached dispatch_body en delegation_guard_tail gate ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->handler_frame_cells child ->frame_record child ->gas_cell en child 112=Word msg ->
active_message_tables gate bs pl rows n bo arr tx log builder msg fence first ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
(j=168 \/j=176) ->dispatch_order en(child+n2w j)%w ->message_warm_handle gate child msg ->evaluate(delegation_guard_tail,gate)=(Some(panSem.Return rv),ended) ->
(gas_cell ended msg (j-16)=gas_cell gate msg (j-16) /\gas_cell ended child j=gas_cell gate child j).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor J Ord Handle Run.
assert(Range:168<=j<=176)by lia.
assert(Safe:untouched_dispatch_slot j /\ j<>64 /\ j<>184)by(destruct J as[->| ->];unfold untouched_dispatch_slot;cbn;intuition lia).
destruct Safe as(Safe & D64 & D184);pose proof(proj1 Safe)as Max.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached dispatch_body en after_delegation_test u ->evaluate(after_delegation_test,u)=(Some(panSem.Return rv),ended) ->
forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(final_dispatch_heap_word start en u ended lower child msg rv a M (declaration_base _ _ _ D) U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
pose proof G as(hp & old & fresh & warm & Hptr & Alb & Hi & _ & _ & F0 & F1 & F2 & _).
assert(Size:w2n msg+176<=scratchStart)by(change(w2n heap_limit)with scratchStart in Hi;lia).
set(x:=(msg+n2w (j-16))%w);set(y:=(child+n2w j)%w).
assert(X:w2n x=w2n msg+(j-16))by(unfold x;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Y:w2n y=w2n child+j)by(unfold y;rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);reflexivity).
assert(Old:dispatch_recipient_word en msg x /\dispatch_recipient_word en msg y).
{ split;[left;unfold contained_word;lia|right;split;[pose proof(proj1 Fr);lia|exact Ord]]. }
assert(Away:forall a,a=x \/a=y ->a<>(child+n2w 64)%w /\a<>(child+n2w 184)%w).
{ intros a [->| ->];split;intro Bad;apply(f_equal w2n)in Bad;rewrite frame_slot_offset in Bad by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Fin:forall u,reached dispatch_body en after_delegation_test u ->evaluate(after_delegation_test,u)=(Some(panSem.Return rv),ended) ->
memory ended x=memory u x /\memory ended y=memory u y).
{ intros u AtF End;split.
- apply(Finish u AtF End x);[lia|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;destruct J as[->| ->];discriminate Bad|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;destruct J as[->| ->];discriminate Bad].
- exact(final_dispatch_slot en u ended child msg rv j Me Ev Cells Fr Link Size Safe Ord AtF End). }
destruct(finished_delegated_buffer gate ended false rv bs tx msg fence first base Mg G Run)
as[(_ & Visit & End)|(end_arm & key & stop & copied & last & Where & Rest & Frame & K & (Al & Gap & Obs) & Gc & Exit)].
- exact(Fin gate(reached_trans _ _ _ _ _ _ At Visit)End).
- change(reached delegation_guard_tail gate after_delegation_test end_arm /\evaluate(after_delegation_test,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next & End).
destruct(Fin end_arm(reached_trans _ _ _ _ _ _ At Next)End)as(Fx & Fy).
set(owns:=add_interval base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(copied_warm_handle gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab & Ec & Wc & Field).
assert(Slot:leaf_table_slot copied child 168 tab)by(split;[exact(scalar_frame_access copied child 168 Mc Fr ltac:(lia) eq_refl)|exact Wc]).
destruct(finished_warming_words copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto) ltac:(left;left;right;auto) (or_introl Reg) ltac:(pose proof(w2n_lt stop);lia) (allocated_message_query key stop base Al Gap) Rest)
as(warmed & fin & Warm & Tail & Eq & Kw & Gw & Wwarm).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(delegated_message_code_words input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail)
as(post & z & Stores & Done & Back & Gz & Wcode).
pose proof(reached_trans _ _ _ _ _ _ Site Stores)as AtStores.
assert(Miss:forall i,List.In i [104;112;120;168] ->x<>(msg+n2w i)%w).
{ intros i I EqX;unfold x in EqX;apply WORD_EQ_ADD_LCANCEL in EqX;destruct I as[<-|[<-|[<-|[<-|[]]]]];destruct J as[->| ->];discriminate EqX. }
assert(Upper:forall i,i<=192 ->x<>(child+n2w i)%w).
{ intros i I EqX;apply(f_equal w2n)in EqX;rewrite frame_slot_offset in EqX by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(delegated_result_away en child msg x (memory post x) Me Ev Cells Link Miss Upper post None z AtStores eq_refl Done Logic.I)as Dx.
pose proof(delegated_result_slot en post z child msg j Me Ev Cells Fr Link Size Safe AtStores Done)as Dy.
destruct Obs as(Ptr & _ & Wcopy);unfold heap_ptr_at in Hptr,Ptr;rewrite Ptr in Hptr;injection Hptr as ->.
assert(Copy:forall a,a=x \/a=y ->memory copied a=memory gate a).
{ intros a [->| ->];apply Wcopy;[left;lia|right;change(w2n heap_limit)with scratchStart in Hi;pose proof(proj1 Fr);pose proof Gc as(hh & _o & _f & _w & _ & _ & Limit & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds);destruct(proj2 Bounds hp (w2n stop-w2n hp)(or_intror(conj eq_refl eq_refl)))as(_ & _ & EndKey);change(w2n heap_limit)with scratchStart in Limit;lia]. }
assert(Kept:forall a,a=x \/a=y ->memory end_arm a=memory gate a).
{ intros a Sel;assert(O:dispatch_recipient_word en msg a)by(destruct Sel as[->| ->];apply Old).
assert(Observed:framed_table_word owns a)by(exact(proj1(message_external_region copied bs tx msg fence first owns a Gc (or_introl Reg)(forget_recipient_order en msg a O)))).
change(memory(state_frame end_arm)a=memory gate a);rewrite Frame,Eq,Back;change(memory z a=memory gate a).
assert(Dz:memory z a=memory post a)by(destruct Sel as[->| ->];assumption).
rewrite Dz,(Wcode a O),(Wwarm a Observed (proj1(Away a Sel))(proj2(Away a Sel)));exact(Copy a Sel). }
change(memory ended x=memory gate x /\memory ended y=memory gate y);rewrite Fx,Fy;split;apply Kept;auto.
Qed.
Theorem history_dispatch_access_words input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
handler_frame_cells child ->frame_record child ->leaf_table_slot en child 112 msg ->message_warm_handle en child msg ->
system_recipient_inputs en msg bs ->active_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->dispatch_order en(child+n2w 168)%w ->
(j=168 \/j=176) ->dispatch_order en(child+n2w j)%w ->evaluate(dispatch_body,en)=(preparation_outcome false rv,ended) ->
gas_cell ended msg (j-16)=gas_cell en msg (j-16) /\gas_cell ended child j=gas_cell en child j.
Proof.
intros D start Sys Entry U P Time Cells Fr Link (tab & Ev & ChildSlot & MsgSlot) Inputs G Order Floor Ord J OrdLink Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(finished_system_recipient_site false _ _ en ended child msg rv (reached_root _ _) (proj1 Me) Ev Link (system_recipient_dispatch_inputs en msg bs Inputs) Run)
as(site & last & target & Visit & Eq & Key & Target & Name & Final & Eval).
pose proof Inputs as(ptr & Low & High & Field & _);rewrite Field in Target;injection Target as <-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail recipient_code_site),site)=(preparation_outcome false rv,last))in Eval.
destruct(unary_finished_with_continuation false dispatch_body en site last _ _ _ _ _ _ _ ptr rv (proj1 Ms) (no_dispatch_nonfee_error (strlit "ext_code_of") eq_refl) Visit Fn Key Eval)
as(ex & ef & val & post & end_post & AtEx & Arg & Frame & Call & Post & Tail & FramePost & Exit & Slot & Names).
assert(Gx:active_message_tables ex bs pl rows n bo arr tx log builder msg fence first)by(change(active_message_tables(state_frame ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp & old & fresh & warm & _ & _ & _ & Bf & Tf & Mf & Top & Hfirst & _).
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,query_words ptr 20 a ->exists b len,base b len /\contained_word b len a).
{ intros a Owned;destruct(preblock_query_covered bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia) ltac:(lia) Fit a Owned)as(b & len & Cover & Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(dispatch_ext_code_words input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base (fun _ _ O=>O) D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia) Q Call)as(Ge & Word).
assert(Mp:has_word post(strlit "msg")msg)by(unfold has_word;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached dispatch_body en delegation_guard_tail gate /\state_frame gate=state_frame post /\evaluate(delegation_guard_tail,gate)=(preparation_outcome false rv,z) /\state_frame end_post=state_frame z).
{ assert(Both:exists gate z,reached dispatch_body en delegation_guard_tail gate /\has_word gate(strlit "msg")msg /\state_frame gate=state_frame post /\evaluate(delegation_guard_tail,gate)=(preparation_outcome false rv,z) /\state_frame end_post=state_frame z).
{ exact(returning_delegation_guard _ _ _ _ msg rv (path_code _ _ (proj1 Me) _ _ Post) Post Mp Tail). }
destruct Both as(gate & z & A & _ & B & R & Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate & z & Site & Gp & R & Z).
assert(Gg:active_message_tables gate bs pl rows n bo arr tx log builder msg fence first)by(change(active_message_tables(state_frame gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,dispatch_recipient_word en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(state_frame gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(state_frame ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:message_warm_handle gate child msg).
{ exists tab;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ (proj1 Me) dispatch_keeps_ev Site));exact Ev|split];unfold gas_cell;rewrite Obs;try assumption.
- right;split;[rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct(history_guard_access_words input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first j D Sys Entry Site U P Time Ev Cells Fr (proj2 Link) Gg Order Floor J OrdLink Handle R)as(MsgKeep & Held).
split.
{ change(gas_cell(state_frame ended)msg (j-16)=gas_cell en msg (j-16));rewrite Final,Exit,Z.
change(gas_cell z msg (j-16)=gas_cell en msg (j-16));rewrite MsgKeep;unfold gas_cell;apply Obs.
left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
change(gas_cell(state_frame ended)child j=gas_cell en child j);rewrite Final,Exit,Z;change(gas_cell z child j=gas_cell en child j).
rewrite Held;unfold gas_cell;apply Obs;right;split;[assert(j<=232)by(destruct J as[->| ->];lia);rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact OrdLink].
Qed.
End Qz3565.

Module Qz3566.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3565 Qz6f5 Qzf0c Qz1b8f Qzd65 Qzdfe Qzd4 Qz3 Qz4e8 Qze11 Qze17 Qz450 Qz44f Qz4a Qz23 Qze47 Qz184 Qz18 Qz1da Qzdf7 Qz8af Qze44 Qzdbd Qz2ac Qz5d5 Qz3d2 Qz2e23 Qze1 Qz26ea Qz81 Qz8b8 Qz1429 Qz54 Qz3b4 Qze3 Qz5 Qzd0e Qz1e Qz1987 Qz159 Qzddd Qz13d3.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Theorem history_preparation_height input ctxt s0 k sys s t post lower child msg te bs pl rows n bo arr tx log builder fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys process_child_tail s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
opened_child_layout s child ->gas_cell s child 112=Word msg ->empty_message s msg te ->
system_recipient_inputs s msg bs ->active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->message_warm_handle s child msg ->
evaluate(process_child_tail,s)=(Some(panSem.Return(ValWord child)),t) ->
reached(function_body guestFn_process_unchecked_system_transaction)sys prepared post ->child_message_links s child msg ->gas_cell post child 16=Word(n2w 0) /\
(exists ptr,sourceBase<=w2n ptr /\w2n ptr+24<=w2n bs /\gas_cell post msg 32=Word ptr) /\child_message_links post child msg.
Proof.
intros D start Sys Child U P Time Layout Link Empty Inputs Group Order Floor Handle Run AtPost Links.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Child)as Root;pose proof(path_mapped _ _ _ _ M0 Root)as M.
assert(Success:evaluate(preparation,s)=(None,post)).
{ apply(reached_system_preparation_succeeded sys s post (path_code _ _ (proj1 M0) _ _ Sys));[eapply reached_child;[eapply reached_child;[exact Child|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]|exact AtPost]. }
pose proof(initialized_preparation_height input ctxt s0 k s child D
(reached_trans _ _ _ _ _ _ Root (child_tail_preparation_site s))(proj1(proj2 Layout)))as Height.
assert(Keep:forall finish,journal_child_exit false s finish t (ValWord child) ->
gas_cell finish child 16=gas_cell s child 16 ->gas_cell finish msg 32=gas_cell s msg 32 ->child_message_links finish child msg ->gas_cell post child 16=Word(n2w 0) /\
(exists ptr,sourceBase<=w2n ptr /\w2n ptr+24<=w2n bs /\gas_cell post msg 32=Word ptr) /\child_message_links post child msg).
{ intros finish (z & Site & Eq & Tail) S R Lk.
assert(z=post)by(exact(unique_system_prepared sys z post (path_code _ _ (proj1 M0) _ _ Sys)(reached_trans _ _ _ _ _ _ Child Site)AtPost));subst z.
split.
2:{ split;[|exact(child_message_links_frame finish post child msg (f_equal fst Eq) Lk)].
destruct Inputs as(ptr & Low & High & _ & Field & _).
exists ptr;split;[exact Low|split;[exact High|]].
rewrite <-Field,<-R;unfold gas_cell;now rewrite(f_equal fst Eq:memory post=memory finish). }
rewrite <-Height,<-S;unfold gas_cell;now rewrite(f_equal fst Eq:memory post=memory finish). }
destruct(journal_child_preparation_path_with_outcome s t (ValWord child)(proj1 M) Run)as[Skip|(raised & depth & finish & rv & Prep & Visit & Eq & PrepRun & Exit & Cause)].
{ exact(Keep s Skip eq_refl eq_refl Links). }
assert(Normal:raised=false)by(destruct raised;[pose proof(Cause eq_refl);congruence|reflexivity]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Prep Visit))as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem;pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
assert(L:opened_child_layout depth child)by(destruct Layout as(Fr & B & rec & G & E);split;[exact Fr|rewrite Gl;split;[exact B|exists rec;auto]]).
assert(K:gas_cell depth child 112=Word msg)by(unfold gas_cell;rewrite Mem;exact Link).
assert(Env:empty_message depth msg te)by(unfold empty_message,gas_cell in *;now rewrite Mem).
assert(Args:system_recipient_inputs depth msg bs)by(unfold system_recipient_inputs,gas_cell in *;now rewrite Mem).
pose proof Group as(hp & old & fresh & warm & H & Al & Hi & _).
assert(Fr:table_heap_frame s depth hp hp).
{ constructor;try assumption;try lia;try now rewrite Gl.
- unfold heap_ptr_at;rewrite Gl;exact H.
- now rewrite(proj2 Md),(proj2 M).
- pose proof(reached_trans _ _ _ _ _ _ Prep Visit)as Route;clear -Route;induction Route;[reflexivity|];rewrite <-IHRoute;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- intros;now rewrite Mem. }
pose proof(frame_message_tables s depth bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)as GD.
pose proof L as(Rec & Ev & _);pose proof Env as(Sized & _ & Te & Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(scalar_frame_access depth child 112 Md Rec);[lia|reflexivity]).
destruct(empty_depth_finished_dispatch raised depth finish child msg te rv (proj1 Md) Ev Dom K Te Zero PrepRun)
as(dispatch & ended & val & At & Frame & Eval & End).
pose proof(path_mapped _ _ _ _ Md At)as Me.
assert(LinkE:leaf_table_slot dispatch child 112 msg)by(change(leaf_table_slot(state_frame dispatch)child 112 msg);rewrite Frame;exact(conj Dom K)).
assert(InputsE:system_recipient_inputs dispatch msg bs)by(change(system_recipient_inputs(state_frame dispatch)msg bs);now rewrite Frame).
assert(Ge:active_message_tables dispatch bs pl rows n bo arr tx log builder msg fence first)by(change(active_message_tables(state_frame dispatch)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
assert(HandleE:message_warm_handle dispatch child msg).
{ change(message_warm_handle(state_frame dispatch)child msg);rewrite Frame;change(message_warm_handle depth child msg);unfold message_warm_handle,gas_cell in *;now rewrite Mem,Gl. }
assert(Cells:handler_frame_cells child)by(apply constructor_cells;rewrite <-(proj2 Me);apply(scalar_frame_access dispatch child _ Me Rec);[lia|reflexivity|lia|reflexivity]).
assert(U':unpaired_releases_from Qz1e.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia) Aren)).
assert(P':saved_pair_words Qz1e.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
pose proof(reached_return_time _ _ _ _ Child)as EndTime;rewrite Run in EndTime;cbn[snd]in EndTime;pose proof(evaluate_clock _ _ _ _ Run)as T.
assert(Ord:dispatch_order dispatch(child+n2w 168)%w)by(apply(opened_slot_order_at_dispatch start s depth dispatch lower child _ M0 (declaration_base _ _ _ D) U' P' (reached_trans _ _ _ _ _ _ Root Prep) ltac:(lia) Layout Visit Eq At);rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia).
subst raised;apply(Keep finish Exit).
assert(Words:forall j,List.In j [8;16;232] ->gas_cell finish child j=gas_cell s child j).
{ intros j Member;assert(O:dispatch_order dispatch(child+n2w j)%w).
{ apply(opened_slot_order_at_dispatch start s depth dispatch lower child _ M0 (declaration_base _ _ _ D) U' P' (reached_trans _ _ _ _ _ _ Root Prep) ltac:(lia) Layout Visit Eq At).
assert(j<=232)by(destruct Member as[<-|[<-|[<-|[]]]];lia);rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia. }
pose proof(system_dispatch_stack_word input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first j D Sys (reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At))) U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord Member O Eval)as Held.
change(gas_cell(state_frame finish)child j=gas_cell s child j);rewrite End;change(gas_cell ended child j=gas_cell s child j);rewrite Held.
change(gas_cell(state_frame dispatch)child j=gas_cell s child j);rewrite Frame;change(gas_cell depth child j=gas_cell s child j);unfold gas_cell;now rewrite Mem. }

- apply Words;cbn;auto.
- assert(O:dispatch_order dispatch(child+n2w 112)%w).
{ apply(opened_slot_order_at_dispatch start s depth dispatch lower child _ M0 (declaration_base _ _ _ D) U' P' (reached_trans _ _ _ _ _ _ Root Prep) ltac:(lia) Layout Visit Eq At).
rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia. }
pose proof(system_dispatch_recipient input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first D Sys
(reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At)))
U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord O Eval)as R32.
change(gas_cell(state_frame finish)msg 32=gas_cell s msg 32);rewrite End;change(gas_cell ended msg 32=gas_cell s msg 32);rewrite R32.
change(gas_cell(state_frame dispatch)msg 32=gas_cell s msg 32);rewrite Frame;unfold gas_cell;exact(f_equal(fun m=>m(msg+n2w 32)%w)Mem).
- assert(Pair:forall j,j=168 \/j=176 ->
gas_cell finish msg (j-16)=gas_cell s msg (j-16) /\gas_cell finish child j=gas_cell s child j).
{ intros j J.
assert(O:dispatch_order dispatch(child+n2w j)%w).
{ apply(opened_slot_order_at_dispatch start s depth dispatch lower child _ M0 (declaration_base _ _ _ D) U' P' (reached_trans _ _ _ _ _ _ Root Prep) ltac:(lia) Layout Visit Eq At).
rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia. }
destruct(history_dispatch_access_words input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first j D Sys
(reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At)))
U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord J O Eval)as(Wm & Wc).
unfold gas_cell in Wm,Wc|-*.
rewrite(f_equal (@memory _ _) End:memory finish=memory ended),Wm,Wc,(f_equal (@memory _ _) Frame:memory dispatch=memory depth),Mem;auto. }
destruct(Pair 168 (or_introl eq_refl))as(MA & CA).
destruct(Pair 176 (or_intror eq_refl))as(MK & CK).
change(168-16)with 152 in MA;change(176-16)with 160 in MK.
unfold child_message_links,load_table;unfold gas_cell in MA,CA,MK,CK.
rewrite MA,CA,MK,CK;exact Links.
Qed.
End Qz3566.

Module Qz3567.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd64 Qzd65 Qz1c3 Qzdfe Qz8b7 Qzd4 Qze5a Qz3 Qz1 Qz1393 Qzd62 Qz44f Qz8b1 Qz184 Qz1da Qzdf7 Qzdbd Qz382 Qz5d5 Qz1427 Qz13b4 Qze1 Qz26ea Qz81 Qz1429 Qz54 Qzd66 Qz3b4 Qze3 Qz5 Qz1e Qz13ac Qz5ff Qz354c Qz13d3 Qz118e.
Import Qz3564 Qze15 Qzf0c Qz3566 Qze25.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation builder:=Qz8b7.BuilderKeyBuffer.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Theorem history_prepared_tables input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv ready child t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys prepared ready ->evaluate(prepared,ready)=(Some(panSem.Return(ValWord child)),t) ->
exists after before last packet tx log buf dir floor msg fence first stop,
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(builder buf)fence first)packet stop in
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys process_child_tail after /\has_word after(strlit "msg")msg /\
reached process_child_tail after prepared ready /\
reached body sys system_incorporate_then_mark before /\has_word before(strlit "out")packet /\
evaluate(system_incorporate_then_mark,before)=(Some(panSem.Return rv),last) /\
system_builder_geometry sys bs tx arr buf floor /\
w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop /\
message_tables_owning ready bs tx msg fence first owns /\
withdrawal_catalog_before ready bs pl rows n bo arr tx log buf cell dir floor(w2n fence) /\gas_cell ready child 16=Word(n2w 0) /\
gas_cell ready child 112=Word msg /\
(exists ptr,sourceBase<=w2n ptr /\w2n ptr+24<=w2n bs /\gas_cell ready msg 32=Word ptr) /\child_message_links ready child msg.
Proof.
intros D start Out Sys U P Time Run Prior Cell Scope Call.
set(Pub:=fun (tx log buf directory msg fence first:word 64)(floor:N)(packet stop:word 64)(mid returned:state 64 HostMemory.HostMemory)=>
w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop /\
forall y f z,reached body sys process_child_tail y ->
evaluate(process_child_tail,y)=(Some(panSem.Return(ValWord f)),z) ->
has_word y(strlit "msg")msg /\gas_cell ready f 16=Word(n2w 0) /\
(exists ptr,sourceBase<=w2n ptr /\w2n ptr+24<=w2n bs /\gas_cell ready msg 32=Word ptr) /\child_message_links ready f msg).
assert(Data: (exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first,
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys message_wrapper wrapper /\
evaluate(message_wrapper,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\
reached message_wrapper wrapper process_body process /\
evaluate(process_body,process)=(Some(panSem.Return(ValWord frame)),mid) /\
reached body sys system_incorporate_then_mark before /\
evaluate(system_incorporate_then_mark,before)=(Some(panSem.Return rv),last) /\
state_frame before=state_frame returned /\state_frame fin=state_frame last /\clock fin=clock last /\
lower<=clock mid /\
has_word before(strlit "out")packet /\has_word process(strlit "msg")msg /\empty_message process msg te /\
storage_key_order bs tx /\w2n sponge_frontier<=w2n bs /\
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
active_block_transaction_tables process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
active_message_tables process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) msg fence first /\
system_recipient_inputs process msg bs /\
withdrawal_catalog_before process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
leaf_table_slot process msg 152 first /\
system_builder_geometry sys bs tx arr buf floor /\
(exists target,has_word sys(strlit "target")target /\gas_cell process msg 24=Word target /\memory process target=memory sys target) /\
exists stop,
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
message_tables_owning process bs tx msg fence first owns /\
Pub tx log buf directory msg fence first floor packet stop mid returned)).
{ pose proof(returning_system_runtime_result_path input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Sys U P Time Run Prior Cell)as ProcessData.
destruct ProcessData as(process & mid & opened0 & msg & te & wrapper & returned & before & last & packet & tx & log & buf & directory & floor & fence & first
& JournalName & WSite & Wrap & PSite & Process & Before & Remain & WrapperFrame & Exit & Cl & Tmid & Result & Name & Empty
& Order & Front & Floor & ArrBuf & Align & BufFit & G & Warm & Inputs & C & First & Builder & (target & Target & TargetWord & TargetRead) & stop & Reservation & Results).
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
assert(Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len H;now left).
exists process,mid,opened0,msg,te,wrapper,returned,before,last,packet,tx,log,buf,directory,floor,fence,first.
do 26(split;[assumption|]).
split;[exists target;auto|].
exists stop;split;[exact Reservation|].
destruct Results as(Room & Ext & _).
split;[exact Room|split;[exact Ext|]].
intros y f z Hit Eval.
pose proof(reached_trans _ _ _ _ _ _ WSite PSite)as Body.
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as Root.
assert(Un:unpaired_releases_from Qz1e.entry_call start(lower+1))
by(intros p x callee args b ls sh C0 S0 A E B Arenas;exact(U p x callee args b ls sh C0 S0 A E ltac:(lia) Arenas)).
assert(Pn:saved_pair_words Qz1e.entry_call start(lower+1))
by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(process_open_preserves_owned_before input ctxt s0 k lower process mid opened0 msg te bs pl rows n bo arr tx log buf cell directory floor fence first (w2n fence) owns
D Un Pn Cover (reached_trans _ _ _ _ _ _ Root Body) Name Empty Reservation Inputs C Process Tmid)
as(other & last0 & TailAt & Tail0 & _ & _ & _ & Msg & Layout & _ & Link & Env & Handle & Recipient & _ & Wa & _).
assert(other=y).
{ apply(unique_system_preparation sys other y (path_code _ _ (evaluate_decls_functions _ guestAst s0 D:code start=guest_table) _ _ Root)).
- exact(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Body TailAt)(child_tail_preparation_site other)).
- exact(reached_trans _ _ _ _ _ _ Hit(child_tail_preparation_site y)). }
subst other;rewrite Eval in Tail0;injection Tail0 as Eq _;subst opened0.
split;[exact Msg|].
destruct(history_open_links input ctxt s0 k lower process mid f msg D Un Pn
(reached_trans _ _ _ _ _ _ Root Body) Name (proj1 Empty) Process Tmid)as(a & z0 & Open & _ & Links).
assert(a=y).
{ apply(unique_system_preparation sys a y (path_code _ _ (evaluate_decls_functions _ guestAst s0 D:code start=guest_table) _ _ Root)).
- exact(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Body Open)(child_tail_preparation_site a)).
- exact(reached_trans _ _ _ _ _ _ Hit(child_tail_preparation_site y)). }
subst a.
exact(history_preparation_height input ctxt s0 k sys y z ready lower f msg te bs pl rows n bo arr tx log (builder buf) fence first
D Root Hit U P ltac:(rewrite Run;exact Time) Layout Link Env Recipient
(narrow_message_tables y bs tx msg fence first _ _ Cover Wa) Order Front Handle Eval Scope (Links(message_access_handles process bs tx msg fence first _ Warm))). }
destruct(preparation_catalog_from_process input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv Pub D Out Sys U P Time Run Prior Cell Data)
as(after & tailfin & opened & msg & before & last & packet & tx & log & buf & dir & floor & fence & first & target & stop & Journal & At & Tail & Mark & Name & End & Final & Clock & Target & Lo & Hi & Operand & Stable & Geometry & Publish & Cases).
pose proof(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ (reached_trans _ _ _ _ _ _ Out Sys))as C.
assert(Prep:reached body sys preparation after).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
pose proof(reached_system_preparation_succeeded sys after ready C Prep Scope)as Success.
assert(Ready:exists launch,reached process_child_tail after prepared launch /\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord opened)),tailfin) /\active_child launch opened /\
message_tables_owning launch bs tx msg fence first (Qzd62.add_interval
(message_table_regions bs pl rows n bo arr tx log(Qz8b7.BuilderKeyBuffer buf)fence first) packet stop) /\withdrawal_catalog_before launch bs pl rows n bo arr tx log buf cell dir floor(w2n fence) /\
dispatch_startup_fields after launch opened msg /\(gas_cell launch msg 168=Word(n2w 1) \/memory launch target=memory after target)).
{ destruct Cases as[(_ & _ & _ & Normal)|(raised & dis & en & val & finish & post & end_ & code_value & Outcome & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Normal & Exn)].
- destruct Normal as(l & R & E & A & G & Bnd & F & O);exists l;auto 8.
- destruct raised;[pose proof(Outcome eq_refl)as Bad;rewrite Success in Bad;discriminate|].
destruct(Normal eq_refl)as(_ & _ & l & R & E & A & G & Bnd & F & O);exists l;auto 8. }
destruct Ready as(launch & R & E & A & G & Bnd & (Link & Flag & Code) & O).
assert(ready=launch)by(exact(unique_system_prepared sys ready launch C Scope (reached_trans _ _ _ _ _ _ At R)));subst launch.
destruct Publish as(_ & _ & _ & _ & Room & Ext & Msg).
exists after,before,last,packet,tx,log,buf,dir,floor,msg,fence,first,stop.
destruct(Msg after opened tailfin At Tail)as(LocalMsg & Height & Recipient).
rewrite Call in E;injection E as Eq _;subst opened.
do 12(split;[assumption|]);exact(conj Height(conj Link Recipient)).
Qed.
End Qz3567.

Module Qz3568.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz141d Qz141c Qzd78 Qz118e Qzd65 Qzd66 Qz8b7 Qzde Qz8b1 Qz5d5 Qz321 Qze0 Qzd7f Qze3 Qz54 Qz55 Qz8b8 Qz1da Qz1c6 Qz1a9 Qz5 Qz3 Qze1 Qz81 Qz18 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz141e Qz141f.
Import Qz1420 Qz1422 Qze5c Qz2e54 Qz5ff Qz31b Qzcb8 Qz1 Qze77 Qzde Qz8b1 Qzd4 Qz450.
Theorem system_prepared_driver_words input ctxt s0 k sys s t child lower msg target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
system_launch_operand sys ->has_word sys(strlit "target")target ->
reached (function_body guestFn_process_unchecked_system_transaction)sys prepared s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock t ->active_child s child ->evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->
gas_cell s child 112=Word msg ->gas_cell s msg 136=Word(n2w 0) ->
(gas_cell s msg 168=Word(n2w 1) \/gas_cell s msg 104=Word target) ->
(gas_cell s msg 168=Word(n2w 1) \/memory s target=memory sys target) ->
w2n msg+176<=scratchStart ->w2n target<scratchStart ->
exists head last rv,reached prepared s driver head /\evaluate(driver,head)=(Some(panSem.Return rv),last) /\
state_frame t=state_frame last /\(exists u,caller_path(before_call "frame_start")process_launch_tail u prepared s /\quiet_system_message u child) /\forall a,w2n a<scratchStart ->memory head a=memory s a.
Proof.
intros D start Sys Miss Target Scope U P Time Ev Run Link Flag Code Operand Room TargetLow.
pose proof(reached_trans _ _ _ _ _ _ Sys Scope)as Root.
assert(Un:unpaired_releases_from Qz1e.entry_call start(lower+1))
by(intros p x f args prog0 ls sh C0 S0 A E B Arenas;exact(U p x f args prog0 ls sh C0 S0 A E ltac:(lia) Arenas)).
assert(Pn:saved_pair_words Qz1e.entry_call start(lower+1))
by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(prepared_driver_older_words input ctxt s0 k lower s t child D Un Pn Root Time Ev Run)
as(launch & head & last & rv & Path & Visit & At & Drive & End & Keep).
pose proof(evaluate_clock _ _ _ _ Run)as Le.
destruct(snapshot_older_words input ctxt s0 k lower s launch D Un Pn Root ltac:(lia) Path)as(Names & _).
assert(A:active_child launch child)by(unfold active_child;now rewrite Names).
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Lroot.
pose proof(reached_return_time _ _ _ _ Visit)as LL;rewrite Run in LL;cbn[snd]in LL.
destruct(evaluate(process_launch_tail,launch))as[x y]eqn:R in LL;cbn[snd]in LL.
pose proof(evaluate_clock _ _ _ _ R)as CL.
destruct(initialized_launch_record input ctxt s0 k lower launch child D Un Pn Lroot ltac:(lia) A)as(rec & Fr & Cur & Floor & Gap).
rewrite Names in Cur.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Q:quiet_system_message launch child).
{ refine(snapshot_system_recipient_quiet s launch child rec msg target (path_code _ _ C _ _ Root) Cur Floor Gap _ Room TargetLow Path Link Flag _).
2:{ destruct Code as[Disable|To];[now left|];destruct Operand as[Disable|Saved];[now left|].
right;split;[exact To|intro Held].
exact(Miss target Target launch (reached_trans _ _ _ _ _ _ Scope Visit) (eq_trans Held Saved)). }
destruct(frame_record_room child Fr)as(H & _);change scratchEnd with 2965299200 in H;change(dimword 64)with 18446744073709551616;lia. }
exists head,last,rv;exact(conj(reached_trans _ _ _ _ _ _ Visit At)(conj Drive(conj End(conj (ex_intro _ launch(conj Path Q))(Keep Q))))).
Qed.
End Qz3568.

Module Qz3569.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz141d Qz141c Qzd78 Qz118e Qzd65 Qzd66 Qz8b7 Qzde Qz8b1 Qz5d5 Qz321 Qze0 Qzd7f Qze3 Qz54 Qz55 Qz8b8 Qz1da Qz1c6 Qz1a9 Qz5 Qz3 Qze1 Qz81 Qz18 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz141e Qz141f.
Import Qz1420 Qz1422 Qze5c Qz1426 Qz5ff Qz31b Qzcb8 Qz1 Qze77 Qzde Qz8b1 Qzd4 Qz450.
Import Qz1428 Qz1429 Qz3568 Qz2e54 Qz13d3 Qz1393 Qz1c3 Qz382 Qz3b4 Qze5a Qze59 Qze47 Qz13ca Qzd65 Qz159 Qz142b Qz142c Qz142d Qz118e.
Local Abbreviation builder:=Qz8b7.BuilderKeyBuffer.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Theorem system_prepared_driver_launch input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv ready t child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
system_launch_operand sys ->
reached Qz1e.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys prepared ready ->active_child ready child ->evaluate(prepared,ready)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->
exists head last ret,reached prepared ready driver head /\evaluate(driver,head)=(Some(panSem.Return ret),last) /\
state_frame t=state_frame last /\
(exists tx log buf dir floor msg fence first packet stop,
let owns:=Qzd62.add_interval(message_table_regions bs pl rows n bo arr tx log(builder buf)fence first)packet stop in
message_tables_owning head bs tx msg fence first owns /\withdrawal_catalog_before head bs pl rows n bo arr tx log buf cell dir floor(w2n fence)) /\(forall a,w2n a<scratchStart ->memory head a=memory ready a) /\exists u,caller_path(before_call "frame_start")process_launch_tail u prepared ready /\quiet_system_message u child.
Proof.
intros D start Miss Out Sys U P Time Run Prior Cell Scope Ev Call Cut.
destruct(returning_system_catalog_preparation_outcome input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Sys U P Time Run Prior Cell)
as(after & tailfin & opened & msg & before & last & packet & tx & log & buf & dir & floor & fence & first & target & stop & Journal & At & Tail & Mark & Name & End & Final & Clock & Target & Lo & Hi & Operand & Stable & Geometry & Publish & Cases).
pose proof(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ (reached_trans _ _ _ _ _ _ Out Sys))as C.
assert(Prep:reached body sys preparation after).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
pose proof(reached_system_preparation_succeeded sys after ready C Prep Scope)as Success.
assert(Ready:exists launch,reached process_child_tail after prepared launch /\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord opened)),tailfin) /\active_child launch opened /\
message_tables_owning launch bs tx msg fence first (Qzd62.add_interval
(message_table_regions bs pl rows n bo arr tx log(Qz8b7.BuilderKeyBuffer buf)fence first) packet stop) /\withdrawal_catalog_before launch bs pl rows n bo arr tx log buf cell dir floor(w2n fence) /\
dispatch_startup_fields after launch opened msg /\(gas_cell launch msg 168=Word(n2w 1) \/memory launch target=memory after target)).
{ destruct Cases as[(_ & _ & _ & Normal)|(raised & dis & en & val & finish & post & end_ & code_value & Outcome & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Normal & Exn)].
- destruct Normal as(l & R & E & A & G & Bnd & F & O);exists l;auto 8.
- destruct raised;[pose proof(Outcome eq_refl)as Bad;rewrite Success in Bad;discriminate|].
destruct(Normal eq_refl)as(_ & _ & l & R & E & A & G & Bnd & F & O);exists l;auto 8. }
destruct Ready as(launch & R & E & A & G & Bnd & (Link & Flag & Code) & O).
assert(ready=launch)by(exact(unique_system_prepared sys ready launch C Scope (reached_trans _ _ _ _ _ _ At R)));subst launch.
rewrite Call in E;injection E as <- <-.
pose proof G as(h & os & fs & ws & _ & _ & Max & BsEnd & TxEnd & Gap & MsgEnd & FEnd & _).
change(w2n h<=scratchStart)in Max.
assert(Choices:gas_cell ready msg 168=Word(n2w 1) \/gas_cell ready msg 104=Word target)by(destruct Code as[Disable|To];[now left|right;now rewrite To]).
assert(Saved:gas_cell ready msg 168=Word(n2w 1) \/memory ready target=memory sys target)by(destruct O as[Disable|Held];[now left|right;exact(eq_trans Held Stable)]).
destruct(system_prepared_driver_words input ctxt s0 k sys ready t child lower msg target D (reached_trans _ _ _ _ _ _ Out Sys) Miss Target Scope U P Cut Ev Call Link Flag Choices Saved ltac:(lia) ltac:(lia))
as(head & z & ret & Head & Drive & Back & (launch & Path & Quiet) & Words).
exists head,z,ret;split;[exact Head|split;[exact Drive|split;[exact Back|split;[|exact(conj Words(ex_intro _ launch(conj Path Quiet)))]]]].
assert(Un:unpaired_releases_from Qz1e.entry_call start(lower+1))
by(intros p x f args prog0 ls sh C0 S0 A0 E0 B0 Arenas;exact(U p x f args prog0 ls sh C0 S0 A0 E0 ltac:(lia) Arenas)).
assert(Pn:saved_pair_words Qz1e.entry_call start(lower+1))
by(intros tag x sp fp S0 B0;exact(P tag x sp fp S0 ltac:(lia))).
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys Scope))as Global.
set(owns:=Qzd62.add_interval(message_table_regions bs pl rows n bo arr tx log(builder buf)fence first)packet stop)in *.
destruct(prepared_owned_catalog_driver input ctxt s0 k lower ready t child bs pl rows n bo arr tx log buf cell dir floor msg fence first owns
D Un Pn Global Cut Ev (fun b len Own=>or_introl Own) G Bnd Call)as(u & uend & actual & done_ & v & Visit & Pu & Names & Tc & Eval & EndFrame & Site & DR & Ac & Gu & W).
assert(launch=u)by(exact(caller_path_deterministic _ _ launch u _ _ Path Pu));subst u.
assert(actual=head)by(exact(unique_system_driver sys actual head C (reached_trans _ _ _ _ _ _ Scope(reached_trans _ _ _ _ _ _ Visit Site))(reached_trans _ _ _ _ _ _ Scope Head)));subst actual.
exists tx,log,buf,dir,floor,msg,fence,first,packet,stop;exact(W Quiet).
Qed.
End Qz3569.

Module Qz356a.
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
Import Qz111f Qz116d Qz118d Qz114a Qz1105 Qz2c26 Qz3072 Qz2c27 Qz2bf8 Qz17fd Qz5 Qz670.
Import Qz3227 Qz15bf Qz1394 Qzf0d Qz16af Qz1765 Qzd66 Qz118e Qzc08 Qz15bc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem history_bound_entry (s:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor (fence:word 64) packet bytes:
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell dir floor (w2n fence) ->w2n fence<=w2n packet ->
history_zone_gap s dir fence (dimword 64) ->
bounded_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes.
Proof.
intros Catalog Room Gap.
destruct(seed_runtime_catalog_before s bs pl rows n bo arr tx log buf cell dir floor (w2n fence) Catalog)as(hp & parts & records & zones & old & fresh & index & H & D & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Reads).
assert(IX:forall b len,instance_segments index b len ->segment_apart b len packet bytes).
{ intros b len Seg;left;pose proof(proj2 Reads index Name Ready b len Seg);lia. }
destruct(history_limited_lists s hp dir parts records zones fence D Reads Gap)as(New & Limit & Small & Ret).
exists hp,parts,(necessary_record s hp dir),(history_zones zones fence (dimword 64)),old,fresh,index.
do 18(split;[shelve|]). Unshelve. all:try assumption.
- intros r I c l S;exact(Ret c l (Sep r I c l S)).
- intros c l S;exact(Ret c l (Safe c l S)).
- destruct Floor as(L & A & Z);split;[exact L|split].
+ intros ad I;exact(A ad(I _ _ _ D)).
+ intros ad j c l I ((q & n0 & Q & Lo & Hi) & _).
exact(N.le_trans _ _ _ (Z ad j q n0 (I _ _ _ D) Q) Lo).
- destruct Regions as(C & A & E & F & I).
exact(conj(Ret _ _ C)(conj(Ret _ _ A)(conj(Ret _ _ E)(conj(Ret _ _ F)(Ret _ _ I))))).
- exact(conj Limit Small).
Qed.

Theorem history_register_entry (s:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes:
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell dir floor (w2n fence) ->
owns packet bytes ->w2n msg+176<=w2n packet ->
history_zone_gap s dir tx (dimword 64) ->message_warm_order s msg ->
registered_heap s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes.
Proof.
intros M Catalog Own Room (h & ps & rs & zs & D & Gap) (A & K).
pose proof M as(_ & _ & _ & _ & _ & _ & _ & _ & Tf & Fm & _).
assert(Fit:w2n fence<=w2n packet)by lia.
assert(L:history_zone_gap s dir fence (dimword 64)).
{ exists h,ps,rs,zs;split;[exact D|].
intros ad j b len R Z;specialize(Gap ad j b len R Z);unfold segment_apart in *;left;pose proof(w2n_lt b);lia. }
pose proof(history_bound_entry s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes Catalog Fit L)as Bounded.
destruct(register_scan_from_warm_order s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(seed_owned_runtime_tables s bs tx msg fence first owns M) Own Fit Bounded A K)
as(Tables & hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & _) & IX).
split;[exact Tables|].
exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX.
Qed.
End Qz356a.

Module Qz356b.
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
Import Parameters.
Import Qz1c6 Qz2e9 Qzd4 Qz3 Qz4e8 Qz1 Qz2ee Qz3c8 Qze92 Qz4a Qz2c2 Qzde Qz8b4 Qz8b1 Qze0 Qz18 Qz1da Qz3d2 Qze93 Qzd78 Qz54 Qz55 Qz321 Qz328 Qz5 Qz3dd Qz3db Qze63 Qz68.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section StartupFields.
Variable offset:N.
Hypothesis Slot:offset=112 \/offset=168 \/offset=176.
Lemma exception_stack_pointer {F}(s t:state 64 F)ev rec err rv:
mapped s ->empty_word s ->active_child s ev ->frame_record ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
w2n rec+104<=w2n ev ->has_word s(strlit "err")err ->evaluate(exception_fn,s)=(Some(panSem.Return rv),t) ->
gas_cell t ev offset=gas_cell s ev offset.
Proof.
intros M Empty Ev Fr Cur Gap Err Run.
assert(Cells:handler_frame_cells ev)by(apply constructor_cells;rewrite <-(proj2 M);apply(scalar_frame_access s ev _ M Fr);[lia|reflexivity|lia|reflexivity]).
assert(Keep:forall i,List.In i [112;168;176] ->active_cell t ev rec (ev+n2w i)%w (gas_cell s ev i)).
{ intros i In;apply(mapped_handler_cell s t ev rec err rv _ _ M Empty (conj Ev(conj Cur eq_refl)) Gap Cells);[|exact Err|exact Run].
split.
- intros j Mask Eq;apply offset_equal in Eq;destruct In as[<-|[<-|[<-|[]]]],Mask as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];try discriminate Eq;try reflexivity.
- assert(I:i<=232)by(destruct In as[<-|[<-|[<-|[]]]];lia).
intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(pose proof(proj1 Cells);lia);lia. }
exact(proj2(proj2(Keep offset ltac:(cbn;intuition)))).
Qed.
Lemma pointer_same_data {F}(s t:state 64 F) ev:memory_globals t=memory_globals s ->gas_cell t ev offset=gas_cell s ev offset.
Proof. intro E;unfold gas_cell;now rewrite(f_equal fst E:memory t=memory s). Qed.
Theorem quiet_start_pointer {F}(s t:state 64 F) ev rec ret:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->quiet_system_message s ev ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->gas_cell t ev offset=gas_cell s ev offset.
Proof.
intros M Fr Gap Live Q Run;pose proof Live as(Ev & Cur & Empty & St).
destruct(frame_start_path _ _ _ (proj1 M) Run)as(en & z & before & last & Entry & C & Path & Tail & End).
assert(Pre:gas_cell before ev offset=gas_cell s ev offset /\ FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec)).
{ destruct Path as[(v & Body & Eq)|(v & handler & Body & Err & Eq & Hcode & Catch)].
- pose proof(eq_trans Eq (quiet_prologue_data s en z ev (Some(panSem.Return v)) M Ev Q Entry ltac:(discriminate) Body))as Same.
split;[exact(pointer_same_data s before ev Same)|rewrite(f_equal snd Same:globals before=globals s);exact Cur].
- destruct(caught_handler_body handler before v Hcode Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:state_frame st=state_frame z)by exact Eq.
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(state_frame st));rewrite Hst;exact(mapped_preserved _ _ _ _ Body Men)).
pose proof(eq_trans(f_equal (@memory_globals F) Hst)(quiet_prologue_data s en z ev (Some(panSem.Exception(strlit "EvmErr")v)) M Ev Q Entry ltac:(discriminate) Body))as Same.
destruct(startup_stack_data s st ev rec Same Live)as(V & R & B & P).
pose proof(exception_stack_pointer st u ev rec err rv Mst B V Fr R Gap Loc Hand)as Height.
pose proof(exception_stack_placement st u ev rec err rv Mst B V Fr R Gap P Loc Hand)as(_ & Cu & _).
split;[rewrite(pointer_same_data u before ev(f_equal (@memory_globals F) Res)),Height;exact(pointer_same_data s st ev Same)|change(FLOOKUP(globals(state_frame before))(strlit "cur_cont")=Some(ValWord rec));now rewrite Res]. }
destruct Pre as(H & CurB);rewrite(pointer_same_data last t ev End),<-H.
destruct(startup_tail_writes _ _ _ _ CurB Tail)as(_ & [Same|(_ & Safe)]);unfold gas_cell;[now rewrite Same|apply Safe].
assert(Max:offset<=176)by lia.
intro E;apply(f_equal w2n)in E;destruct Fr as(_ & Fit & _);change(w2n ev+280<=2965299200)in Fit;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma snapshot_pointer {F}(s u:state 64 F)ev rec:
code s=guest_table ->frame_record ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
caller_path(before_call "frame_start") process_launch_tail u prepared s ->gas_cell u ev offset=gas_cell s ev offset.
Proof.
intros C Fr Gap R Path;destruct(before_mark_state _ _ _ _ _ Path)as(last & Snap & Same).
assert(Max:offset<=176)by lia.
destruct(snapshot_effect s last rec C R Snap)as(_ & Keep);rewrite(pointer_same_data last u ev(eq_sym Same));unfold gas_cell;apply Keep;intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_ & Fit & _);change(w2n ev+280<=2965299200)in Fit;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End StartupFields.
End Qz356b.

Module Qz356c.
Import Qz1765.
Import Qz31f8 Qz670.
Import Qzf0d Qz30cb Qz30c9.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd64 Qzd65 Qz1c3 Qzdfe Qz8b7 Qzd4 Qze5a Qz3 Qz1 Qz1393 Qzd62 Qz44f Qz8b1 Qz184 Qz1da Qzdf7 Qzdbd Qz382 Qz5d5 Qz1427 Qz13b4 Qz26ea Qz81 Qz1429 Qz54 Qzd66 Qz3b4 Qze3 Qz5 Qz1e Qz13ac Qz5ff Qz354c Qz13d3 Qz118e.
Import Qz3567 Qz3487 Qz3220 Qz8f2 Qz2e54 Qz8b8 Qz3569 Qz142c Qz142b Qzd78 Qz1c6 Qzc08 Qz60e Qz1dc1 Qz1180 Qz321 Qze0 Qz5fe.
Import Qz356a Qz3466 Qz3237 Qz3226 Qz15bf Qz2b47 Qz15af Qz159 Qze1.
Import Qze63 Qz2fce Qze40 Qz1c7 Qz7ca Qz22e7 Qz1050.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation builder:=Qz8b7.BuilderKeyBuffer.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

Import Qzf0c Qz6f5 Qz4a Qz356b Qz141e Qze25 Qz141f Qz2b43 Qze93 Qz21d4 Qz198f Qz21d8 Qz3de Qz142d Qz23 Qz2ac Qz18 Qz3b9.

Theorem history_driver_tables input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
entry_cache start sys bs arr ->w2n bs+80<=w2n(block_key_address bs) ->w2n sponge_frontier<=w2n bs ->
system_launch_operand sys ->
exists after launch launched child head before mark packet tx log buf dir floor msg fence first stop,
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(builder buf)fence first)packet stop in
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys process_child_tail after /\has_word after(strlit "msg")msg /\
reached process_child_tail after process_launch_tail launch /\
evaluate(process_launch_tail,launch)=(Some(panSem.Return(ValWord child)),launched) /\active_child launch child /\quiet_system_message launch child /\
active_message_tables launch bs pl rows n bo arr tx log(builder buf)msg fence first /\
reached process_launch_tail launch driver head /\
reached body sys system_incorporate_then_mark before /\has_word before(strlit "out")packet /\
evaluate(system_incorporate_call,before)=(None,mark) /\
system_builder_geometry sys bs tx arr buf floor /\
w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop /\
message_tables_owning head bs tx msg fence first owns /\
withdrawal_catalog_before head bs pl rows n bo arr tx log buf cell dir floor(w2n fence) /\
(message_warm_order head msg /\registered_heap head bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet)) /\
driver_stack_placed head /\(forall ev,active_child head ev ->cell_nat head ev 16=0) /\
(forall ev,active_child head ev ->gas_cell head ev 112=Word msg) /\
(exists ptr,sourceBase<=w2n ptr /\w2n ptr+24<=w2n bs /\gas_cell head msg 32=Word ptr) /\
(forall ev,active_child head ev ->child_message_links head ev msg) /\
(exists ready,reached process_child_tail after prepared ready /\account_snapshot ready head bs tx /\prior_segment_frame ready head tx /\(caller_table_links ready ->caller_table_links head)).
Proof.
intros D start Out Sys U P Time Run Prior Cell Cache Lo Sponge Miss.
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as Root.
destruct(history_prepared_credit input ctxt s0 k sys fin lower bs pl rows n bo arr cell rv D Root U P Time Run Prior Cache Lo Sponge)
as(ready & child & rec & fee & Scope & (t & Call) & Fr & Gap & (Ev & Cur & _) & _).
pose proof(reached_return_time _ _ _ _ Scope)as Bound;rewrite Run,Call in Bound;cbn[snd]in Bound.
assert(Cut:lower<=clock t)by lia.
destruct(history_prepared_tables input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv ready child t D Out Sys U P Time Run Prior Cell Scope Call)
as(after & before & last & packet & tx & log & buf & dir & floor & msg & fence & first & stop &
J & At & Msg & To & Seen & Output & Both & Geo & Room & Ext & G & Bnd & Zero & Link & Recipient & Links).
rewrite system_incorporate_shape in Both.
destruct(returning_sequence system_incorporate_call system_mark_dec _ _ _ eq_refl Both)as(mark & Inc & Mark).
destruct(system_prepared_driver_launch input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv ready t child
D Miss Out Sys U P Time Run Prior Cell Scope Ev Call Cut)
as(_ & _ & _ & _ & _ & _ & _ & _ & actual & Pa & Q).
destruct(raised_transaction_cut _ _ _ U P)as(Un & Pn).
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(builder buf)fence first)packet stop)in *.
destruct(prepared_owned_catalog_driver input ctxt s0 k lower ready t child bs pl rows n bo arr tx log buf cell dir floor msg fence first owns
D Un Pn (reached_trans _ _ _ _ _ _ Root Scope) Cut Ev (fun b len Own=>or_introl Own) G Bnd Call)
as(u & uend & head & done_ & v & Visit & Pu & Names & Tc & Eval & EndFrame & Site & DR & Ac & Gu & W).
assert(actual=u)by exact(caller_path_deterministic _ _ actual u _ _ Pa Pu);subst actual.
exists after,u,uend,child,head,before,mark,packet,tx,log,buf,dir,floor,msg,fence,first,stop.
do 3(split;[assumption|]).
split;[exact(reached_trans _ _ _ _ _ _ To Visit)|].
do 3(split;[assumption|]).
split;[exact(narrow_message_tables u bs tx msg fence first owns _ (fun b len Own=>or_introl Own) Gu)|].
do 7(split;[assumption|]).
destruct(W Q)as(Tables & Catalog).
split;[exact Tables|split;[exact Catalog|]].
assert(V:reached body sys process_launch_tail u)by exact(reached_trans _ _ _ _ _ _ Scope Visit).
split.
- pose proof Catalog as(_ & _ & _ & _ & (_ & Account & _) & _).
pose proof Gu as(h & os & fs & ws & Ptr & _ & Hi & _ & _ & _ & _ & _ & _ & Ts & _).
assert(Cap:forall hp,heap_ptr_at u hp ->w2n hp<=scratchStart).
{ intros hp H;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-;exact Hi. }
destruct(history_head_region input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after u uend head child tx log dir
_ (unrestricted_seed sys bo arr pl rows n bs cell Prior) D Out Sys U P Time Run Prior Cell At J
(reached_trans _ _ _ _ _ _ To Visit) Eval Ac Q Ts Site Cap Account)as(Reads & Warm).
split;[exact(Warm msg Msg)|].
exact(history_register_entry head bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet
(w2n stop-w2n packet) Tables Catalog (or_intror(conj eq_refl eq_refl)) Room
(history_zone_start head dir _ tx Reads)(Warm msg Msg)).
- pose proof(evaluate_clock _ _ _ _ Call)as Earlier.
destruct(launch_buffer_at_quiet_driver input ctxt s0 k lower out sys fin rv bs pl rows n bo arr cell ready u u uend child head
D U P Out Sys Root Time Run Prior Cell Scope ltac:(lia) Pu eq_refl V Tc Ac Q Eval Site)
as(_ & Stack & _).
split;[exact Stack|].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root V)as Launch.
pose proof(reached_trans _ _ _ _ _ _ Root Scope)as Ready.
pose proof(path_code _ _ (proj1 M) _ _ Ready)as Cr.
pose proof(actual_system_prepared_stack input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv ready child
D Out Sys U P Time Run Prior Cell Scope Ev)as Placed.
pose proof(installed_frame_words input ctxt s0 k _ _ ready(strlit "evm_empty") D Ready ltac:(cbn;auto))as Empty.
assert(St:startup_stack ready child rec)by exact(conj Ev(conj Cur(conj Empty Placed))).
pose proof(snapshot_stack ready u child rec Cr Fr Gap St Pu)as Su.
pose proof(snapshot_height ready u child rec Cr Fr Gap Cur Pu)as Z.
destruct(launch_driver_older_words input ctxt s0 k lower u uend child D Un Pn Launch Tc Ac Eval)
as(en & mid & r & h & final & ret & En & EnFrame & Body & H & HFrame & _ & _ & Older).
assert(h=head)by exact(unique_system_driver sys h head (path_code _ _ (proj1 M) _ _ Root)
(reached_trans _ _ _ _ _ _ V H)(reached_trans _ _ _ _ _ _ V Site));subst h.
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Launch) En)as Me.
assert(Se:startup_stack en child rec)by(change(startup_stack(state_frame en)child rec);now rewrite EnFrame).
assert(Qe:quiet_system_message en child)by(change(quiet_system_message(state_frame en)child);now rewrite EnFrame).
assert(A:active_child head child).
{ change(active_child(state_frame head)child);rewrite HFrame;exact(proj1(quiet_start_stack en mid child rec r Me Fr Gap Se Qe Body)). }
assert(Unique:forall ev,active_child head ev ->ev=child).
{ intros ev Act;unfold active_child in Act,A;rewrite A in Act;now injection Act. }
assert(HighWord:forall i,i=112 \/i=168 \/i=176 ->gas_cell head child i=gas_cell ready child i).
{ intros i Slot.
change(gas_cell(state_frame head)child i=gas_cell ready child i);rewrite HFrame.
change(gas_cell mid child i=gas_cell ready child i);rewrite(quiet_start_pointer i Slot en mid child rec r Me Fr Gap Se Qe Body).
change(gas_cell(state_frame en)child i=gas_cell ready child i);rewrite EnFrame.
exact(snapshot_pointer i Slot ready u child rec Cr Fr Gap Cur Pu). }
assert(LowWord:forall i,i<=168 ->gas_cell head msg i=gas_cell ready msg i).
{ intros i I.
destruct(snapshot_older_words input ctxt s0 k lower ready u D Un Pn Ready ltac:(lia) Pu)as(_ & Old).
pose proof Gu as(hp & os & fs & ws & _ & _ & Cap & _ & _ & _ & Size & Top & _).
change(w2n hp<=scratchStart)in Cap.
assert(B:w2n(msg+n2w i)%w<scratchStart).
{ rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
unfold gas_cell;rewrite(Older Q _ B);exact(Old _ B). }
split;[|split;[|split;[|split]]].
2:{ intros ev Act;rewrite(Unique ev Act),(HighWord 112 (or_introl eq_refl));exact Link. }
2:{ destruct Recipient as(ptr & Low & High & Field).
exists ptr;split;[exact Low|split;[exact High|]].
rewrite LowWord by lia;exact Field. }
2:{ intros ev Act;rewrite(Unique ev Act).
unfold gas_cell in HighWord,LowWord;unfold child_message_links,load_table.
rewrite !HighWord by lia;rewrite !LowWord by lia;exact Links. }
2:{ exists ready;split;[exact To|].
pose proof G as(hp & os & fs & ws & Ptr & _ & Cap & _).
change(w2n hp<=scratchStart)in Cap.
destruct Se as(Act & Cont & Em & Place).
destruct(quiet_start_keys en mid child rec r (cons (strlit "heap_ptr") nil)
ltac:(vm_compute;reflexivity) Me Em Act Cont Fr Gap Qe Body)as(Keys & _).
assert(Ph:heap_ptr_at head hp).
{ change(heap_ptr_at(state_frame head)hp);rewrite HFrame.
change(heap_ptr_at mid hp);unfold heap_ptr_at;rewrite Keys by(cbn;auto).
change(heap_ptr_at(state_frame en)hp);rewrite EnFrame.
change(heap_ptr_at u hp);unfold heap_ptr_at;now rewrite Names. }
pose proof(reached_trans _ _ _ _ _ _ Visit Site)as R.
pose proof(message_group_block_rows ready bs pl rows n bo arr tx log (builder buf) msg fence first owns (fun b len Own=>or_introl Own) G)as Gr.
pose proof(message_group_block_rows head bs pl rows n bo arr tx log (builder buf) msg fence first owns (fun b len Own=>or_introl Own) Tables)as Gh.
split.
{ refine(interval_accounts ready head bs pl rows n bo arr tx log (builder buf) msg fence first owns (seed_owned_runtime_tables ready bs tx msg fence first owns G)
(fun b len Own=>or_introl Own) (reached_domain _ _ _ _ R)(Qz7ca.reached_byte_order _ _ _ _ R) _).
intros a L EndAddr _ _.
destruct(snapshot_older_words input ctxt s0 k lower ready u D Un Pn Ready ltac:(lia) Pu)as(_ & Old).
rewrite(Older Q a ltac:(lia));apply Old;lia. }
split.
{ intros b0 len x Low Size Fit Inside.
pose proof G as(h0 & _ & _ & _ & _ & _ & Limit & _ & TxRoom & FenceRoom & MsgRoom & HEnd & _).
change(w2n h0<=scratchStart)in Limit.
destruct(snapshot_older_words input ctxt s0 k lower ready u D Un Pn Ready ltac:(lia) Pu)as(_ & Old).
unfold contained_word in Inside;rewrite(Older Q x ltac:(lia));apply Old;lia. }
refine(older_caller_links ready head bs pl rows n bo arr tx log (builder buf) Gr Gh hp hp Ptr Ph (N.le_refl _)
(reached_domain _ _ _ _ R)(Qz7ca.reached_byte_order _ _ _ _ R) _).
intros h a H0 L K;unfold heap_ptr_at in Ptr,H0;rewrite Ptr in H0;injection H0 as <-.
destruct(snapshot_older_words input ctxt s0 k lower ready u D Un Pn Ready ltac:(lia) Pu)as(_ & Old).
rewrite(Older Q a ltac:(lia));apply Old;lia. }
intros ev Act;rewrite(Unique ev Act).
unfold cell_nat;change(gas_cell head child 16)with(gas_cell(state_frame head)child 16);rewrite HFrame.
change(gas_cell(state_frame mid)child 16)with(gas_cell mid child 16);rewrite(quiet_start_height en mid child rec r Me Fr Gap Se Qe Body).
change(gas_cell en child 16)with(gas_cell(state_frame en)child 16);rewrite EnFrame.
change(gas_cell(state_frame u)child 16)with(gas_cell u child 16);rewrite Z,Zero;reflexivity.
Qed.
End Qz356c.

Module Qz356d.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz111f Qz1c09 Qz1c3 Qz1101 Qz1051 Qz3 Qz17c Qz1393 Qz118c Qz156d Qz44f Qz18 Qz5d5 Qze1 Qz8c7 Qz81 Qz3220 Qz2c05 Qz3236 Qz321 Qz3b4 Qze3 Qz5 Qz1e Qz8f2 Qz13ac Qz159.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).
Local Example tail_ts:keeps_key (strlit "ts") no_fresh_tx process_child_tail=true.
Proof. vm_compute;reflexivity. Qed.
Local Example system_accounts:keeps_key (strlit "bal_accounts") after_builder_name body=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst.

(* The parameter of the directory read predicate is instantiated at the
   initial heap and recovered at the transaction actually used by launch. *)
Lemma history_heap_origin_seed {F}(s:state 64 F)bo arr pl rows n bs cell:
prior_withdrawal_catalog s bo arr pl rows n bs cell ->
history_read_seed s (fun owner _ _=>heap_ptr_at s owner).
Proof.
intros Prior hp dir H Name.
destruct(heap_read_seed s bo arr pl rows n bs cell Prior hp dir H Name)
as(h & ps & rs & zs & D & _ & _ & Lists).
exists h,ps,rs,zs;split;[exact D|].
split;[intros;exact H|split;[intros;exact H|]].
intros ad I k;exact(resident_list_enlarge s (heap_reads hp) (fun _ _=>heap_ptr_at s hp)
ad _ _ (fun _ _ _=>H) (Lists ad I k)).
Qed.

Theorem history_launch_heap input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after launch tx:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys process_child_tail after ->reached process_child_tail after process_launch_tail launch ->
FLOOKUP(globals launch)(strlit "ts")=Some(ValWord tx) ->
heap_ptr_at sys tx.
Proof.
intros D start Out To U P Cut Run Prior Cell Tail At Ts.
pose proof(path_code _ _ (evaluate_decls_functions _ guestAst s0 D:code start=guest_table) _ _
(reached_trans _ _ _ _ _ _ Out To))as C.
pose proof(proj1(forallb_forall _ _)miss_layout_keys (strlit "ts") ltac:(cbn;tauto))as Keys.
apply andb_true_iff in Keys as[Closed _].
rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ (path_code _ _ C _ _ Tail) tail_ts At))in Ts.
pose proof Prior as(_ & _ & _ & h & dir & _ & _ & _ & _ & _ & (_ & Account & _) & _).
assert(Name:FLOOKUP(globals after)(strlit "bal_accounts")=Some(ValWord dir)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 accounts_key_preserved) _ _ _ _ C system_accounts Tail));exact Account. }
destruct(history_open_region input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after tx dir
(fun owner _ _=>heap_ptr_at sys owner)(history_heap_origin_seed sys bo arr pl rows n bs cell Prior)
D Out To U P Cut Run Prior Cell Tail Ts Name)as(hp & ps & rs & zs & (_ & _ & _ & _ & Index & _) & Read & _).
destruct(directory_index_layout after hp dir ps rs Index)
as(ks & ns & ord & pos & cap & Layout & End & Min & Cap & Sep).
apply(Read dir 88);left;exists ks,ns,ord,pos,cap.
exact(conj Layout(conj End(conj Min(conj Cap(conj Sep (or_introl(conj eq_refl eq_refl))))))).
Qed.

Lemma history_entry_live (start sys:state 64 HostMemory.HostMemory)bs arr:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start body sys ->entry_cache start sys bs arr ->
exists ws item,live_cache sys ws item.
Proof.
intros M B Root (hp & ws & item & H & (Low & _) & Cache & _).
assert(Fresh:reached Qz1e.entry_call start Qz8c7.fresh_tx_call sys)
by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(Qz8c7.fresh_tx_site_heap start sys Qz8c7.fresh_tx_call M B eq_refl Fresh)
as(base & P & _ & Hi & Al).
unfold heap_ptr_at in H;rewrite H in P;injection P as <-.
exists ws,item,hp;refine(conj H(conj Al(conj Hi(conj _ Cache)))).
exact(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Low).
Qed.

(* Take the buffer from the named index in the prior catalog. The
   transaction and floor may come from independent launch witnesses. *)
End Qz356d.

Module Qz356e.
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
Import Qz111f Qz1c09 Qz107e Qz114a Qz118c Qzed2 Qz54 Qz1144 Qz5 Qz670 Qzc08 Qz159 Qz10e4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz273e Qz279e Qz2bf7 Qz1180 Qzc0d.


Import Qz2c1c Qz2c05 Qz2c39 Qz118d Qz2bf9 Qz2c04.

Import Qz2c28 Qz2bf8 Qz1104 Qz17b7 Qz1105.

Import Qz2c3a Qz2c27 Qz18.

(* The directory witness used by a writer can contain unrelated entries.
   Restrict the earlier witness to actual records before applying the
   writer frame, so the two witnesses need not agree on unused slots. *)
Import Qzc09.

Lemma area_reads_step {F}(s t:state 64 F)dir bound hp top parts records zones ix:
history_reads_within s dir bound ->
catalog_directory s hp dir parts records zones ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->mapped s ->heap_ptr_at t top ->w2n hp<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
(forall c l,directory_read_piece s hp dir parts records zones c l \/instance_segments ix c l ->
forall a,contained_word c l a ->memory t a=memory s a) ->
history_reads_within t dir bound.
Proof.
intros(h & ps & rs & zs & Old & Read & Idx & Lists) D Name Ready M Ptr Grow Dom Byte A I Keep.
assert(h=hp)by(pose proof(proj1 D)as P;pose proof(proj1 Old)as H;unfold heap_ptr_at in H,P;rewrite H in P;now injection P).
subst h.
set(req:=necessary_record s hp dir).
pose proof(minimize_directory _ _ _ _ _ _ Old)as Mini.
assert(Seen:history_frozen s dir (w2n hp) ps req zs ix).
{ exists hp;refine(conj Mini(conj _ (conj Name Ready)));split.
- intros c l J;exact(proj2(proj2(directory_piece_bounds _ _ _ _ _ _ Mini c l J))).
- intros r N R c l J;exact(proj2(instance_span s hp r c l R J)). }
assert(W:forall c l,directory_read_piece s hp dir ps req zs c l ->
forall a,contained_word c l a ->memory t a=memory s a).
{ intros c l J;exact(Keep c l (or_introl(necessary_piece _ _ _ _ _ _ _ _ _ _ D J))). }
destruct(history_frozen_step s t dir _ ps req zs ix hp top Seen M (proj1 D) Ptr Grow Dom Byte A I
ltac:(intros c l [J|J];[exact(W c l J)|exact(Keep c l(or_intror J))]))
as(stop & New & _ & _ & After).
exists stop,ps,req,zs;split;[exact New|].
refine(catalog_reads_within_frame s t hp stop dir ps ps req zs bound ix Mini _ W Name I Ready After).
split;[|split;[exact Idx|]].
- intros c l J;exact(Read c l (necessary_piece _ _ _ _ _ _ _ _ _ _ Old J)).
- intros ad J;exact(Lists ad (J _ _ _ Old)).
Qed.

Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import HostMemory.
Import Qz1c09 Qz267a Qz3ae Qz318 Qz1b3 Qz1b4 Qz319 Qz2db Qz3ad Qz189a Qzf46 Qzf Qz1da Qz5be Qz7c1 Qz31e Qz81 Qz31d4 Qz306c Qz3ab Qz3b4 Qze3 Qz5.
Import Qz2ac Qz1051 Qz17c Qz107e Qz2e5 Qz2c04 Qz234d Qz114a Qz159 Qz670 Qz18 Qz54 Qz4f Qz31d5 Qze1 Qz1144 Qz118d Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Example directory_checks:
forallb(entry_ok(strlit "bal_accounts")after_builder_name)(functions guestAst)=true /\
keeps_key(strlit "bal_accounts")after_builder_name frame_iteration=true /\
forallb(entry_ok(builder_index_name false)after_builder_name)(functions guestAst)=true /\
keeps_key(builder_index_name false)after_builder_name frame_iteration=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import Qz31dc Qz3076 Qz31f4 Qz2c05 Qz2c39 Qz2bf9 Qz111f.

Lemma area_reads_same {F}(s t:state 64 F)dir bound:
state_frame t=state_frame s ->history_reads_within s dir bound ->
history_reads_within t dir bound.
Proof.
intros Frame (hp & ps & rs & zs & D & Keep).
exists hp,ps,rs,zs;split;[exact(catalog_directory_same_frame s t hp dir ps rs zs Frame D)|].
change(catalog_reads_within (state_frame t) hp dir ps rs zs bound).
rewrite Frame;exact Keep.
Qed.

Lemma area_reads_head {F}(s:state 64 F)dir bound tx:
history_reads_within s dir (bounded_reads bound tx) ->
history_reads_within s dir bound.
Proof.
intros(h & ps & rs & zs & D & Read & Idx & Lists).
exists h,ps,rs,zs;refine(conj D(conj _ (conj _ _))).
- intros p k J;exact(proj2(Read p k J)).
- intros ix N R p k J;exact(proj2(Idx ix N R p k J)).
- intros ad J k;exact(resident_list_enlarge s _ _ ad _ _ (fun p l (Q:bounded_reads bound tx p l)=>proj2 Q) (Lists ad J k)).
Qed.

(* Retain any fixed read region through the driver, including disjointness
   with the private storage registry. *)
Theorem area_reads_live {F}(Live:state 64 F->Prop)(s:state 64 F)dir bound ceiling lower lo owns:
mapped s ->covered_reads dir lo ceiling owns s ->
history_read_writes Live s dir ceiling lower lo owns ->
history_reads_within s dir bound ->
forall x,live_history Live s x ->enters_loop frame_guard x=true ->lower<clock x ->
history_reads_within x dir bound.
Proof.
intros M Seed Writes Start x Past;induction Past as[|a b P IH Prefix On Run La Lb];intros Again Time.
- exact(area_reads_same s (initial_frames s) dir bound eq_refl Start).
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock b<=clock a-1)in Le.
assert(Early:lower<clock a)by lia.
pose proof(history_live_limit Live s dir ceiling lower lo owns M Seed Writes a P On Early)as Cover.
destruct(Writes a b Prefix P On Run Again Time La (Lb Again) Cover)
as(hp & parts & records & zones & index & H & Cap & (h & Dir & _ & Name & Ready) & Keep).
assert(h=hp)by(pose proof(proj1 Dir)as T;unfold heap_ptr_at in T,H;rewrite H in T;now injection T).
subst h.
pose proof(path_mapped _ _ _ _ M (buffer_prefix_reached s a Prefix))as Ma.
destruct(history_next_heap a b hp (proj1 Ma) H Cap On Run)as(top & Pt & Grow & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct directory_checks as(C & K & I & J).
exact(area_reads_step a b dir bound hp top parts records zones index (IH On Early) Dir Name Ready Ma Pt Grow D B
(run_keeps_key _ _ C (frame_iteration,dec_clock a)(proj1 Ma) K _ _ Run)
(run_keeps_key _ _ I (frame_iteration,dec_clock a)(proj1 Ma) J _ _ Run) Keep).
Qed.
End Qz356e.

Module Qz356f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzc08 Qz670 Qz159 Qzd4 Qz3.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qze97 Qzed2.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz1ba Qzd52 Qzdcb.
Import Qz1833 Qz1684 Qzf0d Qzd60 Qz1837.

Import Qzd65 Qz2011 Qz1765 Qz3068 Qz8b7 Qz1466 Qz1683.

(* Inner journal targets belong to the same group as the transaction
   tables. In particular every replay keeps the entire message interval. *)
Lemma message_journal_group {F}(x:state 64 F)bs pl rows n bo arr tx log address builder msg fence first prior:
rollback_live_p x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
journal_group x log fence (w2n first-w2n fence).
Proof.
intros Live.
pose proof Live as(count & inners & N & _ & (_ & outer & _ & _ & _ & Id & (_ & (_ & Slot) & _) & _) & Hist &
(hp & old & fresh & warm & Lay) & _ & Ext & Cv).
pose proof Lay as(H & Al & Lim & _).
destruct(Ext hp old fresh warm Lay)as(Group & _).
refine(tracked_from_live x bs pl rows n bo arr tx log address builder msg fence first prior
(message_table_regions bs pl rows n bo arr tx log builder fence first) fence (w2n first-w2n fence)
(fun _=>False) Live (ex_intro _ hp(ex_intro _ old(ex_intro _ fresh(ex_intro _ warm Lay))))
(or_intror(conj eq_refl eq_refl)) _ ltac:(intros;contradiction) ltac:(intros;contradiction)).
intros rn i h r Name Lt T Ptr Ready No c k Seg.
rewrite N in Name;injection Name as <-.
destruct(Hist i Lt)as(t & key & val & Sl & _ & _ & Known);rewrite T in Sl;injection Sl as <-.
destruct Known as[(off & Io & _ & S)|[Eq|Reg]].
- exfalso;apply No;exists off;split;[cbn in Io|-*;tauto|exact S].
- exfalso;apply No;exists 32;split;[cbn;auto|congruence].
- destruct(Cv _ Reg)as(q & I & E).
destruct(proj1 Group q (in_or_app _ _ _ (or_introl I)))as(R & Apart).
assert(q=r)by exact(reusable_address_unique x hp h q r R Ready E).
subst q;exact(Apart fence (w2n first-w2n fence) c k (or_intror(conj eq_refl eq_refl)) Seg).
Qed.

Lemma history_journal_message {F}(x y:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames:
storage_head bs pl rows n bo arr tx log buf msg fence first x frames ->
group_pass x y log ->message_warm_order x msg ->message_warm_order y msg.
Proof.
intros (_ & _ & _ & addr & lo & prior & Low & State & Floor & Gap) Pass Warm.
pose proof(message_journal_group x bs pl rows n bo arr tx log addr (BuilderKeyBuffer buf) msg fence first prior State)as Group.
destruct State as(_ & _ & _ & _ & _ & _ & (hp & _ & _ & _ & H & _ & _ & _ & Tx & Fence & Msg & Fit & _ & _ & _ & _ & _ & _ & _ & Bounds) & _).
pose proof(proj1(Bounds fence (w2n first-w2n fence) (or_intror(conj eq_refl eq_refl))))as Base.
assert(Below:forall q,heap_ptr_at x q ->w2n fence+(w2n first-w2n fence)<=w2n q).
{ intros q Q;unfold heap_ptr_at in H,Q;rewrite H in Q;injection Q as <-;lia. }
refine(message_warm_order_frame x y msg ltac:(pose proof(w2n_lt first);lia) _ Warm).
intros p I;apply(proj2(Pass fence (w2n first-w2n fence) (fun _=>False) Base ltac:(lia) Below Group)).
unfold contained_word in *;lia.
Qed.
End Qz356f.

Module Qz3570.
Import Qz2c05 Qz31f4.
Import Qz129f.
Import Qz31df Qz2e4.
Import Qz31f8.
Import Qz30c9 Qz319a.
Import Qz1684.
Import Qz3226 Qz2c27.
Import Qz322d.
Import Qz2c29.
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
Import Qzd65 Qz22e9 Qz1c09 Qz1833 Qz21ab Qz182f Qz184b Qz2761 Qz8b7 Qz1e6f Qz167f Qz167d Qz1b4 Qz23 Qz189a Qzd52 Qzf46 Qzf Qz18 Qz1da Qz2e5 Qz2ac Qz81 Qz54 Qz22f1 Qz2485 Qz234d Qz306b Qz306d Qz3068 Qz306e Qz2e4 Qz5 Qz1e Qz159 Qz22e7.
Import Qz3225.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz356f Qz3239 Qz234e Qz3407 Qz3229 Qz1765 Qz4a Qz670 Qz1b3 Qze1 Qze3 Qzc.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition enabled_warm_order (head:S) msg high:=
forall x y,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
high+1<clock y ->message_warm_order x msg ->message_warm_order y msg.

Lemma warm_order_prefix (head:S) msg high:
enabled_warm_order head msg high ->message_warm_order head msg ->
forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
high+1<clock x ->message_warm_order x msg.
Proof.
intros Step Warm x Prefix;induction Prefix as[|a b P IH On E];intros Next Cut.
- exact Warm.
- pose proof(evaluate_clock _ _ _ _ E)as Bound;change(clock b<=clock a-1)in Bound.
exact(Step a b P On E Next Cut (IH On ltac:(lia))).
Qed.

Lemma terminal_order (head last:S) ret high bs pl rows n bo arr tx log buf msg fence first floor (Live:S->Prop):
mapped head ->creation_journal_bounds bs tx log bo arr floor ->
evaluate(driver,head)=(Some(panSem.Return ret),last) ->high+1<=clock last ->
enabled_warm_order head msg high ->message_warm_order head msg ->
(forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->high<=clock x ->
live_history Live head x /\caller_table_links x) ->
(forall a,payment_origin Live head a high ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) ->
message_warm_order last msg.
Proof.
intros M Geo Run Cut Steps Warm Ready Storage.
destruct(terminal_root_iteration head last ret (proj1 M) Run)as(x & mid & ep & fin & Pr & On & Lt & Frame & Epi & Root & End).
destruct(Ready x Pr On ltac:(lia))as(Hist & Links).
assert(Age:high+1<=clock x)by lia.
destruct(Storage x (ex_intro _ x(conj Pr(conj On(conj Age(conj eq_refl Hist))))))as(frames & Store).
pose proof(path_mapped _ _ _ _ M(buffer_prefix_reached head x Pr))as Mx.
assert(Mid:mapped mid)by(change(mapped(state_frame mid));now rewrite Frame).
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x mid frames Frame Store)as St.
destruct(receipt_history_restore mid ep bs pl rows n bo arr tx log buf msg fence first frames floor
Mid Geo (caller_table_links_frame x mid Frame Links) St Epi)as(_ & _ & _ & _ & Groups & _).
assert(W:message_warm_order mid msg).
{ change(message_warm_order(state_frame mid)msg);rewrite Frame;exact(warm_order_prefix head msg high Steps Warm x Pr On ltac:(lia)). }
pose proof(history_journal_message mid ep bs pl rows n bo arr tx log buf msg fence first frames St Groups W)as Order.
unfold message_warm_order;rewrite (f_equal(@memory _ _)End:memory last=memory fin),(root_restore_memory ep fin Root);exact Order.
Qed.

Lemma publish_message_order (last tailfin before:S) bs pl rows n bo arr tx log buf msg fence first packet stop:
history_source_publication tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->
state_frame tailfin=state_frame last ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
message_warm_order last msg ->message_warm_order before msg.
Proof.
intros (_ & _ & _ & Write & _) End Room Size Warm.
refine(message_warm_order_frame tailfin before msg ltac:(pose proof(w2n_lt stop);lia) _ _).
- intros a H;apply Write;intros i Small E;subst a;unfold contained_word in H.
rewrite frame_slot_offset in H by(pose proof(w2n_lt stop);lia);lia.
- change(message_warm_order(state_frame tailfin)msg);now rewrite End.
Qed.
End Qz3570.

Module Qz3571.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz22e9 Qz1 Qz1a9 Qz1b3 Qz18 Qz1da Qz2ac Qz15af Qz81 Qz2348 Qz15bf Qz15c3 Qz5 Qz159 Qzddd Qz22e7 Qz1576.
Import Qz1739 Qzf46 Qz2e5 Qzf Qz1b4 Qz472 Qz1b0 Qz46f Qz40 Qze93 Qze3 Qze1 Qz54 Qz4f Qzde Qzc Qz10.
Import Qz234d.
Import Qz234e Qz189a.
Import Qz2c04 Qz31dc Qz114a Qz118d Qz670 Qzc06 Qz15bc Qz1144 Qz111f Qz116d Qzc08 Qz107e.
Import Qz3076.
Import Qz3395 Qz30bb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import HostMemory.
Import Qz3570 Qz356f Qz3407 Qz3239 Qz3068 Qz1e6f Qz1765 Qz167f Qz2e4 Qz46d Qz8b7 Qz339f Qz46c Qz464 Qz1727.
Section Driver.
Local Abbreviation F:=HostMemory.HostMemory.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.



Definition warm_child_site (s:state 64 F) lower:=
forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,a)=(None,b) ->lower<clock b ->payment_origin L s a (lower+1) ->
L a ->L b ->forall frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames ->
forall ep,evaluate(Qz46d.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->reached frame_finish_select a child_arm ep ->
evaluate(child_arm,ep)=(None,b) ->
message_warm_order ep msg ->message_warm_order b msg.

Definition warm_dispatch_site (s:state 64 F) lower:=
forall a b (op:word 8),history_dispatch_edge L s a b lower ->reached driver s frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<clock b ->
payment_origin L s a (lower+1) ->L a ->L b ->
message_warm_order a msg ->message_warm_order b msg.

Theorem enabled_warm_sites (s:state 64 F) high:
let lower:=high+1 in
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->L s ->
payment_driver_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s high ->
creation_journal_bounds bs tx log bo arr floor ->
(forall a,payment_origin L s a high ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) ->
warm_child_site s lower ->warm_dispatch_site s lower ->
enabled_warm_order s msg high.
Proof.
intros lower M Own Room Init Sites Geo Storage Child Other pre y Prefix On0 Iter On Cut Warm.
pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
pose proof(payment_driver_history bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s high M Own Room Init Sites)as Heads.
destruct(Heads pre Prefix On0 ltac:(lia))as(History & Old).
destruct(Heads y (prefix_next s pre y Prefix On0 Iter) On ltac:(lia))as(_ & Next).
assert(Gf:forall x y0,state_frame y0=state_frame x ->G x ->G y0).
{ intros x y0 E (R & W);split;[exact(registered_message_frame x y0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(caller_table_links_frame x y0 E W). }
assert(Lf:forall x y0,state_frame y0=state_frame x ->L x ->L y0).
{ intros x y0 E (R & ev & rec & Fr & Low & Gap & Stack);split;[exact(Gf x y0 E R)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(startup_stack(state_frame y0)ev rec);now rewrite E]]]]. }
destruct(frame_loop_enter _ On0)as(w0 & Guard0 & NZ & Pos0).

assert(Above:lower+1+1<=clock pre)by(unfold lower;lia).
pose proof(Lf pre (dec_clock pre) eq_refl Old)as Before.
pose proof(reached_child _ _ _ _ _ _ (buffer_prefix_reached s pre Prefix)(while_body_run _ _ _ w0 Guard0 NZ Pos0))as At.
destruct(history_iteration_results driver s (dec_clock pre) y (path_code _ _ (proj1 M) _ _ At) At Iter)as[(mid & fin & Site & _ & Done & Frame & End & ->)|(pc & out & Site & Body & -> & Pc & NC)].
+ assert(Origin:payment_origin L s mid (lower+1))by(exists pre;exact(conj Prefix(conj On0(conj Above (conj Frame History))))).

assert(Orig:payment_origin L s mid high)by(exists pre;refine(conj Prefix(conj On0(conj _ (conj Frame History))));lia).
destruct(Storage mid Orig)as(frames & Head).
pose proof(Lf pre mid Frame Old)as LM.
assert(Wmid:message_warm_order mid msg)by(change(message_warm_order(state_frame mid)msg);now rewrite Frame).
pose proof(path_mapped _ _ _ _ M Site)as Mm.
destruct(finish_branches_root mid fin Done End)as(ep & _ & Epi & Exit).
destruct(receipt_history_restore mid ep bs pl rows n bo arr tx log buf msg fence first frames floor
Mm Geo (proj2(proj1 LM)) Head Epi)as(_ & _ & _ & _ & Groups & _).
pose proof(history_journal_message mid ep bs pl rows n bo arr tx log buf msg fence first frames Head Groups Wmid)as Wep.
change(message_warm_order fin msg).
destruct Exit as[(_ & Root)|(Kind & Path & Arm)].
* unfold message_warm_order;rewrite(root_restore_memory _ _ Root);exact Wep.
* exact(Child mid fin Site Done End Cut Origin LM (Lf (leave_local (dec_clock pre) fin (strlit "done")) fin eq_refl Next)
frames Head ep Epi Kind Path Arm Wep).
+ set(a:=frame_call_state(before_selection (dec_clock pre))pc)in *.
pose proof(Lf (dec_clock pre) a eq_refl Before)as La;destruct(frame_fetch_byte a out Body)as(op & Fetch).
assert(Origin:payment_origin L s a (lower+1))by(exists pre;exact(conj Prefix(conj On0(conj Above (conj eq_refl History))))).
change(message_warm_order out msg).
destruct(classic(priced_stack_at a op))as[Test|No].
* pose proof La as(Ga & ev & rec & Fr & Low & Gap & St).
pose proof(proj1(proj1 Ga))as(hp & os & fs & ws0 & Ptr & _ & Max & _ & _ & _ & Msg & Bound & _).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(priced_dispatch_footprint a out ev rec hp op Test Fetch Ma Fr Low Gap St Ptr Max Body)as(S & K & W).

apply(message_warm_order_frame a out msg ltac:(pose proof(w2n_lt hp);lia));[|exact Warm].
intros p [_ Hi];apply W;lia.
* assert(Edge0:history_dispatch_edge L s a out lower).
{ exists pre,pc;exact(conj Prefix(conj History(conj On0(conj Iter(conj On(conj Cut(conj eq_refl(conj Pc NC)))))))). }
exact(Other a out op Edge0 Site Fetch No Body Cut Origin La (Lf (leave_dispatch (dec_clock pre) out pc) out eq_refl Next) Warm).
Qed.
End Driver.
End Qz3571.

Module Qz3572.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz22e9 Qz1 Qz1a9 Qz1b3 Qz18 Qz1da Qz2ac Qz15af Qz81 Qz2348 Qz15bf Qz15c3 Qz5 Qz159 Qzddd Qz22e7 Qz1576.
Import Qz1739 Qzf46 Qz2e5 Qzf Qz1b4 Qz472 Qz1b0 Qz46f Qz40 Qze93 Qze3 Qze1 Qz54 Qz4f Qzde Qzc Qz10.
Import Qz234d.
Import Qz234e Qz189a.
Import Qz2c04 Qz31dc Qz114a Qz118d Qz670 Qzc06 Qz15bc Qz1144 Qz111f Qz116d Qzc08 Qz107e.
Import SourceSemantics.
Import HostMemory.
Import Qz3396 Qzc09 Qz1180 Qz1e6f Qz1ab1 Qz2171 Qz2176 Qz2090 Qz1e Qzd2a.
Import Qzdef Qz10d5 Qz17c Qz6ad Qz152c Qz1aad Qz8f2 Qz6ac Qz1b71 Qzc49.
Import Qz3076.
Import Qz3395 Qz30bb.
Open Scope N_scope.
Local Example tload_keeps_bs:keeps_key(strlit "bs")after_init_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate guest_table.


Import HostMemory.
Import Qz3396 Qzc09 Qz1180 Qz1e6f Qz1ab1 Qz2171 Qz2176 Qz2090 Qz1e Qzd2a.
Import Qz3397 Qz305b Qz20c4 Qz208f Qz1f4d Qz2f9d BBCopy Qz1bb6 Qz3061 Qz5d5 Qz44f Qz8b1 Qz23 Qz1ac2.
Import Qz2f01 Qz24b7 Qz24b8 Qz1f51 Qzd4 Qz18c6 Qz4a Qz3d1 Qz1b67 Qz3060 Qz2488 Qz188a Qz450 Qz1374 Qz127b Qz63 Qz5f7 Qz189f Qz20ae.
Import Qz3076.
Import Qz3395 Qz30bb.
Open Scope N_scope.
Local Opaque evaluate guest_table.


Import Qz3571 Qz1765 Qz2487.
Section Regions.

Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.


Definition order_mutations (s:state 64 HostMemory.HostMemory) lower:=
forall a b (op:word 8),history_dispatch_edge L s a b lower ->reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)packet_writers -> ~List.In(w2n op)log_bytes ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<clock b ->
payment_origin L s a (lower+1) ->L a ->L b ->message_warm_order a msg ->message_warm_order b msg.

Definition order_memory (s:state 64 HostMemory.HostMemory) lower:=
forall a b (op:word 8),history_dispatch_edge L s a b lower ->reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->w2n op<>92 ->read_case(w2n op) ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<clock b ->
payment_origin L s a (lower+1) ->L a ->L b ->message_warm_order a msg ->message_warm_order b msg.

Theorem order_memory_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start driver head ->
w2n sponge_frontier<=w2n arr+128 ->w2n arr+128<=w2n tx ->
payment_meter_origin head lower L ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
order_mutations head lower ->
order_memory head lower.
Proof.
intros D start M U P Root Low Floor Fuel Heads Write.
intros a b op Edge0 At Fetch No Ar Hash Temp Cases E Time Origin Live Next Bound.
destruct(classic(List.In(w2n op)packet_writers))as[Writer|Reader].
{ destruct(classic(List.In(w2n op)log_bytes))as[InLog|Other].
2:{ exact(Write a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound). }
destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
assert(Cut:lower+1<=clock pre)by lia.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(Heads pre History On Cut)as(((ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _) & _) &
((_ & Full) & Floors & _) & _).
assert(Chain:current_chain pre ev rec tail)
by exact(conj(proj1(proj1 X))(conj(proj1(proj2(proj1 X)))Spill)).
destruct(Full ev rec tail Chain)as((l & Inv) & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Logs:watched_logs(state_frame a)ev rec l)by(rewrite Eq;exact(watched_logs_start pre ev rec tail l Fr Inv)).
pose proof(packet_floor_log pre a ev msg _ (f_equal (@memory 64 _) Eq)
(Floors ev rec tail Chain ev rec (or_introl eq_refl)) (proj2(proj1 Logs)))as After.
pose proof(proj1(payment_dispatch_ranges start a pre (proj1 M) Site Eq
(Fuel pre Prefix On Cut History a op Eq At Fetch (or_intror(or_intror InLog)))))as Copy.
pose proof(consumer_arenas start pre frame_loop lower M (declaration_base guestAst _ s0 D) U P eq_refl
(reached_trans _ _ _ _ _ _ Root(buffer_prefix_reached head pre Prefix)) ltac:(lia))as A.
assert(Arena:guest_arenas a)by(change(guest_arenas(state_frame a));now rewrite Eq).
assert(Entry:executing_stack_state a ev rec)by(change(executing_stack_state(state_frame a)ev rec);now rewrite Eq).
assert(Bf:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Eq).
assert(Range:160<=w2n op<=164)by(destruct InLog as[H|[H|[H|[H|[H|[]]]]]];lia).
pose proof(proj1(proj1(proj1 Live)))as(hp & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Fst & LimitHp & _).
change(w2n hp<=scratchStart)in Max.
assert(Storage:frame_log_storage a ev l hp (fun x=>w2n x+8<=w2n msg+176)).
{ change(watched_logs a ev rec l)in Logs.
destruct Logs as((_ & l' & data & n0 & cap & Slot & Vec & Min & High & Pos & Fit & End & _) & _ & Addr).
rewrite Addr in Slot;injection Slot as <-.
exists data,n0,cap;refine(conj Ptr(conj Max(conj Vec(conj Pos(conj Fit(conj Min(conj High(conj End _)))))))).
intros c Small;split;[lia|left].
destruct(N.lt_ge_cases (w2n data) scratchStart)as[Heap|Scratch];[|lia].
specialize(After l data Addr (proj1 Vec) Heap);lia. }
destruct(watched_log_footprint start a b ev rec l (w2n op) hp _ Storage M Site Range Fetch
(path_mapped _ _ _ _ M Site) Fr Gap Entry Logs Bf Arena Copy E)as(_ & _ & _ & W & _).
refine(message_warm_order_frame a b msg ltac:(pose proof(w2n_lt first);lia) _ Bound).
intros x [_ Hi];exact(W x Hi). }
destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
assert(Cut:lower+1<=clock pre)by lia.
pose proof(proj1(proj1(Heads pre History On Cut)))as Bank.
assert(Kind:read_memory_code a(w2n op)).
{ unfold read_memory_code.
destruct Cases as[Bad|[Ranges|[LoadOp|[HashOp|[Ret|Rev]]]]].
- contradiction.
- destruct(payment_dispatch_ranges start a pre (proj1 M) (reached_trans _ _ _ _ _ _ Root At) Eq
(Fuel pre Prefix On Cut History a op Eq At Fetch (or_introl Ranges)))as(Copy & Store).
assert(Split:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ cbn in Ranges;intuition congruence. }
destruct Split as[C|S];[right;left;exact(conj C Copy)|right;right;right;right;exact(conj S Store)].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev. }
pose proof Live as((((hp & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Fst & LimitHp & _) & _) & _) & Stack).
destruct(payment_memory_interval input ctxt s0 k head pre a b lower (w2n op) hp D M U P Root At Prefix Cut Eq Bank Ptr Max Stack Kind Fetch E)
as(_ & _ & W).
refine(message_warm_order_frame a b msg ltac:(pose proof(w2n_lt first);lia) _ Bound).
intros x [Lo Hi];apply W;lia.
Qed.
Theorem order_from_memory input ctxt s0 k s lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start driver s ->
digit_workspace_before start pl ->w2n pl<=w2n arr+128 ->w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
order_memory s lower ->warm_dispatch_site bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower.
Proof.
intros D start M Head Digit Pl KeyEnd (Bl & End & Gap & Arr & Floor) Writers.
intros a b op Edge0 At Fetch No Call Cut Origin Live Next Bound.
pose proof(reached_trans _ _ _ _ _ _ Head At)as Site.
pose proof Live as(((Reg & _) & _) & Stack).
destruct Reg as(hp & os & fs & warm & H & Al & Max & BL & TL & MF & Fst & LimitHp & Bs & _).
change(w2n hp<=scratchStart)in Max.
destruct(classic(read_arithmetic op))as[Ar|Ar].
{ destruct(arithmetic_interval input ctxt s0 k a b op pl D M Site Ar Fetch Call Digit Stack)as(_ & _ & _ & _ & W).
refine(message_warm_order_frame a b msg ltac:(pose proof(w2n_lt first);lia) _ Bound).
intros x [Lo Hi];apply W;lia. }
destruct(N.eq_dec(w2n op)64)as[Hash|Hash].
{ change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Hash in Fetch.
destruct Stack as(ev & rec & Fr & Small & Space & St).
destruct(ancestor_sparse_dispatch start a b ev rec _ bs M Site ancestor_byte_checked Fetch Fr Small Space St Bs ltac:(lia) Call)
as(_ & _ & W).
refine(message_warm_order_frame a b msg ltac:(pose proof(w2n_lt first);lia) _ Bound).
intros x [Lo Hi];apply W;[right|];lia. }
destruct(N.eq_dec(w2n op)92)as[Temp|Temp].
2:{ exact(Writers a b op Edge0 At Fetch No Ar Hash Temp (pending_read_byte a op Ar Hash Temp No) Call Cut Origin Live Next Bound). }
unfold w2w in Fetch;rewrite Temp in Fetch.
destruct Stack as(ev & rec & Fr & Small & Space & St).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(initialized_dispatch_after_evm_key input ctxt s0 k a D Site)as(bs0 & kb & A & B & Key & Before).
rewrite Bs in B;injection B as <-.
assert(Sk:forall q u,reached frame_dispatch_call a q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros q u R;destruct(initialized_dispatch_storage_key input ctxt s0 k a q u D Site R)as(b' & B' & K').
rewrite(proj2(reached_keeps_key _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ma)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as <-;exact K'. }
destruct(tload_hole_dispatch input ctxt s0 k a b ev rec kb(block_key_address bs)D Site Fetch Fr Small Space St Key Sk ltac:(lia) ltac:(lia) Call)as(_ & _ & W).
refine(message_warm_order_frame a b msg ltac:(pose proof(w2n_lt first);lia) _ Bound).
intros x [Lo Hi];apply W;[unfold tload_keep;lia|lia].
Qed.
End Regions.
End Qz3572.

Module Qz3573.
Import Qzf0d.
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
Import Qz3398 Qz3075 Qz22fe Qz3045.


Import Qz30bb.
Import Qzd4 Qz44f Qz3399 Qz339a.
Import Qz2f01 Qz22e9 Qz208f Qz2090 Qz8b7 Qz1 Qz1e6f Qz114a Qz188a Qz189f Qz1a9 Qz1b3 Qz1b4 Qz3d1 Qz8b1 Qz15aa Qzf Qz1da Qz1374 Qz248f Qz5d5 Qz15af Qz1b42 Qze93 Qz81 Qz54 Qz55 Qz3394 Qz2c04 Qz3076 Qz339b Qz234e Qz3061 Qz234d Qz248c Qz15bf Qz15c3 Qze3 Qz5 Qz670 Qzc08 Qz1e Qz3b9 Qz159 Qz22e7 Qz4f.
Import Qz1aac Qz8f2.
Import Qz2f9d BBCopy Qz127b.
Import Qz339d Qz31db Qz3068.
Import Qz339e Qz2332 Qz22eb Qz2fa5 Qz2faa Qz2fac Qzd65 Qzf0d Qzd52 Qz2fd9 Qz30bd Qz23 Qz26ec.
Import Qz339f Qz46d Qz46c Qz464 Qz2ac Qz18.
Import Qzde Qz3395 Qz2f7a.
Import Qz3572 Qz1765.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Section Regions.

Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.


Definition order_no_tstore (s:state 64 HostMemory.HostMemory) lower:=
forall a b (op:word 8),history_dispatch_edge L s a b lower ->reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)packet_writers -> ~List.In(w2n op)log_bytes ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<clock b ->
payment_origin L s a (lower+1) ->L a ->L b ->message_warm_order a msg ->w2n op<>93 ->message_warm_order b msg.

Theorem history_tstore_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(forall p len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->reached Qz1e.entry_call start driver head ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
order_no_tstore head lower ->
order_mutations bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start Sub Root Key (Bl & End & Gap & Arr & Floor) Heads Sites.
intros a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound.
destruct(N.eq_dec(w2n op)93)as[Store|Miss].
2:{ exact(Sites a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound Miss). }
destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev & rec & tail & root & stack & X & Nest & _) & _) & _ & _ & Journal).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Space & _) & _).
assert(Entry:executing_stack_state a ev rec)by(change(executing_stack_state(state_frame a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R & Links) & Stack);split.
- split;[exact(registered_message_frame a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Eq) R)|].
exact(caller_table_links_frame a pre (eq_sym Eq) Links).
- destruct Stack as(p & r & Fp & Lo & Hi & St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(startup_stack(state_frame pre)p r);now rewrite <-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(Tables & _ & _ & _ & _ & _ & _ & J & Cap).
unfold w2w in Fetch;rewrite Store in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h & os & fs & ws0 & Ptr & _ & Max & _ & Tf & Fm & Mf & Fh & _).
refine(message_warm_order_frame a b msg ltac:(pose proof(w2n_lt first);lia) _ Bound).
intros x [Lo Hi].
assert(Mode:journal_word a bs tx log msg fence first x).
{ exists owns,fence,(w2n first-w2n fence).
split;[exact R|split;[exact(Sub _ _ (or_intror(conj eq_refl eq_refl)))|split;[right;split;[lia|left;lia]|]]].
unfold contained_word;lia. }
exact(transient_packet_observe input ctxt s0 k a b ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first x
D (reached_trans _ _ _ _ _ _ Root At) Fetch E Entry Fr Space Tables Bl ltac:(lia) J Cap Mode).
Qed.
Definition order_no_self (s:state 64 HostMemory.HostMemory) lower:=
forall a b (op:word 8),history_dispatch_edge L s a b lower ->reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)packet_writers -> ~List.In(w2n op)log_bytes ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<clock b ->
payment_origin L s a (lower+1) ->L a ->L b ->message_warm_order a msg ->w2n op<>93 ->w2n op<>71 ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\0<cell_nat a ev 16) ->
memory_globals a<>memory_globals s ->message_warm_order b msg.

Theorem history_self_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(forall p len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->reached Qz1e.entry_call start driver head ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
w2n sponge_frontier<=w2n bs ->receipt_root_query head msg owns ->
(forall ev,active_child head ev ->cell_nat head ev 16=0) ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
order_no_self head lower ->
order_no_tstore head lower.
Proof.
intros D start U P Sub Root Key (Bl & End & Gap & Arr & Floor) Sponge Query EmptyHead Heads Sites.
intros a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss.
destruct(N.eq_dec(w2n op)71)as[Byte|Missing].
2:{ assert(Ne:w2n op<>74)by(intro Yes;apply NotAr;right;rewrite Yes;cbn;auto).
assert(Operands:forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\0<cell_nat a ev 16).
{ intros ev Active;destruct(unpriced_operands a op ev No Active)as(Enough & Empty).
split;[exact Enough|].
destruct(N.eq_dec(cell_nat a ev 16)0)as[Zero|Pos];[|lia].
destruct(Empty Zero)as[Same|[Bad|[]]];congruence. }
refine(Sites a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Missing Operands _).
intro Same;pose proof(f_equal snd Same:globals a=globals head)as Gl;pose proof(f_equal fst Same:memory a=memory head)as Mem.
destruct Live as(_ & ev & rec & Fr & Small & Space & St).
pose proof(proj1 St)as Ev;pose proof(proj2(Operands ev Ev))as Positive.
assert(EvH:active_child head ev)by(unfold active_child;now rewrite <-Gl).
specialize(EmptyHead ev EvH);unfold cell_nat,gas_cell in Positive,EmptyHead;rewrite Mem,EmptyHead in Positive;lia. }
destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev & rec & tail & root & stack & X & Nest & Spill & _) & Keys) & _ & Targets & Journal).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Space & _) & _).
assert(Entry:executing_stack_state a ev rec)by(change(executing_stack_state(state_frame a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R & Links) & Stack);split.
- split;[exact(registered_message_frame a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Eq) R)|].
exact(caller_table_links_frame a pre (eq_sym Eq) Links).
- destruct Stack as(p & r & Fp & Lo & Hi & St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(startup_stack(state_frame pre)p r);now rewrite <-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(Tables & _).
pose proof(receipt_lookup_indexes a bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Tables (proj2(proj1 Live)) ltac:(lia))as Ix.
pose proof(proj1 X)as(Ev & Cur & _).
assert(Chain:current_chain pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(Target:receipt_readable_target bs tx msg fence first pre ev).
{ destruct(classic(saved_target pre ev rec tail))as[Saved|Missing].
- exact(saved_target_readable pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(receipt_origin_readable head pre bs tx msg fence first ev owns Query (proj1(proj1(proj1 Pre)))
(target_from_stack head bs msg pre ev rec tail (proj1 Targets) Chain Missing)). }
unfold w2w in Fetch;rewrite Byte in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h & os & fs & ws0 & Ptr & _ & Max & _ & Tf & Fm & Mf & Fh & _).
refine(message_warm_order_frame a b msg ltac:(pose proof(w2n_lt first);lia) _ Bound).
intros addr [Low High];change(w2n heap_limit)with scratchStart in Max.
assert(Watch:exists c len,owns c len /\contained_word c len addr).
{ exists fence,(w2n first-w2n fence);split;[exact(Sub _ _ (or_intror(conj eq_refl eq_refl)))|unfold contained_word;lia]. }
refine(history_selfbalance_cell input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D U P (reached_trans _ _ _ _ _ _ Root At) Fetch E ltac:(lia) Entry Fr Space Ix
(readable_target_frame bs tx msg fence first pre a ev Eq Target) Sponge owns R addr ltac:(lia) ltac:(lia) _).
exact Watch.
Qed.
Definition order_no_account (s:state 64 HostMemory.HostMemory) lower:=
forall a b (op:word 8),history_dispatch_edge L s a b lower ->reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)packet_writers -> ~List.In(w2n op)log_bytes ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<clock b ->
payment_origin L s a (lower+1) ->L a ->L b ->message_warm_order a msg ->w2n op<>93 ->w2n op<>71 ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\0<cell_nat a ev 16) ->
memory_globals a<>memory_globals s ->~((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60) ->message_warm_order b msg.

Theorem history_account_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start driver head ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->

(forall p len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->
panSem.code start=guest_table ->payment_meter_origin head lower L ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
order_no_account head lower ->order_no_self head lower.
Proof.
intros D start U P Root Key (_ & JL & BO & Arr & _) Sub CodeStart Fuel Heads Sites.
intros a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff.
destruct(classic(((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60)))as[Kind|Else].
2:{ exact(Sites a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff Else). }
destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _) & Keys) & (Full & Pack & Owned & _) & Targets & Journal).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Space & _) & _).
assert(Entry:executing_stack_state a ev rec)by(change(executing_stack_state(state_frame a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R & Links) & Stack);split.
- split;[exact(registered_message_frame a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Eq) R)|].
exact(caller_table_links_frame a pre (eq_sym Eq) Links).
- destruct Stack as(p & r & Fp & Lo & Hi & St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(startup_stack(state_frame pre)p r);now rewrite <-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_ & Sponge & Bl & End & (e & r & aa & ak & _ & _ & _ & Links) & Core & _ & Jname & _).
pose proof Links as((EvA & _) & T & _).
pose proof(proj1(proj1 Entry))as Active.
unfold active_child in EvA,Active;rewrite Active in EvA;injection EvA as <-.
pose proof T as(ptr & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k a bs tx D (reached_trans _ _ _ _ _ _ Root At) Bs Ts Fit ltac:(lia))as Order.
pose proof(handles_from_core a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
pose proof(proj1 X)as(Ev & Cur & _).
assert(Chain:current_chain pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & Xi) & _).
pose proof(xinv_data pre a root stack ev rec tail l Nest (f_equal(@memory_globals _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(packet_owner_reserved start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(reserved_chain_mg pre a bs tx msg fence first _ (f_equal(@memory 64 _)Eq)
(f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
assert(Copy:w2n op=60 ->copy_ready a).
{ intro Code;exact(proj1(payment_dispatch_ranges start a pre CodeStart
(reached_trans _ _ _ _ _ _ Root At) Eq
(Fuel pre Prefix On Cut History a op Eq At Fetch (or_intror(or_introl Code))))). }
assert(BufA:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Eq).
unfold w2w in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h & os & fs & ws0 & Ptr & _ & Max & _ & Tf & Fence0 & Mf & Fh & _).
refine(message_warm_order_frame a b msg ltac:(pose proof(w2n_lt first);lia) _ Bound).
intros addr [Low High];change(w2n heap_limit)with scratchStart in Max.
assert(Watch:exists c len,owns c len /\contained_word c len addr).
{ exists fence,(w2n first-w2n fence);split;[exact(Sub _ _ (or_intror(conj eq_refl eq_refl)))|unfold contained_word;lia]. }
refine(history_account_cell input ctxt s0 k a b (w2n op) lower root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first aa ak
D Kind Copy BufA (reached_trans _ _ _ _ _ _ Root At) U P Sponge Nest Xa Res Handles (proj2 Links) Fetch E ltac:(lia) Order addr ltac:(lia) ltac:(lia) _).
split;[reflexivity|exists owns;split;[exact R|split;[lia|exact Watch]]].
Qed.
End Regions.
End Qz3573.

Module Qz3574.
Import Qz21ab.
Import Qzf0d.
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
Import Qz3398 Qz3075 Qz22fe Qz3045.


Import Qz30bb.
Import Qzd4 Qz44f Qz3399 Qz339a.
Import Qz2f01 Qz22e9 Qz208f Qz2090 Qz8b7 Qz1 Qz1e6f Qz114a Qz188a Qz189f Qz1a9 Qz1b3 Qz1b4 Qz3d1 Qz8b1 Qz15aa Qzf Qz1da Qz1374 Qz248f Qz5d5 Qz15af Qz1b42 Qze93 Qz81 Qz54 Qz55 Qz3394 Qz2c04 Qz3076 Qz339b Qz234e Qz3061 Qz234d Qz248c Qz15bf Qz15c3 Qze3 Qz5 Qz670 Qzc08 Qz1e Qz3b9 Qz159 Qz22e7 Qz4f.
Import Qz1aac Qz8f2.
Import Qz2f9d BBCopy Qz127b.
Import Qz339d Qz31db Qz3068.
Import Qz339e Qz2332 Qz22eb Qz2fa5 Qz2faa Qz2fac Qzd65 Qzf0d Qzd52 Qz2fd9 Qz30bd Qz23 Qz26ec.
Import Qz339f Qz46d Qz46c Qz464 Qz2ac Qz18.
Import Qzde Qz3395 Qz2f7a.
Import Qz3572 Qz1765.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz3573 Qz22f1 Qze97 Qz670.

Definition message_record (msg p:word 64)(n:N):=p=msg /\n=176.

Lemma runtime_message_record {F}(s:state 64 F)bs tx msg fence first owns:
runtime_tables_owning s bs tx msg fence first owns ->
owns fence (w2n first-w2n fence) ->
runtime_tables_owning s bs tx msg fence first (message_record msg).
Proof.
intros(h & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & (Gr & Pairs) & ND & Bounds) Own.
pose proof(Bounds _ _ Own)as(Min & _).
exists h,os,fs,ws;do 13(split;[assumption|]).
split;[split;[|exact Pairs]|split;[exact ND|intros b k [-> ->];lia]].
intros r I;destruct(Gr r I)as(R & Ap);split;[exact R|intros b k c l [-> ->] P].
pose proof(Ap _ _ c l Own P);unfold segment_apart in *;lia.
Qed.
Section Regions.

Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.


Definition order_no_store (s:state 64 HostMemory.HostMemory) lower:=
forall a b (op:word 8),history_dispatch_edge L s a b lower ->reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)packet_writers -> ~List.In(w2n op)log_bytes ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<clock b ->
payment_origin L s a (lower+1) ->L a ->L b ->message_warm_order a msg ->w2n op<>93 ->w2n op<>71 ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\0<cell_nat a ev 16) ->
memory_globals a<>memory_globals s ->~((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60) ->w2n op<>85 ->message_warm_order b msg.

Theorem warm_store_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start driver head ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
receipt_root_query head msg owns ->
(forall p len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->
panSem.code start=guest_table ->payment_light_sites start (lower+1) ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall a,payment_origin L head a lower ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) ->
order_no_store head lower ->
order_no_account bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start U P Root Key (_ & JL & BO & Arr & _) Query Sub CodeStart Lights Heads Stored Sites.
intros a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff Else.
destruct(N.eq_dec(w2n op)85)as[Yes|No85].
2:{ exact(Sites a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff Else No85). }
destruct Lights as(_ & _ & _ & _ & _ & Ready & _).
pose proof(history_dispatch_ready start head a b L lower op 85 _ Root
(fun x Past On Cut=>proj1(proj1(Heads x Past On Cut))) Ready Edge0 At Fetch No Writer E Yes)as Memory.
destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _) & Keys) & (Full & Pack & Owned & _) & Targets & Journal).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Space & _) & _).
assert(Entry:executing_stack_state a ev rec)by(change(executing_stack_state(state_frame a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R & Links) & Stack);split.
- split;[exact(registered_message_frame a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Eq) R)|].
exact(caller_table_links_frame a pre (eq_sym Eq) Links).
- destruct Stack as(p & r & Fp & Lo & Hi & St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(startup_stack(state_frame pre)p r);now rewrite <-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_ & Sponge & Bl & End & (e & r & aa & ak & _ & _ & _ & Links) & Core & _ & Jname & _).
pose proof Links as((EvA & _) & T & _).
pose proof(proj1(proj1 Entry))as Active.
unfold active_child in EvA,Active;rewrite Active in EvA;injection EvA as <-.
pose proof T as(ptr & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k a bs tx D (reached_trans _ _ _ _ _ _ Root At) Bs Ts Fit ltac:(lia))as Order.
pose proof(handles_from_core a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
pose proof(proj1 X)as(Ev & Cur & _).
assert(Chain:current_chain pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & Xi) & _).
pose proof(xinv_data pre a root stack ev rec tail l Nest (f_equal(@memory_globals _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
assert(BufA:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Eq).
unfold w2w in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
rewrite Yes in Fetch.
assert(Here:payment_origin L head a lower)by(exists pre;exact(conj Prefix(conj On(conj Cut(conj Eq History))))).
destruct(Stored a Here)as(frames & Storage).
assert(Target:receipt_readable_target bs tx msg fence first pre ev).
{ destruct(classic(saved_target pre ev rec tail))as[Saved|Missing].
- exact(saved_target_readable pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(receipt_origin_readable head pre bs tx msg fence first ev owns Query (proj1(proj1(proj1 Pre)))
(target_from_stack head bs msg pre ev rec tail (proj1 Targets) Chain Missing)). }
pose proof(runtime_message_record a bs tx msg fence first owns R (Sub _ _ (or_intror(conj eq_refl eq_refl))))as Reg.
assert(Away:cache_clear_of (message_record msg) a).
{ intros ws0 it H p len [-> ->] c size Seg.
destruct(proj1 Storage)as(ws1 & other & Gaps & _ & H1 & _).
destruct(live_cache_unique a ws0 it ws1 other H H1)as(-> & ->).
exact(proj2(proj2(Gaps c size Seg))). }
refine(message_warm_order_frame a b msg ltac:(pose proof(w2n_lt first);lia) _ Bound).
intros addr WordIn.
refine(history_store_dispatch_region input ctxt s0 k (lower+1) a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak frames (message_record msg)
D (reached_trans _ _ _ _ _ _ Root At) Fetch E Xa Fr Space (proj2 Links) _ _ (proj2(proj1 Live))
(readable_target_frame bs tx msg fence first pre a ev Eq Target) ltac:(lia) (Memory ev rec Entry Fr Space) BufA Bl _ End Storage
Reg Away ltac:(intros p len0 [-> ->];right;lia) Sponge
(runtime_subset b bs tx msg fence first _ owns (proj1(proj1(proj1 Next))) Sub)
msg 176 addr (conj eq_refl eq_refl) ltac:(lia) WordIn).
{ intros p0 s1 f args body ls sh Ok Get Call Ent Cut1;exact(U p0 s1 f args body ls sh Ok Get Call Ent ltac:(lia)). }
{ intros tag st scratch frame Reach Cut1;exact(P tag st scratch frame Reach ltac:(lia)). }
exact(dispatch_key_gap input ctxt s0 k a bs tx log D (conj CodeStart (Qz23.declaration_domain _ _ _ D))
(reached_trans _ _ _ _ _ _ Root At) Bs Ts Jname Fit).
Qed.
End Regions.
End Qz3574.

Module Qz3575.
Import Qz21ab.
Import Qzf0d.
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
Import Qz3398 Qz3075 Qz22fe Qz3045.


Import Qz30bb.
Import Qzd4 Qz44f Qz3399 Qz339a.
Import Qz2f01 Qz22e9 Qz208f Qz2090 Qz8b7 Qz1 Qz1e6f Qz114a Qz188a Qz189f Qz1a9 Qz1b3 Qz1b4 Qz3d1 Qz8b1 Qz15aa Qzf Qz1da Qz1374 Qz248f Qz5d5 Qz15af Qz1b42 Qze93 Qz81 Qz54 Qz55 Qz3394 Qz2c04 Qz3076 Qz339b Qz234e Qz3061 Qz234d Qz248c Qz15bf Qz15c3 Qze3 Qz5 Qz670 Qzc08 Qz1e Qz3b9 Qz159 Qz22e7 Qz4f.
Import Qz1aac Qz8f2.
Import Qz2f9d BBCopy Qz127b.
Import Qz339d Qz31db Qz3068.
Import Qz339e Qz2332 Qz22eb Qz2fa5 Qz2faa Qz2fac Qzd65 Qzf0d Qzd52 Qz2fd9 Qz30bd Qz23 Qz26ec.
Import Qz339f Qz46d Qz46c Qz464 Qz2ac Qz18.
Import Qzde Qz3395 Qz2f7a.
Import Qz3572 Qz1765.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz3573 Qz22f1 Qze97 Qz670.

Import Qz3574.
Section Regions.

Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.


Definition order_no_load (s:state 64 HostMemory.HostMemory) lower:=
forall a b (op:word 8),history_dispatch_edge L s a b lower ->reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)packet_writers -> ~List.In(w2n op)log_bytes ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<clock b ->
payment_origin L s a (lower+1) ->L a ->L b ->message_warm_order a msg ->w2n op<>93 ->w2n op<>71 ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\0<cell_nat a ev 16) ->
memory_globals a<>memory_globals s ->~((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60) ->w2n op<>85 ->w2n op<>84 ->message_warm_order b msg.

Theorem warm_load_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start driver head ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
(forall p len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall a,payment_origin L head a lower ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) ->
order_no_load head lower ->
order_no_store bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start U P Root Key (_ & JL & BO & Arr & _) Sub Heads Stored Sites.
intros a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff Else No85.
destruct(N.eq_dec(w2n op)84)as[Yes|No84].
2:{ exact(Sites a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff Else No85 No84). }
destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _) & Keys) & (Full & Pack & Owned & _) & Targets & Journal).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Space & _) & _).
assert(Entry:executing_stack_state a ev rec)by(change(executing_stack_state(state_frame a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R & Links) & Stack);split.
- split;[exact(registered_message_frame a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Eq) R)|].
exact(caller_table_links_frame a pre (eq_sym Eq) Links).
- destruct Stack as(p & r & Fp & Lo & Hi & St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(startup_stack(state_frame pre)p r);now rewrite <-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_ & Sponge & Bl & End & (e & r & aa & ak & _ & _ & _ & Links) & Core & _ & Jname & _).
pose proof Links as((EvA & _) & T & _).
pose proof(proj1(proj1 Entry))as Active.
unfold active_child in EvA,Active;rewrite Active in EvA;injection EvA as <-.
pose proof T as(ptr & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k a bs tx D (reached_trans _ _ _ _ _ _ Root At) Bs Ts Fit ltac:(lia))as Order.
pose proof(handles_from_core a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
pose proof(proj1 X)as(Ev & Cur & _).
assert(Chain:current_chain pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & Xi) & _).
pose proof(xinv_data pre a root stack ev rec tail l Nest (f_equal(@memory_globals _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
assert(BufA:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Eq).
unfold w2w in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
rewrite Yes in Fetch.
assert(Here:payment_origin L head a lower)by(exists pre;exact(conj Prefix(conj On(conj Cut(conj Eq History))))).
destruct(Stored a Here)as(frames & Storage).
pose proof(runtime_message_record a bs tx msg fence first owns R (Sub _ _ (or_intror(conj eq_refl eq_refl))))as Reg.
assert(Away:cache_clear_of (message_record msg) a).
{ intros ws0 it H p len [-> ->] c size Seg.
destruct(proj1 Storage)as(ws1 & other & Gaps & _ & H1 & _).
destruct(live_cache_unique a ws0 it ws1 other H H1)as(-> & ->).
exact(proj2(proj2(Gaps c size Seg))). }
refine(message_warm_order_frame a b msg ltac:(pose proof(w2n_lt first);lia) _ Bound).
intros addr WordIn.
exact(history_sload_region input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first tail l aa ak
D (reached_trans _ _ _ _ _ _ Root At) Fetch E Xa Fr Space (proj2 Links) U P ltac:(lia) BufA (proj1 Storage)
(message_record msg) Away ltac:(intros p len0 [-> ->];lia)
(message_record msg) Reg msg 176 addr (conj eq_refl eq_refl) (conj eq_refl eq_refl) ltac:(lia) WordIn).
Qed.
End Regions.
End Qz3575.

Module Qz3576.
Import Qz21ab.
Import Qzf0d.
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
Import Qz3398 Qz3075 Qz22fe Qz3045.


Import Qz30bb.
Import Qzd4 Qz44f Qz3399 Qz339a.
Import Qz2f01 Qz22e9 Qz208f Qz2090 Qz8b7 Qz1 Qz1e6f Qz114a Qz188a Qz189f Qz1a9 Qz1b3 Qz1b4 Qz3d1 Qz8b1 Qz15aa Qzf Qz1da Qz1374 Qz248f Qz5d5 Qz15af Qz1b42 Qze93 Qz81 Qz54 Qz55 Qz3394 Qz2c04 Qz3076 Qz339b Qz234e Qz3061 Qz234d Qz248c Qz15bf Qz15c3 Qze3 Qz5 Qz670 Qzc08 Qz1e Qz3b9 Qz159 Qz22e7 Qz4f.
Import Qz1aac Qz8f2.
Import Qz2f9d BBCopy Qz127b.
Import Qz339d Qz31db Qz3068.
Import Qz339e Qz2332 Qz22eb Qz2fa5 Qz2faa Qz2fac Qzd65 Qzf0d Qzd52 Qz2fd9 Qz30bd Qz23 Qz26ec.
Import Qz339f Qz46d Qz46c Qz464 Qz2ac Qz18.
Import Qzde Qz3395 Qz2f7a.
Import Qz3572 Qz1765.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz3573 Qz22f1 Qze97.

Import Qz3574.
Import Qz2f01 Qz208f Qz1f4d Qz114a Qz188a Qz1a9 Qz1b4 Qzde Qz8b1 Qz15aa Qz24e7 Qzf Qz1da Qz15af Qz81 Qz55 Qz3575 Qz2c04 Qz3395 Qz3076 Qz234e Qz234d Qz2f7a Qz15bf Qz5 Qz670 Qzc08 Qz1e Qz3b9 Qz159 Qz22e7 Qz4f.
Section Regions.

Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.


Definition warm_launch (s:state 64 HostMemory.HostMemory) lower:=
forall a b (op:word 8),history_dispatch_edge L s a b lower ->
reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->List.In(w2n op)launch_bytes ->evaluate(frame_dispatch_call,a)=(None,b) ->
lower<clock b ->payment_origin L s a (lower+1) ->L a ->L b ->message_warm_order a msg ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\0<cell_nat a ev 16) ->
memory_globals a<>memory_globals s ->message_warm_order b msg.

Definition warm_destruct (s:state 64 HostMemory.HostMemory) lower:=
forall a b,reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(n2w 255)) ->
evaluate(frame_dispatch_call,a)=(None,b) ->lower<clock b ->payment_origin L s a (lower+1) ->L a ->L b ->message_warm_order a msg ->
(forall ev,active_child a ev ->0<cell_nat a ev 16) ->
(forall ev rec,executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->destruct_fields a ev rec) ->
message_warm_order b msg.

Theorem warm_last_writers input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start driver head ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
(forall p len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall a,payment_origin L head a lower ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) ->
w2n sponge_frontier<=w2n bs ->receipt_root_query head msg owns ->
(forall ev,active_child head ev ->cell_nat head ev 16=0) ->
panSem.code start=guest_table ->payment_meter_origin head lower L ->payment_light_sites start (lower+1) ->
warm_launch head lower ->warm_destruct head lower ->
order_mutations bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start U P Site Key Bounds Sub Active Stored Sponge Query Empty Code Fuel Light Launch Destroy.
refine(Qz3573.history_tstore_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k head lower
D Sub Site Key Bounds Active _).
refine(Qz3573.history_self_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k head lower
D U P Sub Site Key Bounds Sponge Query Empty Active _).
refine(Qz3573.history_account_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k head lower
D U P Site Key Bounds Sub Code Fuel Active _).
refine(warm_store_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k head lower
D U P Site Key Bounds Query Sub Code Light Active Stored _).
refine(warm_load_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k head lower
D U P Site Key Bounds Sub Active Stored _).
destruct Light as(_ & _ & Ready & _).
assert(Heads:forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->banked_buffer_head start x)
by(intros x Past On Cut;exact(proj1(proj1(Active x Past On Cut)))).
intros a b op Edge0 At Fetch No _ _ _ Writer NotLog Run Time Origin Live Next Bound
N93 N71 Operands Diff Excl N85 N84.
assert(N49:w2n op<>49)by tauto.
assert(N63:w2n op<>63)by tauto.
assert(N59:w2n op<>59)by tauto.
assert(N60:w2n op<>60)by tauto.
destruct(N.eq_dec(w2n op)255)as[Yes|No255].
- pose proof(history_dispatch_ready start head a b L lower op 255 _ Site Heads Ready Edge0 At Fetch No Writer Run Yes)as Fields.
unfold w2w in Fetch;rewrite Yes in Fetch.
exact(Destroy a b At Fetch Run Time Origin Live Next Bound (fun ev A=>proj2(Operands ev A)) Fields).
- refine(Launch a b op Edge0 At Fetch No _ Run Time Origin Live Next Bound Operands Diff).
clear -Writer NotLog N93 N71 N49 N63 N59 N60 N84 N85 No255.
unfold packet_writers in Writer;unfold log_bytes in NotLog;unfold launch_bytes.
cbn[List.In]in Writer,NotLog|-*.
repeat (destruct Writer as[W|Writer];[first[congruence|exfalso;apply NotLog;tauto|tauto]|]);contradiction.
Qed.
End Regions.
End Qz3576.

Module Qz3577.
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
Import Qzd65 Qz22e9 Qz20b3 Qz22eb Qz26ec Qz8b7 Qz1e6f Qz114a Qz188a Qz189f Qz1b4 Qz3d1 Qz8b1 Qz127b Qz1aac Qzf Qz1da Qz1374 Qz1b65 Qz248f Qz5d5 Qz15af Qz1b42 Qze93 Qz81 Qz54 Qz55 Qz31db Qz2c04 Qz346d Qz346e Qz3076 Qz234e Qz3061 Qz234d Qz24bc Qz248c Qz2fa5 Qz306b Qz3068 Qz2faa Qz2fac Qz15bf Qz15c3 Qze3 Qz5 Qz670 Qzc08 Qz1e Qz8f2 Qz159 Qz2e95 Qz22e7 Qz4f.
Import Qz2f01 Qz15aa Qz1a9 Qz18 Qz3395 Qz207c Qz1cea Qz450 Qz23 Qz3476 Qz2ac.
Import Qz3b9.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz3576 Qz1765.
Section History.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Definition warm_paid_creation (s:state 64 HostMemory.HostMemory) lower:=
forall a b (op:word 8),history_dispatch_edge L s a b lower ->
reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->((w2n op=241 \/w2n op=242) \/w2n op=240 \/w2n op=245) ->evaluate(frame_dispatch_call,a)=(None,b) ->
lower<clock b ->payment_origin L s a (lower+1) ->L a ->L b ->message_warm_order a msg ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\0<cell_nat a ev 16) ->
memory_globals a<>memory_globals s ->message_warm_order b msg.

Theorem warm_quiet_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start driver head ->
w2n(block_key_address bs)+64<=w2n arr+128 ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
w2n arr+128<=w2n tx ->
(forall p len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->
warm_paid_creation head lower ->
warm_launch bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start U P Root Key Heads Arr Sub Rest.
intros a b op Edge0 At Fetch No Byte E Time Origin Live Next Bound Pop Diff.
destruct(classic(w2n op=244 \/w2n op=250))as[Kind|Other].
2:{ refine(Rest a b op Edge0 At Fetch No _ E Time Origin Live Next Bound Pop Diff).
unfold launch_bytes in Byte;cbn[List.In]in Byte;intuition congruence. }
destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _) & Keys) & (Full & Pack & Owned & _) & Targets & Journal).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Space & _) & _).
assert(Entry:executing_stack_state a ev rec)by(change(executing_stack_state(state_frame a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R & Links) & Stack);split.
- split;[exact(registered_message_frame a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Eq) R)|].
exact(caller_table_links_frame a pre (eq_sym Eq) Links).
- destruct Stack as(p & r & Fp & Lo & Hi & St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(startup_stack(state_frame pre)p r);now rewrite <-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_ & Sponge & Bl & End & (e & r & aa & ak & _ & _ & _ & Links) & Core & _ & Jname & _).
pose proof Links as((EvA & _) & T & _).
pose proof(proj1(proj1 Entry))as Active.
unfold active_child in EvA,Active;rewrite Active in EvA;injection EvA as <-.
pose proof(handles_from_core a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(BufA:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Eq).
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h & os & fs & ws0 & Ptr & _ & Max & _ & Tf & Fence0 & Mf & Fh & _).
refine(message_warm_order_frame a b msg ltac:(pose proof(w2n_lt first);lia) _ Bound).
intros addr WordIn.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(initialized_handler_layout input ctxt s0 k a bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Site Handles)as Layout.
destruct(proj2(proj2 Links))as((fl & Rows) & Child).
destruct(warm_links_from_rows a fl ev aa ak msg Rows Child)as(W1 & W2).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ E)as Clock.
pose proof(cut_dispatch_arenas start a lower M (Qz450.declaration_base _ _ _ D) U P Site ltac:(lia))as Arena.
pose proof WordIn as(Low & High).
refine(history_quiet_dispatch addr input ctxt s0 k lower a b (w2n op) ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D U P Site E ltac:(lia) Kind Fetch Fr Space Entry BufA Arena T Layout Child W1 W2 ltac:(lia) _).
pose proof(proj1(proj1(proj2 Layout)))as BlockFloor.
split;[reflexivity|exists owns;split;[exact R|split;[lia|]]].
exists fence,(w2n first-w2n fence);split;[exact(Sub _ _ (or_intror(conj eq_refl eq_refl)))|unfold contained_word;lia].
Qed.
End History.
End Qz3577.

Module Qz3578.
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
Import Qz207c Qz223b Qz208f Qz1f4d Qz3 Qz1cea Qz450 Qz1a9 Qz1b3 Qzde Qz480 Qz23 Qz15aa Qz18 Qz46f Qz10 Qz3395 Qz347e Qz3477 Qz2f7a Qz31b3 Qz2f7e Qz12ab Qzc Qz3b9 Qz63.
Import Qzd65 Qz22e9 Qz20b3 Qz22eb Qz26ec Qz8b7 Qz1e6f Qz114a Qz188a Qz189f Qz1b4 Qz3d1 Qz8b1 Qz127b Qz1aac Qzf Qz1da Qz1374 Qz1b65 Qz248f Qz5d5 Qz15af Qz1b42 Qze93 Qz81 Qz54 Qz55 Qz31db Qz2c04 Qz346d Qz346e Qz3076 Qz234e Qz3061 Qz234d Qz24bc Qz248c Qz2fa5 Qz306b Qz3068 Qz2faa Qz2fac Qz15bf Qz15c3 Qze3 Qz5 Qz670 Qzc08 Qz1e Qz8f2 Qz159 Qz2e95 Qz22e7 Qz4f.
Import Qz347f Qz3485 Qz2ef1 Qz207e Qz2f46 Qz2f45 Qz1cfb Qzd4 Qz16fc Qz2eb5 Qzd7b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz3486 Qz3577 Qz3574 Qz1765 Qz347e.
Section History.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Theorem warm_paid_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start (lower+1) ->saved_pair_words Qz1e.entry_call start (lower+1) ->
reached Qz1e.entry_call start driver head ->
payment_seeds start lower ->creation_journal_bounds bs tx log bo arr floor ->
receipt_root_query head msg owns ->w2n(block_key_address bs)+64<=w2n arr+128 ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall p len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->
warm_paid_creation bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start U P Root Seeds Bounds Query Key Heads Sub.
intros a b op Edge0 At Fetch No Byte E Time Origin Live Next Bound Pop Diff.
destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _) & Keys) & (Full & Pack & Owned & _) & Targets & Journal).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Space & _) & _).
assert(Entry:executing_stack_state a ev rec)by(change(executing_stack_state(state_frame a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R & Links) & Stack);split.
- split;[exact(registered_message_frame a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Eq) R)|].
exact(caller_table_links_frame a pre (eq_sym Eq) Links).
- destruct Stack as(p & r & Fp & Lo & Hi & St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(startup_stack(state_frame pre)p r);now rewrite <-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_ & Sponge & Bl & End & (e & r & aa & ak & _ & _ & _ & Links) & Core & _ & Jname & _).
pose proof Links as((EvA & _) & T & _).
pose proof(proj1(proj1 Entry))as Active.
unfold active_child in EvA,Active;rewrite Active in EvA;injection EvA as <-.
pose proof(handles_from_core a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(BufA:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Eq).
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h & os & fs & ws0 & Ptr & _ & Max & _ & Tf & Fence0 & Mf & Fh & _).
pose proof(runtime_message_record a bs tx msg fence first owns R (Sub _ _ (or_intror(conj eq_refl eq_refl))))as Reg.
refine(message_warm_order_frame a b msg ltac:(pose proof(w2n_lt first);lia) _ Bound).
intros addr WordIn.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(initialized_handler_layout input ctxt s0 k a bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Site Handles)as Layout.
destruct(proj2(proj2 Links))as((fl & Rows) & Child).
destruct(warm_links_from_rows a fl ev aa ak msg Rows Child)as(W1 & W2).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ E)as Clock.
pose proof(cut_dispatch_arenas start a (lower+1) M (Qz450.declaration_base _ _ _ D) U P Site ltac:(lia))as Arena.
pose proof WordIn as(Low & High).
pose proof(proj1 X)as(Ev & Cur & _).
assert(Chain:current_chain pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(Target:receipt_readable_target bs tx msg fence first pre ev).
{ destruct(classic(saved_target pre ev rec tail))as[Saved|Missing].
- exact(saved_target_readable pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(receipt_origin_readable head pre bs tx msg fence first ev owns Query (proj1(proj1(proj1 Pre)))
(target_from_stack head bs msg pre ev rec tail (proj1 Targets) Chain Missing)). }
destruct(Seeds lower (N.le_refl _))as(_ & _ & _ & _ & _ & Launch & _).
destruct(Launch head bs pl rows n bo arr tx log buf msg fence first L Root ltac:(intros x Fx;exists owns;exact(conj(proj1(proj1(proj1 Fx)))Query)))as(Paid & Cr & Warm & _).
destruct Byte as[Kind|Kind].
{ pose proof(history_paid_fields start head a b L lower op Root (fun x Past On Cut=>proj1(proj1(Heads x Past On Cut))) Paid Edge0 At Fetch No Kind E ev rec Entry Fr Space BufA Arena)as Fields.
destruct Bounds as(_ & JL & BO & Arr & _).
exact(history_paid_dispatch_word (message_record msg) msg 176 addr input ctxt s0 k (lower+1) a b (w2n op) ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D U P Site E ltac:(lia) Kind Fetch Fr Space Entry Arena Layout Child W1 W2 BufA T
(readable_target_frame bs tx msg fence first pre a ev Eq Target) Jname Fields Reg (conj eq_refl eq_refl) WordIn ltac:(lia) ltac:(lia) ltac:(lia)).
}
pose proof(history_creation_ready input ctxt s0 k head a b L lower op D U P Root (fun x Past On Cut=>proj1(proj1(Heads x Past On Cut))) Warm Cr Edge0 At Fetch No Kind E ev rec Entry Fr Space BufA Arena)as Ready.
destruct Bounds as(_ & JL & BO & Arr & _).
destruct(proj2 Full ev rec tail Chain)as((l & Xi) & _).
pose proof(xinv_data pre a root stack ev rec tail l Nest (f_equal(@memory_globals _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(packet_owner_reserved start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(reserved_chain_mg pre a bs tx msg fence first _ (f_equal(@memory 64 _)Eq)
(f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
pose proof T as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct(proj2(proj1 Live) bs tx Bs Ts)as(Fields & TxRows & _).
refine(history_creation_dispatch_word (message_record msg) msg 176 addr root stack tail l input ctxt s0 k (lower+1) a b ev rec bs pl rows n bo arr tx log msg fence first buf (w2n op)
D Reg (conj eq_refl eq_refl) WordIn ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Fetch U P Site Kind E ltac:(lia) Nest Xa Arena BufA Layout
(readable_target_frame bs tx msg fence first pre a ev Eq Target) Res Ready _ _ Jname Fields TxRows).
- rewrite !load_cell_word;exact(f_equal panSem.Word (proj1 Child)).
- intros h0 P0.
destruct(rebase_child_rows_to_runtime a bs tx h0 msg fence first owns ev fl aa ak R P0 Rows(proj1 Child)(proj2 Child))
as(A & _ & _ & _ & Ra & _).
exists aa;split;[rewrite A,(proj1 Child);apply load_cell_word|exact Ra].
Qed.
End History.
End Qz3578.

Module Qz3579.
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
Import Qzd65 Qz22e9 Qz20b3 Qz22eb Qz26ec Qz8b7 Qz1e6f Qz114a Qz188a Qz189f Qz1b4 Qz3d1 Qz8b1 Qz127b Qz1aac Qzf Qz1da Qz1374 Qz1b65 Qz248f Qz5d5 Qz15af Qz1b42 Qze93 Qz81 Qz54 Qz55 Qz31db Qz2c04 Qz346d Qz346e Qz3076 Qz234e Qz3061 Qz234d Qz24bc Qz248c Qz2fa5 Qz306b Qz3068 Qz2faa Qz2fac Qz15bf Qz15c3 Qze3 Qz5 Qz670 Qzc08 Qz1e Qz8f2 Qz159 Qz2e95 Qz22e7 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz3576 Qz3574 Qz1765 Qz22f1 Qz21ab Qzf0d.
Section History.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Theorem warm_destruct_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start driver head ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
receipt_root_query head msg owns ->
(forall p len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->

(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x) ->
warm_destruct bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start U P Root Key Bounds Query Sub Heads Every.
destruct Bounds as(_ & JL & BO & _).
intros a b At Fetch E Time Origin Live Next Bound Positive Fields.
destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _) & Keys) & (Full & Pack & Owned & _) & Targets & Journal).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Space & _) & _).
assert(Entry:executing_stack_state a ev rec)by(change(executing_stack_state(state_frame a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R & Links) & Stack);split.
- split;[exact(registered_message_frame a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Eq) R)|].
exact(caller_table_links_frame a pre (eq_sym Eq) Links).
- destruct Stack as(p & r & Fp & Lo & Hi & St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(startup_stack(state_frame pre)p r);now rewrite <-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_ & Sponge & Bl & End & (e & r & aa & ak & _ & _ & _ & Links) & Core & _ & Jname & _).
pose proof Links as((EvA & _) & T & _).
pose proof(proj1(proj1 Entry))as Active.
unfold active_child in EvA,Active;rewrite Active in EvA;injection EvA as <-.
pose proof T as(ptr & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k a bs tx D (reached_trans _ _ _ _ _ _ Root At) Bs Ts Fit ltac:(lia))as Order.
pose proof(handles_from_core a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
pose proof(proj1 X)as(Ev & Cur & _).
assert(Chain:current_chain pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & Xi) & _).
pose proof(xinv_data pre a root stack ev rec tail l Nest (f_equal(@memory_globals _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(packet_owner_reserved start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(reserved_chain_mg pre a bs tx msg fence first _ (f_equal(@memory 64 _)Eq)
(f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
assert(BufA:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Eq).
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h & os & fs & ws0 & Ptr & _ & Max & _ & Tf & Fence0 & Mf & Fh & _).
assert(Target:receipt_readable_target bs tx msg fence first pre ev).
{ destruct(classic(saved_target pre ev rec tail))as[Saved|Missing].
- exact(saved_target_readable pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(receipt_origin_readable head pre bs tx msg fence first ev owns Query (proj1(proj1(proj1 Pre)))
(target_from_stack head bs msg pre ev rec tail (proj1 Targets) Chain Missing)). }
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(initialized_handler_layout input ctxt s0 k a bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Site Handles)as Layout.
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first pre a _ Eq (Every pre History On Cut ev rec tail Chain))as Storage.
pose proof(proj2(packet_owner_reserved start pre bs tx msg fence first Full Pack Owned) ev rec tail Chain ev rec (or_introl eq_refl))as Log.
assert(Ca:current_chain a ev rec tail).
{ pose proof(proj1 Entry)as(Ev0 & Cur0 & _).
exact(conj Ev0(conj Cur0(spill_chain_memory pre a ev rec _ (f_equal(@memory 64 _)Eq) Spill))). }
pose proof(runtime_message_record a bs tx msg fence first owns R (Sub _ _ (or_intror(conj eq_refl eq_refl))))as Reg.
assert(Away:cache_clear_of (message_record msg) a).
{ intros wc it H p len [-> ->] c size Seg.
destruct(proj1 Storage)as(ws1 & other & Gaps & _ & H1 & _).
destruct(live_cache_unique a wc it ws1 other H H1)as(-> & ->).
exact(proj2(proj2(Gaps c size Seg))). }
refine(message_warm_order_frame a b msg ltac:(pose proof(w2n_lt first);lia) _ Bound).
intros addr WordIn.
refine(history_destruct_head (message_record msg) msg 176 addr input ctxt s0 k a b ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l h
D U P Site Fetch E ltac:(lia) Layout (proj2(proj2(proj2 Links))) (readable_target_frame bs tx msg fence first pre a ev Eq Target)
Jname (Fields ev rec Entry Fr Space) Bl End Ca Nest Xa Ptr BufA Res (reserved_log_transfer pre a bs tx msg fence first ev Eq Log)
(packet_stack_frame pre a msg Eq Pack)(packet_owner_frame pre a bs tx msg fence first Eq Owned) Storage
Reg Away (fun p len0 Q=>or_intror Q) (conj eq_refl eq_refl) WordIn ltac:(lia)).
Qed.
End History.
End Qz3579.

Module Qz357a.
Import Qzd2a Qz306b.
Import Qz21ab.
Import Qzf0d.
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
Import Qz3398 Qz3075 Qz22fe Qz3045.


Import Qz30bb.
Import Qzd4 Qz44f Qz3399 Qz339a.
Import Qz2f01 Qz22e9 Qz208f Qz2090 Qz8b7 Qz1 Qz1e6f Qz114a Qz188a Qz189f Qz1a9 Qz1b3 Qz1b4 Qz3d1 Qz8b1 Qz15aa Qzf Qz1da Qz1374 Qz248f Qz5d5 Qz15af Qz1b42 Qze93 Qz81 Qz54 Qz55 Qz3394 Qz2c04 Qz3076 Qz339b Qz234e Qz3061 Qz234d Qz248c Qz15bf Qz15c3 Qze3 Qz5 Qz670 Qzc08 Qz1e Qz3b9 Qz159 Qz22e7 Qz4f.
Import Qz1aac Qz8f2.
Import Qz2f9d BBCopy Qz127b.
Import Qz339d Qz31db Qz3068.
Import Qz339e Qz2332 Qz22eb Qz2fa5 Qz2faa Qz2fac Qzd65 Qzf0d Qzd52 Qz2fd9 Qz30bd Qz23 Qz26ec.
Import Qz339f Qz46d Qz46c Qz464 Qz2ac Qz18.
Import Qzde Qz3395 Qz2f7a.
Import Qz3572 Qz1765.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz3573 Qz22f1 Qze97.

Import Qz3574.
Import Qz2f01 Qz208f Qz1f4d Qz114a Qz188a Qz1a9 Qz1b4 Qzde Qz8b1 Qz15aa Qz24e7 Qzf Qz1da Qz15af Qz81 Qz55 Qz3575 Qz2c04 Qz3395 Qz3076 Qz234e Qz234d Qz2f7a Qz15bf Qz5 Qz670 Qzc08 Qz1e Qz3b9 Qz159 Qz22e7 Qz4f.
Import Qz3576 Qz3577 Qz3578 Qz3579 Qz3571 Qz1dc1 Qz31b3 Qz3068 Qz346f Qz3397.
Section Regions.

Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.


Theorem warm_all_dispatch input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start driver head ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
(forall p len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall a,payment_origin L head a lower ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) ->
w2n sponge_frontier<=w2n bs ->receipt_root_query head msg owns ->
(forall ev,active_child head ev ->cell_nat head ev 16=0) ->
panSem.code start=guest_table ->payment_meter_origin head lower L ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x) ->
payment_seeds start lower ->mapped start ->digit_workspace_before start pl ->
w2n sponge_frontier<=w2n pl ->w2n pl<=w2n arr+128 ->
warm_dispatch_site bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start U P Site Key Bounds Sub Active Stored Sponge Query Empty Code Fuel Every Seeds M Digit Low PL.
destruct(raised_transaction_cut _ _ _ U P)as(Uplus & Pplus).
destruct(Seeds lower (N.le_refl _))as(_ & _ & _ & _ & Light & _).
pose proof Bounds as(_ & _ & _ & Arr & _).
refine(order_from_memory bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k head lower D M Site Digit PL Key Bounds _).
refine(order_memory_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k head lower D M U P Site (N.le_trans _ _ _ Low PL) Arr Fuel Active _).
refine(warm_last_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k head lower D U P Site Key Bounds Sub Active Stored Sponge Query Empty Code Fuel Light _ _).
- refine(warm_quiet_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k head lower D U P Site Key Active Arr Sub _).
exact(warm_paid_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k head lower D Uplus Pplus Site Seeds Bounds Query Key Active Sub).
- exact(warm_destruct_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k head lower D U P Site Key Bounds Query Sub Active Every).
Qed.
End Regions.
End Qz357a.

Module Qz357b.
Import Qz12fe.
Import Qz31bb Qz1321 Qz1342.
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
Import Qz2ef Qz1f47 Qz1f45 Qz1f46 Qz3 Qz1 Qz1719 Qz150a Qz2b2 Qzde Qz1376 Qz8b1 Qz2037 Qz1305 Qz473 Qz1323 Qz18 Qze67 Qz1350 Qz123e Qz1353 Qz31e Qz81 Qz3059 Qz15bf Qz1981 Qz5 Qz1010 Qz135b Qz134d Qz486 Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qze93 Qz2fe7 Qz2fcd.
Import extra.
Import SourceSemantics.

Import Qzd65 Qz22e9 Qz182f Qz8b7 Qz2c2 Qze6f Qz248f Qz2fd9 Qz1659 Qz8f2 Qz6a5.

Import Qz1318 Qz18c2 Qz18c3 Qz165a Qz18c4 Qz15bf Qze97 Qzc08 Qz670 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz2ac Qz31e Qz1010 Qz1 Qz150a Qzd4 Qzde Qz4f Qz378 Qz159 Qz3.
Open Scope N_scope.
Import Qz165a Qz134c Qz76 Qz1d0 Qz8b1 Qz2b2 Qz17c Qz18c1.
Import Qz18c8 Qz135b Qz135a Qz486 Qz4a Qz318 Qz18c5.
Local Abbreviation success:=(function_body guestFn_incorporate_child_on_success).
Import Qz31e4 Qz21f7 Qzf2.
Import Qz31bb Qz31e3 Qz3076 Qze3 Qz4f Qz31bc Qz2049 Qz1ea2 Qz3de Qz12fe Qz1342 Qz1659.
Section Body.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).



Lemma message_success (pre en x z:state 64 HostMemory.HostMemory) child rec parent prev kind message rest site args body ls rt r:
mapped en ->empty_word en ->return_parent pre en child rec parent prev kind message rest ->
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
w2n(block_key_address bs)+59<=w2n tx ->
lreach (function_body guestFn_finish_child) en site x ->calls_here site(strlit "incorporate_child_on_success")args ->
Qz81.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->
registered_heap call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links call ->
(forall ev,active_child x ev ->frame_record ev ->~empty_merge_input call ev ->
history_parent_packet bs tx msg fence first x ev) ->
forall watch,contained_word msg 176 watch ->memory z watch=memory call watch.
Proof.
intros M EmptyEn (_ & _ & _ & _ & _ & _ & Low & Placed & High & Ev & Cur & Slot & _) Cover KeyGap Lex Here Enter call Body End R Packet watch Cell.
assert(Slot0:gas_cell en rec 0=panSem.Word parent)by(unfold gas_cell;rewrite(proj1 WORD_ADD_0);exact Slot).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Lex))as Mx.
assert(Empty:empty_word x)by exact(reached_global_word _ _ _ _ _ (lreach_reached _ _ _ _ Lex)EmptyEn).
assert(Args:has_word x(strlit "child")child /\active_child x parent /\site=incorporate_success_call).
{ destruct(finish_incorporate_message_reach en x site args Lex Here)as[Arm|(ds & P & _ & Switch & _ & -> & Eq)].
- destruct(finish_incorporate_creation en x site args Lex Here Arm)as(sn & mid & ds & v & _ & _ & _ & _ & P & _ & Switch & _ & -> & Eq).
split;[|exact(conj(Switch rec parent Cur Slot0)Eq)].
unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|].
rewrite(dispatch_child en ds P);exact Ev.
- split;[unfold has_word;rewrite(dispatch_child en ds P);exact Ev|exact(conj(Switch rec parent Cur Slot0)Eq)]. }
destruct Args as(Ch & Actual & ->).
destruct Here as(_ & <-).
destruct(quiet_call_finishes_as_return x z (strlit "incorporate_child_on_success") _ body ls rt r (proj1 Mx)
ltac:(vm_compute;reflexivity) Enter Body End)as(rv & ->).
assert(B:body=success)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
subst body.
assert(Name:has_word call(strlit "child")child).
{ pose proof Enter as(vs & A & Lk & _);rewrite(proj1 Mx)in Lk.
assert(Fn:FLOOKUP guest_table(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(success,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lk)as(m & -> & Lm & _).
cbn[extra.OPT_MMAP eval]in A;unfold has_word in Ch;rewrite Ch in A;injection A as ->;exact Lm. }
assert(Handles:lookup_handles x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first).
{ set(builder:=BuilderKeyBuffer buf).
assert(Rx:runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first).
{ exact(preserve_reservations_frame call x bs tx msg fence first eq_refl _
(runtime_table_restriction call bs tx msg fence first owns _ Cover (proj1(proj1 R)))). }
split.
- exact(receipt_lookup_indexes x _ _ _ _ _ _ _ _ _ _ _ _ Rx (caller_table_links_frame call x eq_refl (proj2 R)) KeyGap).
- split.
+ exact(runtime_handle_order x bs pl rows n bo arr tx log builder msg fence first Rx (Build_record_table 152 20 24 4)(or_introl eq_refl)).
+ exact(runtime_handle_order x bs pl rows n bo arr tx log builder msg fence first Rx (Build_record_table 160 52 56 4)(or_intror(or_introl eq_refl))). }

pose proof(proj1(proj1 R))as(hp & old & fresh & warm & L).
change(owned_rollback_layout call bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H & Al & Lim & _).
assert(Gap:w2n child+280<=w2n parent)by lia.

assert(Visit:reached incorporate_success_call x success call)by exact(reached_child _ _ _ _ _ _ (reached_root _ _)(called_run _ _ _ _ _ _ _ Enter)).
destruct(classic(empty_merge_input call parent))as[Zero|Nonempty].
- change(w2n hp<=scratchStart)in Lim.
pose proof L as(_ & _ & _ & _ & _ & _ & MF & FH & _).
exact(proj2(proj1(empty_registered_merge call z parent rv Mx Actual Placed Zero Body))watch ltac:(unfold contained_word in Cell;lia)).
- refine(history_success_cells bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x z child parent ls rv hp old fresh warm
Mx Placed Gap Ch Name Actual Empty Handles (Packet parent Actual Placed Nonempty) L Cover Visit Body watch _).
left;left;left;right;right;left;exact Cell.
Qed.
End Body.
End Qz357b.

Module Qz357c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz8b7 Qz3 Qz1e6f Qz167f Qz16f5 Qz1684 Qz473 Qz18 Qz2ac Qz123e Qz31e Qz81 Qz31b5 Qz3073 Qz2485 Qz15bf Qz5 Qz670 Qz159 Qz173 Qzf41 Qz22e7.
Open Scope N_scope.

Import alignment.
Import Qz356f.
Section Writers.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation reg s extra:=(registered_heap s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).

Local Abbreviation undo:=(function_body guestFn_state_restore).

Theorem warm_restore_word root:mapped entry ->
creation_journal_bounds bs tx log bo arr floor ->
history_restore_inputs entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns root ->
forall q args s body ls rt r z,reached root entry q s ->calls_here q(strlit "state_restore")args ->
Qz81.entry_call s(strlit "state_restore")args body ls rt ->
let call:=set_locals ls(dec_clock s)in evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
reg call owns /\caller_table_links call ->
forall p,contained_word msg 176 p ->memory z p=memory call p.
Proof.
intros M Bounds Replay q args s body ls rt r z At Here Enter call Ev Flow Time (R & Links) p Cell.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Fn:FLOOKUP guest_table(strlit "state_restore")=Some([(strlit "snap",One)],(undo,One)))by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return s z _ _ _ _ _ _ (proj1 Ms) restore_quiet Enter Ev Flow)as(rv & ->).
pose proof Enter as(vs & Args & Lookup & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn Lookup)as ->.
destruct(classical_dec(FLOOKUP(locals call)(strlit "snap")=FLOOKUP(globals call)(strlit "journal_n")))as[Eq|Ne].
- pose proof(unchanged_restore call z rv Eq Ev)as ->.
reflexivity.
- destruct(Replay q args s ls rt rv z At Here Enter Ev Time R Links Ne)as(_ & address & prior & Live & Floor).
destruct(restore_exit call z _ Ev)as(last & W & _ & ->).
destruct(payment_restore_iterations call last bs pl rows count bo arr tx log buf address msg fence first floor
Ms Links Bounds (rollback_live_p_live call bs pl rows count bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior Live) W)
as(_ & _ & _ & _ & Pass).
pose proof Live as(_ & _ & _ & _ & _ & _ & (hp & _ & _ & _ & H & _ & _ & _ & Tx & Fence & Msg & Fit & _) & _).
pose proof(message_journal_group call bs pl rows count bo arr tx log address (BuilderKeyBuffer buf) msg fence first prior Live)as Group.
assert(Below:forall top,heap_ptr_at call top ->w2n fence+(w2n first-w2n fence)<=w2n top).
{ intros top Q;change(heap_ptr_at call hp)in H;unfold heap_ptr_at in H,Q;rewrite H in Q;injection Q as <-;lia. }
assert(L:88<=w2n fence)by(pose proof(proj1 R)as(_ & _ & _ & _ & _ & _ & _ & Bs & Tx0 & _);lia).
exact(proj2(Pass fence (w2n first-w2n fence) (fun _=>False)L ltac:(lia) Below Group)p
ltac:(unfold contained_word in *;lia)).
Qed.
End Writers.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz150a Qz2c2 Qz473 Qz18 Qz1718 Qz1b41 Qz10 Qz123e Qz81 Qz3059 Qz201a Qz15bf Qz1bce Qz5 Qz670 Qzc Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.

Import extra.
Import SourceSemantics.
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.

Lemma warm_retdata_word(x z:state 64 F) args body ls rt r watch:
mapped x ->owns packet bytes ->w2n msg+176<=w2n packet ->w2n watch+8<=w2n msg+176 ->empty_word x ->
Qz81.entry_call x(strlit "set_retdata")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->
payment_other_finish bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns r x call z (strlit "set_retdata") args ->
G call ->memory z watch=memory call watch.
Proof.
intros Mx Owned Room Low Empty Enter call Body End Site R.
unfold payment_other_finish in Site.
assert(Rd:bool_decide(strlit "set_retdata"=strlit "set_retdata")=true)by(apply bool_decide_spec;reflexivity). rewrite Rd in Site.
destruct(Site R)as(ev & Active & Placed & Reuse).
assert(Before:forall a,a=watch ->w2n a+8<=w2n packet).
{ intros a ->;destruct(proj1(proj1 R))as(hp & os & fs & warm & Ptr & Al & Max & _ & TF & FM & _);lia. }
refine(proj2(registered_finish_retdata bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
(fun a=>a=watch) x z args body ls rt r ev Mx Owned Room Before Active Placed Empty Enter _ Body End (proj1 R))watch eq_refl).
intros len cap Arg Cap NZ Fits.
destruct(decide(args=[Var Local(strlit "empty");panLang.Const(n2w 0)]))as[->|Nonliteral].
+ destruct(Qz1bce.retdata_arguments x _ body ls rt (proj1 Mx) Enter)as(src & size & Args & _ & N).
cbn[extra.OPT_MMAP]in Args;destruct(eval x (Var Local(strlit "empty")))in Args;[|discriminate].
injection Args as _ E;subst size;change(FLOOKUP ls(strlit "n")=Some(ValWord len))in Arg.
exfalso;apply NZ;unfold ValWord in N,Arg;congruence.
+ exact(registered_buffer_read bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns
(set_locals ls(dec_clock x)) ev len cap Mx Active Placed (Reuse Nonliteral) Cap NZ Fits).
Qed.

End Body.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd65 Qz8b7 Qz46c Qz1e6f Qz150a Qzd62 Qz1713 Qz16f3 Qz325 Qz2c2 Qz3de Qz473 Qz18 Qz2ac Qz31e Qz81 Qz31b5 Qz31b6 Qz31b4 Qz2349 Qz234a Qz3059 Qz234b Qz15bf Qze3 Qz5 Qz670 Qz1010 Qz1e Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.

Import extra.
Import Qz31b7.
Section Calls.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.

Theorem warm_non_scratch initial (ep en:state 64 F) lower watch:
mapped initial ->reached Qz1e.entry_call initial child_arm ep ->mapped ep ->
reached child_arm ep Qz325.finish_body en ->
empty_word en ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) packet stop b len ->owns b len) ->
creation_journal_bounds bs tx log bo arr floor ->
history_restore_inputs ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns child_arm ->
payment_publications ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns child_arm ->
payment_finish_frames en bs tx msg fence first ->
contained_word msg 176 watch ->
history_four_calls bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower watch ->
history_other_calls bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower watch.
Proof.
intros M0 Root M Path Empty Owned Room Cover Bounds Restore All (kid & rec & parent & Active & Cur & Par & Fk & Fp & Creation)
Cell Four site f args x body ls rt o y Pick Lex Here Enter call Body End Time Kind Site R Same.
pose proof(lreach_reached _ _ _ _ Lex)as At.
pose proof(reached_trans _ _ _ _ _ _ Path At)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Mx.
destruct(decide(f=strlit "state_restore"))as[->|Diff].
- split.
+ exact(history_child_restores ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
child_arm M Cover Room Bounds Restore site args x body ls rt o y Hit Here Enter Body End Time R).
+ exact(warm_restore_word ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
child_arm M Bounds Restore site args x body ls rt o y Hit Here Enter Body End Time R watch Cell).
- assert(Other:payment_other_finish bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns o x call y f args).
{ destruct(decide(f=strlit "create_finish"))as[->|No];[|exact(Site Diff No)].
destruct(payment_creation_at_finish en x site args rec kid bs tx msg fence first body ls rt
(proj1 Mx) Cur Active Creation Lex Here Enter)as(Ac & Key).
intros _;exists kid;exact(conj Ac(conj Fk(fun _ _=>Key))). }
split.
+ pose proof(entry_reached _ _ _ _ _ _ _ _ _ Hit Here Enter)as Inside.
exact(payment_other_step bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
initial site x body ls rt f args o y lower M0 (reached_trans _ _ _ _ _ _ Root Hit) Here Time Mx Owned Room
(reached_global_word _ _ _ _ _ At Empty) Enter Body End
(payment_publications_reach ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns child_arm body _ Inside All) Other R).
+ exact(Four site f args x body ls rt o y (finish_other_choices f Pick Kind Diff) Lex Here Enter Body End Time Other R Same).
Qed.
End Calls.
End Qz357c.

Module Qz357d.
Import Qzf.
Import Qz1f4d Qzf46 Qz1b4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzd65 Qz22e9 Qz8b7 Qz46c Qz46d Qz1 Qz1e6f Qzd62 Qz325 Qz464 Qz1684 Qz1b3 Qz473 Qz18 Qz1da Qz2ac Qz15af Qz81 Qz54 Qz3065 Qz306f Qz3074 Qz3071 Qz3072 Qz3076 Qz234e Qz3059 Qz3068 Qz31b3 Qz15bf Qz15c3 Qz5 Qz670 Qz22e7.
Import Qz305d Qz31b4 Qz234b Qz3de Qz2c2 Qze3.
Import Qz31b7 Qz31b5 Qz31b8 Qz2349 Qz31b9 Qz1cfe Qz2e2a Qz1e Qz8b1.
Import Qz31ba Qz31e Qz1010.
Import Qz8f2 Qz31bb Qz1719 Qzde.
Open Scope N_scope.
Local Opaque evaluate guest_table.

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
Import Qzd65 Qz22e9 Qz184b Qz21f7 Qz8b7 Qzd4 Qz46c Qz46d Qz1 Qz1e6f Qz467 Qz325 Qz464 Qzf2 Qz1b3 Qz1b4 Qz3d1 Qz473 Qzf Qz18 Qz1da Qz2ac Qz15af Qz81 Qz54 Qz306f Qz31bc Qz3076 Qz31c5 Qz234e Qz3059 Qz234b Qz3061 Qz234d Qz2fe6 Qz306b Qz3068 Qz15bf Qze3 Qz5 Qz670 Qz22e7.
Import Qz31cf Qz31d0 Qz1e Qz44f Qzd62.
Import Qz31d1.
Import Qz31c3 Qz248e Qz1981 Qz1377 Qzde.
Import Qz2349 Qz2341 Qz8b8 Qz182f Qzf0d Qz4f Qzddd Qz8b1 Qz3.
Import Qz31ce.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table.

Import Qz31bc Qz357b Qz357c Qz356f Qz3571 Qz1765.
Section Driver.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Theorem warm_finish_arm start s lower sel:
mapped start ->reached Qz1e.entry_call start driver s ->
(forall a,reached driver s frame_finish_select a ->creation_journal_names a log ->
payment_publications a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns frame_finish_select) ->
base_addr start=n2w sourceBase ->w2n sponge_frontier<=w2n bs ->w2n sponge_frontier<=floor ->w2n sponge_frontier<=w2n arr+128 ->
(forall en,reached driver s Qz325.finish_body en ->creation_journal_names en log ->
forall p,contained_word msg 176 p ->
history_code_accounts Qz325.finish_body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns p) ->
mapped s ->w2n msg+176<=w2n packet ->w2n(block_key_address bs)+64<=w2n arr+128 ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) packet stop b len ->owns b len) ->
creation_journal_bounds bs tx log bo arr floor ->
(forall a,payment_origin L s a lower ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) ->
covered_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start s lower sel ->
finish_body_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s lower sel ->
(forall x,live_history L s x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
covered_reads dir (w2n arr+128) (w2n tx) sel x) ->
warm_child_site bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower.
Proof.
intros M0 Root Publish Addr Sponge Floor0 Arr Words M Room KeyBound Cover Bounds Storage Input Body Reads
a b At Done E Cut Origin (Ga & Sa) Live frames Head ep Epi Kind Path Arm Warm.
pose proof(proj1(proj1 Ga))as(h0 & os & fs & ws0 & Ptr & _ & Max & BL & TF & FM & MF & FH & _).
pose proof Bounds as(_ & _ & _ & ArrTx & _).
assert(Read:covered_reads dir (w2n arr+128) (w2n tx) sel a).
{ destruct Origin as(pre & Past & On & Tick & Same & Hist).
exact(covered_same _ _ _ _ pre a Same (Reads pre Hist On ltac:(lia))). }
refine(message_warm_order_frame ep b msg ltac:(pose proof(w2n_lt first);lia) _ Warm).
intros p Cell.
assert(Own:owns fence (w2n first-w2n fence))by exact(Cover _ _ (or_introl(or_intror(conj eq_refl eq_refl)))).
assert(WordIn:contained_word fence (w2n first-w2n fence) p)by(unfold contained_word in *;lia).
pose proof(path_mapped _ _ _ _ M At)as Ma.
assert(Here:payment_origin L s a lower).
{ destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
exists pre;split;[exact Prefix|split;[exact On|split;[lia|exact(conj Eq History)]]]. }
pose proof(covered_limit _ _ _ _ _ Read)as Keep.
destruct(history_epilogue_links a ep bs pl rows n bo arr tx log buf msg fence first frames floor Ma Bounds (proj2 Ga) Head Epi)
as(Links & Protected & Move).
assert(Ge:G ep).
{ split;[|exact Links].
pose proof Head as(_ & _ & _ & address & lo & prior & Low & State & Floor & Gap).
assert(Active:floored_live a bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n tx)).
{ exists prior;split;[exact State|intros tab R;exact(N.le_trans _ _ _ Low (Floor tab R))]. }
exact(history_epilogue_packet bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
a ep frames Cover Room Ma (proj2 Ga) Bounds Head Epi
(history_replays_from_separation bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns a ep
(fun b len K=>Cover b len(or_introl K))
(frozen_replay_separation bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
a ep address Ma (proj2 Ga) Bounds Active (proj2(proj1 Ga)) Keep)) (proj1 Ga)). }
destruct(Input a b At Done E ltac:(lia) Here (conj Ga Sa) ep Epi Kind Arm Ge Read)as((pre & _ & _ & _ & Same & Bank & Seed) & Sites).
assert(Below:w2n p+8<=scratchStart).
{ destruct(proj1(proj1 Ga))as(hp & _ & _ & _ & _ & _ & Max1 & _ & Tx & Fence & Msg & Fit & _).
change(w2n hp<=scratchStart)in Max1;unfold contained_word in Cell;lia. }
refine(history_child_word ep b p lower (mapped_preserved _ _ _ _ Epi Ma) ltac:(lia) Arm ltac:(lia) _).
intros en r z HereEn Edge Entry Run Flow Time.
assert(Gn:G en).
{ split;[exact(registered_message_frame ep en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry (proj1 Ge))|
exact(caller_table_links_frame ep en Entry (proj2 Ge))]. }
destruct(Sites en r z HereEn Edge Entry Run Flow Time Gn)as(Writers & Stack).
split;[|exact Stack].
pose proof(payment_finish_head start pre a ep en bs tx msg fence first (proj1 Ma) Same Bank Seed Epi Kind Entry Protected)as Frames.
pose proof(reached_trans _ _ _ _ _ _ Path HereEn)as ToEn.
assert(Empty:empty_word a)by(destruct Sa as(_ & _ & _ & _ & _ & _ & _ & Empty & _);exact Empty).
refine(history_finish_effects bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en z r lower p
(path_mapped _ _ _ _ Ma ToEn) (reached_global_word _ _ _ _ _ ToEn Empty)
(Cover _ _ (or_intror(conj eq_refl eq_refl))) Room Below Frames Writers _ Run Flow Time Gn).
assert(Restore:history_restore_inputs ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns child_arm).
{ intros q args site ls rt rv z0 Hit Here0 Enter call Ev TimeZ Reg Lnk Different.
pose proof(history_epilogue_start bs pl rows n bo arr tx log buf dir msg fence first a ep frames floor ws packet bytes
Ma (proj2 Ga) Bounds Head (proj2(proj1 Ga)) Keep Epi)as Seed0.
pose proof Sa as(ev & rec & Fr & _ & _ & Act & _).
assert(Ae:active_child ep ev).
{ unfold active_child;rewrite (proj1(proj2 Protected)(strlit "ev")ltac:(cbn;auto));exact Act. }
exact(history_start_operand bs pl rows n bo arr tx log buf dir msg fence first ep call floor
(mapped_preserved _ _ _ _ Epi Ma) Bounds Seed0
(operand_heap_frame ep site call eq_refl (@child_restore_prefix HostMemory.HostMemory ep ev q site args (mapped_preserved _ _ _ _ Epi Ma) Ae Fr Hit Here0))). }
assert(Names:creation_journal_names a log).
{ destruct Head as(_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ &
(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _) & _) & _).
exact(conj J Cap). }
pose proof(payment_publications_reach a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
frame_finish_select child_arm ep Path (Publish a At Names))as All.
refine(warm_non_scratch bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
start ep en lower p M0 (reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ At Path))
(mapped_preserved _ _ _ _ Epi Ma) HereEn (reached_global_word _ _ _ _ _ ToEn Empty)
(Cover _ _ (or_intror(conj eq_refl eq_refl))) Room Cover Bounds Restore All Frames Cell _).
intros site f args x body ls rt o y PickF Lex AtX Enter call Eval End Ty Other Reg Same0.
pose proof(lreach_reached _ _ _ _ Lex)as Reach.
pose proof(path_mapped _ _ _ _ Ma (reached_trans _ _ _ _ _ _ ToEn Reach))as Mx.
destruct(decide(f=strlit "set_retdata"))as[->|NoRet].
- exact(warm_retdata_word bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
x y args body ls rt o p Mx (Cover _ _ (or_intror(conj eq_refl eq_refl))) Room
ltac:(unfold contained_word in Cell;lia) (reached_global_word _ _ _ _ _ (reached_trans _ _ _ _ _ _ ToEn Reach) Empty)
Enter Eval End Other Reg).
- destruct(decide(f=strlit "rollback_child_access"))as[->|NoUndo].
+ exact(history_access_word bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
x y args body ls rt o fence (w2n first-w2n fence) p Mx Own WordIn Below Enter Eval End Other Reg).
+ destruct(Body a b At Done E Cut Here (conj Ga Sa) ep Epi Kind Path Arm Ge
en r z HereEn Edge Entry Run Flow Time Gn Frames)as(Success & Creation).
assert(Cases:f=strlit "create_finish" \/f=strlit "incorporate_child_on_success")
by(clear - PickF NoRet NoUndo;tauto).
destruct Cases as[->| ->].
* assert(Create:history_creation_word bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower p).
{ refine(history_creation_from_code en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns p
(path_mapped _ _ _ _ Ma ToEn) (Cover _ _ (or_intror(conj eq_refl eq_refl))) Room
ltac:(unfold contained_word in Cell;lia) _).
refine(history_set_code_word start en lower Qz325.finish_body bs pl rows n bo arr tx log buf ws dir floor msg fence first
packet stop owns p M0 Addr (reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ At ToEn))
Sponge Floor0 Arr ltac:(unfold contained_word in Cell;lia) (ex_intro _ fence(ex_intro _ _(conj Own WordIn))) Cover _).
intros wide Sub.
pose proof(creation_journal_reached frame_finish_select a _ en log (proj1 Ma) ltac:(split;reflexivity) ToEn Names)as Je.
refine(history_code_updates Qz325.finish_body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first
packet stop wide p (path_mapped _ _ _ _ Ma ToEn) (fun u l I=>Sub u l(Cover u l I)) Bounds Je
ltac:(split;reflexivity) Room fence _ (Sub _ _ Own) ltac:(lia) WordIn _).
intros more Next.
exact(Words en (reached_trans _ _ _ _ _ _ At ToEn) Je p Cell more (fun u l I=>Next u l(Sub u l I))). }
exact(Create site args x body ls rt o y Lex AtX Enter Eval End Ty Other Reg Same0).
* pose proof(epilogue_trans pre a en(epilogue_frame pre a Same)
(epilogue_trans a ep en Protected(epilogue_frame ep en Entry)))as High.
destruct(selected_parent start pre ep en Bank Kind Entry High)
as(child & rec & parent & prev & tag & pm & rest & Chain).
refine(message_success bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
pre en x y child rec parent prev tag pm rest site args body ls rt o
(path_mapped _ _ _ _ Ma ToEn) (reached_global_word _ _ _ _ _ ToEn Empty) Chain
(fun u l I=>Cover u l(or_introl I)) ltac:(lia) Lex AtX Enter Eval End Reg _ p Cell).
exact(Success site args x body ls rt o y Lex AtX Enter Eval End Ty Reg).
Qed.
End Driver.
End Qz357d.

Module Qz357e.
Import Qz340b.
Import Qz356e.
Import Qz31de.
Import Qz340f.
Import Qz3410 Qz31d2.
Import Qz3059 Qz234c.
Import Qz31ef.
Import Qz31ee Qz8b8.
Import Qz31e5.
Import Qz31f2.
Import Qzed2.
Import Qz3411.
Import Qz2c05 Qz31f4.
Import Qz129f.
Import Qz3413 Qz3419 Qz21ab Qz10e4 Qz344e.
Import Qz31f8.
Import Qz345e.
Import Qz345d Qz345c Qz344f Qz3450.
Import Qz30c9.
Import Qz2c25.
Import Qz306c Qz3222.
Import Qz3461 Qz31b2.
Import Qz3460.
Import Qz345b.
Import Qz345a Qz3ab.
Import Qz3458.
Import Qz3457.
Import Qz3456.
Import Qz3454 Qz3455.
Import Qz3453.
Import Qz30bc Qz3462 Qz1700.
Import Qz3229.
Import Qz3226 Qz2c27.
Import Qz322a.
Import Qz322d.
Import Qz3463 Qz1051.
Import Qz2c29.
Import Qz2c1c.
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
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd65 Qz182f Qz26ec Qz1f4f Qz1c3 Qz8b7 Qzf0c Qz3 Qz1 Qz1e6f Qz1393 Qz1898 Qz44f Qz1b4 Qz8b1 Qz23 Qzf46 Qzf Qz18 Qz1da Qz2e5 Qz2ac Qz5d5 Qz15af Qzd78 Qz81 Qz22f1 Qz3220 Qz31f0 Qz3407 Qz325f Qz3264 Qz234e Qz234d Qz2f9a Qz31b3 Qz2faa Qz2fac Qz2e2c Qz15bf Qz1dc1 Qz321 Qz3b4 Qz60b Qze3 Qzf0d Qz5 Qzd2a Qz1e Qz3b9 Qz8f2 Qz5ff Qz22e7.
Import Qz279c Qz304c Qz3408 Qz305c Qz305d Qzd62 Qz1631.
Import Qz2f9d Qze97.
Import Qz3068.
Import Qz33d4 Qz1b3.
Import Qz3466 Qz31dc Qz2c04 Qz4f.
Import Qz3399 Qz3396 Qz3397 Qz3398.
Import Qz114a Qzc08 Qz3076 Qz3075 Qz1765 Qz673.
Import Qz339b Qz3467.
Import Qz31db.
Import Qz3223.
Import Qz31bc.
Import Qz2349.
Import Qz346c Qz31d2 Qz306b.
Import Qz33d5 Qz31d1 Qz670 Qz325.
Import Qz33d7.
Import Qz346f Qz346e.
Import Qz3477.
Import Qz347f.
Import Qz3486.
Import Qz2c28 Qz3238 Qz31de Qz31d5.
Import Qz3263 Qzc0d Qz159.
Import Qz3225.
Open Scope N_scope.
Import Qz2c3a Qz2c39 Qz3237 Qz2c05 Qz3259.
Local Opaque evaluate guest_table guestAst.

Import Qz328d Qz3265 Qz3061 Qz31f3 Qz3290 Qz3488.
Import Qz3291.
Import Qz3221 Qz1c09.
(* The driver needs the lower bound on each watched segment.
   A block-storage lookup is just one way to establish it. *)
Definition high_target_words (sys start finish:state 64 HostMemory.HostMemory) bs tx arr :=
forall q,target_clear sys bs tx arr q ->
forall c len,instance_segments q c len ->w2n arr+128<=w2n c ->
forall a,contained_word c len a ->memory finish a=memory start a.

Import Qz15be Qz15c3 Qz15bc Qz234e Qz139d Qz4a Qzf0d Qz54 Qz159 Qz18.

Lemma payment_packet_published (last tailfin before:state 64 HostMemory.HostMemory)
bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation (stop:word 64) owns:
mapped last ->state_frame tailfin=state_frame last ->
w2n msg+176<=w2n reservation ->w2n reservation+96<=w2n stop ->
owns reservation (w2n stop-w2n reservation) ->
registered_heap last bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation (w2n stop-w2n reservation) ->
history_source_publication tailfin before bs pl rows n bo arr tx log buf msg fence first reservation stop ->
runtime_registered_packet before bs pl rows n bo arr tx log buf ws dir floor reservation (w2n stop-w2n reservation).
Proof.
intros M End Room Size Owned R (_ & Dom & Byte & Write & Keys).
destruct(registered_message_frame last tailfin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End R)as(Tables & Packet).
pose proof Tables as(hp & _ & _ & _ & H & _).
assert(Mt:mapped tailfin)by(change(mapped(state_frame tailfin));now rewrite End).
refine(packet_edits_keep_registration tailfin before bs pl rows n bo arr tx log buf ws dir floor hp hp msg fence first
owns reservation (w2n stop-w2n reservation) Mt Packet H _ (N.le_refl _) Tables Owned Room _ _ Dom Byte _).
- unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H.
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a _ Outside;apply Write;intros i Small E;subst a.
rewrite frame_slot_offset in Outside by(pose proof(w2n_lt stop);lia);lia.
Qed.

Import Qz3570 Qz3571 Qz357a Qz357d.
End Qz357e.

Module Qz357f.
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
Import Parameters.
Import alignment.
Import Qz5 Qz3 Qz1 Qzd4 Qz4a Qz4f Qz18 Qz159 Qz81.
Import Qz378 Qz670 Qz672 Qz6a4 Qz676 Qz189 Qz10f7 Qz10f5.
Import Qz1198 Qz119b Qz119c.

Open Scope N_scope.
Local Opaque evaluate guest_table.


Import Qz119d Qz1044 Qz105e Qz11ae Qz11b3.

(* Keep list headers and their data, dropping the prior output packet.
   A 96-byte packet is neither a 24-byte header nor a multiple of 40. *)
Definition rebound_regions (R:word 64->N->Prop) (packet:word 64) b len:=
(R b len /\ len<>96) \/ (b=packet /\ len=96).

Lemma storage_packet_rebind {F}(s t:state 64 F) hp top R old packet:
storage_regions_inv s hp R old ->
w2n hp<=w2n packet ->w2n packet+96<=w2n top ->
heap_ptr_at t top ->aligned 3 top ->w2n top<=w2n heap_limit ->
(forall l,R l 24 ->forall a,contained_word l 24 a ->memory t a=memory s a) ->
storage_regions_inv t top (rebound_regions R packet) packet.
Proof.
intros (Below & Data & Apart & Formed & Old & _) New Fit Ptr Al Lim Keep.
assert(Low:88<=w2n packet)by(destruct(Below old 96 Old)as(L & _ & H);lia).
assert(Word:w2n top<dimword 64)by apply w2n_lt.
assert(Lists:forall l,R l 24 ->exists d u c,separated_builder_list t packet l d u c 40 /\R d(c*40)).
{ intros l Hl.
destruct(Formed l Hl)as(d & u & c & List).
pose proof(Data l d u c Hl List)as Hd.
destruct(Below l 24 Hl)as(_ & _ & L).
destruct(Below d _ Hd)as(_ & _ & B).
destruct(sep_list_kept s t old l d u c ltac:(lia)
(fun i I=>Keep l Hl _ (header_contained l i I ltac:(lia))) List)as(V & U & C & W & Gap & _).
exists d,u,c;split;[|exact Hd].
refine(conj V(conj U(conj C(conj W(conj Gap _))))).
unfold separate_from_output;lia. }
unfold storage_regions_inv.
refine(conj _ (conj _ (conj _ (conj _ _)))).
- intros b len [(H & _)|(-> & ->)];[destruct(Below b len H)as(A & B & C)|];lia.
- intros l d u c [(H & _)|(_ & Bad)] List;[|discriminate].
destruct(Lists l H)as(base & used & slots & (V & _) & D).
destruct List as(V0 & _ & _ & _ & _ & _ & _ & Width).
destruct(Below base _ D)as(_ & _ & End).
pose proof(w2n_lt heap_limit)as Max.
destruct(vector_words_unique t l base used slots d u c V V0 ltac:(lia) ltac:(lia))as(-> & ->).
left;split;[exact D|lia].
- intros b k c j [(B & _)|(-> & ->)] [(C & _)|(-> & ->)].
+ exact(Apart b k c j B C).
+ right;left;destruct(Below b k B)as(_ & _ & L);lia.
+ right;right;destruct(Below c j C)as(_ & _ & L);lia.
+ left;auto.
- intros l [(H & _)|(_ & Bad)];[|discriminate].
destruct(Lists l H)as(d & u & c & List & _);exists d,u,c;exact List.
- exact(conj(or_intror(conj eq_refl eq_refl))(conj Ptr(conj Al Lim))).
Qed.
End Qz357f.
