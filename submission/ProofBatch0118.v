From Candidate Require Import ProofBatch0044 ProofBatch0053 ProofBatch0054 ProofBatch0040 ProofBatch0002 ProofBatch0010 ProofBatch0039 ProofBatch0006 ProofBatch0012 ProofBatch0060 ProofBatch0051 ProofBatch0059 ProofBatch0062 ProofBatch0087 ProofBatch0061 ProofBatch0000 ProofBatch0070 ProofBatch0117 ProofBatch0066 ProofBatch0004 ProofBatch0007 ProofBatch0021 ProofBatch0014 ProofBatch0086 ProofBatch0090 ProofBatch0003 ProofBatch0045 ProofBatch0052 ProofBatch0034 ProofBatch0001 ProofBatch0038 ProofBatch0027 ProofBatch0055 ProofBatch0024 ProofBatch0050 ProofBatch0071 ProofBatch0028 ProofBatch0011 ProofBatch0036 ProofBatch0063 ProofBatch0023 ProofBatch0025 ProofBatch0049 ProofBatch0083 ProofBatch0067 ProofBatch0042 ProofBatch0097 ProofBatch0048 ProofBatch0029 ProofBatch0043 ProofBatch0022 ProofBatch0058 ProofBatch0056 ProofBatch0073 ProofBatch0078 ProofBatch0032 ProofBatch0057 ProofBatch0033 ProofBatch0041 ProofBatch0037 ProofBatch0064 ProofBatch0065 ProofBatch0020 ProofBatch0013 ProofBatch0085 ProofBatch0005 ProofBatch0077 ProofBatch0081 ProofBatch0015 ProofBatch0008 ProofBatch0016 ProofBatch0026 ProofBatch0031 ProofBatch0035 ProofBatch0076 ProofBatch0068 ProofBatch0107 ProofBatch0075 ProofBatch0030 ProofBatch0089 ProofBatch0088 ProofBatch0082 ProofBatch0069 ProofBatch0080 ProofBatch0009 ProofBatch0019 ProofBatch0091 ProofBatch0072 ProofBatch0074 ProofBatch0046 ProofBatch0084 ProofBatch0116 ProofBatch0102 ProofBatch0101.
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
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.

Module Qz2d80.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qz8b7.
Import Qzd6e Qzd6f Qzd57 Qzd52 Qzdcd Qzd64 Qzd5b Qzd60 Qz6a8 Qz6aa Qz8c5 Qz4f Qz159 Qz4a Qzd5d Qzd5e Qz670 Qzd4 Qz184.
Open Scope N_scope.
Import Qz10e9 Qz10e4 Qzc08 Qzc09 Qzc0c Qzc06 Qz107e Qz6a4.
Import Qz118b Qz1e5c Qz1157 Qz114e Qz1180 Qz114c Qz111f Qz1136 Qz1156 Qz18.
Import Parameters.

Import Qz15c7 Qz15c8.
Import Ast.
Import Qz2d7d Qzdd3 Qz13a0 Qz3 Qz118b Qz54 Qz5 Qz81 Qz1 Qz8d7 Qz8f2 Qz6a5 Qz2ac.
Import Qz2d7e Qz2d7f Qzdd7 Qz679 Qz1c6 Qz8c3 Qz8c5 Qze1 Qz8f.
Import extra.
Theorem ordinary_sender_write_call {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra expr out key value:
mapped s ->ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
eval s expr=Some(ValWord key) ->eval s out=Some(ValWord value) ->
query_owned extra key ->evaluate(withdrawal_write_call TransactionWrite expr out,s)=(None,t) ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell dir floor /\
FLOOKUP(globals t)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals t)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\
(forall storage,gas_cell s tx 32=Word storage ->gas_cell t tx 32=Word storage /\ gas_cell t storage 56=gas_cell s storage 56) /\
forall b len a,extra b len ->contained_word b len a ->
~(w2n log<=w2n a<w2n log+journal_bytes) ->memory t a=memory s a.
Proof.
intros M Layout Scan Low Past Tx Floor Cell Buf Code J Cap K V Q Run.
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
destruct(ordinary_sender_jset en z bs pl rows n bo arr tx log buf cell dir floor extra tab key value rv
M Layout Ce Low Past Tx Floor Cell Buf Code J Cap (proj2 Slot) eq_refl eq_refl eq_refl Q Body)as(Lz & Cz & Keep).
pose proof(ordinary_sender_jset_storage en z bs pl rows n bo arr tx log buf cell dir floor extra tab key value rv
M Layout Ce Low Past Tx Floor Cell Buf Code J Cap (proj2 Slot) eq_refl eq_refl eq_refl Q Body)as(Jz & Capz & Storage).
split;[exact Lz|split;[exact(withdrawal_scan_catalog_frame z (set_locals (locals s) z) _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)|exact(conj Jz(conj Capz(conj Storage Keep)))]].
Qed.
End Qz2d80.

Module Qz2d81.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qz8b7.
Import Qzd6e Qzd6f Qzd57 Qzd52 Qzdcd Qzd64 Qzd5b Qzd60 Qz6a8 Qz6aa Qz8c5 Qz4f Qz159 Qz4a Qzd5d Qzd5e Qz670 Qzd4 Qz184.
Open Scope N_scope.
Import Qz10e9 Qz10e4 Qzc08 Qzc09 Qzc0c Qzc06 Qz107e Qz6a4.
Import Qz118b Qz1e5c Qz1157 Qz114e Qz1180 Qz114c Qz111f Qz1136 Qz1156 Qz18.
Import Parameters.

Import Qz15c7 Qz15c8.
Import Ast.
Import Qz2d7d Qzdd3 Qz13a0 Qz3 Qz118b Qz54 Qz5 Qz81 Qz1 Qz8d7 Qz8f2 Qz6a5 Qz2ac.
Import Qz2d7e Qz2d7f Qzdd7 Qz679 Qz1c6 Qz8c3 Qz8c5 Qze1 Qz8f.
Import extra.
Import Qz2d80 Qz1ddc Qz1fb1 Qzd6a Qz158 Qzdd6 Qz55.
Import Qzdd1 Qzdd8 Qz67 Qz1c6 Qzf0 Qz906.
Section SenderCommit.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(extra:word 64->N->Prop)(key storage:word 64).
Local Abbreviation layout := (ordinary_mark_layout bs pl rows n bo arr tx log buf extra).
Local Abbreviation scan s := (withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor).
Definition sender_commit_invariant (s:state 64 F):=
layout s /\scan s /\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\
gas_cell s tx 32=Word storage /\ root_known_empty s storage.
Theorem ordinary_sender_commit (s t:state 64 F) val ret:
mapped s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
query_owned extra key ->sender_commit_invariant s ->has_word s(strlit "addr")key ->has_word s(strlit "a")val ->
evaluate(function_body guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->
sender_commit_invariant t /\ forall b len a,extra b len ->contained_word b len a ->
~(w2n log<=w2n a<w2n log+journal_bytes) ->memory t a=memory s a.
Proof.
intros M Low Past Tx Floor Cell Buf Code Q Inv Addr Value Run.
set(kept:=fun u:state 64 F=>forall b len a,extra b len ->contained_word b len a ->
~(w2n log<=w2n a<w2n log+journal_bytes) ->memory u a=memory s a).
set(P:=fun u:state 64 F=>exists v,mapped v /\memory_globals u=memory_globals v /\memaddrs u=memaddrs v /\be u=be v /\sender_commit_invariant v /\kept v).
assert(Get:forall u,P u ->sender_commit_invariant u /\kept u).
{ intros u (v & Mv & Data & Dom & Byte & (Lv & Cv & J & Cap & Sl & Rt) & W).
destruct(ordinary_lookup_data v u bs pl rows n bo arr tx log buf extra cell dir floor Mv Data Dom Byte Lv Cv)as(Lu & Cu).
pose proof(f_equal fst Data:memory u=memory v)as Mem;pose proof(f_equal snd Data:globals u=globals v)as Gl.
unfold sender_commit_invariant,root_known_empty,gas_cell,kept in *;rewrite Mem,Gl;auto 9. }
assert(Build:forall u,mapped u ->sender_commit_invariant u ->kept u ->P u).
{ intros u Mu I W;exists u;auto 8. }
assert(Data:data_stable P).
{ intros u v Mem Gl Dom Be (x & Mx & D & B & E & Invx & W);exists x;unfold memory_globals in *;rewrite Mem,Gl,Dom,Be;auto 8. }
apply Get;unshelve refine(commit_from_journal_and_clear P key Data _ _ s t val ret M (Build s M Inv ltac:(intros b len a X Y Z;reflexivity)) Addr Value Run).
- intros u v e1 e2 value Mu Pu A V Write.
destruct(Get u Pu)as((Lu & Cu & J & Cap & Sl & Rt) & W).
destruct(ordinary_sender_write_call u v bs pl rows n bo arr tx log buf cell dir floor extra e1 e2 key value
Mu Lu Cu Low Past Tx Floor Cell Buf Code J Cap A V Q Write)as(Lv & Cv & Jv & Capv & Store & Words).
destruct(Store storage Sl)as(Sv & Root).
apply Build;[exact(mapped_preserved _ _ _ _ Write Mu)|unfold sender_commit_invariant,root_known_empty;rewrite Root;auto 8|].
intros b len a X Y Z;exact(eq_trans(Words b len a X Y Z)(W b len a X Y Z)).
- intros u v rv Mu Pu Clear;destruct(Get u Pu)as((Lu & Cu & J & Cap & Sl & Rt) & W).
pose proof Lu as((h & os & fs & Hp & Al & Lim & Bf & Tf & Bs & Ts & Bl & Tr & _) & _).
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(row_binding_member _ _ _ _ _ Tr InPeer)as(xs & q & ys & Eq & (Access & Field) & _).
assert(Empty:empty_transaction_storage u)by(exists tx,storage;exact(conj Ts(conj(conj Access Sl) Rt))).
pose proof(destroy_storage_empty_frame u v rv Mu Empty Clear)as E.
destruct(evaluate_invariants _ _ _ _ Clear)as(D & _ & B & _);apply(Data u v (f_equal fst E)(f_equal snd E) D B Pu).
Qed.
Lemma sender_commit_frame (u v:state 64 F):
state_frame v=state_frame u ->sender_commit_invariant u ->sender_commit_invariant v.
Proof.
intros Frame (Lu & Cu & J & Cap & Sl & Rt);split.
- change(layout(state_frame v));rewrite Frame;exact Lu.
- split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)|].
change(FLOOKUP(globals(state_frame v))(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals(state_frame v))(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\
gas_cell(state_frame v) tx 32=Word storage /\root_known_empty(state_frame v)storage).
rewrite Frame;exact(conj J(conj Cap(conj Sl Rt))).
Qed.
Theorem ordinary_sender_commit_tail (s t:state 64 F) val ret:
mapped s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
query_owned extra key ->sender_commit_invariant s ->has_word s(strlit "addr")key ->has_word s(strlit "a")val ->
evaluate(commit_balance,s)=(Some(panSem.Return ret),t) ->
sender_commit_invariant t /\ forall b len a,extra b len ->contained_word b len a ->
~(w2n log<=w2n a<w2n log+journal_bytes) ->memory t a=memory s a.
Proof.
intros M Low Past Tx Floor Cell Buf Code Q Inv Addr Value Run.
destruct(returning_sequence _ _ s t ret (eq_refl:falls_through(withdraw_call(strlit "modify_state_commit")
[panLang.Var panLang.Local(strlit "addr");panLang.Var panLang.Local(strlit "a")])=true)Run)as(u & Call & End).
destruct(withdraw_binary s u (strlit "modify_state_commit") (panLang.Var panLang.Local(strlit "addr")) (panLang.Var panLang.Local(strlit "a")) (function_body guestFn_modify_state_commit) key val
(proj1 M) ltac:(vm_compute;reflexivity) Addr Value Call)as(en & fin & rv & Body & A & V & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
destruct(ordinary_sender_commit en fin val rv Me Low Past Tx Floor Cell Buf Code Q
(sender_commit_frame s en Entry Inv) A V Body)as(I & W).
pose proof(eq_trans(direct_return_frame _ _ _ _ End)Exit)as Last.
split;[exact(sender_commit_frame fin t Last I)|].
intros b len a X Y Z;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Last,<-Entry;exact(W b len a X Y Z).
Qed.
End SenderCommit.
End Qz2d81.

Module Qz2d82.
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


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz327.
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Import Qz1dea Qz1df4 Qz1ddf Qz4f5 Qzc7c Qz1454 Qz1010 Qz121e Qz64f Qz64e Qz105f Qzef Qz1c6 Qz1c3.
Import Qz1df5 Qz1de4 Qz784 Qze7.
Import Qz1df6.
Import Qz2310 Qz109e Qzdd1 Qz2311 Qz1099 Qzddd.
Import Qz1de1 Qz1df8 Qz2d7b.
Import Qz2d7c Qz2d81 Qz2325 Qzd52 Qz10aa Qz158.
Theorem ordinary_sender_edit_regions input ctxt s0 k out price s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key storage (regions:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start output_init out ->reached output_init out admission_binding price ->
reached admission_binding price(sender_edit_body balance)s ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
(forall en nib,reached output_init out(function_body guestFn_get_account)en ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
forall b len,regions b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word s(strlit "addr")key ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n tx+72<=w2n storage ->storage_root_cells tx storage s ->
evaluate(sender_edit_body balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
sender_commit_invariant bs pl rows n bo arr tx log buf cell dir floor regions storage t /\
w2n bs+80<=w2n log /\w2n log+journal_bytes<=w2n bo /\
forall b len a,regions b len ->contained_word b len a ->
~(w2n log<=w2n a<w2n log+journal_bytes) ->memory t a=memory s a.
Proof.
intros D start U P Out Price Site Bo Journal EF SB Bs Arr Floor Tx Cell Buf Code Fit Q Addr Layout Scan Above Empty Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Out Price)as Rp.
pose proof(reached_trans _ _ _ _ _ _ Price Site)as Inner.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(ordinary_sender_mutation_regions input ctxt s0 k out s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key regions
D U P Out Inner EF SB ltac:(lia) Cell Buf Code Fit Q Addr Layout Scan Run Cut)
as(mid & fin & Visit & Commit & Exit & Time & Lm & Cm & Words & A & (copied & V) & Root).
destruct(price_journal_and_key start price lower bo M (declaration_base _ _ _ D) U P Rp
ltac:(pose proof(path_clock_bound _ _ _ _ Site);pose proof(evaluate_clock _ _ _ _ Run);lia) Bo)
as(scratch & actual & Order & Before & Globals).
destruct(Globals _ _ Site)as(Js & Cs & Sk);rewrite Journal in Js;injection Js as <-.
pose proof Layout as((_ & _ & _ & _ & _ & _ & _ & _ & B & _) & _).
pose proof(initialized_output_storage_order input ctxt s0 k out _ s bs scratch D Out Inner B Sk)as Ls.
destruct(Globals _ _ (reached_trans _ _ _ _ _ _ Site Visit))as(Jm & Cap & _).
destruct(Root storage ltac:(lia) Above Empty)as(Slot & Zero).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Rp(reached_trans _ _ _ _ _ _ Site Visit)))as Mm.
destruct(ordinary_sender_commit_tail bs pl rows n bo arr tx log buf cell dir floor regions key storage mid fin copied rv Mm
ltac:(lia) ltac:(lia) Tx Floor Cell Buf Code Q (conj Lm(conj Cm(conj Jm(conj Cap(conj Slot Zero))))) A V Commit)
as(Ifin & W).
split;[exact(sender_commit_frame bs pl rows n bo arr tx log buf cell dir floor regions storage fin t Exit Ifin)|].
split;[lia|split;[lia|]]. intros base len a R InWord Away;change(memory(state_frame t)a=memory s a);rewrite Exit;exact(eq_trans(W base len a R InWord Away)(Words base len a R InWord)).
Qed.

Theorem ordinary_returning_sender_edit input ctxt s0 k out price s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key storage:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start output_init out ->reached output_init out admission_binding price ->
reached admission_binding price(sender_edit_body balance)s ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word s(strlit "addr")key ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n tx+72<=w2n storage ->storage_root_cells tx storage s ->
evaluate(sender_edit_body balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
sender_commit_invariant bs pl rows n bo arr tx log buf cell dir floor regions storage t /\
forall b len a,regions b len ->contained_word b len a ->
~(w2n log<=w2n a<w2n log+journal_bytes) ->memory t a=memory s a.
Proof.
intros regions D start U P Out Price Site Bo Journal SB Bs Arr Floor Tx Cell Buf Code Fit Q Addr Layout Scan Above Empty Run Cut.
destruct(ordinary_sender_edit_regions input ctxt s0 k out price s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key storage regions
D U P Out Price Site Bo Journal ltac:(intros en nib At Nib Low base len [[_ Hi]|[-> ->]];lia)
SB Bs Arr Floor Tx Cell Buf Code Fit Q Addr Layout Scan Above Empty Run Cut)as(Inv & _ & _ & W).
exact(conj Inv W).
Qed.
End Qz2d82.

Module Qz2d83.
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
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz327.
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Import Qz1dea Qz1ddf Qz4f5 Qzc7c Qz1454 Qz1010 Qz121e Qz64f Qz64e Qz105f Qzef Qz1c6 Qz1c3.
Import Qz1df5 Qz1de4 Qz784 Qze7.
Import Qz1df6.
Import Qz109e Qzdd1 Qz2311 Qz1099 Qzddd.
Import Qz1df8 Qz2d7b.
Import Qz2d7c Qz2d81 Qz2325 Qzd52 Qz10aa Qz158.
Import Qz2d82 Qz1df9 Qz1649 Qz1061 Qz101e Qzc14 Qz1de1 Qz1df4 Qz2310.
Local Abbreviation cut := (before_mark environment_mark second_account_tail).
Local Definition edit_name (balance:bool):=if balance then strlit "set_account_balance" else strlit "increment_nonce".
Local Definition edit_args (balance:bool):list(exp 64):=if balance then [Var Local(strlit "sender");Var Local(strlit "bal")] else [Var Local(strlit "sender")].
Local Definition edit_params (balance:bool):=if balance then [(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])] else [(strlit "addr",One)].
Local Definition allowed f := bool_decide(f=edit_name false) || bool_decide(f=edit_name true) ||
bool_decide(f=strlit "calculate_blob_gas_price") || arithmetic_reader 8 f.
Local Example edits_checked:checked_frame_control fee_primitive allowed cut=true /\
(keeps_local(strlit "sender")cut && nobind(strlit "sender")cut)%bool=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example edits_bound balance:allcalls(edit_name balance)cut=[edit_args balance] /\
FLOOKUP guest_table(edit_name balance)=Some(edit_params balance,(sender_edit_body balance,One)).
Proof. destruct balance;vm_compute;split;reflexivity. Qed.
Lemma sender_edit_entry {F} balance (caller:state 64 F) args body ls rt key:
code caller=guest_table ->args=edit_args balance ->has_word caller(strlit "sender")key ->
Qz81.entry_call caller(edit_name balance)args body ls rt ->
body=sender_edit_body balance /\ FLOOKUP ls(strlit "addr")=Some(ValWord key).
Proof.
intros C -> S (vs & A & Look & Tick);rewrite C in Look.
pose proof(proj2(edits_bound balance))as Fn;unfold lookup_code in Look;rewrite Fn in Look.
destruct balance;cbn[edit_args extra.OPT_MMAP eval]in A;unfold has_word in S;rewrite S in A.
- destruct(FLOOKUP(locals caller)(strlit "bal"))as[v|]in A;[injection A as <-|discriminate A].
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look];split;[reflexivity|cbn[edit_params list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
- injection A as <-;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look];split;[reflexivity|cbn[edit_params list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.

Theorem ordinary_edits_regions (watch:state 64 HostMemory.HostMemory->Prop) input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage (regions:word 64->N->Prop):
let inv:=fun u:state 64 HostMemory.HostMemory=>ordinary_mark_layout bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\storage_root_cells tx storage u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start output_init out ->reached output_init out admission_binding price ->
reached admission_binding price second_account_tail s ->caller_path environment_mark environment_allocation e second_account_tail s ->
lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word s(strlit "sender")key ->w2n tx+72<=w2n storage ->
(forall b len,regions b len ->w2n bs<=w2n b) ->
(forall u v,memory v=memory u ->watch u ->watch v) ->
(forall balance u v r,reached admission_binding price(sender_edit_body balance)u ->
FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->has_word u(strlit "addr")key ->
inv u ->evaluate(sender_edit_body balance,u)=(Some(panSem.Return r),v) ->lower<=clock v ->w2n log+journal_bytes<=w2n bo ->
(forall b len a,regions b len ->contained_word b len a ->~(w2n log<=w2n a<w2n log+journal_bytes) ->memory v a=memory u a) ->watch u ->watch v) ->
(forall u v r,reached admission_binding price blob_price_body u ->evaluate(blob_price_body,u)=(Some(panSem.Return r),v) ->
(forall a,w2n bs<=w2n a ->memory v a=memory u a) ->watch u ->watch v) ->inv s ->watch s ->inv e /\watch e.
Proof.
intros inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above FloorR Wdata Wedit Wprice Init StartW.
set(pair:=fun u=>inv u /\watch u).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Price)as Rp.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Rp Site))as Ms.
destruct(before_mark_frame _ _ _ _ _ Path)as(last & Before & Last).
destruct(before_mark_clock _ _ _ _ _ Path)as(last' & Before' & Clock);rewrite Before in Before';injection Before' as <-.
destruct(price_journal_and_key start price lower bo M (declaration_base _ _ _ D) U P Rp
ltac:(pose proof(path_clock_bound _ _ _ _ Site);pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia) Bo)
as(scratch & actual & _ & _ & Names).
destruct(Names _ _ Site)as(Js & _);rewrite J in Js;injection Js as <-.
assert(Frame:forall u v,state_frame v=state_frame u ->pair u ->pair v).
{ intros u v Fr ((Lu & Cu & Eu) & Wu);split;[|exact(Wdata u v (f_equal(@memory _ _)Fr)Wu)]. split;[change(ordinary_mark_layout bs pl rows n bo arr tx log buf regions(state_frame v));rewrite Fr;exact Lu|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Fr Cu)|].
change(storage_root_cells tx storage(state_frame v));rewrite Fr;exact Eu. }
assert(Calls:lexical_frame_calls cut s pair allowed).
{ intros site u f args pc ls rt At Here NamesOk Call z val Exec AtU.
pose proof(lreach_reached _ _ _ _ At)as R;pose proof(enter_observed_call cut s site u _ args pc ls rt R Here Call)as CutVisit.
pose proof(before_mark_call_origins environment_mark second_account_tail s site u f args pc ls rt R Here Call)as Seen.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as Inner.
pose proof(path_mapped _ _ _ _ Ms Seen)as Me.
destruct(Frame (state_frame u) en eq_refl AtU)as((L & Scan & Empty) & Wu).
apply(Frame z (state_frame z) eq_refl).
pose proof(lreach_code _ _ _ _ (proj1 Ms) At)as Cu.
assert(Edit:forall balance,f=edit_name balance ->pair z).
{ intros balance ->;pose proof(allcalls_reach _ _ _ _ _ _ At Here)as Actual;rewrite(proj1(edits_bound balance))in Actual;destruct Actual as[Eq|[]].
assert(Addr:has_word u(strlit "sender")key)by(unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ (proj2 edits_checked) At);exact Sender).
destruct(sender_edit_entry balance u args pc ls rt key Cu (eq_sym Eq) Addr Call)as(-> & Name).
pose proof(reached_return_time _ _ _ _ CutVisit)as Time;rewrite Before,Exec in Time;cbn[snd]in Time.
destruct(ordinary_sender_edit_regions input ctxt s0 k out price en z lower balance val bs pl rows n bo arr tx log buf cell dir floor key storage regions
D U P Out Price Inner Bo (proj1(Names _ _ Inner)) ltac:(intros en1 nib At1 Nib NB b len O;specialize(FloorR b len O);lia) SB Bs Arr Floor Tx Cell Buf Code Fit Q Name L Scan Above Empty Exec ltac:(lia))
as((Lz & Cz & _ & _ & Sl & Root) & _ & JournalEnd & Words);split;[exact(conj Lz(conj Cz(conj Sl Root)))|exact(Wedit balance en z val Inner (proj1(Names _ _ Inner)) Name (conj L(conj Scan Empty)) Exec ltac:(lia) JournalEnd Words Wu)]. }
unfold allowed in NamesOk;apply Bool.orb_true_iff in NamesOk as[W|Read].
- apply Bool.orb_true_iff in W as[Either|Bl].
+ apply Bool.orb_true_iff in Either as[N|B];apply bool_decide_spec in N || apply bool_decide_spec in B;
[exact(Edit false N)|exact(Edit true B)].
+ apply bool_decide_spec in Bl;subst f;destruct Call as(vs & Args & Look & Tick).
assert(Fn:FLOOKUP guest_table(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(blob_price_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(ordinary_admission_price input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions
D Out (reached_trans _ _ _ _ _ _ Price Inner) ltac:(lia) L Scan Exec)as(Lz & Cz & High).
pose proof L as((h & _ & _ & H & _) & _).
split;[|exact(Wprice en z val Inner Exec High Wu)]. exact(conj Lz(conj Cz(storage_root_older bs pl rows n bo arr tx log buf storage regions en z h L H ltac:(lia) Above Empty (fun a Lo _=>High a Lo)))).
- destruct Call as(vs & Args & Look & Tick);rewrite Cu in Look;pose proof(arithmetic_reader_sound 8 f Read vs pc ls rt Look en z _ (proj1 Me) Exec)as Data.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
destruct(ordinary_lookup_data en z bs pl rows n bo arr tx log buf regions cell dir floor Me Data Dom Byte L Scan)as(Lz & Cz).
split;[|exact(Wdata en z (f_equal fst Data) Wu)]. split;[exact Lz|split;[exact Cz|]];unfold storage_root_cells,root_known_empty,gas_cell;rewrite(f_equal fst Data:memory z=memory en);exact Empty. }
apply(Frame (state_frame last)e(eq_sym Last)).
refine(checked_lexical_frame_control _ s pair (proj1 Ms) fee_primitive allowed Calls _ _ (proj1 edits_checked) s last _
(lr0 _ _)Before Logic.I (Frame s (state_frame s) eq_refl (conj Init StartW))).
intros p Sp;apply frame_at_lexical_site;exact(primitive_frame_control cut s pair p Sp).
Qed.
Theorem ordinary_edits_preserve_region input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage (regions:word 64->N->Prop):
let inv:=fun u:state 64 HostMemory.HostMemory=>ordinary_mark_layout bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\storage_root_cells tx storage u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start output_init out ->reached output_init out admission_binding price ->
reached admission_binding price second_account_tail s ->caller_path environment_mark environment_allocation e second_account_tail s ->
lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word s(strlit "sender")key ->w2n tx+72<=w2n storage ->
(forall b len,regions b len ->w2n bs<=w2n b) ->
inv s ->inv e /\
forall b len a,regions b len ->contained_word b len a ->w2n bo<=w2n a ->memory e a=memory s a.
Proof.
intros inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above High Init.
set(watch:=fun v:state 64 HostMemory.HostMemory=>forall b len a,regions b len ->contained_word b len a ->
w2n bo<=w2n a ->memory v a=memory s a).
apply(ordinary_edits_regions watch input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage regions
D U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above High).
- intros u v Eq W b len a Own A Lo;rewrite Eq;exact(W b len a Own A Lo).
- intros balance u v r R Jv Name I Run Time End Words W b len a Own A Lo.
rewrite(Words b len a Own A ltac:(lia));exact(W b len a Own A Lo).
- intros u v r R Run Words W b len a Own A Lo.
rewrite(Words a ltac:(lia));exact(W b len a Own A Lo).
- exact Init.
- intros b len a Own A Lo;reflexivity.
Qed.

Theorem ordinary_edits_observed (watch:state 64 HostMemory.HostMemory->Prop) input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
let inv:=fun u:state 64 HostMemory.HostMemory=>ordinary_mark_layout bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\storage_root_cells tx storage u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start output_init out ->reached output_init out admission_binding price ->
reached admission_binding price second_account_tail s ->caller_path environment_mark environment_allocation e second_account_tail s ->
lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word s(strlit "sender")key ->w2n tx+72<=w2n storage ->
(forall u v,memory v=memory u ->watch u ->watch v) ->
(forall balance u v r,reached admission_binding price(sender_edit_body balance)u ->
FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->has_word u(strlit "addr")key ->
inv u ->evaluate(sender_edit_body balance,u)=(Some(panSem.Return r),v) ->lower<=clock v ->watch u ->watch v) ->
(forall u v r,reached admission_binding price blob_price_body u ->evaluate(blob_price_body,u)=(Some(panSem.Return r),v) ->
watch u ->watch v) ->inv s ->watch s ->inv e /\watch e.
Proof.
intros regions inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above Wdata Wedit Wprice Init StartW.
apply(ordinary_edits_regions watch input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage regions
D U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above
ltac:(intros b len [[_ Hi]|[-> ->]];lia) Wdata).
- intros balance u v r R Jv Name I Run Time _ _;exact(Wedit balance u v r R Jv Name I Run Time).
- intros u v r R Run _;exact(Wprice u v r R Run).
- exact Init.
- exact StartW.
Qed.

Theorem ordinary_edits_to_environment input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
let inv:=fun u:state 64 HostMemory.HostMemory=>ordinary_mark_layout bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\storage_root_cells tx storage u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start output_init out ->reached output_init out admission_binding price ->
reached admission_binding price second_account_tail s ->caller_path environment_mark environment_allocation e second_account_tail s ->
lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word s(strlit "sender")key ->w2n tx+72<=w2n storage ->inv s ->inv e.
Proof.
intros regions inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above Init.
exact(proj1(ordinary_edits_observed (fun _=>True) input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage
D U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above
ltac:(auto) ltac:(auto) ltac:(auto) Init Logic.I)).
Qed.
End Qz2d83.

Module Qz2d84.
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
Import Qz1ddd.
Definition header_regions (extra:word 64->N->Prop) (pl bo b:word 64) (len:N):=
extra b len \/ (b=pl /\ len=64) \/ (b=bo /\ len=72).

Lemma ordinary_header_layout {F}(s:state 64 F)bs pl rows n bo arr tx log buf extra:
ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
ordinary_mark_layout bs pl rows n bo arr tx log buf (header_regions extra pl bo) s.
Proof.
intros(G & Ext & Apart);split;[exact G|split].
pose proof G as(h & _ & _ & Hp & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound).
- intros hp Ptr b len [I|[[-> ->]|[-> ->]]];[exact(Ext hp Ptr b len I)| |];
unfold heap_ptr_at in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-;apply Bound.
+ left;right;left;auto.
+ left;right;right;right;left;left;right;left;auto.
- intros h os fs H Bl Tr Gr item I b len c k [O|[[-> ->]|[-> ->]]] Seg.
+ exact(Apart h os fs H Bl Tr Gr item I b len c k O Seg).
+ exact(proj2(proj1 Gr item I)pl 64 c k (or_introl(or_intror(or_introl(conj eq_refl eq_refl)))) Seg).
+ apply(proj2(proj1 Gr item I)bo 72 c k);[left;right;right;right;left;left;right;left;auto|exact Seg].
Qed.

Theorem ordinary_account_header_cells input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop) nib addr rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start account s ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n bs<=w2n bo ->w2n bs<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
query_owned extra addr ->has_word s(strlit "addr")addr ->
evaluate(account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
(forall off,List.In off [48;56] ->gas_cell t pl off=gas_cell s pl off) /\
(forall off,List.In off [56;64] ->gas_cell t bo off=gas_cell s bo off).
Proof.
intros D start At Nib NB SB PB BO Floor EF Cell Buf Key U P L C (Fit & Cover) Name Run Cut.
pose proof(ordinary_header_layout s bs pl rows n bo arr tx log buf extra L)as Lh.
set(reg:=header_regions extra pl bo)in *.
assert(Q:query_owned reg addr).
{ split;[exact Fit|intros a A;destruct(Cover a A)as(b & len & R & W);exists b,len;exact(conj(or_introl R)W)]. }
assert(EFh:forall b len,reg b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b).
{ intros b len [R|[[-> ->]|[-> ->]]];[exact(EF b len R)|lia|lia]. }
destruct(ordinary_account_return input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor reg nib addr rv
D At Nib ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) EFh Cell Buf Key U P Lh C Q Name Run Cut)as(_ & _ & Words).
destruct Lh as((hp & os & fs & Hp & _) & Bound & _).
assert(Pl:reg pl 64)by(right;left;auto).
assert(Bo:reg bo 72)by(right;right;auto).
pose proof(Bound hp Hp pl 64 Pl)as Pfit;pose proof(Bound hp Hp bo 72 Bo)as Bfit.
split;intros off I;unfold gas_cell;[apply(Words pl 64 _ Pl)|apply(Words bo 72 _ Bo)];
cbn[List.In]in I;destruct I as[<-|[<-|[]]];unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz2d84.

Module Qz2d85.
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
Import Qz15c8 Qz1194 Qzab5 Qzbfc Qzddd Qz109b Qz3 Qz906 Qz1c6 Qz1c3 Qz64.
Import Qz2d84 Qz1ddf Qz2315 Qzd2a Qz625 Qz13a3 Qz17c Qz624 Qz450 Qz121e.
Theorem admission_get_code_header_cells {F}(s t:state 64 F)rv bs pl rows n bo arr tx log buf extra:
mapped s ->ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
extra(block_key_address bs)64 ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord(block_key_address bs)) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n(block_key_address bs) ->
w2n(block_key_address bs)+64<=w2n bo ->w2n(block_key_address bs)+64<=w2n tx ->
evaluate(function_body guestFn_get_code,s)=(Some(panSem.Return rv),t) ->
(forall off,List.In off [48;56] ->gas_cell t pl off=gas_cell s pl off) /\
(forall off,List.In off [56;64] ->gas_cell t bo off=gas_cell s bo off).
Proof.
intros M L Own Key PlFit KeyLow BoFit TxFit Run.
pose proof(ordinary_header_layout s bs pl rows n bo arr tx log buf extra L)as Lh.
set(reg:=header_regions extra pl bo)in *.
destruct(ordinary_code_lookup bs pl rows n bo arr tx log buf reg s t rv M Lh (or_introl Own) Key KeyLow TxFit Run)as(_ & Words).
destruct Lh as((hp & os & fs & Hp & _) & Bound & _).
assert(Pl:reg pl 64)by(right;left;auto).
assert(Bo:reg bo 72)by(right;right;auto).
pose proof(Bound hp Hp pl 64 Pl)as Pfit;pose proof(Bound hp Hp bo 72 Bo)as Bfit.
split;intros off I;unfold gas_cell;[apply(Words pl 64 _ Pl)|apply(Words bo 72 _ Bo)];
cbn[List.In]in I;destruct I as[<-|[<-|[]]];unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.

Theorem ordinary_blob_price_payload_words input ctxt s0 k m s t rv pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(transaction_after_fresh false)m ->
reached(transaction_after_fresh false)m blob_price_body s ->
digit_workspace_before start pl ->evaluate(blob_price_body,s)=(Some(panSem.Return rv),t) ->
forall a,w2n pl<=w2n a ->memory t a=memory s a.
Proof.
intros D start At Path Digit Run a A.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(ordinary_prefix_workspace_origin start m M (declaration_base _ _ _ D)(declared_workspace_zero _ _ D)At)
as(_ & ws & Hp & W).
assert(Name:FLOOKUP(globals s)workspace_key=Some(ValWord ws)).
{ rewrite(proj2(reached_keeps_key _ _ workspace_table_checked _ _ _ _ (path_code _ _ (proj1 M) _ _ At)
(eq_refl:keeps_key workspace_key post_workspace_function(transaction_after_fresh false)=true)Path));exact W. }
apply(blob_price_high_words start s t ws rv M (reached_trans _ _ _ _ _ _ At Path)Name Run a).
specialize(Digit ws Hp);lia.
Qed.
End Qz2d85.

Module Qz2d86.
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


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz2e9 Qz327.
Local Abbreviation mark:=(binding_name "sender").
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Import Qz1dea Qz1df4 Qz1ddf Qz4f5 Qzc7c Qz1454 Qz1010 Qz121e Qz64f Qz64e Qz105f Qzef Qz1c6 Qz1c3.
Import Qz1df5 Qz2d85 Qzd2a Qzcca Qz10aa Qz11e5 Qzdef.
Definition admission_header_words {F}(s t:state 64 F) pl bo:=
(forall off,List.In off [48;56] ->gas_cell t pl off=gas_cell s pl off) /\
(forall off,List.In off [56;64] ->gas_cell t bo off=gas_cell s bo off).
Lemma admission_header_words_trans {F}(s u v:state 64 F) pl bo:
admission_header_words s u pl bo ->admission_header_words u v pl bo ->admission_header_words s v pl bo.
Proof.
intros(P & B)(P' & B');split;intros off I;[exact(eq_trans(P' off I)(P off I))|exact(eq_trans(B' off I)(B off I))].
Qed.
Theorem ordinary_admission_suffix_cells input ctxt s0 k out m s t rv bs pl rows n bo arr tx log buf c dir floor key:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out checked_account_tail s ->
reached Qz1e.entry_call start(transaction_after_fresh false)m ->reached(transaction_after_fresh false)m checked_account_tail s ->
digit_workspace_before start pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bs<=floor ->w2n c+8<=w2n bs ->
w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n tx ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->evaluate(checked_account_tail,s)=(Some(panSem.Return rv),t) ->
admission_header_words s t pl bo.
Proof.
intros regions D start Out Site At Path Digit Pl BoOrder Floor Low Buf Key Order Tx L C Run.
set(watch:=fun v=>admission_header_words s v pl bo).
assert(Data:forall u v,memory v=memory u ->watch u ->watch v).
{ intros u v H (A & B);split;intros off I;unfold gas_cell;rewrite H;[exact(A off I)|exact(B off I)]. }
assert(Code:forall u v r,reached output_init out(function_body guestFn_get_code)u ->mapped u ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions u ->watch u ->
evaluate(function_body guestFn_get_code,u)=(Some(panSem.Return r),v) ->watch v).
{ intros u v r Visit Mu Lu Wu Cr.
destruct(output_storage_key_binding input ctxt s0 k out _ u D Out Visit)as(owner & Bs & Sk).
pose proof Lu as((_ & _ & _ & _ & _ & _ & _ & _ & B & _) & _);rewrite B in Bs;injection Bs as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out _ u _ _ D Out Visit B Sk)as Bound.
assert(Own:regions(block_key_address bs)64)by(left;split;[apply active_key_region|lia]).
apply(admission_header_words_trans s u v pl bo Wu).
exact(admission_get_code_header_cells u v r bs pl rows n bo arr tx log buf regions Mu Lu Own Sk Pl ltac:(lia) Key ltac:(lia) Cr). }
assert(Price:forall (u v:state 64 HostMemory.HostMemory) r,reached checked_account_tail s blob_price_body u ->
evaluate(blob_price_body,u)=(Some(panSem.Return r),v) ->ordinary_mark_layout bs pl rows n bo arr tx log buf regions u ->
(forall a,w2n bs<=w2n a ->memory v a=memory u a) ->watch u ->watch v).
{ intros u v r Visit Exec Lu High Wu;apply(admission_header_words_trans s u v pl bo Wu).
pose proof(ordinary_blob_price_payload_words input ctxt s0 k m u v r pl D At (reached_trans _ _ _ _ _ _ Path Visit) Digit Exec)as Keep.
split;intros off I;cbn[List.In]in I;destruct I as[<-|[<-|[]]];unfold gas_cell;apply Keep;
rewrite frame_slot_offset by(pose proof(w2n_lt arr);lia);lia. }
destruct(ordinary_admission_suffix_calls watch input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf c dir floor key
D Out Site Floor Low Buf ltac:(lia) Tx Data Code Price Run (conj L(conj C (conj (fun _ _=>eq_refl)(fun _ _=>eq_refl)))) )as(_ & _ & W).
exact W.
Qed.
End Qz2d86.

Module Qz2d87.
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
Import Qzcc9 Qz8e9 Qz8e8 Qzab6.
Import Qzd13 Qzd51 Qzd22 Qz1c3.
Import Qze2e Qz1631.
Theorem output_nibble_before_payload input ctxt s0 k out p u pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out p u ->
input_nibble_order start pl ->exists nib,FLOOKUP(globals u)nibble_key=Some(ValWord nib) /\w2n nib+64<=w2n pl.
Proof.
intros D start At Later Order;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct output_init_after_tail as(Closed & Good & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Good Bad At)as(q & st & K & Reach & Sub).
pose proof(reached_selected tail_marker _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_block_nibble input ctxt s0 k st D Reach)as(bs & nib & B & Nib & Fit).
pose proof(reached_trans _ _ _ _ _ _ Sub Later)as Full.
assert(Stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true)by(vm_compute;reflexivity).
exists nib;split.
- rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ (path_code _ _ C _ _ Reach) Stable Full));exact Nib.
- apply Order;exact(eq_trans(eq_sym(initialized_attempt_nibble_origin input ctxt s0 k st D Reach))Nib).
Qed.
End Qz2d87.

Module Qz2d88.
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


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz327.
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Import Qz1dea Qz1df4 Qz1ddf Qz4f5 Qzc7c Qz1454 Qz1010 Qz121e Qz64f Qz64e Qz105f Qzef Qz1c6 Qz1c3.
Import Qz1df5 Qz1de4 Qz784 Qze7.
Import Qz1df6 Qz1099.
Local Abbreviation mark:=(binding_name "acct").
Definition second_account_site:=match first_before mark environment_mark after_check with Some q=>q|None=>Skip end.
Import Qz1df9 Qz1df8 Qz1de1 Qz158.
Import Qz2d84 Qz2d86 Qz2d87 Qz1631.
Theorem ordinary_second_account_observed input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key storage:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start output_init out ->reached output_init out after_check p ->
caller_path environment_mark environment_allocation e after_check p ->lower<=clock e ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n arr ->w2n(block_key_address bs)+52<=w2n arr+128 ->
w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word p(strlit "sender")key ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->
w2n tx+72<=w2n storage ->storage_root_cells tx storage p ->
exists bound,reached after_check p second_account_tail bound /\
caller_path environment_mark environment_allocation e second_account_tail bound /\
has_word bound(strlit "sender")key /\ordinary_mark_layout bs pl rows n bo arr tx log buf regions bound /\
withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor /\storage_root_cells tx storage bound /\
(input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->
admission_header_words p bound pl bo).
Proof.
intros regions D start U P Out Site Path Cut SB Order Key Fl Tx Low Buf Fit Q Sender Layout Scan Above Empty.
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
destruct(ordinary_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D (reached_trans _ _ _ _ _ _ Out Here) Nib Nlo SB ltac:(lia) ltac:(lia) ltac:(intros b len [[_ Hi]|[-> ->]];lia)
Low Buf ltac:(lia) U P Ls Ce Q Name Run ltac:(lia))as(Lz & Cz & _).
assert(Ee:storage_root_cells tx storage en).
{ change(storage_root_cells tx storage s);unfold storage_root_cells,root_known_empty,gas_cell;rewrite(f_equal fst Data:memory s=memory p);exact Empty. }
pose proof(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key storage value
D (reached_trans _ _ _ _ _ _ Out Here) Nib Nlo SB ltac:(lia) ltac:(lia) ltac:(intros b len [[_ Hi]|[-> ->]];lia)
Low Buf ltac:(lia) U P Ls Ce Q Name Run ltac:(lia) ltac:(lia) Above Ee)as Ez.
split;[exact Lz|split;[exact(withdrawal_scan_catalog_frame z (set_var(strlit "acct")value(set_locals(locals s)z)) _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)|split;[exact Ez|]]].
intros Ord Sp Pl Bo.
destruct(output_nibble_before_payload input ctxt s0 k out _ en pl D Out Here Ord)as(nib2 & N2 & Nb).
rewrite Nib in N2;injection N2 as <-.
pose proof(ordinary_account_header_cells input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value D
(reached_trans _ _ _ _ _ _ Out Here) Nib Nb Sp ltac:(lia) Bo ltac:(lia)
ltac:(intros b len [[_ Hi]|[-> ->]];lia) Low Buf ltac:(lia) U P Ls Ce Q Name Run ltac:(lia))as Cells.
change(admission_header_words p z pl bo);apply(admission_header_words_trans p en z pl bo);[|exact Cells].
change(admission_header_words p s pl bo);split;intros off I;unfold gas_cell;rewrite(f_equal fst Data:memory s=memory p);reflexivity.
Qed.
End Qz2d88.

Module Qz2d89.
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

Import Qz114b Qz114a Qz1156 Qz1136 Qz107e Qz1157 Qz1194.

Import Qz1621 Qz1620 Qz1390 Qzc06.

Import Qz15c8 Qzdef Qz1148 Qz11e5 Qz115c Qz13bb Qzcde Qzaa1 Qz9d Qza9f Qz13a0.
Import panLang.
Import Qz3 Qz8c3 Qz8d5 Qz662.
Local Abbreviation body:=(function_body guestFn_get_code).

Import Qz1ddf Qz1de1 Qz1de0 Qz158.
Section CodeStorage.
Variable storage:word 64.
Context {F:Type}(bs pl rows n bo arr tx log buf:word 64)(extra:word 64->N->Prop).
Local Abbreviation layout:= (ordinary_mark_layout bs pl rows n bo arr tx log buf extra (F:=F)).
Local Abbreviation addr:=(block_key_address bs).
Lemma code_mark_storage (s t:state 64 F):
mapped s ->layout s ->extra addr 64 ->w2n addr+64<=w2n tx ->
has_word s(strlit "k")addr ->evaluate(mark_read_call 40 "k",s)=(None,t) ->
storage_root_cells tx storage s ->storage_root_cells tx storage t.
Proof.
intros M Layout Own Bound Addr Run (Sl & Rt).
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
assert(SlE:gas_cell en tx 32=Word storage)by(change(gas_cell(state_frame en)tx 32=Word storage);rewrite Entry;exact Sl).
destruct(ordinary_storage_root_set bs pl rows n bo arr tx log buf extra en fin false row (table_address item) addr (n2w 1) rv
Le Member Se Me T K V Fit Query Body storage SlE ltac:(discriminate))as(Sf & Root).
change(storage_root_cells tx storage(state_frame t));rewrite Exit;split;[exact Sf|].
change(gas_cell fin storage 56=Word(n2w 0));rewrite Root;change(gas_cell(state_frame en)storage 56=Word(n2w 0));rewrite Entry;exact Rt.
Qed.
Theorem code_lookup_storage (s t:state 64 F)rv:
mapped s ->layout s ->extra addr 64 ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord addr) ->
w2n bs+80<=w2n addr ->w2n addr+64<=w2n tx ->evaluate(body,s)=(Some(panSem.Return rv),t) ->
w2n tx+72<=w2n storage -> storage_root_cells tx storage s ->storage_root_cells tx storage t.
Proof.
intros M Layout Own Key Low Bound Run Above E.
destruct(get_code_storage_key_transition s t addr rv M Key ltac:(pose proof(w2n_lt tx);lia) Run)
as[(Data & Dom & Byte)|(u & mid & At & K & Gl & Dom & Byte & Around & Mark & Final & Df & Bf)].
- unfold storage_root_cells,root_known_empty,gas_cell;rewrite(f_equal fst Data:memory t=memory s);exact E.
- pose proof(ordinary_key_scratch_layout s u bs pl rows n bo arr tx log buf extra Layout Low Bound Gl Dom Byte Around)as Lu.
pose proof Layout as((hp & _ & _ & H & _) & _).
pose proof(storage_root_above bs pl rows n bo arr tx log buf storage extra s u hp (w2n tx) Layout H (N.le_refl _) Above E
(fun x Lo _=>Around x (or_intror (ltac:(lia):w2n addr+52<=w2n x))))as Eu.
pose proof(code_mark_storage u mid (path_mapped _ _ _ _ M At) Lu Own Bound K Mark Eu)as Em.
unfold storage_root_cells,root_known_empty,gas_cell;rewrite(f_equal fst Final:memory t=memory mid);exact Em.
Qed.
End CodeStorage.
End Qz2d89.

Module Qz2d8a.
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


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz2e9 Qz327.
Local Abbreviation mark:=(binding_name "sender").
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Local Abbreviation check := (function_body guestFn_check_transaction).
Local Abbreviation acct := (function_body guestFn_get_account).
Import Qz1dea Qz1df5 Qz1de1 Qz1df8 Qz2d89 Qzdef Qz11e5 Qz1ddf Qz1df4 Qz158 Qz10aa Qz1c3 Qz6ad Qzcca.
Local Example first_check_lookup:first_sender_account_site=
DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]checked_account_tail.
Proof. reflexivity. Qed.
Local Example first_check_prefix:
prefix_target(binding_name "acct")[strlit "sender"]check=Some first_sender_account_site /\
arithmetic_prefix(binding_name "acct")check=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem ordinary_check_storage input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf c dir floor key storage rv:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start output_init out ->reached output_init out check s ->
evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n arr ->w2n(block_key_address bs)+64<=w2n arr+128 ->
w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n buf+64<=w2n tx ->w2n c+8<=w2n bs ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word s(strlit "sender")key ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->
w2n tx+72<=w2n storage ->storage_root_cells tx storage s ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf c dir floor /\storage_root_cells tx storage t.
Proof.
intros regions D start U P Out Site Run Cut SB Order KeyFit Fl Tx Buf Low Fit Q Sender Layout Scan Above Empty.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct first_check_prefix as(Prefix & Pure).
destruct(checked_prefix_path _ _ _ _ Prefix check s s t rv (reached_root _ _) Run)
as(seen & done_ & Path & Seen & Slots & Sub).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Sub)as(t' & Run' & Fm);rewrite Run in Run';injection Run' as <-.
pose proof(arithmetic_prefix_data _ _ _ _ _ Path Pure (proj1 Ms))as Data.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Rs.
pose proof(path_mapped _ _ _ _ M Rs)as Mseen.
assert(Send:has_word seen(strlit "sender")key)by(unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact Sender).
destruct(sender_read_nibble_order input ctxt s0 k seen D Rs)as(bs' & nib & B & Nib & Nlo).
rewrite first_check_lookup in Sub,Seen.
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
assert(Ee:storage_root_cells tx storage en).
{ change(storage_root_cells tx storage seen);unfold storage_root_cells,root_known_empty,gas_cell;rewrite(f_equal fst Data:memory seen=memory s);exact Empty. }
pose proof(ordinary_account_storage input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key storage value
D (reached_trans _ _ _ _ _ _ At Enter) Nib Nlo SB ltac:(lia) ltac:(lia)
ltac:(intros b len [[_ Hi]|[-> ->]];lia) Low Buf ltac:(lia) U P Ls Ce Q Name Get ltac:(cbn in Time;lia)
ltac:(lia) Above Ee)as Em.
destruct(ordinary_account_return input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D (reached_trans _ _ _ _ _ _ At Enter) Nib Nlo SB ltac:(lia) ltac:(lia)
ltac:(intros b len [[_ Hi]|[-> ->]];lia) Low Buf ltac:(lia) U P Ls Ce Q Name Get ltac:(cbn in Time;lia))as(Lm & Cm & _).
assert(Cq:withdrawal_scan_catalog q bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame mid q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cm)).
assert(DataWatch:forall u v:state 64 HostMemory.HostMemory,memory v=memory u ->storage_root_cells tx storage u ->storage_root_cells tx storage v).
{ intros u v Mem E;unfold storage_root_cells,root_known_empty,gas_cell;rewrite Mem;exact E. }
assert(CodeWatch:forall u v r,reached output_init out(function_body guestFn_get_code)u ->mapped u ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions u ->storage_root_cells tx storage u ->
evaluate(function_body guestFn_get_code,u)=(Some(panSem.Return r),v) ->storage_root_cells tx storage v).
{ intros u v r Visit Mu Lu Eu CodeRun.
destruct(output_storage_key_binding input ctxt s0 k out _ u D Out Visit)as(block & Global & Key).
pose proof Lu as((_ & _ & _ & _ & _ & _ & _ & _ & BlockName & _) & _);rewrite BlockName in Global;injection Global as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out _ u _ _ D Out Visit BlockName Key)as Ord.
assert(Own:regions(block_key_address bs)64)by(left;split;[apply active_key_region|lia]).
exact(code_lookup_storage storage bs pl rows n bo arr tx log buf regions u v r Mu Lu Own
Key ltac:(lia) ltac:(lia) CodeRun Above Eu). }
assert(PriceWatch:forall u v:state 64 HostMemory.HostMemory,ordinary_mark_layout bs pl rows n bo arr tx log buf regions u ->
(forall a,w2n bs<=w2n a ->memory v a=memory u a) ->storage_root_cells tx storage u ->storage_root_cells tx storage v).
{ intros u v Lu High Eu;pose proof Lu as((h & _ & _ & H & _) & _).
exact(storage_root_older bs pl rows n bo arr tx log buf storage regions u v h Lu H ltac:(lia) Above Eu (fun a L _=>High a L)). }
destruct(ordinary_admission_suffix_observed (storage_root_cells tx storage) input ctxt s0 k out q last rv bs pl rows n bo arr tx log buf c dir floor key
D Out (reached_trans _ _ _ _ _ _ Site Next) ltac:(lia) Low Buf KeyFit Tx DataWatch CodeWatch PriceWatch Rest (conj Lm(conj Cq Em)))as(Lt & Ct & Et).
pose proof(eq_trans Fm Exit)as Frame.
split;[change(ordinary_mark_layout bs pl rows n bo arr tx log buf regions(state_frame t));rewrite Frame;exact Lt|].
split;[exact(withdrawal_scan_catalog_frame last t _ _ _ _ _ _ _ _ _ _ _ _ Frame Ct)|].
change(storage_root_cells tx storage(state_frame t));rewrite Frame;exact Et.
Qed.
End Qz2d8a.

Module Qz2d8b.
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


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz2e9 Qz327.
Local Abbreviation mark:=(binding_name "sender").
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Local Abbreviation check := (function_body guestFn_check_transaction).
Local Abbreviation acct := (function_body guestFn_get_account).
Import Qz1dea Qz1df5 Qz1de1 Qz1df8 Qz2d89 Qzdef Qz11e5 Qz1ddf Qz1df4 Qz158 Qz10aa Qz1c3 Qz6ad Qzcca.
Local Example first_check_lookup:first_sender_account_site=
DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]checked_account_tail.
Proof. reflexivity. Qed.
Local Example first_check_prefix:
prefix_target(binding_name "acct")[strlit "sender"]check=Some first_sender_account_site /\
arithmetic_prefix(binding_name "acct")check=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qz2d84 Qz2d86 Qz2d87 Qz1631 Qzd2a.
Theorem ordinary_check_header_cells input ctxt s0 k out m s t lower bs pl rows n bo arr tx log buf c dir floor key rv:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start output_init out ->reached output_init out check s ->
evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
reached Qz1e.entry_call start(transaction_after_fresh false)m ->reached(transaction_after_fresh false)m check s ->
digit_workspace_before start pl ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->
w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n(block_key_address bs)+64<=w2n bo ->w2n bo+88<=w2n arr ->
w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n buf+64<=w2n tx ->w2n c+8<=w2n bs ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word s(strlit "sender")key ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->
admission_header_words s t pl bo.
Proof.
intros regions D start U P Out Site Run Cut AtM FromM Digit NOrder Sponge Pl Bo KeyFit Order Fl Tx Buf Low Fit Q Sender Layout Scan.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct first_check_prefix as(Prefix & Pure).
destruct(checked_prefix_path _ _ _ _ Prefix check s s t rv (reached_root _ _) Run)
as(seen & done_ & Path & Seen & Slots & Sub).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Sub)as(t' & Run' & Fm);rewrite Run in Run';injection Run' as <-.
pose proof(arithmetic_prefix_data _ _ _ _ _ Path Pure (proj1 Ms))as Data.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Rs.
pose proof(path_mapped _ _ _ _ M Rs)as Mseen.
assert(Send:has_word seen(strlit "sender")key)by(unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact Sender).
destruct(output_nibble_before_payload input ctxt s0 k out _ seen pl D Out (reached_trans _ _ _ _ _ _ Site Seen) NOrder)as(nib & Nib & Nlo).
rewrite first_check_lookup in Sub,Seen.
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

assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame seen en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
pose proof(ordinary_account_header_cells input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D (reached_trans _ _ _ _ _ _ At Enter) Nib Nlo Sponge ltac:(lia) Bo ltac:(lia)
ltac:(intros b len [[_ Hi]|[-> ->]];lia) Low Buf ltac:(lia) U P Ls Ce Q Name Get ltac:(cbn in Time;lia))as Head.
destruct(ordinary_account_return input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D (reached_trans _ _ _ _ _ _ At Enter) Nib ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
ltac:(intros b len [[_ Hi]|[-> ->]];lia) Low Buf ltac:(lia) U P Ls Ce Q Name Get ltac:(cbn in Time;lia))as(Lm & Cm & _).
assert(Cq:withdrawal_scan_catalog q bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame mid q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cm)).
pose proof(ordinary_admission_suffix_cells input ctxt s0 k out m q last rv bs pl rows n bo arr tx log buf c dir floor key
D Out (reached_trans _ _ _ _ _ _ Site Next) AtM (reached_trans _ _ _ _ _ _ FromM Next) Digit Pl Bo ltac:(lia) Low Buf KeyFit Order Tx Lm Cq Rest)as Tail.
pose proof(eq_trans Fm Exit)as Frame.
change(admission_header_words s (state_frame t) pl bo);rewrite Frame.
apply(admission_header_words_trans s q last pl bo);[|exact Tail].
change(admission_header_words s mid pl bo).
apply(admission_header_words_trans s en mid pl bo);[|exact Head].
change(admission_header_words s seen pl bo);split;intros off I;unfold gas_cell;rewrite(f_equal fst Data:memory seen=memory s);reflexivity.
Qed.
End Qz2d8b.

Module Qz2d8c.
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


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz327.
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Import Qz1dea Qz1df4 Qz1ddf Qz4f5 Qzc7c Qz1454 Qz1010 Qz121e Qz64f Qz64e Qz105f Qzef Qz1c6 Qz1c3.
Import Qz1df5 Qz1de4 Qz784 Qze7.
Import Qz1df6.
Import Qz2310 Qz109e Qzdd1 Qz2311 Qz1099 Qzddd.
Import Qz1de1 Qz1df8 Qz2d7b.
Import Qz2d7c Qz2d81 Qz2325 Qzd52 Qz10aa Qz158.
Import Qz2d82 Qz2d84 Qz2d86 Qz2d87 Qz1631.
Theorem ordinary_sender_edit_header_cells input ctxt s0 k out price s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key storage:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start output_init out ->reached output_init out admission_binding price ->
reached admission_binding price(sender_edit_body balance)s ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word s(strlit "addr")key ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n tx+72<=w2n storage ->storage_root_cells tx storage s ->
evaluate(sender_edit_body balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
admission_header_words s t pl bo.
Proof.
intros regions D start U P Out Price Site Bo Journal NOrder Sp Pl Bs Arr Floor Tx Cell Buf Code Fit Q Addr Layout Scan Above Empty Run Cut.
pose proof(ordinary_header_layout s bs pl rows n bo arr tx log buf regions Layout)as Lh.
set(reg:=header_regions regions pl bo)in *.
assert(Qh:query_owned reg key).
{ destruct Q as(F & Cover);split;[exact F|intros a W;destruct(Cover a W)as(b & len & R & In);exists b,len;exact(conj(or_introl R)In)]. }
assert(EF:forall en nib,reached output_init out(function_body guestFn_get_account)en ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
forall b len,reg b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b).
{ intros en nib At Nib NB b len R;destruct(output_nibble_before_payload input ctxt s0 k out _ en pl D Out At NOrder)as(other & Name & Bound).
rewrite Nib in Name;injection Name as <-. destruct R as[[[_ Hi]|[-> ->]]|[[-> ->]|[-> ->]]];lia. }
destruct(ordinary_sender_edit_regions input ctxt s0 k out price s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key storage reg
D U P Out Price Site Bo Journal EF ltac:(lia) Bs Arr Floor Tx Cell Buf Code Fit Qh Addr Lh Scan Above Empty Run Cut)
as(_ & LogStart & LogEnd & W).
destruct Lh as((hp & os & fs & Hp & _) & Bound & _).
assert(Preg:reg pl 64)by(right;left;auto).
assert(Breg:reg bo 72)by(right;right;auto).
pose proof(Bound hp Hp pl 64 Preg)as Pfit;pose proof(Bound hp Hp bo 72 Breg)as Bfit.
split;intros off I;unfold gas_cell;[apply(W pl 64 _ Preg)|apply(W bo 72 _ Breg)];
cbn[List.In]in I;destruct I as[<-|[<-|[]]];unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz2d8c.

Module Qz2d8d.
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
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz327.
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Import Qz1dea Qz1ddf Qz4f5 Qzc7c Qz1454 Qz1010 Qz121e Qz64f Qz64e Qz105f Qzef Qz1c6 Qz1c3.
Import Qz1df5 Qz1de4 Qz784 Qze7.
Import Qz1df6.
Import Qz109e Qzdd1 Qz2311 Qz1099 Qzddd.
Import Qz1df8 Qz2d7b.
Import Qz2d7c Qz2d81 Qz2325 Qzd52 Qz10aa Qz158.
Import Qz2d82 Qz1df9 Qz1649 Qz1061 Qz101e Qzc14 Qz1de1 Qz1df4 Qz2310.
Local Abbreviation cut := (before_mark environment_mark second_account_tail).
Import Qz2d83 Qz2d8c Qz2d86 Qz2d85 Qzd2a Qz1631.
Theorem ordinary_edits_header_cells input ctxt s0 k out m price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
let inv:=fun u:state 64 HostMemory.HostMemory=>ordinary_mark_layout bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\storage_root_cells tx storage u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start output_init out ->reached output_init out admission_binding price ->
reached admission_binding price second_account_tail s ->caller_path environment_mark environment_allocation e second_account_tail s ->
lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached Qz1e.entry_call start(transaction_after_fresh false)m ->reached(transaction_after_fresh false)m admission_binding price ->
digit_workspace_before start pl ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word s(strlit "sender")key ->w2n tx+72<=w2n storage ->inv s ->admission_header_words s e pl bo.
Proof.
intros regions inv D start U P Out Price Site Path Cut Bo J AtM FromM Digit Ord Sp Pl Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above Init.
set(watch:=fun v=>admission_header_words s v pl bo).
assert(Data:forall u v,memory v=memory u ->watch u ->watch v).
{ intros u v H (A & B);split;intros off I;unfold gas_cell;rewrite H;[exact(A off I)|exact(B off I)]. }
assert(Edit:forall balance u v r,reached admission_binding price(sender_edit_body balance)u ->
FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->has_word u(strlit "addr")key ->
inv u ->evaluate(sender_edit_body balance,u)=(Some(panSem.Return r),v) ->lower<=clock v ->watch u ->watch v).
{ intros balance u v r R Journal Name (L & Scan & Empty) Exec Time W.
apply(admission_header_words_trans s u v pl bo W).
exact(ordinary_sender_edit_header_cells input ctxt s0 k out price u v lower balance r bs pl rows n bo arr tx log buf cell dir floor key storage
D U P Out Price R Bo Journal Ord Sp Pl Bs Arr Floor Tx Cell Buf Code Fit Q Name L Scan Above Empty Exec Time). }
assert(Blob:forall u v r,reached admission_binding price blob_price_body u ->evaluate(blob_price_body,u)=(Some(panSem.Return r),v) ->
watch u ->watch v).
{ intros u v r R Exec W;apply(admission_header_words_trans s u v pl bo W).
pose proof(ordinary_blob_price_payload_words input ctxt s0 k m u v r pl D AtM (reached_trans _ _ _ _ _ _ FromM R) Digit Exec)as Keep.
destruct Init as(((hp & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bnd) & _) & _).
pose proof(Bnd bo 72 ltac:(left;right;right;right;left;left;right;left;auto))as Bound.
split;intros off I;cbn[List.In]in I;destruct I as[<-|[<-|[]]];unfold gas_cell;apply Keep;
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
exact(proj2(ordinary_edits_observed watch input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage
D U P Out Price Site Path Cut Bo J ltac:(lia) Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above Data Edit Blob Init
(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))).
Qed.
End Qz2d8d.

Module Qz2d8e.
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


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz2e9 Qz327.
Local Abbreviation mark:=(binding_name "sender").
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Import Qz1dea Qz1df4 Qz1ddf Qz4f5 Qzc7c Qz1454 Qz1010 Qz121e Qz64f Qz64e Qz105f Qzef Qz1c6 Qz1c3.
Import Qz1df5 Qz1de4 Qz784 Qze7.
Local Abbreviation check := (function_body guestFn_check_transaction).
Import Qz1df6 Qz2d83 Qz2d88 Qz2d8a Qz1de1 Qz2325.
Import Qz2d86 Qz2d8b Qz2d8d Qz1631 Qzd2a.
Theorem ordinary_price_environment_observed input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key storage:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
let inv:=fun u:state 64 HostMemory.HostMemory=>ordinary_mark_layout bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf c dir floor /\storage_root_cells tx storage u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start output_init out ->reached output_init out admission_binding p ->
caller_path environment_mark environment_allocation e admission_binding p ->lower<=clock e ->
FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals p)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word p(strlit "sender")key ->w2n tx+72<=w2n storage ->inv p ->inv e /\
(forall m,reached Qz1e.entry_call start(transaction_after_fresh false)m ->reached(transaction_after_fresh false)m admission_binding p ->
digit_workspace_before start pl ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n(block_key_address bs)+64<=w2n bo ->w2n bo+88<=w2n arr ->admission_header_words p e pl bo).
Proof.
intros regions inv D start U P Out Site Path Cut Bo J SB Bs Arr Floor Tx Low Buf Code Fit Q Sender Above (Lp & Cp & Ep).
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
destruct(ordinary_check_storage input ctxt s0 k out en z lower bs pl rows n bo arr tx log buf c dir floor key storage value
D U P Out Here Run ltac:(lia) SB ltac:(lia) Code Floor Tx Buf Low Fit Q Se Lp Ce Above Ep)as(Lz & Cz & Ez).
set(bound:=set_var(strlit "price")value(set_locals(locals p)z))in *.
assert(Re:reached admission_binding p after_check bound)
by(eapply reached_child;[apply reached_root|exact Edge]).
assert(Cb:withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame z bound _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)).
assert(Sb:has_word bound(strlit "sender")key)by(unfold bound,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender).
destruct(ordinary_second_account_observed input ctxt s0 k out bound e lower bs pl rows n bo arr tx log buf c dir floor key storage
D U P Out (reached_trans _ _ _ _ _ _ Site Re) Tail Cut SB ltac:(lia) ltac:(lia) Floor Tx Low Buf Fit Q Sb Lz Cb Above Ez)
as(q & Seen & Way & Send & Lq & Cq & Eq & QWords).
pose proof(reached_trans _ _ _ _ _ _ Re Seen)as Second.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(price_journal_and_key start p lower bo M (declaration_base _ _ _ D) U P (reached_trans _ _ _ _ _ _ Out Site)
ltac:(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia) Bo)
as(scratch & actual & _ & _ & Names).
destruct(Names _ _ (reached_root admission_binding p))as(Jp & _);rewrite J in Jp;injection Jp as <-.
split.
- exact(ordinary_edits_to_environment input ctxt s0 k out p q e lower bs pl rows n bo arr tx log buf c dir floor key storage
D U P Out Site Second Way Cut Bo (proj1(Names _ _ Second)) SB Bs Arr Floor Tx Low Buf ltac:(lia) Fit Q Send Above (conj Lq(conj Cq Eq))).
- intros m Rm From Digit Nb Sp Pl Kfit Gap.
assert(AtEn:reached admission_binding p check en)
by(eapply reached_child;[apply reached_root|eapply bound_run with(rt:=rt);exists vs;exact(conj Args(conj Look Tick))]).
pose proof(ordinary_check_header_cells input ctxt s0 k out m en z lower bs pl rows n bo arr tx log buf c dir floor key value
D U P Out Here Run ltac:(lia) Rm (reached_trans _ _ _ _ _ _ From AtEn) Digit Nb Sp Pl Bs Kfit Gap Floor Tx Buf Low Fit Q Se Lp Ce)as Checked.
apply(admission_header_words_trans p q e pl bo).
+ apply(admission_header_words_trans p bound q pl bo);[exact Checked|exact(QWords Nb Sp Pl Bs)].
+ exact(ordinary_edits_header_cells input ctxt s0 k out m p q e lower bs pl rows n bo arr tx log buf c dir floor key storage
D U P Out Site Second Way Cut Bo (proj1(Names _ _ Second)) Rm From Digit Nb Sp Pl Bs Arr Floor Tx Low Buf ltac:(lia) Fit Q Send Above
(conj Lq(conj Cq Eq))).
Qed.
End Qz2d8e.

Module Qz2d8f.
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


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz2e9 Qz327.
Local Abbreviation mark:=(binding_name "sender").
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de3 Qzd6b Qz8cb Qz158 Qz8c7.
Theorem ordinary_sender_allocation_storage {F}(start first pre m alloc:state 64 F)lower bs pl rows n bo arr cells tx log buf c dir floor:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->reached Qz1e.entry_call start(transaction_after_fresh false)m ->
caller_path mark sender_allocation alloc(transaction_after_fresh false)m ->lower<=clock m ->
mapped first ->encoded_descriptor_seed start first bo arr ->transaction_request_invariant bo arr pl rows n bs cells m ->
w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor ->w2n bs+80<=w2n bo ->
gas_cell m bo 24=gas_cell first bo 24 ->
(forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
reached Qz1e.entry_call start Qz8c7.fresh_tx_call pre ->
evaluate(Qz8c7.fresh_tx_call,pre)=(None,m) ->
active_block_transaction_tables alloc bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf c dir floor /\
exists storage,gas_cell alloc tx 32=Word storage /\ root_known_empty alloc storage /\
w2n tx+72<=w2n storage /\ forall hp,heap_ptr_at m hp ->w2n storage+88<=w2n hp.
Proof.
intros M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap Site Fresh.
destruct(ordinary_sender_allocation_witness start first m alloc lower bs pl rows n bo arr cells tx log buf c dir floor
M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap)as(G & C & Words).
split;[exact G|split;[exact C|]].
destruct(fresh_record_geometry start pre m M B Site Fresh)as(base & h & Low & Step & Ts & Hp & Al & Size & Tables).
pose proof Group as(_ & _ & _ & _ & _ & _ & _ & _ & _ & T & _);rewrite T in Ts;injection Ts as <-.
set(row:=Build_record_table 32 20 24 8).
assert(I:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(ordered_row_member _ _ _ _ _ row I Tables)as(storage & stop & After & ((_ & Sl) & Room & ks & ns & ord & half & Layout & Head & Root & Rest) & End).
rewrite Step in After. exists storage;unfold root_known_empty,gas_cell.
split;[rewrite(Words h _ Hp);[exact Sl|rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia]|].
split;[rewrite(Words h _ Hp);[exact Root|rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia]|].
split;[exact After|intros hp H;unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-;lia].
Qed.
End Qz2d8f.

Module Qz2d90.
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


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz2e9 Qz327.
Local Abbreviation mark:=(binding_name "sender").
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Local Abbreviation price := (binding_name "price").
Local Definition validation (f:funname) := bool_decide(f=strlit "validate_transaction").
Import Qz1de5 Qz2d8f Qzd6b Qz158 Qz8c7.
Theorem ordinary_admission_storage input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start(transaction_after_fresh false)m ->lower<=clock p ->
caller_path price admission_binding p(transaction_after_fresh false)m ->
mapped first ->encoded_descriptor_seed start first bo arr ->transaction_request_invariant bo arr pl rows n bs cells m ->
w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor ->w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->
gas_cell m bo 24=gas_cell first bo 24 ->
(forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
reached Qz1e.entry_call start Qz8c7.fresh_tx_call pre ->
evaluate(Qz8c7.fresh_tx_call,pre)=(None,m) ->
exists key storage,let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
has_word p(strlit "sender")key /\w2n bs+80<=w2n key /\query_owned regions key /\
ordinary_mark_layout bs pl rows n bo arr tx log buf regions p /\
withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor /\
gas_cell p tx 32=Word storage /\root_known_empty p storage /\w2n tx+72<=w2n storage.
Proof.
intros D start U P At Cut Path Mf Seed Im Fl Buf Tx Group Scan SB BO Ptr Gap Site Fresh.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(ordinary_admission_route input ctxt s0 k m p lower D U P At Cut Path)as(alloc & key & Head & Hp & Sender & Transfer).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path))as Time.
destruct(ordinary_sender_allocation_storage start first pre m alloc lower bs pl rows n bo arr cells tx log buf c dir floor
M (declaration_base _ _ _ D) U P At Head ltac:(lia) Mf Seed Im Fl Buf Tx Group Scan BO Ptr Gap Site Fresh)
as(G & C & storage & Sl & Rt & Order & _).
assert(Below:w2n bs<=w2n arr)by(destruct Im as((h & sk & hdr & tab & _ & _ & _ & Ord & _) & _);lia).
destruct(Transfer bs pl rows n bo arr tx log buf c dir floor SB ltac:(lia) G C)as(Fit & Q & L & Sc & Words).
destruct G as(h & os & fs & H & Al & Limit & BsFit & TxFit & Bs & Ts & Bl & Tr & Uq & Gr & B).
unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(row_binding_member _ _ _ _ _ Tr InPeer)as(xs & q & ys & Eq & (_ & Field) & _).
change(gas_cell alloc tx 32=Word(table_address q))in Field;rewrite Sl in Field;injection Field as Addr.
assert(I:List.In q(os++fs))by(apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(instance_span alloc key q (table_address q) 88 (proj1(proj1 Gr q I)) ltac:(left;auto))as(_ & Bound).
rewrite <-Addr in Bound.
exists key,storage;cbv zeta;refine(conj Sender(conj Fit(conj Q(conj L(conj Sc(conj _ (conj _ Order))))))).
- unfold gas_cell;rewrite Words;[exact Sl|rewrite frame_slot_offset by(pose proof(w2n_lt key);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt key);lia);lia].
- unfold root_known_empty,gas_cell;rewrite Words;[exact Rt|rewrite frame_slot_offset by(pose proof(w2n_lt key);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt key);lia);lia].
Qed.
End Qz2d90.

Module Qz2d91.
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


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz327.
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Import Qz1dea Qz1df4 Qz1ddf Qz4f5 Qzc7c Qz1454 Qz1010 Qz121e Qz64f Qz64e Qz105f Qzef Qz1c6 Qz1c3.
Import Qz1df5 Qz784 Qze7.
Import Qz1df6 Qz1099.
Import Qz1df9 Qzfda Qz876 Qz32a Qz318 Qz1197 Qz1652 Qz1393 Qzf7.
Import Qz2d7a Qz2d8e Qz2d90 Qz1de1 Qz17c Qzd54 Qz6ad Qz8c7 Qz13a3 Qz161d Qz1de4 Qz1626 Qz1615.
Import Qz2d86 Qz2316 Qz1631 Qzd2a Qz11e5 Qzcca Qz2325.
Lemma ordinary_request_same_headers {F}(s t:state 64 F)bs pl rows n bo arr cells c:
transaction_request_invariant bo arr pl rows n bs cells s ->transaction_request_invariant bo arr pl rows n bs cells t ->
cells c ->admission_header_words s t pl bo.
Proof.
intros ((h & sk & block & tab & _ & _ & _ & _ & (_ & _ & _ & Fields) & _) & Cats)
((h' & sk' & block' & tab' & _ & _ & _ & _ & (_ & _ & _ & Fields') & _) & Cats') I.
destruct(Cats c I)as((_ & _ & _ & _ & _ & H48 & H56) & _).
destruct(Cats' c I)as((_ & _ & _ & _ & _ & H48' & H56') & _).
split;intros off E;cbn[List.In]in E;destruct E as[<-|[<-|[]]].
- exact(eq_trans H48'(eq_sym H48)).
- exact(eq_trans H56'(eq_sym H56)).
- exact(eq_trans(proj2(proj2(Fields' 56 arr(or_introl eq_refl))))(eq_sym(proj2(proj2(Fields 56 arr(or_introl eq_refl)))))).
- exact(eq_trans(proj2(proj2(Fields' 64 (n2w 0)(or_intror(or_introl eq_refl)))))(eq_sym(proj2(proj2(Fields 64 (n2w 0)(or_intror(or_introl eq_refl))))))).
Qed.

Import Qzb04.
Local Example admission_sender_local:spine_slot environment_mark(strlit "sender")admission_binding=true.
Proof. vm_compute;reflexivity. Qed.
End Qz2d91.

Module Qz2d92.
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


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz327.
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Import Qz1dea Qz1df4 Qz1ddf Qz4f5 Qzc7c Qz1454 Qz1010 Qz121e Qz64f Qz64e Qz105f Qzef Qz1c6 Qz1c3.
Import Qz1df5 Qz784 Qze7.
Import Qz1df6 Qz1099.
Import Qz1df9 Qzfda Qz876 Qz32a Qz318 Qz1197 Qz1652 Qz1393 Qzf7.
Import Qz2d7a Qz2d8e Qz2d90 Qz1de1 Qz17c Qzd54 Qz6ad Qz8c7 Qz13a3 Qz161d Qz1de4 Qz1626 Qz1615.
Import Qz140d Qz140c Qzd1f Qz3ab Qzd57 Qzcca Qz6ac Qzd52 Qz1051 Qzd4f Qz184 Qz13ac.
Theorem ordinary_catalog_from_environment_cells {F}(pre e:state 64 F) p bs pl rows n bo arr tx log buf c dir floor:
mapped pre ->reached tx_body pre p e ->installed_key_address e ->
request_output_state pre bo arr(n2w 0) ->prior_withdrawal_catalog pre bo arr pl rows n bs c ->
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) ->
aligned 3 buf ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->
active_block_transaction_tables e bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog e bs pl rows n bo arr tx log buf c dir floor ->
(forall off,List.In off [48;56] ->gas_cell e pl off=gas_cell pre pl off) ->
(forall off,List.In off [56;64] ->gas_cell e bo off=gas_cell pre bo off) ->
request_output_state e bo arr(n2w 0) /\prior_withdrawal_catalog e bo arr pl rows n bs c.
Proof.
intros M Path (owner & Owner & Key) Out (Payload & (idx & Journal) & Ix & h0 & d0 & parts & records & zones & buf0 & floor0 &
_ & _ & _ & _ & _ & KeyEnd & _) J Buf Al Lo Hi Floor Group Scan PlCells BoCells.
destruct Payload as(B0 & PlLow & PlHigh & RowsLow & RowsHigh & P48 & P56).
pose proof Group as(h & os & fs & Hp & _ & Limit & _ & TxFit & Bs & _);rewrite Bs in Owner;injection Owner as <-.
destruct Journal as(hp & sk & actual & block & old & _ & K0 & J0 & Cap0 & Low & Before & End & Gap & _ & Bl).
rewrite J in J0;injection J0 as <-.
destruct Bl as(Bb & _ & Sponge & _ & _ & Sep & _);rewrite B0 in Bb;injection Bb as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & _ & SkClosed & _).
assert(Ksame:FLOOKUP(globals e)sk_key=FLOOKUP(globals pre)sk_key)
by(exact(proj2(reached_keeps_key _ _ SkClosed _ _ _ _ (proj1 M)(eq_refl:keeps_key sk_key after_init_name tx_body=true)Path))).
rewrite Key,K0 in Ksame;injection Ksame as <-.
destruct journal_globals_fixed as((_ & Jclosed) & (_ & Cclosed)).
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))
by(rewrite(proj2(reached_keeps_key _ _ Jclosed _ _ _ _ (proj1 M)(eq_refl:keeps_key(strlit "journal")after_init_name tx_body=true)Path));exact J).
assert(Ce:FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite(proj2(reached_keeps_key _ _ Cclosed _ _ _ _ (proj1 M)(eq_refl:keeps_key(strlit "journal_cap")after_init_name tx_body=true)Path));exact Cap0).
assert(Be:FLOOKUP(globals e)(strlit "bal_key_buf")=Some(ValWord buf))
by(change(FLOOKUP(globals e)builder_key=Some(ValWord buf));rewrite(proj2(reached_keeps_key _ _ (proj1 builder_key_checks) _ _ _ _ (proj1 M)(eq_refl:keeps_key builder_key after_builder_name tx_body=true)Path));exact Buf).
destruct Out as(_hp & _sk & _block & _tab & _ & _ & _ & _ & (Bo & BoFit & _ & Fields) & _).
assert(Fe:output_fields e bo(w2n arr+128)[(56,arr);(64,n2w 0)]).
{ split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ (proj1 M)(eq_refl:keeps_key(strlit "bo")outside_block_callers tx_body=true)Path));exact Bo|].
split;[exact BoFit|split;[exists h;exact(conj Hp(conj (ltac:(lia):w2n arr+128<=w2n h) Limit))|]].
intros off v I;destruct(Fields off v I)as(Small & Dom & Sl);split;[exact Small|split].
- rewrite(proj2(path_mapped _ _ _ _ M Path)),<-(proj2 M);exact Dom.
- rewrite BoCells;[exact Sl|destruct I as[E|[E|[]]];injection E as <- <-;cbn[List.In];tauto]. }
destruct(active_group_journal_read_layout e bs pl rows n bo arr tx log buf h Group Hp Sponge Sep)as(tab & R).
assert(JournalE:journal_output_state e bo arr(n2w 0)).
{ exists h,(block_key_address bs),log,bs,tab;exact(conj Hp(conj Key(conj Je(conj Ce(conj Low(conj Before(conj End(conj Gap(conj Fe R))))))))). }
split;[exact(journal_output_forget _ _ _ _ JournalE)|].
unshelve refine(scan_recovers_prior_withdrawal_catalog e bs pl rows n bo arr tx log buf c dir floor Group Scan _ (ex_intro _ _ JournalE)
Je Be Al Lo Hi Floor KeyEnd).
exact(conj Bs(conj PlLow(conj PlHigh(conj RowsLow(conj RowsHigh(conj (eq_trans(PlCells 48 (or_introl eq_refl)) P48)
(eq_trans(PlCells 56 (or_intror(or_introl eq_refl))) P56))))))).
Qed.
End Qz2d92.

Module Qz2d93.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e Qz81 Qz5 Qz3 Qz1 Qz18 Qz2ac Qze3 Qz450 Qz23 Qz44a Qze1 Qz5d5 Qzc14 Qz31b Qz173 Qzcc3 Qz1c2 Qzd1d Qzd1b Qz8c7 Qz1393 Qz1611 Qz1613 Qzd50 Qzd4 Qz159 Qz4f Qz8f5 Qz318.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=prior_withdrawal_catalog.
Local Abbreviation heap_bound s:=(forall hp,heap_ptr_at s hp ->w2n hp<=w2n heap_limit).

Import Qz383 Qz54 Qz1392 Qz1614 Qz109c.
Import Qz13a3 Qz1615 Qzd68 Qzd64 Qz8b7 Qz118b Qze0 Qz175 Qzf7 Qz679 Qz67 Qz174 Qze7 Qz382 Qz1c6 Qz8b8 Qz5ff.
Import Qz1626 Qzd7f Qz2e9 Qzfc Qz5fa.
Import Qz164a Qz161d Qz784 Qz1623.
Section EnvironmentStage.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs cells).


End EnvironmentStage.
End Qz2d93.

Module Qz2d94.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz111f Qz107e Qz114b Qz114a Qz1180 Qz1390 Qz1391 Qz10e3 Qzd57 Qzc65 Qzc70 Qz383 Qz81 Qz159 Qz4a Qz450 Qz31b Qz5d5 Qz54 Qz8de Qz51 Qz44f Qz18 Qz1e Qz5 Qz3 Qze1 Qz2ac Qz5f7 Qz4f Qz63 Qze78 Qz17c Qz6ac Qzd1f Qz3ab Qzce2 Qzc01 Qzcd7.
Open Scope N_scope.

Import Qz670 Qz8c Qzd4 Qz1393 Qz15ef Qz15f0.

Import Qz15f1 Qze6 Qzfed Qz1615 Qz1617 Qzfe6 Qz615.

Import Qz1619 Qzce2 Qzc01 Qzd50.
Import Qz1618 Qzc09 Qzc06 Qzc08 Qz10e1 Qz10e0 Qzd5d Qzd63 Qz6a5 Qzc0c Qz6aa Qz116d Qz107e.
Import Qz161a Qzd60 Qz10e4 Qzed2 Qz1180.
Import Qz1643 Qz161b.
Import Qz1651 Qz10e3 Qz1390 Qz6a6.
Import Qz1744 Qz140c.
Theorem catalog_table_header_floor {F}(s:state 64 F)bs pl rows n bo arr c:
prior_withdrawal_catalog s bo arr pl rows n bs c ->block_header_floor s bs (w2n bs+80).
Proof.
intros(_ & _ & (hp & log & buf & items & idx & _ & _ & _ & _ & _ & _ & Repr & Gr & _) & _) row tab I Slot.
destruct(find_represented_catalog_row s bs _ _ row Repr I)as(item & Member & (_ & Eq) & _).
rewrite Slot in Eq;injection Eq as ->.
destruct(proj1 Gr item Member)as((Base & _) & Apart).
assert(Sep:segment_apart(n2w 88)(w2n bs+80-88)(table_address item)88).
{ apply Apart;[unfold buffer_block_regions,withdrawal_block_regions;do 5 right;auto|left;auto]. }
unfold segment_apart in Sep;change(w2n(n2w 88:word 64))with 88 in Sep;unfold sourceBase in Base;lia.
Qed.
End Qz2d94.

Module Qz2d95.
Import Base Classical.
Import List.
Import ListNotations.
Import words.
Import panSem.
Import Qz1393 Qz6aa Qz1e07 Qz176f Qz2d94 Qz1744 Qz1767 Qz15f0 Qz10e4 Qzc08 Qzc09 Qzc0c Qzd5b Qz10e0 Qz8de Qz1615 Qz1620 Qz670 Qz159 Qz81 Qz4f Qz44f.
Open Scope N_scope.

Theorem warming_block_rows {F}(e site:state 64 F)bs pl rows n bo arr ws prop:
prior_withdrawal_catalog e bo arr pl rows n bs ws ->w2n sponge_frontier<=w2n bs ->
warming_state_frame e site ->
(forall h a,heap_ptr_at e h ->w2n sponge_frontier<=w2n a ->w2n a+8<=w2n h ->memory site a=memory e a) ->
represented_rows e bs prop ->represented_rows site bs prop.
Proof.
intros Cat Low ((hp & top & He & Ht & Cap) & Reach & Dom & Byte & Globals) Words Sep.
pose proof(catalog_table_header_floor e bs pl rows n bo arr ws Cat)as Floor.
destruct Cat as(_ & _ & (h & log & buf & items & r & Ptr & _ & _ & _ & _ & _ & Bind & Group & _ & Bounds & _) & _).
unfold heap_ptr_at in Ptr,He;rewrite He in Ptr;injection Ptr as <-.
pose proof(Bounds bs 80 (or_introl(conj eq_refl eq_refl)))as HB.
assert(Bt:List.Forall2(represents_block_row site bs)(block_rows++[account_index_table])items).
{ refine(ProofBatch0070.Qz15f0.append_block_slots e site bs hp items ltac:(lia) Dom _ Bind).
intros a [Lo Hi];apply(Words hp a He);lia. }
assert(G:instance_group site hp(buffer_block_regions bs pl rows n log bo arr buf)items).
{ apply(group_data_frame e site hp hp _ items Group (N.le_refl _) Dom Byte).
intros item b len a I Seg [Left Right].
pose proof(instance_span e hp item b len (proj1(proj1 Group item I)) Seg)as Span.
pose proof(bound_row_header e bs _ _ _ Bind Floor item I)as TableFloor.
apply(Words hp a He);lia. }
intros last xs Slots Ready.
assert(E:xs=items)by(exact(bound_instance_list_unique site last hp bs _ xs items Slots Bt Ready (fun q I=>proj1(proj1 G q I)))).
subst xs;exact(Sep hp items Bind (fun q I=>proj1(proj1 Group q I))).
Qed.
End Qz2d95.

Module Qz2d96.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qz19d0 Qzd64 Qz1620 Qz1621 Qzd66 Qzd65 Qz670 Qzc08 Qzd5d Qz8c5 Qzc0c Qz8b7 Qzd62 Qzd5e Qz159 Qzc09 Qz114c Qzddb Qzd5b Qz4a Qz6aa Qz4f Qz6a5.
Open Scope N_scope.

Import Qz15c7 Qz10e4 Qz8f2 Qz1769 Qzc06 Qz675 Qz19d1.
Import List.
Import ListNotations.

Definition environment_table_interval {F}(s:state 64 F)bs arr:=
forall tx hp old fresh owns,FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
receipt_separated_items(block_key_address bs)arr(old++fresh).

Theorem layout_environment_interval {F}(s:state 64 F)bs pl rows n bo arr ts log buf reg:
ordinary_mark_layout bs pl rows n bo arr ts log buf reg s ->
reg(block_key_address bs)(w2n bo-w2n(block_key_address bs)) ->
reg bo(receipt_region_size bo arr) ->w2n(block_key_address bs)<=w2n bo ->w2n bo<=w2n arr ->
environment_table_interval s bs arr.
Proof.
intros ((h & old & fresh & Ptr & A & Cap & Bs & Ts & B & T & Bl & Tr & ND & Gr & Bounds) & Fit & Apart) Gap Rec Lo Hi
tx top xs ys owns Named Bslots Tslots Group.
rewrite T in Named;injection Named as <-.
destruct(record_groups_agree s h top bs ts _ _ old fresh xs ys _ _ Bl Tr Gr Bslots Tslots Group)as(<- & <-).
intros item I b len Seg.
pose proof(Apart h old fresh Ptr Bl Tr Gr item I _ _ b len Gap Seg)as G.
pose proof(Apart h old fresh Ptr Bl Tr Gr item I _ _ b len Rec Seg)as R.
assert(Pos:0<len).
{ destruct(proj1(proj1 Gr item I))as(_ & _ & St & _).
unfold instance_segments,array_segments,table_segment in Seg.
destruct Seg as[(_ & ->)|[(_ & ->)|[(_ & ->)|(_ & ->)]]];lia. }
unfold segment_apart,receipt_region_size in *;lia.
Qed.

Theorem warmed_interval_from_rows {F}(e site:state 64 F)bs pl rows n bo arr tx log buf fence base:
active_block_transaction_tables e bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
(forall hp old fresh,
List.Forall2(represents_block_row e bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row e tx)tx_rows fresh ->
instance_group e hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf) tx)tx)(old++fresh) ->
receipt_separated_items base arr(old++fresh)) ->heap_ptr_at e fence ->
88<=w2n base ->w2n base<=w2n arr ->w2n arr+128<=w2n fence ->
memaddrs site=memaddrs e ->be site=be e ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n fence ->memory site x=memory e x) ->
forall msg first,warmed_message_tables site msg fence first ->
message_tables_owning site bs tx msg fence first
(with_receipt_region(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)base arr) /\cold_message_rows site bs tx fence.
Proof.
intros Group Gap Fence Lo A B Dom Byte Bs Ts Older msg first
(top & warm & Top & Al & Lim & Room & Before & End & Rows & Pair & Distinct & Low).
exact(own_warmed_interval_with_rows e site bs pl rows n bo arr tx log buf msg fence first top warm base Group Gap
Fence Top Al Lim Lo A B Room Before End Dom Byte Bs Ts Older Rows Pair Distinct Low).
Qed.

Definition environment_protects_interval {F}(e:state 64 F)bs pl rows n bo arr base:=
forall tx log buf,active_block_transaction_tables e bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
forall hp old fresh,
List.Forall2(represents_block_row e bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row e tx)tx_rows fresh ->
instance_group e hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf) tx)tx)(old++fresh) ->
receipt_separated_items base arr(old++fresh).

Lemma lowered_interval_protected {F}(e:state 64 F)bs pl rows n bo arr:
environment_table_interval e bs arr ->environment_protects_interval e bs pl rows n bo arr(block_key_address bs).
Proof.
intros Gap tx log buf (h & old & fresh & H & _ & _ & _ & _ & _ & Name & _) hp xs ys Bl Tr G.
exact(Gap tx hp xs ys _ Name Bl Tr G).
Qed.
End Qz2d96.

Module Qz2d97.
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
Import Qz1e Qz81 Qz318 Qz44a Qz18 Qz608 Qz44f Qz44e Qz41a Qz453 Qz44d Qz44b Qz1253 Qz1014 Qz1254 Qz3b8 Qz4f9 Qz1 Qz5 Qz3 Qz67 Qz4f Qz2ef Qz8f Qz2ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7 Qz624 Qz625 Qz927 Qz1c3 Qzfdf Qz3ab Qz7c1 Qz31e Qz3ae Qz3ac Qz2db Qz23 Qz450 Qz17c Qze1 Qze3 Qz55 Qz382 Qz31b.
Import Qz13a3 Qz1256 Qz44f Qz41a Qz44e.
Import Qz784 Qz1dd0 Qz1dd7 Qz1dd6 Qz19d2 Qz1dcf Qz159 Qz670 Qz1dd9 Qz15e7 Qz19bf Qz1623 Qz1615 Qze50 Qzf7 Qz19ce Qz161e Qz161d Qze0 Qzfc Qz150 Qz1744 Qz63 Qz5d5.
Definition warming_listed_rows {F}(a:state 64 F):=forall sn s1 tab,reached msg_node a aa_node sn ->child_run aa_node sn aa_cont s1 ->heap_ptr_at sn tab ->
(exists nalv,FLOOKUP(locals s1)(strlit "nal")=Some(ValWord nalv) /\w2n nalv+1<9223372036854775808 /\
forall(s:state 64 F)j,(forall y,y<>strlit "i" ->FLOOKUP(locals s)y=FLOOKUP(locals s1)y) ->
(forall x,contained_word(n2w 88)(w2n tab-w2n(n2w 88:word 64))x ->memory s x=memory s1 x) ->memaddrs s=memaddrs s1 ->
has_word s(strlit "i")(n2w j) ->j<w2n nalv+1 ->
exists kv,eval s address_key=Some(ValWord kv) /\w2n(n2w 88:word 64)<=w2n kv /\w2n kv+20<=w2n tab).

Definition warming_key_count {F}(a:state 64 F):=exists k,has_word a(strlit "nkeys")(n2w k) /\k<=92274688.
Definition warming_anchor_inputs {F}(a:state 64 F):=warming_key_count a /\warming_listed_rows a.

Definition warming_row_inputs {F}(a:state 64 F):=forall sn s1 tab,reached msg_node a aa_node sn ->child_run aa_node sn aa_cont s1 ->heap_ptr_at sn tab ->
(exists nalv,FLOOKUP(locals s1)(strlit "nal")=Some(ValWord nalv) /\w2n nalv+1<9223372036854775808 /\
forall(s:state 64 F)j,(forall y,y<>strlit "i" ->FLOOKUP(locals s)y=FLOOKUP(locals s1)y) ->
(forall x,contained_word(n2w 88)(w2n tab-w2n(n2w 88:word 64))x ->memory s x=memory s1 x) ->memaddrs s=memaddrs s1 ->
has_word s(strlit "i")(n2w j) ->j<w2n nalv+1 ->
exists kv,eval s address_key=Some(ValWord kv) /\w2n(n2w 88:word 64)<=w2n kv /\w2n kv+20<=w2n tab) /\
(exists r,(forall u:state 64 F,FLOOKUP(locals u)(strlit "tx")=FLOOKUP(locals s1)(strlit "tx") ->memaddrs u=memaddrs s1 ->
(forall x,88<=w2n x ->w2n x+8<=w2n tab ->memory u x=memory s1 x) ->eval u(tx_load 152)=Some(ValWord r)) /\
(r<>n2w 0 ->88<=w2n r /\w2n r+20<=w2n tab)).

Example ordinary_message_cuts:
first_before mark_msg process_message_binding(transaction_after_fresh false)=Some msg_node /\
first_before environment_mark mark_msg(transaction_after_fresh false)=Some environment_allocation.
Proof. vm_compute;split;reflexivity. Qed.
Import Qz1dda Qz1656 Qz1643 Qz785 Qz1ddb.
Import Qz1dfa Qzad2 Qz17c Qz1393.
Import Qz19d1 Qz1e06.
Import Qz1e07 Qz1e05 Qzdbd Qzd4 Qz4a.
Import Parameters.

Definition creation_count_source {F}(e:state 64 F) lower:=
forall a,caller_path mark_msg msg_node a environment_allocation e ->lower<=clock a ->
(forall tx,has_word e(strlit "tx")tx ->gas_cell e tx 152=Word(n2w 0)) ->
exists te,heap_ptr_at e te /\w2n sponge_frontier<=w2n te /\has_word a(strlit "te")te /\
(forall mv,heap_ptr_at a mv ->w2n te+200<=w2n mv) /\gas_cell a te 152=Word(n2w 0).

Theorem warmed_creation_environment {F}(e site:state 64 F) msg first fence:
heap_ptr_at e fence ->warmed_message_tables site msg fence first ->
warmed_recipient site msg(environment_recipient_value e) ->gas_cell site msg 24=Word(n2w 0) ->
warming_origin e site msg ->
(forall a,caller_path mark_msg msg_node a environment_allocation e ->clock site<=clock a ->
(forall tx,has_word e(strlit "tx")tx ->gas_cell e tx 152=Word(n2w 0)) ->
exists te,heap_ptr_at e te /\w2n sponge_frontier<=w2n te /\has_word a(strlit "te")te /\
(forall mv,heap_ptr_at a mv ->w2n te+200<=w2n mv) /\gas_cell a te 152=Word(n2w 0)) ->
(forall a u,caller_path mark_msg msg_node a environment_allocation e ->heap_ptr_at a msg ->
(forall h,heap_ptr_at e h ->w2n h<=w2n msg) ->reached msg_node a creation_branch u ->
FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") ->
(forall y,88<=w2n y ->w2n y+8<=w2n msg ->memory u y=memory a y) ->
creation_lookup_word u (clock site)(fence+n2w 152)%w) ->
empty_message site msg fence.
Proof.
intros Hp (top & warm & _ & _ & High & _ & Fit & End & _)
(key & K & _ & _ & Value) Zero
(a & Path & Visit & M & Ha & Limit & Order & Header & Older & _) Count Read.
rewrite Zero in K;injection K as <-.
destruct(Count a Path (path_clock_bound _ _ _ _ Visit) Value)
as(te & Hte & Floor & Named & Below & Z).
unfold heap_ptr_at in Hte,Hp;rewrite Hp in Hte;injection Hte as <-.
specialize(Below msg Ha).
assert(Cap:w2n msg+176<=scratchStart).
{ change(w2n top<=2952790016)in High;change(w2n msg+176<=2952790016);lia. }
split;[exact Cap|split;[exact Below|split]].
- apply(Header 8 (Word fence) ltac:(lia));intros sn s1 tab At Edge Htab.
exact(proj1(warm_binding_message_fields a sn s1 msg tab M Ha Limit At Edge Htab) fence Named).
- unfold gas_cell in *;apply eq_trans with (memory a (fence+n2w 152)%w);[|exact Z].
apply Older;[rewrite frame_slot_offset|rewrite frame_slot_offset|intros u R Send Mem;exact(Read a u Path Ha Order R Send Mem)];
change(dimword 64)with 18446744073709551616 in *;change scratchStart with 2952790016 in *;lia.
Qed.
End Qz2d97.

Module Qz2d98.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qz19d0 Qzd64 Qz1620 Qz1621 Qzd66 Qzd65 Qz670 Qzc08 Qzd5d Qz8c5 Qzc0c Qz8b7 Qzd62 Qzd5e Qz159 Qzc09 Qz114c Qzddb Qzd5b Qz4a Qz6aa Qz4f Qz6a5.
Open Scope N_scope.

Import Qz19d1.

Theorem own_warmed_regions_with_rows {F}(e site:state 64 F)bs pl rows n bo arr tx log buf msg fence first top warm (extra:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
active_block_transaction_tables e bs pl rows n bo arr tx log builder ->
(forall hp old fresh,heap_ptr_at e hp ->
List.Forall2(represents_block_row e bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row e tx)tx_rows fresh ->
instance_group e hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
forall r,List.In r(old++fresh) ->apart_from extra r) ->heap_ptr_at e fence ->
heap_ptr_at site top ->aligned 3 top ->w2n top<=w2n heap_limit ->
(forall b len,extra b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n fence) ->
w2n fence<=w2n msg ->w2n msg+176<=w2n first ->w2n first+88<=w2n top ->
memaddrs site=memaddrs e ->be site=be e ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n fence ->memory site x=memory e x) ->
List.Forall2(represents_block_row site msg)message_access_rows warm ->
instance_group site top(fun _ _=>False)warm ->List.NoDup(map table_address warm) ->
(forall r,List.In r warm ->w2n first<=w2n(table_address r)) ->
message_tables_owning site bs tx msg fence first
(fun b len=>message_table_regions bs pl rows n bo arr tx log builder fence first b len \/extra b len) /\ cold_message_rows site bs tx fence.
Proof.
intros builder (h & old & fresh & H & A & L & Before & End & B & T & Bl & Tr & ND & G & Bounds)
Gap Fence Top Al Hi Extra Msg Base Last Dom Byte BG TG Keep Bind Warm Unique Low.
pose proof(eq_trans(eq_sym H)Fence)as Eq;injection Eq as <-.
set(reg:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)in *.
pose proof(Gap h old fresh H Bl Tr G)as Separated.
assert(Cells:forall item b len a,List.In item(old++fresh) ->instance_segments item b len ->
contained_word b len a ->memory site a=memory e a).
{ intros item b len a In Seg [Lo Up];destruct(proj1 G item In)as(Ready & Apart).
destruct(instance_span e h item b len Ready Seg)as(Begin & Stop).
assert(Prefix:segment_apart(n2w 88)(w2n bs+80-88)b len)
by(apply Apart;[left;unfold withdrawal_block_regions;right;right;right;right;right;auto|exact Seg]).
unfold segment_apart in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix.
pose proof(proj1 Ready);unfold sourceBase in *;destruct Prefix;apply Keep;lia. }
destruct(table_groups_data_frame e site h h bs pl rows n bo arr tx log builder old fresh Bl Tr G (N.le_refl _)
ltac:(pose proof(w2n_lt h);lia) ltac:(pose proof(w2n_lt h);lia) Dom Byte
ltac:(split;[exact Dom|intros x [Lo Up];apply Keep;lia]) ltac:(split;[exact Dom|intros x [Lo Up];apply Keep;lia])
Cells)as(BlS & TrS & Old).
set(extended:=fun b len=>reg b len \/extra b len).
assert(Range:forall b len,extended b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h).
{ intros b len [I|I];[exact(Bounds b len I)|exact(Extra b len I)]. }
assert(Protected:instance_group site h extended(old++fresh)).
{ split;[|exact(proj2 Old)];intros item I;split;[exact(proj1(proj1 Old item I))|].
intros b len d size [Reg|Ex] Seg;[exact(proj2(proj1 Old item I) b len d size Reg Seg)|exact(Separated item I b len d size Ex Seg)]. }
destruct(join_warmed_groups site h first top extended(old++fresh) warm
Protected ND (fun b len O=>proj2(proj2(Range b len O)))
ltac:(lia) ltac:(lia) Warm Unique Low)as(Full & Names).
split.
2:{ exists old,fresh;split;[exact BlS|split;[exact TrS|]].
intros r I;exact(proj1(proj1 Old r I)). }
exists top,old,fresh,warm;split;[exact Top|split;[exact Al|split;[exact Hi|split;[exact Before|split;[exact End|split;[exact Msg|split;[exact Base|split;[exact Last|]]]]]]]].
split;[rewrite BG;exact B|split;[rewrite TG;exact T|split;[exact BlS|split;[exact TrS|split;[exact Bind|split;[|split;[exact Names|]]]]]]].
- split;[|exact(proj2 Full)];intros item I;destruct(proj1 Full item I)as(R & Apart);split;[exact R|].
intros b len d size [[O|New]|Rec] Sg;apply(Apart b len d size);try exact Sg;unfold add_interval,extended;tauto.
- intros b len [[O|(-> & ->)]|Rec];[pose proof(Bounds b len O)| |pose proof(Range b len (or_intror Rec))];try lia.
Qed.
End Qz2d98.

Module Qz2d99.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qz19d0 Qzd64 Qz1620 Qz1621 Qzd66 Qzd65 Qz670 Qzc08 Qzd5d Qz8c5 Qzc0c Qz8b7 Qzd62 Qzd5e Qz159 Qzc09 Qz114c Qzddb Qzd5b Qz4a Qz6aa Qz4f Qz6a5.
Open Scope N_scope.

Import Qz15c7 Qz19d1 Qz2d98.

Theorem warmed_admission_regions {F}(e site:state 64 F)bs pl rows n bo arr tx log buf msg fence first extra:
ordinary_mark_layout bs pl rows n bo arr tx log buf extra e ->heap_ptr_at e fence ->
memaddrs site=memaddrs e ->be site=be e ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n fence ->memory site x=memory e x) ->
warmed_message_tables site msg fence first ->
message_tables_owning site bs tx msg fence first
(fun b len=>message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/extra b len)
/\cold_message_rows site bs tx fence.
Proof.
intros (Group & Bounds & Sep) Fence D B Bs Ts Keep
(top & warm & Top & Al & Max & Start & Msg & Fit & Bind & Warm & Unique & Low).
exact(own_warmed_regions_with_rows e site bs pl rows n bo arr tx log buf msg fence first top warm extra Group Sep
Fence Top Al Max (Bounds fence Fence) Start Msg Fit D B Bs Ts Keep Bind Warm Unique Low).
Qed.

Import Qz1e07 Qz1e05 Qz19d2 Qz1dfa Qz1 Qzb04 Qzd4 Qz4a Qz673.

Theorem warmed_admission_sender {F}(e site:state 64 F)bs pl rows n bo arr tx log buf msg fence first extra sender:
ordinary_mark_layout bs pl rows n bo arr tx log buf extra e ->heap_ptr_at e fence ->
has_word e(strlit "sender")sender ->owned_query 20 extra sender ->
memaddrs site=memaddrs e ->be site=be e ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n fence ->memory site x=memory e x) ->
warmed_message_tables site msg fence first ->warming_origin e site msg ->
let regions:=fun b len=>message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/extra b len in
gas_cell site msg 16=Word sender /\owned_query 20 regions sender /\message_tables_owning site bs tx msg fence first regions.
Proof.
intros Layout Fence Sender (Fit & Cover) D B Bs Ts Keep Tables
(a & Path & _ & M & Ha & Limit & _ & Header & _) regions.
split.
- refine(warmed_sender_word a site msg sender M Ha Limit _ Header).
unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Path(proj1(proj2 environment_sender_slots)));exact Sender.
- split;[split;[exact Fit|intros w W;destruct(Cover w W)as(b & len & R & C);exists b,len;exact(conj(or_intror R)C)]|].
exact(proj1(warmed_admission_regions e site bs pl rows n bo arr tx log buf msg fence first extra Layout Fence D B Bs Ts Keep Tables)).
Qed.
End Qz2d99.

Module Qz2d9a.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1393 Qz13a2 Qz118b Qz8c7 Qzd64 Qz8b7 Qz173 Qz1e Qz5 Qz3 Qz81 Qze1 Qz18 Qz2ac Qze3 Qz5d5 Qz8b8 Qz64 Qz159 Qz1c6.
Import Qz13a3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* returning_transaction_catalog_after_fresh_with_journal without the current transaction's return:
   only the fresh call and a clock floor after it are needed. *)
Theorem fresh_transaction_catalog_with_journal {F}(start s mid:state 64 F)system lower bo arr pl rows n bs cell:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start(transaction_with_catalog system)s ->
evaluate(Qz8c7.fresh_tx_call,s)=(None,mid) ->lower<=clock mid ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists tx log keybuf directory floor,
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
reached(transaction_with_catalog system)s(transaction_after_fresh system)mid /\
prior_withdrawal_catalog mid bo arr pl rows n bs cell /\
w2n arr+128<=floor /\
w2n arr+128<=w2n keybuf /\aligned 3 keybuf /\w2n keybuf+64<=w2n tx /\
active_block_transaction_tables mid bs pl rows n bo arr tx log(BuilderKeyBuffer keybuf) /\
withdrawal_scan_catalog mid bs pl rows n bo arr tx log keybuf cell directory floor /\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf).
Proof.
intros M B U P At Fresh Clock C CellOrder.
rewrite checked_transaction_fresh_prefix in At|-*.
assert(Site:reached Qz1e.entry_call start Qz8c7.fresh_tx_call s)
by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Before:lower<=clock s)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
pose proof(fresh_call_prior_withdrawal_catalog start s mid lower bo arr pl rows n bs cell M B U P Clock Site Fresh C)as Kept.
destruct C as((Bs & _ & _ & Rlo & Rend & _)&_&Ix&hp & directory & parts & records & zones & keybuf & floor &
Dir & Views & Address & Bound & Buf & KeyEnd & Block & Cell & Buffer & Key).
destruct(fresh_call_catalog_indexed_tables start s mid lower bs pl rows n bo arr hp directory parts records zones keybuf cell floor
M B Site U P Before Fresh ltac:(lia) Bs Ix Dir Views Address (proj2 Bound) Buf CellOrder KeyEnd Block Cell Buffer Key)
as(tx & log & _ & JournalName & Align & KeyLow & KeyFit & Group & Active).
exists tx,log,keybuf,directory,floor;split;[exact JournalName|];split;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|].
exact(conj Kept(conj(proj1 Bound)(conj KeyLow(conj Align(conj KeyFit(conj Group(conj Active Buf))))))).
Qed.
End Qz2d9a.

Module Qz2d9b.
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
Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.
Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz327.
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Import Qz1dea Qz1df4 Qz1ddf Qz4f5 Qzc7c Qz1454 Qz1010 Qz121e Qz64f Qz64e Qz105f Qzef Qz1c3.
Import Qz1df5 Qz784.
Import Qz1df6 Qz1099.
Import Qz1df9 Qzfda Qz876 Qz32a Qz1197 Qz1652.
Import Qz2d7a Qz2d8e Qz2d90 Qz1de1 Qz17c Qzd54 Qz6ad Qz161d Qz1de4 Qz1626.
Import Qz2d86 Qz2316 Qz1631 Qzd2a Qz11e5 Qzcca Qz2325.
Import Qzb04.
Import Qz1e Qz81 Qz5 Qz3 Qz1 Qz18 Qz2ac Qze3 Qz450 Qz23 Qz44a Qze1 Qz5d5 Qzc14 Qz31b Qz173 Qzcc3 Qz1c2 Qzd1d Qzd1b Qz8c7 Qz1393 Qz1611 Qz1613 Qzd50 Qzd4 Qz159 Qz4f Qz8f5 Qz318.
Import Qz383 Qz54 Qz1392 Qz1614 Qz109c.
Import Qz13a3 Qz1615 Qzd68 Qzd64 Qz8b7 Qz118b Qze0 Qz175 Qzf7 Qzd7f Qz679 Qz67 Qz174 Qze7 Qz382 Qz1c6 Qz8b8 Qz5ff.
Import Parameters.
Import Qz1393 Qz13a2 Qz118b Qz8c7 Qzd64 Qz8b7 Qz173 Qz1e Qz5 Qz3 Qz81 Qze1 Qz18 Qz2ac Qze3 Qz5d5 Qz8b8 Qz64 Qz159 Qz1c6.
Import Qz13a3.
Import Qz2d91 Qz1626 Qz2d9a.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Local Example admission_sender_local:spine_slot environment_mark(strlit "sender")admission_binding=true.
Proof. vm_compute;reflexivity. Qed.

(* ordinary_fresh_invariant without the current transaction's return. *)
Theorem ordinary_fresh_invariant_reach {F}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop)(s mid:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start tx_body s ->evaluate(Qz8c7.fresh_tx_call,s)=(None,mid) ->lower<=clock mid ->
(exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->transaction_request_invariant bo arr pl rows n bs cells s ->
transaction_request_invariant bo arr pl rows n bs cells mid /\ordinary_fresh_tables bo arr pl rows n bs cells mid.
Proof.
intros M B U P At Fresh Time(c0 & H0)Low(Out & Cat).
assert(At2:reached Qz1e.entry_call start(Seq Qz8c7.fresh_tx_call(transaction_after_fresh false))s)by exact At.
assert(Site:reached Qz1e.entry_call start Qz8c7.fresh_tx_call s)by(eapply reached_child;[exact At2|apply seq_left_run]).
pose proof(Cat c0 H0)as(_ & (idx & h & key & log & hdr & tab & _ & _ & _ & _ & Klo & Before & End & _) & _).
assert(Bo:88<=w2n bo)by lia.
pose proof(fresh_transaction_request_output start s mid lower bo arr (n2w 0) M B Site U P
ltac:(pose proof(evaluate_clock _ _ _ _ Fresh);lia) Fresh Bo Out)as OutM.
split.
- split;[exact OutM|intros c H;exact(fresh_call_prior_withdrawal_catalog start s mid lower bo arr pl rows n bs c M B U P Time Site Fresh(Cat c H))].
- intros c H.
destruct(fresh_transaction_catalog_with_journal start s mid false lower bo arr pl rows n bs c M B U P At Fresh Time(Cat c H)(Low c H))
as(tx & log0 & buf & dir & floor & _ & _ & _ & Fl & Buf & Al & Tx & Group & Scan & _).
exists tx,log0,buf,dir,floor;auto 8.
Qed.

(* ordinary_transaction_environment_named without the current transaction's return. *)
Theorem ordinary_transaction_environment_named_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start tx_body pre ->
evaluate(Qz8c7.fresh_tx_call,pre)=(None,m) ->
caller_path environment_mark environment_allocation e (transaction_after_fresh false)m ->lower<=clock e ->
mapped first ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->receipt_catalog_seed start first bs pl rows n bo arr ->
encoded_descriptor_seed start first bo arr ->w2n sponge_frontier<=w2n pl ->
(exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->
transaction_request_invariant bo arr pl rows n bs cells pre ->
gas_cell m bo 24=gas_cell first bo 24 ->
(forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
forall c,cells c ->exists tx log buf dir floor key storage,
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) /\
aligned 3 buf /\w2n arr+128<=w2n buf /\w2n buf+64<=w2n tx /\w2n arr+128<=floor /\
w2n bs+80<=w2n key /\query_owned regions key /\ w2n tx+72<=w2n storage /\
ordinary_mark_layout bs pl rows n bo arr tx log buf regions e /\
withdrawal_scan_catalog e bs pl rows n bo arr tx log buf c dir floor /\storage_root_cells tx storage e /\
has_word e(strlit "sender")key /\
(digit_workspace_before start pl ->input_nibble_order start pl ->admission_header_words pre e pl bo).
Proof.
intros D start U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap c InC.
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
assert(First:first_before(binding_name "price")environment_mark(transaction_after_fresh false)=Some admission_binding)by(vm_compute;reflexivity).
destruct(split_caller_path (binding_name "price") environment_mark _ _ _ _ _ Path First)as(p & Head & Tail).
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
pose proof(reached_trans _ _ _ _ _ _ Step A)as FromPre.
pose proof(path_code _ _ (proj1 M) _ _ Root)as PreCode.
destruct OutPre as(hp & sk & block & ref & _ & _ & _ & Arr & (Bo & _) & _).
assert(BoP:FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ PreCode
(eq_refl:keeps_key(strlit "bo")outside_block_callers tx_body=true) FromPre));exact Bo. }
assert(Jp:FLOOKUP(globals p)(strlit "journal")=Some(ValWord log)).
{ rewrite(proj2(reached_keeps_key _ _ (proj2(proj1 journal_globals_fixed)) _ _ _ _ PreCode
(eq_refl:keeps_key(strlit "journal")after_init_name tx_body=true) FromPre));exact Journal. }
destruct(ordinary_price_environment_observed input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key storage D U P Ro Site
Tail Cut BoP Jp ltac:(lia) ltac:(lia) ltac:(lia) Floor ltac:(lia) (Low c InC) Buf Code Fit Q Sender Order (conj L(conj Cs(conj Sl Rt))))
as((Le & Ce & Ee) & Words).
exists tx,log,buf,dir,floor,key,storage;cbv zeta.
do 12 (split;[assumption|]).
split;[unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Tail admission_sender_local);exact Sender|].
intros Digit Nb.
apply(admission_header_words_trans pre m e pl bo (ordinary_request_same_headers pre m bs pl rows n bo arr cells c Initial Im InC)).
apply(admission_header_words_trans m p e pl bo).
- exact(ordinary_admission_cells input ctxt s0 k first m p lower bs pl rows n bo arr cells D U P At ltac:(lia) Head Digit Sp Mf Seed Im FreshTables Cells Margin Ptr Gap).
- destruct(price_journal_and_key start p lower bo M B U P Rp ltac:(lia) BoP)as(scratch & entryLog & Before & EndLog & Names).
destruct(Names _ _ (reached_root _ _))as(_ & _ & Named).
destruct(output_storage_key_binding input ctxt s0 k out _ p D Ro Site)as(owner & Owner & Key).
pose proof L as((_ & _ & _ & _ & _ & _ & _ & _ & BsP & _) & _).
rewrite BsP in Owner;injection Owner as <-;rewrite Key in Named;injection Named as <-.
exact(Words m At A Digit Nb Sp Pl ltac:(lia) Arr).
Qed.
End Qz2d9b.

Module Qz2d9c.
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

Import Qz114b Qz114a Qz1156 Qz1136 Qz107e Qz1157 Qz1194.

Import Qz1621 Qz1620 Qz1390 Qzc06.

Import Qz15c8 Qzdef Qz1148 Qz11e5 Qz115c Qz13bb Qzcde Qzaa1 Qz9d Qza9f Qz13a0.
Import panLang.
Import Qz3 Qz8c3 Qz8d5 Qz662.
Local Abbreviation body:=(function_body guestFn_get_code).

Import Qz1ddf Qz1de1 Qz1de0 Qz158.
Import Qz1dee Qz1ded Qz1dec Qzd5f Qzf79 Qz10e4 Qz8c2 Qz6a6 Qz8c5.
Import Qz15e6 Qz2d19.
Section AccountCode.
Context {F:Type}(bs pl rows count bo arr tx log buf:word 64).
Variable extra:word 64->N->Prop.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Abbreviation layout:=(ordinary_mark_layout bs pl rows count bo arr tx log buf extra (F:=F)).
Local Abbreviation addr:=(block_key_address bs).
Lemma sender_scratch_frame (s t:state 64 F) key:
layout s ->extra key 24 ->aligned 3 key ->w2n tx<=w2n key ->w2n addr+64<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t(w2n addr)52 ->
sender_read_before_edit s tx key ->sender_read_before_edit t tx key.
Proof.
intros ((hp & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & Unique & Gr & Range) & Ext & Apart)
Own Al Above Bound Gl Dom Byte Around S.
pose proof(Ext hp Ptr key 24 Own)as Span.
set(solo:=sender_regions(fun _ _=>False)key).
assert(Q:query_owned solo key)by(apply allocated_sender_query;[exact Al|pose proof(w2n_lt hp);lia]).
refine(sender_read_carry s t tx key ltac:(rewrite Gl;reflexivity) Dom Byte _ S).
intros tab ks ns overlay R O View x Cell.
destruct(sender_cells_peer bs pl rows count bo arr tx log buf solo s key tab ks ns overlay ltac:(pose proof(w2n_lt hp);lia)
Q R O View x Cell hp old fresh Ptr Bl Tr Gr)as(b & len & Owner & Lo & End).
apply Around;destruct Owner as[(-> & ->)|[[Void|(-> & ->)]|(q & I & Bytes & Seg)]];try contradiction;try(right;lia).
destruct(proj1 Gr q (in_or_app _ _ _ (or_intror I)))as(_ & Away).
specialize(Away addr 64 b len (active_key_region bs pl rows count bo arr tx log builder) Seg).
unfold segment_apart in Away;lia.
Qed.
Theorem code_lookup_sender (s t:state 64 F) key rv:
mapped s ->layout s ->extra addr 64 ->extra key 24 ->aligned 3 key ->w2n tx<=w2n key ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord addr) ->
w2n bs+80<=w2n addr ->w2n addr+64<=w2n tx ->query_owned extra key ->sender_read_before_edit s tx key ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->sender_read_before_edit t tx key.
Proof.
intros M Layout Own KeyRegion Al Above Key Low Bound Q S Run.
destruct(get_code_storage_key_transition s t addr rv M Key ltac:(pose proof(w2n_lt tx);lia) Run)
as[(Data & Dom & Byte)|(u & mid & At & K & Gl & Dom & Byte & Around & Mark & Final & Df & Bf)].
- refine(sender_read_carry s t tx key _ Dom Byte _ S);[rewrite(f_equal snd Data:globals t=globals s);reflexivity|].
intros;rewrite(f_equal fst Data:memory t=memory s);reflexivity.
- pose proof(ordinary_key_scratch_layout s u bs pl rows count bo arr tx log buf extra Layout Low Bound Gl Dom Byte Around)as Lu.
pose proof(sender_scratch_frame s u key Layout KeyRegion Al Above Bound Gl Dom Byte Around S)as Su.
pose proof(code_mark_sender bs pl rows count bo arr tx log buf extra u mid key (path_mapped _ _ _ _ M At)
Lu Own Bound K Mark Q Su)as Sm.
refine(sender_read_carry mid t tx key _ Df Bf _ Sm);[rewrite(f_equal snd Final:globals t=globals mid);reflexivity|].
intros;rewrite(f_equal fst Final:memory t=memory mid);reflexivity.
Qed.
End AccountCode.
End Qz2d9c.

Module Qz2d9d.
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


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz2e9 Qz327.
Local Abbreviation mark:=(binding_name "sender").
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Import Qz1dea Qz1df4 Qz1ddf Qz4f5 Qzc7c Qz1454 Qz1010 Qz121e Qz64f Qz64e Qz105f Qzef Qz1c6 Qz1c3.
Import Qz1dee Qz1ded Qz1dec Qz2d9c Qz11e5 Qzdef Qz10aa Qzcca.
Local Definition allowed f := bool_decide(f=strlit "get_code") || bool_decide(f=strlit "calculate_blob_gas_price") || arithmetic_reader 8 f.
Local Example checked_tail:checked_frame_control fee_primitive allowed checked_account_tail=true.
Proof. vm_compute;reflexivity. Qed.

Theorem marked_admission_suffix input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor key:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
let pair:=fun u:state 64 HostMemory.HostMemory=>ordinary_mark_layout bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\sender_read_before_edit u tx key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out checked_account_tail s ->
w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
aligned 3 key ->w2n tx<=w2n key ->
evaluate(checked_account_tail,s)=(Some(panSem.Return rv),t) ->pair s ->pair t.
Proof.
intros regions pair D start Out Site Floor Cell Buf Early End Al Above Run Initial.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
assert(Frame:forall u v,state_frame v=state_frame u ->pair u ->pair v).
{ intros u v Fr (L & C & W);split;[change(ordinary_mark_layout bs pl rows n bo arr tx log buf regions(state_frame v));rewrite Fr;exact L|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Fr C)|change(sender_read_before_edit(state_frame v)tx key);rewrite Fr;exact W]. }
assert(Calls:lexical_frame_calls checked_account_tail s pair allowed).
{ intros site u f args pc ls rt At Here Names Call z val Exec AtU.
pose proof(lreach_reached _ _ _ _ At)as R;pose proof(enter_observed_call _ _ site u _ args pc ls rt R Here Call)as Seen.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as Inner.
pose proof(path_mapped _ _ _ _ Ms Seen)as Me.
destruct(Frame (state_frame u) en eq_refl AtU)as(L & Scan & W).
apply(Frame z (state_frame z) eq_refl).
destruct Call as(vs & Args & Look & Tick);pose proof(lreach_code _ _ _ _ (proj1 Ms) At)as Cu.
unfold allowed in Names;apply Bool.orb_true_iff in Names as[Writer|Read].
- apply Bool.orb_true_iff in Writer as[Gc|Bl].
+ apply bool_decide_spec in Gc;subst f.
assert(Fn:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(function_body guestFn_get_code,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(admission_get_code input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor key
D Out Inner Cell Buf Early End L Scan Exec)as(Lz & Cz & _);refine(conj Lz(conj Cz _)).
destruct(output_storage_key_binding input ctxt s0 k out (function_body guestFn_get_code) en D Out Inner)as(block & Name & Key).
pose proof L as((hp & old & fresh & Ptr & A & Lim & BsEnd & TxEnd & Bs & _) & Ext & _).
rewrite Bs in Name;injection Name as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out (function_body guestFn_get_code) en _ _ D Out Inner Bs Key)as Ord.
assert(Own:regions key 24)by(right;auto).
assert(Q:query_owned regions key)by(apply allocated_sender_query;[exact Al|pose proof(Ext hp Ptr key 24 Own);pose proof(w2n_lt hp);lia]).
refine(code_lookup_sender bs pl rows n bo arr tx log buf regions en z key val Me L _ Own Al Above Key
ltac:(lia) ltac:(lia) Q W Exec).
left;split;[apply active_key_region|lia].
+ apply bool_decide_spec in Bl;subst f.
assert(Fn:FLOOKUP guest_table(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(blob_price_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(ordinary_admission_price input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions
D Out Inner Floor L Scan Exec)as(Lz & Cz & Keep);refine(conj Lz(conj Cz _)).
pose proof L as((hp & old & fresh & Ptr & A & Lim & BsEnd & TxEnd & Bs & Ts & Blk & Tr & Unique & Gr & Range) & Ext & _).
pose proof Lz as((_ & _ & _ & _ & _ & _ & _ & _ & _ & Tz & _) & _).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
refine(sender_read_carry en z tx key ltac:(rewrite Ts,Tz;reflexivity) Dom Byte _ W).
intros tab ks ns overlay ReadSlot O V x CellX;apply Keep.
assert(Own:regions key 24)by(right;auto).
assert(Q:query_owned regions key)by(apply allocated_sender_query;[exact Al|pose proof(Ext hp Ptr key 24 Own);pose proof(w2n_lt hp);lia]).
destruct(sender_cells_peer bs pl rows n bo arr tx log buf regions en key tab ks ns overlay ltac:(pose proof(w2n_lt hp);lia)
Q ReadSlot O V x CellX hp old fresh Ptr Blk Tr Gr)as(b & len & Owner & Lo & Top).
destruct Owner as[(-> & ->)|[[[_ High]|(-> & ->)]|(q & I & Bytes & Seg)]];try lia.
destruct(proj1 Gr q (in_or_app _ _ _ (or_intror I)))as(Ready & Sep).
destruct(instance_span en hp q b len Ready Seg)as(B & EndB).
assert(Prefix:segment_apart(n2w 88)(w2n bs+80-88)b len).
{ apply Sep;[left;unfold withdrawal_block_regions;right;right;right;right;right;auto|exact Seg]. }
unfold segment_apart in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix.
destruct Ready as(Base & _);unfold sourceBase in Base;lia.
- rewrite Cu in Look;pose proof(arithmetic_reader_sound 8 f Read vs pc ls rt Look en z _ (proj1 Me) Exec)as Data.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
destruct(ordinary_lookup_data en z bs pl rows n bo arr tx log buf regions cell dir floor Me Data Dom Byte L Scan)as(Lz & Cz);refine(conj Lz(conj Cz _)).
refine(sender_read_carry en z tx key _ Dom Byte _ W);[rewrite(f_equal snd Data:globals z=globals en);reflexivity|].
intros;rewrite(f_equal fst Data:memory z=memory en);reflexivity. }
apply(Frame (state_frame t) t eq_refl).
refine(checked_lexical_frame_control _ s pair (proj1 Ms) fee_primitive allowed Calls _ _ checked_tail s t _
(lr0 _ _)Run Logic.I (Frame s (state_frame s) eq_refl Initial)).
intros p Sp;apply frame_at_lexical_site;exact(primitive_frame_control checked_account_tail s pair p Sp).
Qed.
End Qz2d9d.

Module Qz2d9e.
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

Import Qz1dee Qz1ded Qz1dec Qz17c Qz1c7 Qzdd9 Qzcdb Qz13b7 Qz8d5 Qz8c3 Qz8b8 Qz3 Qz15c8 Qz1de8.
Theorem sender_after_account_witness input ctxt s0 k en last lower bs pl rows n bo arr tx log buf
(extra:word 64->N->Prop) nib key rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra en ->query_owned extra key ->sender_read_before_edit en tx key ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->sender_read_before_edit last tx key.
Proof.
intros D start At Nib NB SB Extra U P ((hp & old & fresh & Ptr & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds) & Ext & Apart) Q S Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ At)as Code.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(sender_read_carry en last tx key _ Dom Byte _ S).
- exact(run_keeps_key (strlit "ts") ws_member (proj1 witness_ts_check) (after_block_read,en) Code (proj2 witness_ts_check) _ _ Run).
- intros tab ks ns overlay R O View x Cell.
destruct(sender_cells_peer bs pl rows n bo arr tx log buf extra en key tab ks ns overlay
ltac:(pose proof(w2n_lt hp);lia) Q R O View x Cell hp old fresh Ptr Block Tx Gr)
as(b & len & Owner & Lo & End).
apply(witness_word_kept en last x rv Code);[|exact Run].
assert(Range:w2n nib+64<=w2n x /\w2n sponge_frontier<=w2n x /\w2n x+8<=w2n hp).
{ destruct Owner as[(-> & ->)|[E|(q & I & _ & Seg)]];[lia|destruct(Extra _ _ E);specialize(Ext hp Ptr b len E);lia|].
destruct(proj1 Gr q (in_or_app _ _ _ (or_intror I)))as(Ready & Sep).
destruct(instance_span en hp q b len Ready Seg)as(B & Top).
assert(Prefix:segment_apart(n2w 88)(w2n bs+80-88)b len).
{ apply Sep;[left;unfold withdrawal_block_regions;right;right;right;right;right;auto|exact Seg]. }
unfold segment_apart in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix.
destruct Ready as(Base & _);unfold sourceBase in Base;lia. }
exact(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Ptr Limit
(proj2(proj2 Range)) Nib (proj1 Range)(proj1(proj2 Range)) U P Run Cut).
Qed.
Import Qz1de9 Qz1c6 Qz7 Qzab6 Qz8e8 Qz6ad Qz173 Qz676.
Local Abbreviation optional := (function_body guestFn_get_account_optional).
Theorem optional_sender_marked_return input ctxt s0 k s t lower bs pl rows n bo arr tx log buf c dir floor
(extra:word 64->N->Prop) nib key rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start optional s ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->
query_owned extra key ->has_word s(strlit "addr")key ->(sender_read_before_edit s tx key \/exists h,aligned 3 key /\w2n h<=w2n key /\sender_empty_rows s tx h) ->evaluate(optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
sender_read_before_edit t tx key.
Proof.
intros D start At Nib NB SB Extra FitC FitB FitK U P L C Q A Initial Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof L as((hp & old & fresh & _ & _ & _ & _ & _ & _ & Ts & _) & _).
destruct(returning_sequence(mark_read_call 8 "addr") _ s t rv eq_refl Run)as(u & Mark & Tail).
assert(Su:sender_read_before_edit u tx key).
{ destruct Initial as[Marked|(h & Al & Low & Rows)].
- exact(sender_read_repeat s u tx key Ms A Marked Mark).
- exact(first_mark_before_edit s u tx key h Ms A Al (proj1 Q) Low Ts Rows Mark). }
destruct(ordinary_transaction_mark bs pl rows n bo arr tx log buf c dir floor extra FitC FitB FitK s u key Ms L C A Q Mark)as(Lu & Cu & _).
assert(Au:has_word u(strlit "addr")key)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Mark);exact A).
assert(Here:reached optional s (after_account_mark optional)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(mapped_preserved _ _ _ _ Mark Ms)as Mu.
destruct(optional_tail_reached_or_mark _ _ _ _ key rv Here(proj1 Mu)Au Tail)as[Frame|(m & z & fin & v & Frame & Key & Again & Block & Rest & Final)].
- change(sender_read_before_edit(state_frame t)tx key);rewrite Frame;exact Su.
- assert(Mm:mapped m)by(change(mapped(state_frame m));rewrite Frame;exact Mu).
assert(Sm:sender_read_before_edit m tx key)by(change(sender_read_before_edit(state_frame m)tx key);rewrite Frame;exact Su).
assert(Lm:ordinary_mark_layout bs pl rows n bo arr tx log buf extra m)
by(change(ordinary_mark_layout bs pl rows n bo arr tx log buf extra(state_frame m));rewrite Frame;exact Lu).
pose proof(withdrawal_scan_catalog_frame u m _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)as Cm.
pose proof(sender_read_repeat m z tx key Mm Key Sm Again)as Sz.
destruct(ordinary_transaction_mark bs pl rows n bo arr tx log buf c dir floor extra FitC FitB FitK m z key Mm Lm Cm Key Q Again)as(Lz & Cz & _).
assert(Az:has_word z(strlit "addr")key)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Again);exact Key).
pose proof(mapped_preserved _ _ _ _ Again Mm)as Mz.
destruct(block_lookup_frame_reached_read _ _ _ _ key v Block(proj1 Mz)Az Rest)
as[Same|(en & f & before & last & r & Site & Entry & Ae & Record & Exit & Ab & Visit & End & Last)].
+ change(sender_read_before_edit(state_frame t)tx key);rewrite Final,Same;exact Sz.
+ assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mz).
assert(Le:ordinary_mark_layout bs pl rows n bo arr tx log buf extra en)
by(change(ordinary_mark_layout bs pl rows n bo arr tx log buf extra(state_frame en));rewrite Entry;exact Lz).
pose proof(withdrawal_scan_catalog_frame z en _ _ _ _ _ _ _ _ _ _ _ _ Entry Cz)as Ce.
assert(Se:sender_read_before_edit en tx key)by(change(sender_read_before_edit(state_frame en)tx key);rewrite Entry;exact Sz).
pose proof(sender_after_block_mark bs pl rows n bo arr tx log buf extra en f key r Le Me Ae Q Se Record)as Sf.
destruct(ordinary_record_mark bs pl rows n bo arr tx log buf c dir floor extra FitC FitB FitK en f key r Me Le Ce Ae Q Record)as(Lf & _).
assert(Lb:ordinary_mark_layout bs pl rows n bo arr tx log buf extra before)
by(change(ordinary_mark_layout bs pl rows n bo arr tx log buf extra(state_frame before));rewrite Exit;exact Lf).
assert(Sb:sender_read_before_edit before tx key)by(change(sender_read_before_edit(state_frame before)tx key);rewrite Exit;exact Sf).
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,End in Time;change(clock t<=clock last)in Time.
change(sender_read_before_edit(state_frame t)tx key);rewrite Final,Last.
refine(sender_after_account_witness input ctxt s0 k before last lower bs pl rows n bo arr tx log buf extra nib key v
D (reached_trans _ _ _ _ _ _ At Visit) _ NB SB Extra U P Lb Q Sb End ltac:(lia)).
rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ (proj1 Ms) optional_nibble_stable Visit));exact Nib.
Qed.
End Qz2d9e.

Module Qz2d9f.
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
Import Qz2d9e Qz1dee Qz1ded Qz1dec Qz1de9.
Theorem account_marked_return input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop) nib addr rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start account s ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
query_owned extra addr ->has_word s(strlit "addr")addr ->
(sender_read_before_edit s tx addr \/exists h,aligned 3 addr /\w2n h<=w2n addr /\sender_empty_rows s tx h) ->
evaluate(account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
sender_read_before_edit t tx addr.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Q Addr Initial Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Layout:=ordinary_mark_layout (F:=HostMemory.HostMemory) bs pl rows n bo arr tx log buf extra).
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
assert(Time:lower<=clock z)by(pose proof(evaluate_clock _ _ _ _ Rest)as Bound;change(clock fin<=clock z)in Bound;lia).
pose proof(optional_sender_marked_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr v
D Here Nib NB SB EF Cell Buf Key U P Le Ce Q eq_refl Initial Get Time)as Sz.
destruct(ordinary_optional_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr v
D Here Nib NB SB NF SF EF Cell Buf Key U P Le Ce Q eq_refl Get
ltac:(pose proof(evaluate_clock _ _ _ _ Rest)as Bound;change(clock fin<=clock z)in Bound;lia))as(Lz & Cz & Saved).
destruct(Frame z b eq_refl(conj Lz Cz))as(Lb & Cb).
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
pose proof(eq_trans Exit(direct_return_frame _ _ _ _ End))as Result.
change(sender_read_before_edit(state_frame t)tx addr);rewrite Result.
destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact Sz].
assert(E:reached Qz1e.entry_call start empty_sender_call b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ empty_sender_call Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof Lb as(Group & Ext & _).
pose proof Group as(hp & old & fresh & Ptr & Align & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & _).
destruct(returning_empty_account_heap_frame start b mid hp M (declaration_base _ _ _ D)
E Ptr Align Hi ltac:(lia) Call)as(top & [Hp Top AlignStop Span Bg Tg Dom Byte Keep] & Keys).
refine(sender_read_carry b mid tx addr Tg Dom Byte _ Sz).
intros tab ks ns overlay R O View x CellX;apply Keep.
destruct(sender_cells_peer bs pl rows n bo arr tx log buf extra b addr tab ks ns overlay
ltac:(pose proof(w2n_lt hp);lia) Q R O View x CellX hp old fresh Ptr Block Tx Gr)
as(base & len & Owner & Lo & EndX).
destruct Owner as[(-> & ->)|[Ereg|(q & I & _ & Seg)]];[lia|specialize(Ext hp Ptr base len Ereg);lia|].
destruct(instance_span b hp q base len (proj1(proj1 Gr q (in_or_app _ _ _ (or_intror I)))) Seg);lia.
Qed.
Theorem first_account_marked_return input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop) nib addr h rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start account s ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
query_owned extra addr ->has_word s(strlit "addr")addr ->
aligned 3 addr ->w2n h<=w2n addr ->sender_empty_rows s tx h ->
evaluate(account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
sender_read_before_edit t tx addr.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Q Addr Al Low Empty Run Cut.
refine(account_marked_return input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr rv
D At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Q Addr _ Run Cut).
right;exists h;auto.
Qed.
End Qz2d9f.

Module Qz2da0.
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


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz2e9 Qz327.
Local Abbreviation mark:=(binding_name "sender").
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Local Abbreviation check := (function_body guestFn_check_transaction).
Local Abbreviation acct := (function_body guestFn_get_account).
Definition checked_account_tail := match first_sender_account_site with DecCall _ _ _ _ q=>q|_=>Skip end.
Local Example account_binding_shape:first_sender_account_site=
DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]checked_account_tail.
Proof. reflexivity. Qed.
Local Example account_prefix:
prefix_target(binding_name "acct")[strlit "sender"]check=Some first_sender_account_site /\
arithmetic_prefix(binding_name "acct")check=true.
Proof. vm_compute;split;reflexivity. Qed.

Import Qz1de9 Qz1dec Qz2d9f.
Theorem admission_sender_marked_tail input ctxt s0 k s t lower bs pl rows n bo arr tx log buf c dir floor key h rv:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start check s ->evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->w2n bs<=floor ->w2n bs<=w2n key ->w2n c+8<=w2n bs ->
w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
has_word s(strlit "sender")key ->aligned 3 key ->w2n h<=w2n key ->sender_empty_rows s tx h ->
query_owned regions key ->ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->
exists next last,reached check s checked_account_tail next /\
evaluate(checked_account_tail,next)=(Some(panSem.Return rv),last) /\state_frame t=state_frame last /\
has_word next(strlit "sender")key /\sender_read_before_edit next tx key /\
ordinary_mark_layout bs pl rows n bo arr tx log buf regions next /\
withdrawal_scan_catalog next bs pl rows n bo arr tx log buf c dir floor.
Proof.
intros regions D start U P At Run Cut SB Floor KeyLow Cell Buf KeyFit Sender AlignKey Low Empty Q Layout Scan.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct account_prefix as(Prefix & Pure).
destruct(checked_prefix_path _ _ _ _ Prefix check s s t rv (reached_root _ _) Run)
as(seen & done_ & Path & Seen & Slots & Sub).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Sub)as(t' & Run' & Fm);rewrite Run in Run';injection Run' as <-.
pose proof(arithmetic_prefix_data _ _ _ _ _ Path Pure (proj1 Ms))as Data.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Rs.
pose proof(path_mapped _ _ _ _ M Rs)as Mseen.
assert(Send:has_word seen(strlit "sender")key)by(unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact Sender).
destruct(sender_read_nibble_order input ctxt s0 k seen D Rs)as(bs' & nib & B & Nib & Nlo).
rewrite account_binding_shape in Sub,Seen.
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
destruct(ordinary_account_return input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D (reached_trans _ _ _ _ _ _ At Enter) Nib Nlo SB ltac:(lia) ltac:(lia)
ltac:(intros b len [[_ Hi]|[-> ->]];lia) Cell Buf KeyFit U P Ls Ce Q Name Get ltac:(cbn in Time;lia))
as(Lm & Cm & Keep).
exists q,last;split;[exact Next|split;[exact Rest|split;[exact(eq_trans Fm Exit)|]]].
split;[exact Send|split;[exact Marked|split;[exact Lm|]]].
exact(withdrawal_scan_catalog_frame mid q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cm).
Qed.
End Qz2da0.

Module Qz2da1.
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


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz2e9 Qz327.
Local Abbreviation mark:=(binding_name "sender").
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Import Qz1dea Qz1df4 Qz1ddf Qz4f5 Qzc7c Qz1454 Qz1010 Qz121e Qz64f Qz64e Qz105f Qzef Qz1c6 Qz1c3.
Import Qz1df5 Qz1de4 Qz784 Qze7.
Local Abbreviation check := (function_body guestFn_check_transaction).
Import Qz1df6 Qz2d83 Qz2d88 Qz2d8a Qz1de1 Qz2325.
Import Qz2d86 Qz2d8b Qz2d8d Qz1631 Qzd2a.
Import Qz2d9d Qz2da0 Qz1dec Qz1de9.
Theorem price_binding_marked_sender input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key h:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start output_init out ->reached output_init out admission_binding p ->
caller_path environment_mark environment_allocation e admission_binding p ->lower<=clock e ->
w2n sponge_frontier<=w2n bs ->w2n bs<=floor ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->
has_word p(strlit "sender")key ->aligned 3 key ->w2n h<=w2n key ->sender_empty_rows p tx h ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->
exists bound,child_run admission_binding p after_check bound /\caller_path environment_mark environment_allocation e after_check bound /\
has_word bound(strlit "sender")key /\sender_read_before_edit bound tx key /\
ordinary_mark_layout bs pl rows n bo arr tx log buf regions bound /\withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor /\
(forall storage,w2n bs<=w2n arr ->w2n arr+128<=floor ->w2n tx+72<=w2n storage ->
storage_root_cells tx storage p ->storage_root_cells tx storage bound).
Proof.
intros regions D start U P Out Site Path Cut SB Floor Code Tx Low Buf Fit Q Sender Al HKey Empty Lp Cp.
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
destruct(admission_sender_marked_tail input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor key h value
D U P (reached_trans _ _ _ _ _ _ Out Here) Run ltac:(lia) SB Floor ltac:(lia) Low Buf ltac:(lia) Se Al HKey Empty Q Lp Ce)
as(next & last & Visit & End & Final & Send & Sm & Lm & Cm).
pose proof Empty as(_ & Htx & _).
destruct(marked_admission_suffix input ctxt s0 k out next last value bs pl rows n bo arr tx log buf c dir floor key D
Out (reached_trans _ _ _ _ _ _ Here Visit) Floor Low Buf Code Tx Al ltac:(lia) End (conj Lm(conj Cm Sm)))as(Lz & Cz & Sz).
set(bound:=set_var(strlit "price")value(set_locals(locals p)z))in *.
exists bound;split;[exact Edge|split;[exact Tail|]].
split;[unfold bound,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender|].
split;[change(sender_read_before_edit(state_frame z)tx key);rewrite Final;exact Sz|].
split;[change(ordinary_mark_layout bs pl rows n bo arr tx log buf regions(state_frame z));rewrite Final;exact Lz|].
split;[exact(withdrawal_scan_catalog_frame last bound _ _ _ _ _ _ _ _ _ _ _ _ Final Cz)|].
intros storage Ord Fl Above Ep.
exact(proj2(proj2(ordinary_check_storage input ctxt s0 k out en z lower bs pl rows n bo arr tx log buf c dir floor key storage value
D U P Out Here Run ltac:(lia) SB Ord Code Fl Tx Buf Low Fit Q Se Lp Ce Above Ep))).
Qed.
End Qz2da1.

Module Qz2da2.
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


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz327.
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Import Qz1dea Qz1df4 Qz1ddf Qz4f5 Qzc7c Qz1454 Qz1010 Qz121e Qz64f Qz64e Qz105f Qzef Qz1c6 Qz1c3.
Import Qz1df5 Qz1de4 Qz784 Qze7.
Import Qz1df6 Qz1099.
Local Abbreviation mark:=(binding_name "acct").
Definition second_account_site:=match first_before mark environment_mark after_check with Some q=>q|None=>Skip end.
Import Qz1df9 Qz1df8 Qz1de1 Qz158.
Import Qz2d84 Qz2d86 Qz2d87 Qz1631.
Import Qz2d9f Qz1ded Qz1dec.
Theorem second_account_marked_return input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start output_init out ->reached output_init out after_check p ->
caller_path environment_mark environment_allocation e after_check p ->lower<=clock e ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n arr ->w2n(block_key_address bs)+52<=w2n arr+128 ->
w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word p(strlit "sender")key ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->
sender_read_before_edit p tx key ->
exists bound,reached after_check p second_account_tail bound /\
caller_path environment_mark environment_allocation e second_account_tail bound /\
has_word bound(strlit "sender")key /\ordinary_mark_layout bs pl rows n bo arr tx log buf regions bound /\
withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor /\sender_read_before_edit bound tx key /\
(forall storage,w2n tx+72<=w2n storage ->storage_root_cells tx storage p ->storage_root_cells tx storage bound).
Proof.
intros regions D start U P Out Site Path Cut SB Order Key Fl Tx Low Buf Fit Q Sender Layout Scan Marked.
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
destruct(ordinary_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D (reached_trans _ _ _ _ _ _ Out Here) Nib Nlo SB ltac:(lia) ltac:(lia) ltac:(intros b len [[_ Hi]|[-> ->]];lia)
Low Buf ltac:(lia) U P Ls Ce Q Name Run ltac:(lia))as(Lz & Cz & _).
assert(MarkEn:sender_read_before_edit en tx key).
{ change(sender_read_before_edit s tx key);refine(sender_read_carry p s tx key _ _ _ _ Marked).
- rewrite(f_equal snd Data:globals s=globals p);reflexivity.
- rewrite(proj2 Ms);exact(eq_sym(proj2 Mp)).
- exact(Qze50.reached_byte_order _ _ _ _ (cut_path_reaches _ _ _ _ _ Head)).
- intros;rewrite(f_equal fst Data:memory s=memory p);reflexivity. }
pose proof(account_marked_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D (reached_trans _ _ _ _ _ _ Out Here) Nib Nlo SB ltac:(lia) ltac:(lia) ltac:(intros b len [[_ Hi]|[-> ->]];lia)
Low Buf ltac:(lia) U P Ls Ce Q Name (or_introl MarkEn) Run ltac:(lia))as Ez.
split;[exact Lz|split;[exact(withdrawal_scan_catalog_frame z (set_var(strlit "acct")value(set_locals(locals s)z)) _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)|split;[exact Ez|]]].
intros storage Above Empty.
assert(Ee:storage_root_cells tx storage en).
{ change(storage_root_cells tx storage s);unfold storage_root_cells,root_known_empty,gas_cell;rewrite(f_equal fst Data:memory s=memory p);exact Empty. }
exact(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key storage value
D (reached_trans _ _ _ _ _ _ Out Here) Nib Nlo SB ltac:(lia) ltac:(lia) ltac:(intros b len [[_ Hi]|[-> ->]];lia)
Low Buf ltac:(lia) U P Ls Ce Q Name Run ltac:(lia) ltac:(lia) Above Ee).
Qed.
End Qz2da2.

Module Qz2da3.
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

Import Qz114b Qz114a Qz1156 Qz1136 Qz107e Qz1157 Qz1194.

Import Qz1621 Qz1620 Qz1390 Qzc06.

Import Qz15c8 Qzdef Qz1148 Qz11e5 Qz115c Qz13bb Qzcde Qzaa1 Qz9d Qza9f Qz13a0.
Import panLang.
Import Qz3 Qz8c3 Qz8d5 Qz662.
Local Abbreviation body:=(function_body guestFn_get_code).

Import Qz1ddf Qz1de1 Qz1de0 Qz158.
Import Qz1dee Qz1ded Qz1dec Qzd5f Qzf79 Qz10e4 Qz8c2 Qz6a6 Qz8c5.
Import Qz1deb Qz1dd6 Qz10cb Qz1de8 Qz676 Qz5b0 Qz425 Qz189 Qz16b Qz581 Qz199a Qze9a Qz14e Qz67 Qz151 Qz70b Qz53c.
Import Qz1def Qz70d Qz674.
Import Qz15e6 Qzd52.
Import Qz1df0.
Import Qz1df1.
Lemma sender_phase_high {F}(s t:state 64 F)bs pl rows count bo arr tx log buf extra key live:
ordinary_mark_layout bs pl rows count bo arr tx log buf extra s ->extra key 24 ->aligned 3 key ->w2n bs<=w2n key ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall x,w2n bs<=w2n x ->memory t x=memory s x) ->sender_phase live s tx key ->sender_phase live t tx key.
Proof.
intros ((h & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & Unique & Gr & Range) & Ext & Apart)
Own Al Above G D E Keep Phase.
rename h into hp;rename Ptr into Hp.
set(solo:=sender_regions(fun _ _=>False)key).
assert(Q:query_owned solo key)by(apply allocated_sender_query;[exact Al|pose proof(Ext hp Hp key 24 Own);pose proof(w2n_lt hp);lia]).
assert(Cells:forall x,transaction_peer_cell bs pl rows count bo arr tx log buf solo s x ->memory t x=memory s x).
{ intros x Geo;destruct(Geo hp old fresh Hp Bl Tr Gr)as(b & len & Owner & Lo & End);apply Keep.
destruct Owner as[(-> & ->)|[[No|(-> & ->)]|(q & I & Bytes & Seg)]];try contradiction;[lia|pose proof(Ext hp Hp key 24 Own);lia|].
destruct(proj1 Gr q (in_or_app _ _ _ (or_intror I)))as(Ready & Sep).
destruct(instance_span s hp q b len Ready Seg)as(B & Top).
assert(Prefix:segment_apart(n2w 88)(w2n bs+80-88)b len).
{ apply Sep;[left;unfold withdrawal_block_regions;right;right;right;right;right;auto|exact Seg]. }
unfold segment_apart in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix.
destruct Ready as(Base & _);unfold sourceBase in Base;lia. }
destruct live.
- exact(sender_present_transport bs pl rows count bo arr tx log buf key s t ltac:(pose proof(w2n_lt hp);lia) Q G D E Cells Phase).
- refine(sender_read_carry s t tx key G D E _ Phase).
intros r ks ns o R O Vw x X;apply Cells.
exact(sender_cells_peer bs pl rows count bo arr tx log buf solo s key r ks ns o ltac:(pose proof(w2n_lt hp);lia) Q R O Vw x X).
Qed.
End Qz2da3.

Module Qz2da4.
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

Import Qz114b Qz114a Qz1156 Qz1136 Qz107e Qz1157 Qz1194.

Import Qz1621 Qz1620 Qz1390 Qzc06.

Import Qz15c8 Qzdef Qz1148 Qz11e5 Qz115c Qz13bb Qzcde Qzaa1 Qz9d Qza9f Qz13a0.
Import panLang.
Import Qz3 Qz8c3 Qz8d5 Qz662.
Local Abbreviation body:=(function_body guestFn_get_code).

Import Qz1ddf Qz1de1 Qz1de0 Qz158.
Import Qz1dee Qz1ded Qz1dec Qzd5f Qzf79 Qz10e4 Qz8c2 Qz6a6 Qz8c5.
Import Qz1deb Qz1dd6 Qz10cb Qz1de8 Qz676 Qz5b0 Qz425 Qz189 Qz16b Qz581 Qz199a Qze9a Qz14e Qz67 Qz151 Qz70b Qz53c.
Import Qz1def Qz70d Qz674.
Lemma overlay_value_outside_search {F}(s:state 64 F) hp item ks ns key (extra:word 64->N->Prop):
instance_ready s hp item ->table_bytes item=20 ->table_stride item=24 ->apart_from extra item ->
query_owned extra key ->singleton_sender_view s (table_address item)ks(n2w 24)ns(n2w 1)key ->
~singleton_sender_cells(table_address item)ks(n2w 24)ns(n2w 1)key(node_field_word ns(n2w 1)(n2w 8)).
Proof.
intros(Base & Width & Wide & Min & Ak & An & Ao & End & Shape) Size Str Apart [Fit Query] V.
set(a:=table_arrays_at item)in *;set(cap:=array_capacity a)in *.
assert(Ix:1<=cap)by(unfold cap,array_capacity;lia).
assert(L:exists pos,insertion_table_layout s (table_address item)(array_keys a)(array_nodes a)(array_order a)pos 20 24 cap).
{ rewrite Size,Str in Shape;destruct Shape as[(L & _)|(p & q & ((L & _) & _) & _)];eauto. }
destruct L as(pos & (Lo & Room & Lim) & KL & KN & _ & _ & _ & _ & [_ K] & [_ N] & _).
destruct V as(_ & _ & [_ K'] & [_ N'] & _);rewrite K in K';injection K' as <-;rewrite N in N';injection N' as <-.
set(ns:=array_nodes a)in *.
assert(At8:w2n(node_field_word ns(n2w 1)(n2w 8))=w2n ns+40).
{ rewrite(bounded_node_field ns(n2w 1)(n2w 8) cap ltac:(pose proof(w2n_lt(array_order a));lia) Ix ltac:(change(8<32);lia)).
change(w2n(n2w 1:word 64))with 1;change(w2n(n2w 8:word 64))with 8;lia. }
intros[(off & Off & Header)|[Tag|(j & J & [Stored|Asked])]].
- assert(O:off<=56)by(destruct Off as[<-|[<-|[<-|[<-|[<-|[]]]]]];lia).
rewrite Header,frame_slot_offset in At8 by(pose proof(w2n_lt ns);lia);lia.
- rewrite Tag,(bounded_node_field ns(n2w 1)(n2w 24) cap ltac:(pose proof(w2n_lt(array_order a));lia) Ix ltac:(change(24<32);lia))in At8.
change(w2n(n2w 1:word 64))with 1 in At8;change(w2n(n2w 24:word 64))with 24 in At8;lia.
- destruct(row_query_segment(array_keys a)(n2w 1)20 24 3 cap Ak eq_refl ltac:(lia) Ix
ltac:(pose proof(w2n_lt ns);lia))as(_ & Words).
assert(Q:query_words (array_keys a+n2w 1*n2w 24)%w 20 (node_field_word ns(n2w 1)(n2w 8))).
{ exists j;split;[exact J|rewrite Stored;unfold sender_leaf_key;rewrite(proj1 WORD_ADD_0);reflexivity]. }
destruct(Words _ Q);lia.
- assert(Q:query_words key 20(node_field_word ns(n2w 1)(n2w 8)))by(exists j;auto).
destruct(Query _ Q)as(b & len & R & Low & High).
assert(Seg:instance_segments item ns ((cap+1)*32))by(right;right;left;auto).
specialize(Apart b len ns _ R Seg);unfold segment_apart in Apart;lia.
Qed.
Theorem repeat_overlay_set {F}(s t:state 64 F) bs pl rows count bo arr tx log buf extra tab key value ret:
ordinary_mark_layout bs pl rows count bo arr tx log buf extra s ->
sender_overlay_present s tx key ->gas_cell s tx 16=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
query_owned extra key ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
sender_overlay_present t tx key.
Proof.
intros Group ((Ts & r & rk & rn & Read & View & Lane) & o & ok & onode & Over & Ov) Slot M T K V Q Run.
destruct Over as[OD OS];rewrite Slot in OS;injection OS as <-.
pose proof Group as((hp & old & fresh & Ptr & A & Limit & BsFit & TxFit & Bs & Ts' & Block & Tx & Unique & Gr & Range) & Ext & Apart).
set(row:=Build_record_table 16 20 24 32).
destruct(row_binding_member s tx _ fresh row Tx (or_intror(or_introl eq_refl)))
as(pre & item & post & Eq & ([_ Field] & Size & Str)).
change(gas_cell s tx 16=Word(table_address item))in Field;rewrite Slot in Field;injection Field as Addr.
assert(I:In item (old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Outside:~singleton_sender_cells tab ok (n2w 24) onode (n2w 1) key(node_field_word onode(n2w 1)(n2w 8))).
{ rewrite Addr in Ov|-*;apply(overlay_value_outside_search s hp item ok onode key extra
(proj1(proj1 Gr item I)) Size Str (Apart hp old fresh Ptr Block Tx Gr item I) Q Ov). }
destruct(overlay_set_keeps_read bs pl rows count bo arr tx log buf extra s t tab key value ret Group Slot M T K V Q Run
r rk rn Read View)as(Keep & Header).
set(accept:=fun (base idx:word 64)=>base=onode /\idx=n2w 1).
destruct(resident_sender_set_exact s t tab key (Word value) ret accept M T K V
(singleton_view_index s tab ok (n2w 24) onode (n2w 1) key accept Ov (conj eq_refl eq_refl)) Run)
as(G & base & idx & (-> & ->) & Value & Other).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & E & _).
split.
- split;[rewrite G;exact Ts|exists r,rk,rn].
split;[split;[rewrite D;exact(proj1 Read)|rewrite Header by lia;exact(proj2 Read)]|].
split;[apply(singleton_view_frame s t _ _ _ _ _ _ D E);[intros;apply Keep;left;assumption|exact View]|].
rewrite Keep by(right;reflexivity);exact Lane.
- exists tab,ok,onode;split;[split;[rewrite D;exact OD|rewrite Header by lia;exact Slot]|].
apply(singleton_view_frame s t _ _ _ _ _ _ D E);[|exact Ov].
intros x Cell;apply Other;intro X;subst x;contradiction.
Qed.
End Qz2da4.

Module Qz2da5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qz8b7.
Import Qzd6e Qzd6f Qzd57 Qzd52 Qzdcd Qzd64 Qzd5b Qzd60 Qz6a8 Qz6aa Qz8c5 Qz4f Qz159 Qz4a Qzd5d Qzd5e Qz670 Qzd4 Qz184.
Open Scope N_scope.
Import Qz10e9 Qz10e4 Qzc08 Qzc09 Qzc0c Qzc06 Qz107e Qz6a4.
Import Qz118b Qz1e5c Qz1157 Qz114e Qz1180 Qz114c Qz111f Qz1136 Qz1156 Qz18.
Import Parameters.

Import Qz15c7 Qz15c8.
Import Ast.
Import Qz2d7d Qzdd3 Qz13a0 Qz3 Qz118b Qz54 Qz5 Qz81 Qze1 Qz1 Qz8d7 Qz8f2 Qz6a5 Qz2ac.
Import Qz1def Qz2da4 Qz1df0 Qz1ded Qz1dee Qz1dec Qz15e6.
Theorem journal_set_sender_present {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra tab key value ret:
mapped s ->ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
gas_cell s tx 16=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
extra key 24 ->aligned 3 key ->w2n tx<=w2n key ->
(sender_read_before_edit s tx key \/sender_overlay_present s tx key) ->query_owned extra key ->evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
sender_overlay_present t tx key.
Proof.
intros M Layout Scan Low Past Tx Floor Cell Buf Code J Cap Slot T K V Own Align Above Status Q Run.
pose proof Q as(Fit & Cover).
pose proof Layout as((hp & old & fresh & H & A & Limit & BsFit & TxFit & Bs & Ts & Bl & Tr & _) & Bounds & _).
destruct(returning_jset_writer (function_body guestFn_jset)s s t hp log tab key value ret M H Limit
ltac:(pose proof(w2n_lt hp);lia) J Cap T K V(reached_root _ _)Run)
as(en & fin & rv & next & count & At & Body & Frame & _ & Te & Ke & Ve & Al & Span & _ & Gl & Dom & Byte & Write).
assert(Hn:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
destruct(ordinary_journal_frame s en bs pl rows n bo arr tx log hp next buf cell dir floor extra
M Layout Scan H Hn Al Span Low Past Tx Floor Dom Byte Write
ltac:(intros nm [<-|[<-|[<-|[<-|[]]]]];rewrite Gl,!FLOOKUP_UPDATE;reflexivity))as(Le & Ce).
set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
assert(Se:gas_cell en tx(record_offset row)=Word tab).
{ change(memory en(tx+n2w 16)%w=Word tab);rewrite Write;[exact Slot| |];
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
set(solo:=sender_regions(fun _ _=>False)key).
assert(Ticket:query_owned solo key)by(apply allocated_sender_query;[exact Align|pose proof(Bounds hp H key 24 Own);pose proof(w2n_lt hp);lia]).
assert(G:FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
assert(PeerKeep:forall x,transaction_peer_cell bs pl rows n bo arr tx log buf solo s x ->memory en x=memory s x).
{ intros x Geo;destruct(sender_peer_extent bs pl rows n bo arr tx log buf key s extra hp Layout H Own ltac:(lia) Above x Geo);apply Write;assumption. }
change(sender_overlay_present(state_frame t)tx key);rewrite Frame.
destruct Status as[Empty|Present].
- refine(first_overlay_set bs pl rows n bo arr tx log buf extra en fin tab key value rv Le _ Align Se
(path_mapped _ _ _ _ M At) Te Ke Ve Q Body).
refine(sender_read_carry s en tx key G Dom Byte _ Empty).
intros r ks ns o R O Vw x X;apply PeerKeep.
exact(sender_cells_peer bs pl rows n bo arr tx log buf solo s key r ks ns o ltac:(pose proof(w2n_lt hp);lia) Ticket R O Vw x X).
- refine(repeat_overlay_set en fin bs pl rows n bo arr tx log buf extra tab key value rv Le _ Se
(path_mapped _ _ _ _ M At) Te Ke Ve Q Body).
exact(sender_present_transport bs pl rows n bo arr tx log buf key s en ltac:(pose proof(w2n_lt hp);lia) Ticket G Dom Byte PeerKeep Present).
Qed.
End Qz2da5.

Module Qz2da6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qz8b7.
Import Qzd6e Qzd6f Qzd57 Qzd52 Qzdcd Qzd64 Qzd5b Qzd60 Qz6a8 Qz6aa Qz8c5 Qz4f Qz159 Qz4a Qzd5d Qzd5e Qz670 Qzd4 Qz184.
Open Scope N_scope.
Import Qz10e9 Qz10e4 Qzc08 Qzc09 Qzc0c Qzc06 Qz107e Qz6a4.
Import Qz118b Qz1e5c Qz1157 Qz114e Qz1180 Qz114c Qz111f Qz1136 Qz1156 Qz18.
Import Parameters.

Import Qz15c7 Qz15c8.
Import Ast.
Import Qz2d7d Qzdd3 Qz13a0 Qz3 Qz118b Qz54 Qz5 Qz81 Qz1 Qz8d7 Qz8f2 Qz6a5 Qz2ac.
Import Qz2d7e Qz2d7f Qzdd7 Qz679 Qz1c6 Qz8c3 Qz8c5 Qze1 Qz8f.
Import extra.
Import Qz2da5 Qz1def Qz1dec.
Theorem ordinary_write_sender_present {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra expr out key value:
mapped s ->ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
eval s expr=Some(ValWord key) ->eval s out=Some(ValWord value) ->
extra key 24 ->aligned 3 key ->w2n tx<=w2n key ->
(sender_read_before_edit s tx key \/sender_overlay_present s tx key) ->query_owned extra key ->evaluate(withdrawal_write_call TransactionWrite expr out,s)=(None,t) ->
sender_overlay_present t tx key.
Proof.
intros M Layout Scan Low Past Tx Floor Cell Buf Code J Cap K V Own Align Above Status Q Run.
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
exact(journal_set_sender_present en z bs pl rows n bo arr tx log buf cell dir floor extra tab key value rv
M Layout Ce Low Past Tx Floor Cell Buf Code J Cap (proj2 Slot) eq_refl eq_refl eq_refl Own Align Above Status Q Body).
Qed.
End Qz2da6.

Module Qz2da7.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz184 Qz54 Qz4f Qz44f Qze97 Qz1281 Qze2f Qzc08.
Open Scope N_scope.
Import Qz1403 Qze98 Qzebc Qzd4 Qz1.
Import Qze99 Qzef0 Qz19f3 Qzeed Qzc06 Qz670 Qz4a.
Import Qz19fc Qz19fb.
Import Qz1f8a Qz140a.
Import Qz6a5 Qz1f8b Qzc0c Qz6aa Qz6a4 Qzd64 Qz159.
Import alignment.
Import Qz5 Qz3 Qz1f8c Qzf84 Qzf83 Qzf15 Qz18 Qzdf2 Qz4a Qz1 Qz670 Qz17c Qz889 Qzc49 Qzc06 Qz54b.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz662 Qz8c5 Qzd5d Qzd5e Qzd5f Qzd60 Qzed2 Qz663 Qzd71 Qzc09 Qzc0c.
Import Qz8c3 Qz1f8f.
Import Qz67 Qzdd8 Qzdd7 Qzdd6 Qz4f5 Qz64 Qz906 Qzd6a Qz7 Qz1c6 Qz8c Qz16a.
Import Qz1fb1.
Section Commit.
Context {F:Type}(Pre P:state 64 F->Prop)(addr:word 64).
Hypothesis PreFrame:forall s t,state_frame t=state_frame s ->Pre s ->Pre t.
Hypothesis Data:data_stable P.
Hypothesis Put:forall s t e1 e2 val,mapped s ->P s ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->
evaluate(withdrawal_write_call TransactionWrite e1 e2,s)=(None,t) ->P t.
Hypothesis Clear:forall s t rv,mapped s ->P s ->evaluate(function_body guestFn_destroy_storage,s)=(Some(panSem.Return rv),t) ->P t.
Hypothesis First:forall s t e1 e2 val,mapped s ->Pre s ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->
evaluate(withdrawal_write_call TransactionWrite e1 e2,s)=(None,t) ->P t.
Local Lemma frame s t:state_frame t=state_frame s ->P s ->P t.
Proof. intros E;apply(Data s t (f_equal (@memory _ _)E)(f_equal (@globals _ _)E)(f_equal (@memaddrs _ _)E)(f_equal (@be _ _)E)). Qed.
Local Lemma first_call s t val e1 e2:mapped s ->Pre s ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->
evaluate(withdraw_call(strlit "set_account")[e1;e2],s)=(None,t) ->P t.
Proof.
intros M W A V Run;destruct(withdraw_binary s t (strlit "set_account") e1 e2 (function_body guestFn_set_account) addr val (proj1 M)ltac:(vm_compute;reflexivity)A V Run)
as(en & fin & rv & E & K & Va & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
destruct(returning_sequence(withdrawal_write_call TransactionWrite (Var Local(strlit "addr"))(Var Local(strlit "a"))) _ en fin rv eq_refl E)as(u & Call & End).
exact(frame u t(eq_trans Exit(direct_return_frame _ _ _ _ End))(First en u (Var Local(strlit "addr"))(Var Local(strlit "a")) val Me(PreFrame s en Entry W)K Va Call)).
Qed.
Theorem first_commit_post s t val ret:mapped s ->Pre s ->has_word s(strlit "addr")addr ->has_word s(strlit "a")val ->
evaluate(function_body guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->P t.
Proof.
intros M S A V Run;destruct(returning_sequence(withdraw_call(strlit "set_account")[Var Local(strlit "addr");Var Local(strlit "a")]) _ s t ret eq_refl Run)as(u & Write & Rest).
pose proof(first_call s u val (Var Local(strlit "addr"))(Var Local(strlit "a")) M S A V Write)as U.
pose proof(mapped_preserved _ _ _ _ Write M)as Mu.
assert(Au:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Write);exact A).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Rest)as(vs & pc & ls & sh & v & mid & last & Args & L & Call & Tail & ->).
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 Mu)Call)as Reads end.
injection Reads as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & B & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Up:P b)by(exact(Data u b Mem G D B U)).
assert(Ab:has_word b(strlit "addr")addr)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Au).
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Call Mu)).
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q b last ret eq_refl Tail)as(z & Test & End)end.
lazymatch goal with |- P ?fin=>apply(frame last fin eq_refl) end;apply(frame z last(direct_return_frame _ _ _ _ End)).
destruct(if_or_skip _ _ _ _ Test)as[(bit & _ & _ & Destroy)| ->];[|exact Up].
destruct(withdraw_unary b z (strlit "destroy_account") (Var Local(strlit "addr")) (strlit "addr")(function_body guestFn_destroy_account)addr (proj1 Mb)ltac:(vm_compute;reflexivity) Ab Destroy)as(en & fin & v0 & E & Addr & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mb).
exact(frame fin z Exit(ProofBatch0090.Qz1fb1.destroy_returns P addr Data Put Clear en fin v0 Me(frame b en Entry Up)Addr E)).
Qed.

End Commit.
End Qz2da7.

Module Qz2da8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qz8b7.
Import Qzd6e Qzd6f Qzd57 Qzd52 Qzdcd Qzd64 Qzd5b Qzd60 Qz6a8 Qz6aa Qz8c5 Qz4f Qz159 Qz4a Qzd5d Qzd5e Qz670 Qzd4 Qz184.
Open Scope N_scope.
Import Qz10e9 Qz10e4 Qzc08 Qzc09 Qzc0c Qzc06 Qz107e Qz6a4.
Import Qz118b Qz1e5c Qz1157 Qz114e Qz1180 Qz114c Qz111f Qz1136 Qz1156 Qz18.
Import Parameters.

Import Qz15c7 Qz15c8.
Import Ast.
Import Qz2d7d Qzdd3 Qz13a0 Qz3 Qz118b Qz54 Qz5 Qz81 Qz1 Qz8d7 Qz8f2 Qz6a5 Qz2ac.
Import Qz2d7e Qz2d7f Qzdd7 Qz679 Qz1c6 Qz8c3 Qz8c5 Qze1 Qz8f.
Import extra.
Import Qz2d80 Qz1ddc Qz1fb1 Qzd6a Qz158 Qzdd6 Qz55.
Import Qzdd1 Qzdd8 Qz67 Qz1c6 Qzf0 Qz906.
Import Qz2d81 Qz2da6 Qz2da7 Qz1df0 Qz1def Qz1dec Qz15e6 Qz1ded.
Section SenderCommit.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(extra:word 64->N->Prop)(key storage:word 64).
Local Abbreviation layout := (ordinary_mark_layout bs pl rows n bo arr tx log buf extra).
Local Abbreviation scan s := (withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor).
Local Abbreviation inv := (sender_commit_invariant bs pl rows n bo arr tx log buf cell dir floor extra storage (F:=F)).
Local Abbreviation status s := (sender_read_before_edit s tx key \/sender_overlay_present s tx key).
Theorem sender_commit_present (s t:state 64 F) val ret:
mapped s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
extra key 24 ->aligned 3 key ->w2n tx<=w2n key ->query_owned extra key ->inv s ->status s ->has_word s(strlit "addr")key ->has_word s(strlit "a")val ->
evaluate(function_body guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->
sender_overlay_present t tx key.
Proof.
intros M Low Past Tx Floor Cell Buf Code Own Al Above Q Inv Status Addr Value Run.
set(Pre:=fun u:state 64 F=>inv u /\status u).
set(Post:=fun u:state 64 F=>exists v,mapped v /\memory_globals u=memory_globals v /\memaddrs u=memaddrs v /\be u=be v /\
inv v /\sender_overlay_present v tx key).
assert(PreFrame:forall u v,state_frame v=state_frame u ->Pre u ->Pre v).
{ intros u v Frame [I S];split;[exact(sender_commit_frame bs pl rows n bo arr tx log buf cell dir floor extra storage u v Frame I)|].
change(status(state_frame v));rewrite Frame;exact S. }
assert(Data:data_stable Post).
{ intros u v Mem Gl Dom Be (x & Mx & D & B & E & Invx & W);exists x;unfold memory_globals in *;rewrite Mem,Gl,Dom,Be;auto 8. }
assert(Get:forall u,Post u ->inv u /\sender_overlay_present u tx key).
{ intros u (v & Mv & D & Dom & Byte & (Lv & Cv & J & Cap & Sl & Rt) & W).
destruct(ordinary_lookup_data v u bs pl rows n bo arr tx log buf extra cell dir floor Mv D Dom Byte Lv Cv)as(Lu & Cu).
pose proof(f_equal fst D:memory u=memory v)as Mem;pose proof(f_equal snd D:globals u=globals v)as Gl.
split;[unfold sender_commit_invariant,root_known_empty,gas_cell;rewrite Mem,Gl;auto 8|].
pose proof Lv as((hp & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & _) & Ext & _).
refine(sender_present_transport bs pl rows n bo arr tx log buf key v u ltac:(pose proof(w2n_lt hp);lia) _
ltac:(rewrite Gl;reflexivity) Dom Byte _ W).
- apply allocated_sender_query;[exact Al|pose proof(Ext hp Ptr key 24 Own);pose proof(w2n_lt hp);lia].
- intros;rewrite Mem;reflexivity. }
assert(Write:forall u v e1 e2 value,mapped u ->Pre u ->eval u e1=Some(ValWord key) ->eval u e2=Some(ValWord value) ->
evaluate(withdrawal_write_call TransactionWrite e1 e2,u)=(None,v) ->Post v).
{ intros u v e1 e2 value Mu ((Lu & Cu & J & Cap & Sl & Rt) & S) A V Write.
pose proof(ordinary_write_sender_present u v bs pl rows n bo arr tx log buf cell dir floor extra e1 e2 key value
Mu Lu Cu Low Past Tx Floor Cell Buf Code J Cap A V Own Al Above S Q Write)as Pres.
destruct(ordinary_sender_write_call u v bs pl rows n bo arr tx log buf cell dir floor extra e1 e2 key value
Mu Lu Cu Low Past Tx Floor Cell Buf Code J Cap A V Q Write)as(Lv & Cv & Jv & Capv & Store & Words).
destruct(Store storage Sl)as(Sv & Root).
exists v;split;[exact(mapped_preserved _ _ _ _ Write Mu)|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
split;[unfold sender_commit_invariant,root_known_empty;rewrite Root;auto 8|exact Pres]. }
refine(proj2(Get t _)).
refine(first_commit_post Pre Post key PreFrame Data _ _ Write s t val ret M (conj Inv Status) Addr Value Run).
- intros u v e1 e2 value Mu Pu A V Wr;destruct(Get u Pu)as(I & Present).
exact(Write u v e1 e2 value Mu (conj I(or_intror Present)) A V Wr).
- intros u v rv Mu Pu Clear;destruct(Get u Pu)as((Lu & Cu & J & Cap & Sl & Rt) & W).
pose proof Lu as((h & os & fs & Hp & Align & Lim & Bf & Tf & Bs & Ts & Bl & Tr & _) & _).
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(row_binding_member _ _ _ _ _ Tr InPeer)as(xs & q & ys & Eq & (Access & Field) & _).
assert(Empty:empty_transaction_storage u)by(exists tx,storage;exact(conj Ts(conj(conj Access Sl) Rt))).
pose proof(destroy_storage_empty_frame u v rv Mu Empty Clear)as E.
destruct(evaluate_invariants _ _ _ _ Clear)as(D & _ & B & _);exact(Data u v (f_equal fst E)(f_equal snd E) D B Pu).
Qed.
Theorem sender_commit_tail_present (s t:state 64 F) val ret:
mapped s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
extra key 24 ->aligned 3 key ->w2n tx<=w2n key ->query_owned extra key ->inv s ->status s ->has_word s(strlit "addr")key ->has_word s(strlit "a")val ->
evaluate(commit_balance,s)=(Some(panSem.Return ret),t) ->
sender_overlay_present t tx key.
Proof.
intros M Low Past Tx Floor Cell Buf Code Own Al Above Q Inv Status Addr Value Run.
destruct(returning_sequence _ _ s t ret (eq_refl:falls_through(withdraw_call(strlit "modify_state_commit")
[panLang.Var panLang.Local(strlit "addr");panLang.Var panLang.Local(strlit "a")])=true)Run)as(u & Call & End).
destruct(withdraw_binary s u (strlit "modify_state_commit") (panLang.Var panLang.Local(strlit "addr")) (panLang.Var panLang.Local(strlit "a")) (function_body guestFn_modify_state_commit) key val
(proj1 M) ltac:(vm_compute;reflexivity) Addr Value Call)as(en & fin & rv & Body & A & V & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(StatE:status en)by(change(status(state_frame en));rewrite Entry;exact Status).
pose proof(sender_commit_present en fin val rv Me Low Past Tx Floor Cell Buf Code Own Al Above Q
(sender_commit_frame bs pl rows n bo arr tx log buf cell dir floor extra storage s en Entry Inv) StatE A V Body)as Present.
pose proof(eq_trans(direct_return_frame _ _ _ _ End)Exit)as Last.
change(sender_overlay_present(state_frame t)tx key);rewrite Last;exact Present.
Qed.
End SenderCommit.
End Qz2da8.

Module Qz2da9.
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


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz327.
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Import Qz1dea Qz1df4 Qz1ddf Qz4f5 Qzc7c Qz1454 Qz1010 Qz121e Qz64f Qz64e Qz105f Qzef Qz1c6 Qz1c3.
Import Qz1df5 Qz1de4 Qz784 Qze7.
Import Qz1df6.
Import Qz2310 Qz109e Qzdd1 Qz2311 Qz1099 Qzddd.
Import Qz1de1 Qz1df8 Qz2d7b.
Import Qz1dd7 Qz2d9f Qz1def Qz1df1.
Theorem sender_mutation_phase input ctxt s0 k out s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key live (regions:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start output_init out ->reached output_init out(sender_edit_body balance)s ->
(forall en nib,reached output_init out(function_body guestFn_get_account)en ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
forall b len,regions b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->has_word s(strlit "addr")key ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
regions key 24 ->aligned 3 key ->sender_phase live s tx key ->
evaluate(sender_edit_body balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
exists mid fin,reached(sender_edit_body balance)s commit_balance mid /\
evaluate(commit_balance,mid)=(Some(panSem.Return rv),fin) /\state_frame t=state_frame fin /\clock t=clock fin /\
ordinary_mark_layout bs pl rows n bo arr tx log buf regions mid /\
withdrawal_scan_catalog mid bs pl rows n bo arr tx log buf cell dir floor /\
sender_phase live mid tx key /\
has_word mid(strlit "addr")key /\ (exists copied,has_word mid(strlit "a")copied) /\
forall storage,w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->storage_root_cells tx storage s ->storage_root_cells tx storage mid.
Proof.
intros D start U P Out Site EF SB Floor Cell Buf Key Fit Q Addr Layout Scan Own AlignKey Phase Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as R.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M R)as Ms.
pose proof(reached_root(sender_edit_body balance)s)as Self;rewrite sender_edit_shape in Self at 2;rewrite sender_edit_shape in Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Self Run)
as(vs & pc & ls & rt & value & z & fin & Args & Look & Enter & Get & Next & Rest & Exit & Time).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Ms) Fn Look)as ->.
rewrite(proj1 Ms)in Look;destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(v & -> & Name & _).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(output_nibble_order input ctxt s0 k out _ en D Out (reached_trans _ _ _ _ _ _ Site Enter))as(owner & nib & B & Nib & Nlo).
pose proof Layout as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _);change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as <-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)
by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).
pose proof(evaluate_clock _ _ _ _ Rest)as Rem;change(clock fin<=clock z)in Rem.
destruct(ordinary_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key value
D (reached_trans _ _ _ _ _ _ R Enter) Nib Nlo SB ltac:(lia) ltac:(lia)
(EF en nib (reached_trans _ _ _ _ _ _ Site Enter) Nib Nlo) Cell Buf Key U P Layout Ce Q Name Get ltac:(lia))
as(Lz & Cz & Kz).
assert(PhaseZ:sender_phase live z tx key).
{ destruct live.
- pose proof Layout as((hp & os & fs & Ptr & A & Hi & _) & _).
destruct(account_overlay_frame en z value key hp (fun _=>True) (path_mapped _ _ _ _ Ms Enter) Name Ptr A Hi
(present_sender_pair en tx key (fun _=>True) Phase) Get)as(_ & Words & _).
destruct(evaluate_invariants _ _ _ _ Get)as(Dom & _ & Byte & _).
pose proof Layout as((_ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _) & _).
pose proof Lz as((_ & _ & _ & _ & _ & _ & _ & _ & _ & Tz & _) & _).
apply(sender_phase_older en z bs pl rows n bo arr tx log buf regions hp key true Layout Ptr Own AlignKey
ltac:(change(FLOOKUP(globals z)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"));congruence) Dom Byte
(fun x Top=>Words x Logic.I Top) Phase).
- exact(account_marked_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key value
D (reached_trans _ _ _ _ _ _ R Enter) Nib Nlo SB ltac:(lia) ltac:(lia)
(EF en nib (reached_trans _ _ _ _ _ _ Site Enter) Nib Nlo) Cell Buf Key U P Layout Ce Q Name (or_introl Phase) Get ltac:(lia)). }
assert(Amount:sender_amount_width b balance).
{ intros Bal x X;apply(reached_edit_amount start s balance (proj1 M) R Bal x);unfold b in X;cbn [set_var set_locals locals]in X;rewrite FLOOKUP_UPDATE in X;exact X. }
pose proof Lz as(Group & Bounds & _);pose proof Group as(h & _ & _ & Hp & _ & Limit & _).
destruct(sender_edit_commit_arguments _ s b fin balance h rv Ms Next Hp Limit Amount Rest)as(mid & At & Commit & (G & Old) & Room & Copied & LocalAddr).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
pose proof(path_mapped _ _ _ _ Ms At)as Mm.
set(top:=heap_next h(n2w 56))in *.
assert(Ht:heap_ptr_at mid top)by(unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Cb:withdrawal_scan_catalog b bs pl rows n bo arr tx log buf cell dir floor)
by(exact(withdrawal_scan_catalog_frame z b _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)).
assert(Dm:memaddrs mid=memaddrs b)by(rewrite(proj2 Mm);exact(eq_sym(proj2 Mb))).
assert(Be:be mid=be b)by(rewrite(Qze50.reached_byte_order _ _ _ _ At);symmetry;exact(Qze50.reached_byte_order _ _ _ _ Next)).
destruct(active_catalog_older_frame b mid h top bs pl rows n bo arr tx log buf cell dir floor Mb Group Cb Hp Ht
ltac:(apply aligned_align) ltac:(lia) Dm Be (fun a _ E=>Old a E)
ltac:(intros nm [<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity))as(Gm & Cm).
exists mid,fin;split;[exact At|split;[exact Commit|split;[exact Exit|split;[exact Time|split]]]].
- exact(ordinary_mark_layout_older b mid bs pl rows n bo arr tx log buf regions h top Lz Gm Hp Ht ltac:(lia) Dm Be(fun a _ E=>Old a E)).
- split;[exact Cm|split].
+ exact(sender_phase_older b mid bs pl rows n bo arr tx log buf regions h key live Lz Hp Own AlignKey
ltac:(rewrite G,FLOOKUP_UPDATE;reflexivity) Dm Be Old PhaseZ).
+ split.
* unfold has_word;rewrite LocalAddr;unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
* split;[exists h;exact Copied|]. intros storage Ltx Above Empty.
pose proof(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key storage value
D (reached_trans _ _ _ _ _ _ R Enter) Nib Nlo SB ltac:(lia) ltac:(lia)
(EF en nib (reached_trans _ _ _ _ _ _ Site Enter) Nib Nlo) Cell Buf Key U P Layout Ce Q Name Get ltac:(lia) Ltx Above Empty)as Ez.
exact(storage_root_older bs pl rows n bo arr tx log buf storage regions b mid h Lz Hp Ltx Above Ez (fun a _ E=>Old a E)).
Qed.
End Qz2da9.

Module Qz2daa.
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


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz327.
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Import Qz1dea Qz1df4 Qz1ddf Qz4f5 Qzc7c Qz1454 Qz1010 Qz121e Qz64f Qz64e Qz105f Qzef Qz1c6 Qz1c3.
Import Qz1df5 Qz1de4 Qz784 Qze7.
Import Qz1df6.
Import Qz2310 Qz109e Qzdd1 Qz2311 Qz1099 Qzddd.
Import Qz1de1 Qz1df8 Qz2d7b.
Import Qz2d7c Qz2d81 Qz2325 Qzd52 Qz10aa Qz158.
Import Qz2da8 Qz1df1 Qz1def Qz1dec Qz2da9.
Theorem returning_edit_sender_present input ctxt s0 k out price s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key storage live (regions:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start output_init out ->reached output_init out admission_binding price ->
reached admission_binding price(sender_edit_body balance)s ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
(forall en nib,reached output_init out(function_body guestFn_get_account)en ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
forall b len,regions b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word s(strlit "addr")key ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n tx+72<=w2n storage ->storage_root_cells tx storage s ->
regions key 24 ->aligned 3 key ->w2n tx<=w2n key ->sender_phase live s tx key ->
evaluate(sender_edit_body balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
sender_overlay_present t tx key.
Proof.
intros D start U P Out Price Site Bo Journal EF SB Bs Arr Floor Tx Cell Buf Code Fit Q Addr Layout Scan Above Empty Own AlignKey KeyLow Phase Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Out Price)as Rp.
pose proof(reached_trans _ _ _ _ _ _ Price Site)as Inner.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(sender_mutation_phase input ctxt s0 k out s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key live regions
D U P Out Inner EF SB ltac:(lia) Cell Buf Code Fit Q Addr Layout Scan Own AlignKey Phase Run Cut)
as(mid & fin & Visit & Commit & Exit & Time & Lm & Cm & PhaseM & A & (copied & V) & Root).
destruct(price_journal_and_key start price lower bo M (declaration_base _ _ _ D) U P Rp
ltac:(pose proof(path_clock_bound _ _ _ _ Site);pose proof(evaluate_clock _ _ _ _ Run);lia) Bo)
as(scratch & actual & Order & Before & Globals).
destruct(Globals _ _ Site)as(Js & Cs & Sk);rewrite Journal in Js;injection Js as <-.
pose proof Layout as((_ & _ & _ & _ & _ & _ & _ & _ & B & _) & _).
pose proof(initialized_output_storage_order input ctxt s0 k out _ s bs scratch D Out Inner B Sk)as Ls.
destruct(Globals _ _ (reached_trans _ _ _ _ _ _ Site Visit))as(Jm & Cap & _).
destruct(Root storage ltac:(lia) Above Empty)as(Slot & Zero).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Rp(reached_trans _ _ _ _ _ _ Site Visit)))as Mm.
assert(Status:sender_read_before_edit mid tx key \/sender_overlay_present mid tx key)by(destruct live;[right|left];exact PhaseM).
pose proof(sender_commit_tail_present bs pl rows n bo arr tx log buf cell dir floor regions key storage mid fin copied rv Mm
ltac:(lia) ltac:(lia) Tx Floor Cell Buf Code Own AlignKey KeyLow Q (conj Lm(conj Cm(conj Jm(conj Cap(conj Slot Zero))))) Status A V Commit)as Present.
change(sender_overlay_present(state_frame t)tx key);rewrite Exit;exact Present.
Qed.
End Qz2daa.

Module Qz2dab.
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
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz327.
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Import Qz1dea Qz1ddf Qz4f5 Qzc7c Qz1454 Qz1010 Qz121e Qz64f Qz64e Qz105f Qzef Qz1c6 Qz1c3.
Import Qz1df5 Qz1de4 Qz784 Qze7.
Import Qz1df6.
Import Qz109e Qzdd1 Qz2311 Qz1099 Qzddd.
Import Qz1df8 Qz2d7b.
Import Qz2d7c Qz2d81 Qz2325 Qzd52 Qz10aa Qz158.
Import Qz2d82 Qz1df9 Qz1649 Qz1061 Qz101e Qzc14 Qz1de1 Qz1df4 Qz2310.
Import Qz2d83 Qzdd8 Qz1df1 Qz2da3 Qz2daa Qz1def Qz1dec.
Definition balance_mark(p:prog 64):=match p with Seq(Call _ f _) _=>bool_decide(f=strlit "set_account_balance")|_=>false end.
Definition balance_site:=Seq(withdraw_call(strlit "set_account_balance")[Var Local(strlit "sender");Var Local(strlit "bal")])(Seq Skip environment_allocation).
Local Abbreviation cut := (before_mark balance_mark second_account_tail).
Local Definition allowed f := bool_decide(f=strlit "increment_nonce") || bool_decide(f=strlit "calculate_blob_gas_price") || arithmetic_reader 8 f.
Example balance_cut:first_before balance_mark environment_mark second_account_tail=Some balance_site /\
spine_slot balance_mark (strlit "sender") second_account_tail=true /\
checked_frame_control fee_primitive allowed cut=true /\(keeps_local(strlit "sender")cut && nobind(strlit "sender")cut)%bool=true /\
allcalls(strlit "increment_nonce")cut=[[Var Local(strlit "sender")]].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem before_balance_marked input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
let inv:=fun u:state 64 HostMemory.HostMemory=>ordinary_mark_layout bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\storage_root_cells tx storage u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start output_init out ->reached output_init out admission_binding price ->
reached admission_binding price second_account_tail s ->caller_path balance_mark balance_site e second_account_tail s ->
lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word s(strlit "sender")key ->w2n tx+72<=w2n storage ->
aligned 3 key ->w2n tx<=w2n key ->inv s ->sender_read_before_edit s tx key ->
inv e /\exists live,sender_phase live e tx key.
Proof.
intros regions inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above AlignKey KeyLo Init StartW.
set(watch:=fun v:state 64 HostMemory.HostMemory=>exists live,sender_phase live v tx key).
assert(Own:regions key 24)by(right;auto).
set(pair:=fun u=>inv u /\watch u).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Price)as Rp.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Rp Site))as Ms.
destruct(before_mark_frame _ _ _ _ _ Path)as(last & Before & Last).
destruct(before_mark_clock _ _ _ _ _ Path)as(last' & Before' & Clock);rewrite Before in Before';injection Before' as <-.
destruct(price_journal_and_key start price lower bo M (declaration_base _ _ _ D) U P Rp
ltac:(pose proof(path_clock_bound _ _ _ _ Site);pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia) Bo)
as(scratch & actual & _ & _ & Names).
destruct(Names _ _ Site)as(Js & _);rewrite J in Js;injection Js as <-.
assert(Frame:forall u v,state_frame v=state_frame u ->pair u ->pair v).
{ intros u v Fr ((Lu & Cu & Eu) & Wu);split;[|destruct Wu as(live & Phase);exists live;change(sender_phase live(state_frame v)tx key);rewrite Fr;exact Phase]. split;[change(ordinary_mark_layout bs pl rows n bo arr tx log buf regions(state_frame v));rewrite Fr;exact Lu|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Fr Cu)|].
change(storage_root_cells tx storage(state_frame v));rewrite Fr;exact Eu. }
assert(Calls:lexical_frame_calls cut s pair allowed).
{ intros site u f args pc ls rt At Here NamesOk Call z val Exec AtU.
pose proof(lreach_reached _ _ _ _ At)as R;pose proof(enter_observed_call cut s site u _ args pc ls rt R Here Call)as CutVisit.
pose proof(before_mark_call_origins balance_mark second_account_tail s site u f args pc ls rt R Here Call)as Seen.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as Inner.
pose proof(path_mapped _ _ _ _ Ms Seen)as Me.
destruct(Frame (state_frame u) en eq_refl AtU)as((L & Scan & Empty) & Wu).
apply(Frame z (state_frame z) eq_refl).
pose proof(lreach_code _ _ _ _ (proj1 Ms) At)as Cu.
assert(Edit:f=strlit "increment_nonce" ->pair z).
{ intros ->;pose proof(allcalls_reach _ _ _ _ _ _ At Here)as Actual;rewrite(proj2(proj2(proj2(proj2 balance_cut))))in Actual;destruct Actual as[Eq|[]].
assert(Addr:has_word u(strlit "sender")key)by(unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ (proj1(proj2(proj2(proj2 balance_cut)))) At);exact Sender).
destruct(sender_edit_entry false u args pc ls rt key Cu (eq_sym Eq) Addr Call)as(-> & Name).
pose proof(reached_return_time _ _ _ _ CutVisit)as Time;rewrite Before,Exec in Time;cbn[snd]in Time.
destruct(ordinary_returning_sender_edit input ctxt s0 k out price en z lower false val bs pl rows n bo arr tx log buf cell dir floor key storage
D U P Out Price Inner Bo (proj1(Names _ _ Inner)) SB Bs Arr Floor Tx Cell Buf Code Fit Q Name L Scan Above Empty Exec ltac:(lia))
as((Lz & Cz & _ & _ & Sl & Root) & _);split;[exact(conj Lz(conj Cz(conj Sl Root)))|].
destruct Wu as(live & Phase);exists true.
refine(returning_edit_sender_present input ctxt s0 k out price en z lower false val bs pl rows n bo arr tx log buf cell dir floor key storage live regions
D U P Out Price Inner Bo (proj1(Names _ _ Inner)) _ SB Bs Arr Floor Tx Cell Buf Code Fit Q Name L Scan Above Empty
Own AlignKey KeyLo Phase Exec ltac:(lia)).
intros entry nib AtNib Nib NB b len [[_ Hi]|[-> ->]];lia. }
unfold allowed in NamesOk;apply Bool.orb_true_iff in NamesOk as[W|Read].
- apply Bool.orb_true_iff in W as[N|Bl].
+ apply bool_decide_spec in N;exact(Edit N).
+ apply bool_decide_spec in Bl;subst f;destruct Call as(vs & Args & Look & Tick).
assert(Fn:FLOOKUP guest_table(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(blob_price_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(ordinary_admission_price input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions
D Out (reached_trans _ _ _ _ _ _ Price Inner) ltac:(lia) L Scan Exec)as(Lz & Cz & High).
pose proof L as((h & _ & _ & H & _) & _).
split.
2:{ destruct Wu as(live & W);exists live.
pose proof L as((_ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _) & _).
pose proof Lz as((_ & _ & _ & _ & _ & _ & _ & _ & _ & Tz & _) & _).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
exact(sender_phase_high en z bs pl rows n bo arr tx log buf regions key live L Own AlignKey ltac:(lia)
ltac:(rewrite Ts,Tz;reflexivity) Dom Byte High W). }
exact(conj Lz(conj Cz(storage_root_older bs pl rows n bo arr tx log buf storage regions en z h L H ltac:(lia) Above Empty (fun a Lo _=>High a Lo)))).
- destruct Call as(vs & Args & Look & Tick);rewrite Cu in Look;pose proof(arithmetic_reader_sound 8 f Read vs pc ls rt Look en z _ (proj1 Me) Exec)as Data.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
destruct(ordinary_lookup_data en z bs pl rows n bo arr tx log buf regions cell dir floor Me Data Dom Byte L Scan)as(Lz & Cz).
split.
2:{ destruct Wu as(live & W);exists live;pose proof L as((hp & os & fs & Hp & _) & _).
refine(sender_phase_older en z bs pl rows n bo arr tx log buf regions hp key live L Hp Own AlignKey
ltac:(rewrite(f_equal snd Data:globals z=globals en);reflexivity) Dom Byte _ W).
intros;rewrite(f_equal fst Data:memory z=memory en);reflexivity. }
split;[exact Lz|split;[exact Cz|]];unfold storage_root_cells,root_known_empty,gas_cell;rewrite(f_equal fst Data:memory z=memory en);exact Empty. }
apply(Frame (state_frame last)e(eq_sym Last)).
refine(checked_lexical_frame_control _ s pair (proj1 Ms) fee_primitive allowed Calls _ _ (proj1(proj2(proj2 balance_cut))) s last _
(lr0 _ _)Before Logic.I (Frame s (state_frame s) eq_refl (conj Init(ex_intro _ false StartW)))).
intros p Sp;apply frame_at_lexical_site;exact(primitive_frame_control cut s pair p Sp).
Qed.
End Qz2dab.

Module Qz2dac.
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
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz327.
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Import Qz1dea Qz1ddf Qz4f5 Qzc7c Qz1454 Qz1010 Qz121e Qz64f Qz64e Qz105f Qzef Qz1c6 Qz1c3.
Import Qz1df5 Qz1de4 Qz784 Qze7.
Import Qz1df6.
Import Qz109e Qzdd1 Qz2311 Qz1099 Qzddd.
Import Qz1df8 Qz2d7b.
Import Qz2d7c Qz2d81 Qz2325 Qzd52 Qz10aa Qz158.
Import Qz2d82 Qz1df9 Qz1649 Qz1061 Qz101e Qzc14 Qz1de1 Qz1df4 Qz2310.
Import Qz2d83 Qzdd8 Qz1df1 Qz2da3 Qz2daa Qz1def Qz1dec.
Import Qz2dab Qz679 Qz8f Qz890.
Local Abbreviation balance_call := (withdraw_call(strlit "set_account_balance")[Var Local(strlit "sender");Var Local(strlit "bal")]).
Lemma balance_call_exit {F}(s e:state 64 F):
caller_path environment_mark environment_allocation e balance_site s ->
exists z,evaluate(balance_call,s)=(None,z) /\state_frame z=state_frame e /\clock z=clock e.
Proof.
intros Path;destruct(before_mark_frame _ _ _ _ _ Path)as(z & Run & Fr).
destruct(before_mark_clock _ _ _ _ _ Path)as(z' & Run' & E);rewrite Run in Run';injection Run' as <-.
change(evaluate(Seq balance_call (Seq Skip Skip),s)=(None,z))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(balance_call,s))as[[r|]last]eqn:Call;[discriminate Run|].
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn Skip)in Run;
cbn[evaluate_body]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as <-.
exists last;auto.
Qed.
Theorem environment_sender_present input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
let inv:=fun u:state 64 HostMemory.HostMemory=>ordinary_mark_layout bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\storage_root_cells tx storage u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start output_init out ->reached output_init out admission_binding price ->
reached admission_binding price second_account_tail s ->caller_path environment_mark environment_allocation e second_account_tail s ->
lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word s(strlit "sender")key ->w2n tx+72<=w2n storage ->
aligned 3 key ->w2n tx<=w2n key ->inv s ->sender_read_before_edit s tx key ->
sender_overlay_present e tx key.
Proof.
intros regions inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above AlignKey KeyLo Init StartW.
destruct(split_caller_path balance_mark environment_mark _ _ _ _ _ Path (proj1 balance_cut))as(u & Head & Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as Seen.
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Time.
destruct(before_balance_marked input ctxt s0 k out price s u lower bs pl rows n bo arr tx log buf cell dir floor key storage
D U P Out Price Site Head ltac:(lia) Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above AlignKey KeyLo Init StartW)
as((L & Scan & Empty) & live & Phase).
destruct(balance_call_exit u e Tail)as(z & Call & Frame & Cl).
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & pc & ls & rt & val & fin & Args & Look & Body & _ & Exit).
assert(Entry:Qz81.entry_call u (strlit "set_account_balance") [Var Local(strlit "sender");Var Local(strlit "bal")] pc ls rt).
{ exists vs;split;[exact Args|split;[exact Look|eapply returned_discard_has_clock;exact Call]]. }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as Visit.
pose proof(reached_trans _ _ _ _ _ _ Out Price)as Rp.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Rp Visit))as Mu.
assert(Su:has_word u(strlit "sender")key)by(unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Head (proj1(proj2 balance_cut)));exact Sender).
destruct(sender_edit_entry true u _ pc ls rt key (proj1 Mu) eq_refl Su Entry)as(-> & Name).
set(en:=set_locals ls(dec_clock u))in *.
assert(Esite:reached admission_binding price (sender_edit_body true) en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|eapply called_run;exact Entry]. }
destruct(price_journal_and_key start price lower bo M (declaration_base _ _ _ D) U P Rp
ltac:(pose proof(path_clock_bound _ _ _ _ Visit);lia) Bo)as(scratch & actual & _ & _ & Names).
destruct(Names _ _ Site)as(Js & _);rewrite J in Js;injection Js as <-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)
by(exact(withdrawal_scan_catalog_frame u en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).
assert(Cf:lower<=clock fin).
{ rewrite Exit in Cl;change(clock fin=clock e)in Cl;lia. }
pose proof(returning_edit_sender_present input ctxt s0 k out price en fin lower true val bs pl rows n bo arr tx log buf cell dir floor key storage live regions
D U P Out Price Esite Bo (proj1(Names _ _ Esite)) ltac:(intros entry nib AtNib Nib NB b len [[_ Hi]|[-> ->]];lia)
SB Bs Arr Floor Tx Cell Buf Code Fit Q Name L Ce Above Empty (or_intror(conj eq_refl eq_refl)) AlignKey KeyLo Phase Body Cf)as Present.
change(sender_overlay_present(state_frame e)tx key);rewrite <-Frame,Exit;exact Present.
Qed.
End Qz2dac.

Module Qz2dad.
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
Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.
Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz327.
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Import Qz1dea Qz1df4 Qz1ddf Qz4f5 Qzc7c Qz1454 Qz1010 Qz121e Qz64f Qz64e Qz105f Qzef Qz1c3.
Import Qz1df5 Qz784.
Import Qz1df6 Qz1099.
Import Qz1df9 Qzfda Qz876 Qz32a Qz1197 Qz1652.
Import Qz2d7a Qz2d8e Qz2d90 Qz1de1 Qz17c Qzd54 Qz6ad Qz161d Qz1de4 Qz1626.
Import Qz2d91 Qz2d92.

Import Qz2d86 Qz2316 Qz1631 Qzd2a Qz11e5 Qzcca Qz2325.
Import Qzb04.
Import Qz1e Qz81 Qz5 Qz3 Qz1 Qz18 Qz2ac Qze3 Qz450 Qz23 Qz44a Qze1 Qz5d5 Qzc14 Qz31b Qz173 Qzcc3 Qz1c2 Qzd1d Qzd1b Qz8c7 Qz1393 Qz1611 Qz1613 Qzd50 Qzd4 Qz159 Qz4f Qz8f5 Qz318.
Import Qz383 Qz54 Qz1392 Qz1614 Qz109c.
Import Qz13a3 Qz1615 Qzd68 Qzd64 Qz8b7 Qz118b Qze0 Qz175 Qzf7 Qzd7f Qz679 Qz67 Qz174 Qze7 Qz382 Qz1c6 Qz8b8 Qz5ff.
Import Parameters.
Import Qz1393 Qz13a2 Qz118b Qz8c7 Qzd64 Qz8b7 Qz173 Qz1e Qz5 Qz3 Qz81 Qze1 Qz18 Qz2ac Qze3 Qz5d5 Qz8b8 Qz64 Qz159 Qz1c6.
Import Qz13a3.
Import Qz2d91 Qz1626 Qz2d9a.
Import Qz2d9b.
Open Scope N_scope.

(* The environment-level request invariant without the current transaction's return. *)
Theorem ordinary_transaction_environment_observed_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start tx_body pre ->
evaluate(Qz8c7.fresh_tx_call,pre)=(None,m) ->
caller_path environment_mark environment_allocation e (transaction_after_fresh false)m ->lower<=clock e ->
mapped first ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->receipt_catalog_seed start first bs pl rows n bo arr ->
encoded_descriptor_seed start first bo arr ->w2n sponge_frontier<=w2n pl ->
(exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->
transaction_request_invariant bo arr pl rows n bs cells pre ->
gas_cell m bo 24=gas_cell first bo 24 ->
(forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
forall c,cells c ->exists tx log buf dir floor key storage,
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) /\
aligned 3 buf /\w2n arr+128<=w2n buf /\w2n buf+64<=w2n tx /\w2n arr+128<=floor /\
w2n bs+80<=w2n key /\query_owned regions key /\ w2n tx+72<=w2n storage /\
ordinary_mark_layout bs pl rows n bo arr tx log buf regions e /\
withdrawal_scan_catalog e bs pl rows n bo arr tx log buf c dir floor /\storage_root_cells tx storage e /\
(digit_workspace_before start pl ->input_nibble_order start pl ->admission_header_words pre e pl bo).
Proof.
intros D start U P At Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap c InC.
destruct(ordinary_transaction_environment_named_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P At Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap c InC)
as(tx & log & buf & dir & floor & key & storage & J & B & Al & Buf & Fit & Fl & Order & Q & Size & L & Scan & Empty & _ & Words).
exists tx,log,buf,dir,floor,key,storage;cbv zeta;do 12(split;[assumption|]);exact Words.
Qed.

Theorem ordinary_transaction_environment_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start tx_body pre ->
evaluate(Qz8c7.fresh_tx_call,pre)=(None,m) ->
caller_path environment_mark environment_allocation e (transaction_after_fresh false)m ->lower<=clock e ->
mapped first ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->receipt_catalog_seed start first bs pl rows n bo arr ->
encoded_descriptor_seed start first bo arr ->w2n sponge_frontier<=w2n pl ->
(exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->
transaction_request_invariant bo arr pl rows n bs cells pre ->
gas_cell m bo 24=gas_cell first bo 24 ->
(forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
forall c,cells c ->exists tx log buf dir floor key storage,
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) /\
aligned 3 buf /\w2n arr+128<=w2n buf /\w2n buf+64<=w2n tx /\w2n arr+128<=floor /\
w2n bs+80<=w2n key /\query_owned regions key /\ w2n tx+72<=w2n storage /\
ordinary_mark_layout bs pl rows n bo arr tx log buf regions e /\
withdrawal_scan_catalog e bs pl rows n bo arr tx log buf c dir floor /\storage_root_cells tx storage e.
Proof.
intros D start U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap c InC.
destruct(ordinary_transaction_environment_observed_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap c InC)
as(tx & log & buf & dir & floor & key & storage & J & B & Al & Buf & Fit & Fl & Order & Q & Size & L & Scan & Empty & _).
exists tx,log,buf,dir,floor,key,storage;cbv zeta.
exact(conj J(conj B(conj Al(conj Buf(conj Fit(conj Fl(conj Order(conj Q(conj Size(conj L(conj Scan Empty))))))))))).
Qed.

Theorem ordinary_environment_invariant_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start tx_body pre ->
evaluate(Qz8c7.fresh_tx_call,pre)=(None,m) ->
caller_path environment_mark environment_allocation e (transaction_after_fresh false)m ->lower<=clock e ->
mapped first ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->receipt_catalog_seed start first bs pl rows n bo arr ->
encoded_descriptor_seed start first bo arr ->w2n sponge_frontier<=w2n pl ->
(exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->
transaction_request_invariant bo arr pl rows n bs cells pre ->
gas_cell m bo 24=gas_cell first bo 24 ->
(forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
(forall off,List.In off [48;56] ->gas_cell e pl off=gas_cell pre pl off) ->
(forall off,List.In off [56;64] ->gas_cell e bo off=gas_cell pre bo off) ->
transaction_request_invariant bo arr pl rows n bs cells e.
Proof.
intros D start U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap PlCells BoCells.
pose proof(ordinary_transaction_environment_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P
Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap)as Tables.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(FromPre:reached tx_body pre (transaction_after_fresh false)m)
by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ FromPre (cut_path_reaches _ _ _ _ _ Path))as AtE.
assert(First:first_before(binding_name "price")environment_mark(transaction_after_fresh false)=Some admission_binding)by(vm_compute;reflexivity).
destruct(split_caller_path (binding_name "price") environment_mark _ _ _ _ _ Path First)as(p & Head & Tail).
pose proof(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ FromPre(cut_path_reaches _ _ _ _ _ Head)))as Rp.
destruct ProofBatch0117.Qz2d7a.admission_after_output as(Closed & Allowed & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Allowed Bad Rp)as(cmd & out & Marked & Ro & Site).
pose proof(reached_selected alloc_output_mark _ _ _ _ (proj1 M) Ro Marked)as I;destruct block_output_dominates_messages as(_ & _ & _ & Only & _).
rewrite Only in I;destruct I as[<-|[]].
pose proof(output_storage_key_binding input ctxt s0 k out environment_allocation e D Ro (reached_trans _ _ _ _ _ _ Site (cut_path_reaches _ _ _ _ _ Tail)))as Sk.
destruct Initial as(Output & Prior).
assert(Each:forall c,cells c ->request_output_state e bo arr(n2w 0) /\prior_withdrawal_catalog e bo arr pl rows n bs c).
{ intros c InC;destruct(Tables c InC)as(tx & log & buf & dir & floor & key & storage & J & B & Al & Lo & Hi & Fl & _ & _ & _ & L & Scan & _).
exact(ordinary_catalog_from_environment_cells pre e environment_allocation bs pl rows n bo arr tx log buf c dir floor
(path_mapped _ _ _ _ M Root) AtE Sk Output (Prior c InC) J B Al Lo Hi Fl (proj1 L) Scan PlCells BoCells). }
destruct Cells as(c & C);split;[exact(proj1(Each c C))|intros d Hd;exact(proj2(Each d Hd))].
Qed.

Theorem ordinary_initialized_environment_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start tx_body pre ->
evaluate(Qz8c7.fresh_tx_call,pre)=(None,m) ->
caller_path environment_mark environment_allocation e (transaction_after_fresh false)m ->lower<=clock e ->
mapped first ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->receipt_catalog_seed start first bs pl rows n bo arr ->
encoded_descriptor_seed start first bo arr ->w2n sponge_frontier<=w2n pl ->
(exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->
transaction_request_invariant bo arr pl rows n bs cells pre ->
gas_cell m bo 24=gas_cell first bo 24 ->
(forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
digit_workspace_before start pl ->input_nibble_order start pl ->transaction_request_invariant bo arr pl rows n bs cells e.
Proof.
intros D start U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap Digit Nib.
pose proof Cells as(c & InC).
destruct(ordinary_transaction_environment_observed_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap c InC)
as(tx & log & buf & dir & floor & key & storage & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Words).
destruct(Words Digit Nib)as(Pl & Bo).
exact(ordinary_environment_invariant_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap Pl Bo).
Qed.
End Qz2dad.

Module Qz2dae.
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
Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.
Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz327.
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Import Qz1dea Qz1df4 Qz1ddf Qz4f5 Qzc7c Qz1454 Qz1010 Qz121e Qz64f Qz64e Qz105f Qzef Qz1c3.
Import Qz1df5 Qz784.
Import Qz1df6 Qz1099.
Import Qz1df9 Qzfda Qz876 Qz32a Qz1197 Qz1652.
Import Qz2d7a Qz2d8e Qz2d90 Qz1de1 Qz17c Qzd54 Qz6ad Qz161d Qz1de4 Qz1626.
Import Qz2d86 Qz2316 Qz1631 Qzd2a Qz11e5 Qzcca Qz2325.
Import Qz1de9 Qz2da1 Qz2da2 Qz1dec.
Import Qz2dac Qz1def Qz2d83.
Import Qzb04.
Import Qz1e Qz81 Qz5 Qz3 Qz1 Qz18 Qz2ac Qze3 Qz450 Qz23 Qz44a Qze1 Qz5d5 Qzc14 Qz31b Qz173 Qzcc3 Qz1c2 Qzd1d Qzd1b Qz8c7 Qz1393 Qz1611 Qz1613 Qzd50 Qzd4 Qz159 Qz4f Qz8f5 Qz318.
Import Qz383 Qz54 Qz1392 Qz1614 Qz109c.
Import Qz13a3 Qz1615 Qzd68 Qzd64 Qz8b7 Qz118b Qze0 Qz175 Qzf7 Qzd7f Qz679 Qz67 Qz174 Qze7 Qz382 Qz1c6 Qz8b8 Qz5ff.
Import Parameters.
Import Qz1393 Qz13a2 Qz118b Qz8c7 Qzd64 Qz8b7 Qz173 Qz1e Qz5 Qz3 Qz81 Qze1 Qz18 Qz2ac Qze3 Qz5d5 Qz8b8 Qz64 Qz159 Qz1c6.
Import Qz13a3.
Import Qz2d91 Qz1626.
Import Qz2d9b Qz2d9a.
Open Scope N_scope.
Local Opaque guestAst guest_table.

(* transaction_sender_before_nonce without the current transaction's return. *)
Theorem transaction_sender_before_nonce_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start tx_body pre ->
evaluate(Qz8c7.fresh_tx_call,pre)=(None,m) ->
caller_path environment_mark environment_allocation e (transaction_after_fresh false)m ->lower<=clock e ->
mapped first ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->receipt_catalog_seed start first bs pl rows n bo arr ->
encoded_descriptor_seed start first bo arr ->w2n sponge_frontier<=w2n pl ->
(exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->
transaction_request_invariant bo arr pl rows n bs cells pre ->
gas_cell m bo 24=gas_cell first bo 24 ->
(forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
forall c,cells c ->exists out p q tx log buf dir floor key,
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
reached Qz1e.entry_call start output_init out /\reached output_init out admission_binding p /\
reached admission_binding p second_account_tail q /\caller_path environment_mark environment_allocation e second_account_tail q /\
aligned 3 key /\w2n tx+72<=w2n key /\has_word q(strlit "sender")key /\
ordinary_mark_layout bs pl rows n bo arr tx log buf regions q /\withdrawal_scan_catalog q bs pl rows n bo arr tx log buf c dir floor /\
sender_read_before_edit q tx key /\sender_overlay_present e tx key /\
ordinary_mark_layout bs pl rows n bo arr tx log buf regions e /\w2n sponge_frontier<=w2n bs /\w2n bs+80<=w2n key.
Proof.
intros D start U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap c InC.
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
assert(First:first_before(binding_name "price")environment_mark(transaction_after_fresh false)=Some admission_binding)by(vm_compute;reflexivity).
destruct(split_caller_path (binding_name "price") environment_mark _ _ _ _ _ Path First)as(p & Head & Tail).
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
as(bound & Edge & TailB & Sb & Mb & Lb & Cb & CheckStorage).
pose proof(reached_child _ _ _ _ _ _ Site Edge)as Rb.
destruct(second_account_marked_return input ctxt s0 k out bound e lower bs pl rows n bo arr tx log buf c dir floor key
D U P Ro Rb TailB Cut ltac:(lia) ltac:(lia) ltac:(lia) Floor ltac:(lia) (Low c InC) Buf Fit Q Sb Lb Cb Mb)
as(q & Qsite & Final & Sq & Lq & Cq & Mq & LookupStorage).
exists out,p,q,tx,log,buf,dir,floor,key;cbv zeta.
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
destruct(price_journal_and_key start p lower bo M B U P Rp ltac:(lia) BoP)as(scratch & actual & _ & _ & Names).
destruct(Names _ _ (reached_root admission_binding p))as(J0 & _);rewrite Jp in J0;injection J0 as <-.
pose proof(CheckStorage storage ltac:(lia) Floor Order (conj Sl Rt))as Eb.
pose proof(LookupStorage storage Order Eb)as Eq.
do 5 (split;[assumption|]);split;[lia|];do 4 (split;[assumption|]).
split;[exact(environment_sender_present input ctxt s0 k out p q e lower bs pl rows n bo arr tx log buf c dir floor key storage
D U P Ro Site Second Final Cut BoP (proj1(Names _ _ Second)) ltac:(lia) ltac:(lia) ltac:(lia) Floor ltac:(lia)
(Low c InC) Buf ltac:(lia) Fit Q Sq Order KeyAlign ltac:(lia) (conj Lq(conj Cq Eq)) Mq)|].
split;[|split;lia].
exact(proj1(ordinary_edits_to_environment input ctxt s0 k out p q e lower bs pl rows n bo arr tx log buf c dir floor key storage
D U P Ro Site Second Final Cut BoP (proj1(Names _ _ Second)) ltac:(lia) ltac:(lia) ltac:(lia) Floor ltac:(lia)
(Low c InC) Buf ltac:(lia) Fit Q Sq Order (conj Lq(conj Cq Eq)))).
Qed.
End Qz2dae.

Module Qz2daf.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qz1e07 Qz15e4 Qz118e Qzddb Qzd64 Qz8b7 Qz118b Qz1393 Qz44f Qz159 Qz5fa Qz1e Qz81 Qzf7 Qz382 Qz175 Qze3 Qz63 Qz31b Qz5d5 Qz107e Qz1 Qz5 Qz3 Qz18 Qz23 Qze1 Qz2ac.
Import Qz1051 Qz1e08.
Import Qz784 Qz19d2 Qz1e06 Qz4f.
Import Qz1e5d Qz1620 Qzd66 Qzd65.
Import Qzdbd Qzd4.
Import Qz1fe2.
Import Qz1fe3 Qz19d1.
Open Scope N_scope.


(* warmed_wrapper_catalog without the wrapper entry: the warm message tables give the site heap pointer and its alignment. *)
Theorem warmed_wrapper_catalog_reach {F}(e site:state 64 F) bo arr pl rows n bs ws
tx log buf dir floor fence(msg first:word 64):
mapped e ->warming_state_frame e site ->
(forall h x,heap_ptr_at e h ->w2n sponge_frontier<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x) ->
active_block_transaction_tables e bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog e bs pl rows n bo arr tx log buf ws dir floor ->
heap_ptr_at e fence ->w2n sponge_frontier<=w2n bs ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->
warmed_message_tables site msg fence first ->
active_block_transaction_tables site bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before site bs pl rows n bo arr tx log buf ws dir floor(w2n fence).
Proof.
intros Me ((eh & top & He & Ht & Span) & ToSite & Dom & Byte & Globals)
Words Group Scan Fence Sponge Bs Floor WT.
pose proof(eq_trans(eq_sym He)Fence)as E;injection E as <-.
destruct WT as(h & warm & Ptr & Al & _).
pose proof(eq_trans(eq_sym Ptr)Ht)as E;injection E as <-.
assert(Keep:forall x,w2n bs<=w2n x ->w2n x+8<=w2n eh ->memory site x=memory e x)
by(intros x Lo Hi;apply(Words eh x He);lia).
assert(Names:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals site)k=FLOOKUP(globals e)k).
{ intros k [<-|[<-|[<-|[<-|[]]]]];apply Globals;cbn[List.In decoder_catalog_globals];tauto. }
split.
- exact(active_table_frame e site bs pl rows n bo arr tx log(BuilderKeyBuffer buf)eh h Group He Ht Al Span
(Names _ (or_introl eq_refl))(Names _ (or_intror(or_introl eq_refl))) Dom Byte Keep).
- apply(bounded_catalog_above_block e site bs pl rows n bo arr tx log buf ws dir floor eh h (w2n eh) Me Group
(withdrawal_catalog_before_seed e eh bs pl rows n bo arr tx log buf ws dir floor(w2n eh)Scan He(N.le_refl _))
Bs ltac:(lia) He Ht Al Span Dom Byte Keep Names).
Qed.
End Qz2daf.

Module Qz2db0.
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
Import Qz1e Qz81 Qz318 Qz44a Qz18 Qz608 Qz453 Qz44d Qz44b Qz1253 Qz1014 Qz1254 Qz3b8 Qz4f9 Qz1 Qz5 Qz3 Qz67 Qz4f Qz2ef Qz8f Qz2ac.
Import Qz7 Qz624 Qz625 Qz927 Qz1c3 Qzfdf Qz3ab Qz7c1 Qz31e Qz3ae Qz3ac Qz2db Qz23 Qz450 Qze1 Qze3 Qz55 Qz382 Qz31b.
Import Qz13a3 Qz1256 Qz44f Qz41a Qz44e.
Import Qz784 Qz1dd0 Qz1dd7 Qz1dd6 Qz19d2 Qz1dcf Qz159 Qz670 Qz1dd9 Qz15e7 Qz19bf Qz1623 Qz1615 Qze50 Qzf7 Qz19ce Qz161e Qz161d Qze0 Qzfc Qz150 Qz1744 Qz63 Qz5d5.
Import Qz1dda Qz1656 Qz1643 Qz785 Qz1ddb.
Import Qz1dfa Qzad2 Qz17c Qz1393.
Import Qz19d1 Qz1e06.
Import Qz1e05 Qzd4.
Import Qz1e07 Qz1e33 Qz1345.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* The ordinary environment warming at an invoke site, also exporting both access-row links of the site's message. *)
Theorem ordinary_environment_warming_frame_links {F}(start mid site:state 64 F)lower bo arr pl rows n bs cells (watch:state 64 F->word 64->Prop):
let inv:=transaction_request_invariant bo arr pl rows n bs cells (F:=F) in
(forall e h,caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->
lower<=clock e ->inv e ->heap_ptr_at e h ->forall x,watch e x ->w2n sponge_frontier<=w2n x /\w2n x+8<=w2n h) ->mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start(transaction_after_fresh false)mid ->lower<=clock site ->
caller_path process_message_binding invoke_message site(transaction_after_fresh false)mid ->
(exists c,cells c) ->w2n sponge_frontier<=w2n pl ->w2n bs<=w2n bo ->
(forall e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->
lower<=clock e ->inv e /\block_header_floor e bs (w2n sponge_frontier)) ->
(forall e a mv,caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->
lower<=clock e ->caller_path mark_msg msg_node a environment_allocation e ->
caller_path mark_msg msg_node a(transaction_after_fresh false)mid ->lower<=clock a ->heap_ptr_at a mv ->
w2n mv<=w2n heap_limit ->(forall h,heap_ptr_at e h ->w2n h<=w2n mv) ->warming_key_count a /\warming_row_inputs a) ->
(forall e a u mv,caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->
lower<=clock e ->caller_path mark_msg msg_node a environment_allocation e ->caller_path mark_msg msg_node a(transaction_after_fresh false)mid ->
heap_ptr_at a mv ->(forall h,heap_ptr_at e h ->w2n h<=w2n mv) ->reached msg_node a creation_branch u ->
FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") ->
(forall x,88<=w2n x ->w2n x+8<=w2n mv ->memory u x=memory a x) ->
exists key,has_word u(strlit "sender")key /\sender_protected_pair u key(creation_watched a mv bs pl rows n bo arr cells) /\forall x,watch e x ->sender_protected_pair u key (fun y=>y=x)) ->
(forall msg,has_word site(strlit "m")msg ->warm_link_at site msg 152 /\warm_link_at site msg 160) /\inv site /\
((forall e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->
lower<=clock e ->block_receipt_rows e bs bo arr) ->block_receipt_rows site bs bo arr) /\
exists e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid /\lower<=clock e /\
warming_state_frame e site /\warmed_message_at_environment e site /\forall x,watch e x ->memory site x=memory e x.
Proof.
intros inv WordRange M B U P Mid Cut Path Cells Pl Bs Env Warm Creation.
destruct(split_caller_path mark_msg process_message_binding _ _ _ _ _ Path(proj1 ordinary_message_cuts))as(a & ToA & After).
destruct(split_caller_path environment_mark mark_msg _ _ _ _ _ ToA(proj2 ordinary_message_cuts))as(e & ToE & EtoA).
pose proof(cut_path_reaches _ _ _ _ _ ToA)as Rma;pose proof(cut_path_reaches _ _ _ _ _ After)as Ras.
pose proof(cut_path_reaches _ _ _ _ _ EtoA)as Rea.
pose proof(path_clock_bound _ _ _ _ Ras)as Ta;pose proof(path_clock_bound _ _ _ _ Rea)as Te.
destruct(Env e ToE ltac:(lia))as(Ie & Fl).
pose proof(reached_trans _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ ToE))as AtE.
destruct(environment_anchor_geometry start e a bo arr pl rows n bs cells M B Cells AtE EtoA Pl Bs Fl Ie)
as(mv & Ha & Limit & Ia & Sp & Lay & Order).
pose proof(reached_trans _ _ _ _ _ _ Mid Rma)as AtA.
pose proof(path_mapped _ _ _ _ M AtA)as Ma.
destruct(ordinary_prefix_arenas start mid lower M B U P Mid ltac:(pose proof(path_clock_bound _ _ _ _ Rma);lia))
as(h & fp & sp & [H _] & Lo & Hi & _).
destruct(Warm e a mv ToE ltac:(lia) EtoA ToA ltac:(lia) Ha Limit Order)as((k & Nk & Bound) & Keys).
assert(NkVal:w2n(n2w k:word 64)=k)by(rewrite w2n_n2w;apply N.mod_small;change(k<18446744073709551616);lia).
destruct(alloc_bounds_at_anchor mid a h mv (n2w k)(path_mapped _ _ _ _ M Mid)H ltac:(unfold sourceBase in Lo;lia)
Hi ToA Ha Nk ltac:(rewrite NkVal;change(dimword 64)with 18446744073709551616;lia) ltac:(rewrite NkVal;lia))as(KS & KK).
destruct(transaction_environment_heap start e environment_allocation M B eq_refl AtE)as(eh & He & _ & Le & _).
assert(Me:mapped e)by exact(path_mapped _ _ _ _ M AtE).
assert(WordBounds:forall x,watch e x ->w2n sponge_frontier<=w2n x /\w2n x+8<=w2n mv)
by(intros x W;pose proof(WordRange e eh ToE ltac:(lia) Ie He x W);pose proof(Order eh He);lia).
assert(Fr:(exists first,(warm_link_at site mv 152 /\warm_link_at site mv 160) /\has_word site(strlit "m")mv /\warmed_message_tables site mv mv first /\
(forall valid,(forall sn s1 tab,reached msg_node a aa_node sn ->child_run aa_node sn aa_cont s1 ->heap_ptr_at sn tab ->seeded_recipient s1 mv valid) ->warmed_recipient site mv valid) /\warming_header_transfer a site mv /\warming_word_transfer a site mv) /\frozen bo arr pl rows n bs cells a mv site /\forall x,watch e x ->memory site x=memory a x).
{ apply(warming_from_framed_msg_tablesL a mv bo arr pl rows n bs cells site (watch e) WordBounds Ma Ha Limit Ia Cells Sp ltac:(exists sponge_state_address,sponge_pad_address;exact Lay) KS KK).
- intros sn s1 tab Q Cr Hp;destruct(Keys sn s1 tab Q Cr Hp)as(KA & TX);split;[|exact(conj KA TX)].
destruct(precompile_warming_region start sn s1 tab M B(reached_trans _ _ _ _ _ _ AtA Q)Hp(reached_child _ _ _ _ _ _ (reached_root _ _)Cr))
as(base & Pb & L & R).
exists base;split;[exact Pb|split;[change(w2n(n2w 88:word 64))with 88;change(w2n sponge_frontier)with 2701132496 in L;lia|exact R]].
- intros u R Sender Keep;destruct(Creation e a u mv ToE ltac:(lia) EtoA ToA Ha Order R Sender Keep)as(key & Name & Pair & Words).
split;[exact(creation_call_from_sender_pair a u mv bo arr pl rows n bs cells (clock site)key Ha Ia Name Pair)|].
intros x W;exact(resident_lookup_word u key (clock site)x (path_mapped _ _ _ _ Ma R) Name (Words x W)).
- exact After. }
destruct Fr as((first & Links & Named & Tables & Target & Header & Older) & Fr & Words).
assert(Fa:frozen bo arr pl rows n bs cells e eh a).
{ apply(environment_message_frozen_frame start e a eh bo arr pl rows n bs cells sponge_state_address sponge_pad_address
M AtE EtoA He Le Cells Ie);[|exact(initialized_environment_sponge start e M B AtE)].
intros d x D Read;exact(prefix_catalog_read_floor e eh bs pl rows n bo arr d _ He (proj2 Ie d D) Pl Bs Fl x Read). }
split;[intros msg0 Hm0;unfold has_word in Named,Hm0;rewrite Named in Hm0;injection Hm0 as <-;exact Links|].
split;[exact(frozen_inv bo arr pl rows n bs cells a mv Cells Ma Ia Ha site(path_mapped _ _ _ _ Ma Ras)(reached_byte_order _ _ _ _ Ras) Fr)|].
split.
2:{ exists e;split;[exact ToE|split;[lia|split]].
- pose proof(path_mapped _ _ _ _ Ma Ras)as Ms.
destruct(frozen_core_at bo arr pl rows n bs cells e eh a Ma (reached_byte_order _ _ _ _ Rea) Fa)as(_ & _ & _ & _ & K1).
destruct(frozen_core_at bo arr pl rows n bs cells a mv site Ms (reached_byte_order _ _ _ _ Ras) Fr)as(_ & _ & (top & Ht & Low & High) & _ & K2).
split;[exists eh,top;pose proof(Order eh He);split;[exact He|split;[exact Ht|lia]]|].
split;[exact(reached_trans _ _ _ _ _ _ Rea Ras)|].
split;[rewrite(proj2 Ms);exact(eq_sym(proj2 Me))|split;[exact(reached_byte_order _ _ _ _ (reached_trans _ _ _ _ _ _ Rea Ras))|]].
intros key [->|In].
+ exact(proj2(reached_keeps_key _ _ (proj1 message_transaction_pointer) _ _ _ _ (proj1 Me)
(proj2(proj2 environment_sender_slots)) (reached_trans _ _ _ _ _ _ Rea Ras))).
+ rewrite(K2 key In);exact(K1 key In).
- split.
{ intros fence Fence Seed;exists mv,first;split;[exact Named|split].
- destruct Tables as(top & warm & Ptr & Al & Lim & Room & Tail).
exists top,warm;split;[exact Ptr|split;[exact Al|split;[exact Lim|split;[exact(Order fence Fence)|exact Tail]]]].
- split;[|exists a;exact(conj EtoA(conj Ras(conj Ma(conj Ha(conj Limit(conj Order(conj Header(conj Older (warmed_funding_split start a site mv (proj1 M) Ma Ha Limit AtA Header)))))))))].
apply (Target (environment_recipient_value e));intros sn s1 tab Q Edge Tab.
exact(proj2(warming_target_from_environment start e a sn s1 mv tab M B AtE EtoA Ha Limit Order Seed Q Edge Tab)). }
intros x W;rewrite(Words x W).
destruct(WordRange e eh ToE ltac:(lia) Ie He x W)as(Floor & BoundX);exact(environment_message_word e a eh _ _ x Me He Le
(initialized_environment_sponge start e M B AtE) EtoA Floor ltac:(lia)). }
intros Before;destruct Cells as(c & C).
apply(frozen_receipt_rows a site mv bs pl rows n bo arr c cells Ma (path_mapped _ _ _ _ Ma Ras)
(reached_byte_order _ _ _ _ Ras) Ha C (proj2 Ia c C));[|exact Fr].
apply(frozen_receipt_rows e a eh bs pl rows n bo arr c cells Me Ma (reached_byte_order _ _ _ _ Rea) He C
(proj2 Ie c C) (Before e ToE ltac:(lia))).
exact Fa.
Qed.
End Qz2db0.

Module Qz2db1.
Import Qz1e5d.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e08 Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.
Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.
Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz327.
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Import Qz1dea Qz1df4 Qz1ddf Qz4f5 Qzc7c Qz1454 Qz1010 Qz121e Qz64f Qz64e Qz105f Qzef Qz1c3.
Import Qz1df5 Qz784.
Import Qz1df6 Qz1099.
Import Qz1df9 Qzfda Qz876 Qz32a Qz1197 Qz1652.
Import Qz2d7a Qz2d8e Qz2d90 Qz1de1 Qz17c Qzd54 Qz6ad Qz161d Qz1de4.
Import Qz2d91 Qz2d92.
Import Qz2d93 Qz164a Qz1626 Qz1750 Qz1638 Qzd59 Qzcb8 Qz1656.
Import Qz1e07 Qz19d2 Qz1dd6 Qz1dd7 Qz1744.
Import Qz1dfa Qz1def Qz15e6 Qz2d94.
Import Qz1e06.
Import Qz1621 Qz19d1 Qz1fe3 Qz1051 Qzd52.
Import Qz2d95 Qz1767 Qz2d96.
Import Qz2d97 Qzdbd.
Import Qz2d99 Qz1fe2 Qzf0d.
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz4a Qz184 Qz8d7 Qz378.

Import Qz2d86 Qz2316 Qz1631 Qzd2a Qz11e5 Qzcca Qz2325.
Import Qzb04.
Import Qz1e Qz81 Qz5 Qz3 Qz1 Qz18 Qz2ac Qze3 Qz450 Qz23 Qz44a Qze1 Qz5d5 Qzc14 Qz31b Qz173 Qzcc3 Qz1c2 Qzd1d Qzd1b Qz8c7 Qz1393 Qz1611 Qz1613 Qzd50 Qzd4 Qz159 Qz4f Qz8f5 Qz318.
Import Qz383 Qz54 Qz1392 Qz1614 Qz109c.
Import Qz13a3 Qz1615 Qzd68 Qzd64 Qz8b7 Qz118b Qze0 Qz175 Qzf7 Qzd7f Qz679 Qz67 Qz174 Qze7 Qz382 Qz1c6 Qz8b8 Qz5ff.
Import Parameters.
Import Qz13a2 Qz8c7 Qz173 Qz8b8 Qz64 Qz1c6.
Import Qz13a3.
Import Qz2d91 Qz1626.

Import Qz1de9 Qz2da1 Qz2da2 Qz1dec.
Import Qz2dac Qz1def Qz2d83.
Import Qz2d9b Qz2d9a.
Import Qz1e07 Qz15e4 Qz118e Qzddb Qzd64 Qz8b7 Qz118b Qz1393 Qz44f Qz159 Qz5fa Qz1e Qz81 Qzf7 Qz382 Qz175 Qze3 Qz63 Qz31b Qz5d5 Qz107e Qz1 Qz5 Qz3 Qz18 Qz23 Qze1 Qz2ac.
Import Qz1051 Qz1e08.
Import Qz784 Qz19d2 Qz1e06 Qz4f.
Import Qz1e5d Qz1620 Qzd66 Qzd65.
Import Qzdbd Qzd4.
Import Qz1fe2.
Import Qz1fe3 Qz19d1.
Import Qz2dad Qz2dae Qz2daf.
Import Qz2db0 Qz1345.
Open Scope N_scope.
Local Opaque guestAst guest_table.

(* ordinary_prefix_layout_reach also exporting the warm links at 152/160 (shared Ca/links producer). *)
Theorem ordinary_prefix_layout_links_reach input ctxt s0 k b first lower bs pl rows n bo arr ws cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=transaction_request_invariant bo arr pl rows n bs cells (F:=HostMemory.HostMemory) in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start beacon_call_site b ->lower<=clock b ->has_word b(strlit "pl")pl ->
mapped first ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->receipt_catalog_seed start first bs pl rows n bo arr ->
encoded_descriptor_seed start first bo arr ->(exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->
(forall pre mid e a mv,reached Qz1e.entry_call start tx_body pre ->inv pre ->evaluate(Qz8c7.fresh_tx_call,pre)=(None,mid) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->lower<=clock e ->
caller_path mark_msg msg_node a environment_allocation e ->caller_path mark_msg msg_node a(transaction_after_fresh false)mid ->
lower<=clock a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->warming_anchor_inputs a /\environment_recipient_seed e) ->
forall pre m site,reached Qz1e.entry_call start tx_body pre ->inv pre ->
gas_cell pre bo 24=gas_cell first bo 24 /\block_receipt_rows pre bs bo arr ->
evaluate(Qz8c7.fresh_tx_call,pre)=(None,m) ->
caller_path process_message_binding invoke_message site(transaction_after_fresh false)m ->
lower<=clock site ->
inv m ->ordinary_fresh_tables bo arr pl rows n bs cells m ->
(forall msg,has_word site(strlit "m")msg ->warm_link_at site msg 152 /\warm_link_at site msg 160) /\
inv site /\ ((forall e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->
lower<=clock e ->block_receipt_rows e bs bo arr) ->block_receipt_rows site bs bo arr) /\exists e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m /\
lower<=clock e /\warming_state_frame e site /\gas_cell site bo 24=gas_cell e bo 24 /\
(forall h x,heap_ptr_at e h ->w2n sponge_frontier<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x) /\
(forall prop,represented_rows e bs prop ->represented_rows site bs prop) /\
(forall protected,88<=w2n protected ->w2n protected<=w2n arr ->
(environment_protects_interval e bs pl rows n bo arr protected /\environment_recipient_seed e /\environment_input_recipient e bs) ->
creation_count_source e lower ->forall c,cells c ->warmed_catalog_range start site bo arr pl rows n bs c protected).

Proof.
intros D start inv U P Beacon Cut Name Mf Catalog Receipt Seed Cells Low Warm.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(beacon_payload_digits input ctxt s0 k b lower pl D U P Beacon Cut Name)as Digits.
destruct(initialized_beacon_spans input ctxt s0 k b lower D U P Cut Beacon)as(other & hdr & block & count & _ & Nib & Sponge & Pl & _).
unfold has_word in Name,Pl;rewrite Name in Pl;injection Pl as <-.
intros pre m site At Initial ReceiptPre Fresh Path TimeS Im Tables.
assert(Mid:reached Qz1e.entry_call start(transaction_after_fresh false)m)
by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof Receipt as(pub & rcs & receipt_count & _ & _ & _ & Order & Before & RcEnd & _).
destruct ReceiptPre as(PtrPre & SepPre).
pose proof Cells as(c & C);pose proof Initial as(_ & Cats).
assert(Fsite:reached Qz1e.entry_call start Qz8c7.fresh_tx_call pre)
by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(ordinary_fresh_receipt_guards start pre m lower bs pl rows n bo arr c M (declaration_base _ _ _ D) U P
ltac:(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia) Fsite Fresh(Cats c C) SepPre)as(Keep & Gap).
pose proof(eq_trans Keep PtrPre)as Ptr.
set(slot:=(bo+n2w 24)%w).
assert(Slot:w2n slot=w2n bo+24).
{ unfold slot;apply frame_slot_offset;pose proof(proj1 Initial)as(hp & buf & bs0 & tab & _ & _ & _ & Bound & _);pose proof(w2n_lt arr);lia. }
set(watch:=fun (e:state 64 HostMemory.HostMemory)(x:word 64)=>w2n sponge_frontier<=w2n x /\forall h,heap_ptr_at e h ->w2n x+8<=w2n h).
assert(Hits:forall e a u mv,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->
lower<=clock e ->caller_path mark_msg msg_node a environment_allocation e ->heap_ptr_at a mv ->
(forall h,heap_ptr_at e h ->w2n h<=w2n mv) ->reached msg_node a creation_branch u ->
FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") ->
(forall x,88<=w2n x ->w2n x+8<=w2n mv ->memory u x=memory a x) ->
exists key,has_word u(strlit "sender")key /\forall protect,sender_protected_pair u key protect).
{ intros e a u mv EnvPath CutE ToA Ha Bound R Send MemKeep.
destruct(transaction_sender_before_nonce_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells
D U P At Fresh EnvPath CutE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap c C)
as(out & p & q & tx & log & buf & dir & floor & key & _ & _ & _ & Tail & Align & _ & Sq & _ & _ & _ & Present & Layout & SB & Lower).
assert(Se:has_word e(strlit "sender")key)by(unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Tail (proj1 environment_sender_slots));exact Sq).
destruct(sender_at_creation start e a u bs pl rows n bo arr tx log buf key mv _ M (declaration_base _ _ _ D)
(reached_trans _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ EnvPath)) ToA R Bound Send MemKeep Layout (or_intror(conj eq_refl eq_refl))
Align SB ltac:(lia) Se Present)as(Named & Hit).
exists key;split;[exact Named|intro protect;exact(present_sender_pair u tx key _ Hit)]. }
enough(R:(forall msg,has_word site(strlit "m")msg ->warm_link_at site msg 152 /\warm_link_at site msg 160) /\inv site /\((forall e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->
lower<=clock e ->block_receipt_rows e bs bo arr) ->block_receipt_rows site bs bo arr) /\
exists e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m /\lower<=clock e /\
inv e /\warming_state_frame e site /\warmed_message_at_environment e site /\forall x,watch e x ->memory site x=memory e x).
{ destruct R as(Lk & I & Rows & e & ToE & TimeE & Ie & Data & AtMessage & Preserved);split;[exact Lk|];split;[exact I|split;[exact Rows|exists e;split;[exact ToE|split;[exact TimeE|split;[exact Data|split]]]]].
- apply(Preserved slot);split;[pose proof Catalog as((_ & _ & PlEnd & _) & _);lia|].
intros h H;pose proof(proj2 Ie c C)as(_ & _ & (eh & log & buf & items & r & He & _ & _ & _ & BL & BH & _) & _).
unfold heap_ptr_at in H,He;rewrite H in He;injection He as <-.
pose proof(proj1 Ie)as(h0 & kb & bs0 & tab0 & _ & _ & _ & Bound & _);lia.
- assert(Older:forall h x,heap_ptr_at e h ->w2n sponge_frontier<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x).
{ intros h x H Floor Room;apply Preserved;split;[exact Floor|].
intros h' H';pose proof(eq_trans(eq_sym H)H')as E;injection E as <-;exact Room. }
split;[exact Older|split].
{ intros prop R0;refine(warming_block_rows e site bs pl rows n bo arr c prop (proj2 Ie c C) _ Data Older R0).
pose proof Catalog as((_ & _ & EndPl & _) & _);lia. }
intros protected LoProtected HiProtected (GapE & RecipientSeed & InBlock) Count d Dd.
destruct(ordinary_transaction_environment_named_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells
D U P At Fresh ToE TimeE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap d Dd)
as(tx & log & buf & dir & floor & key & storage & J & B & _ & BufLo & EndB & Floor & _ & SenderQuery & StorageLo & L & Scan & Empty & SenderE & _).
pose proof(cut_path_reaches _ _ _ _ _ Path)as ToSite.
pose proof(cut_path_reaches _ _ _ _ _ ToE)as Env.
assert(LocalSite:reached tx_body pre invoke_message site)
by(eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|exact ToSite]).
pose proof(path_code _ _ (proj1 M) _ _ At)as PreCode.
pose proof Data as((fence & h & Fence & Limit) & _);pose proof(proj1 L)as Group.
assert(SB:w2n sponge_frontier<=w2n bs)by(pose proof Catalog as((_ & _ & PlEnd & _) & _);lia).
exists tx,log,buf,dir,floor,fence,e;split;[exact(reached_trans _ _ _ _ _ _ Mid Env)|split;[exact(proj1(proj2 Data))|split;[exact Fence|split]]].
+ rewrite(proj2(reached_keeps_key _ _ (proj2(proj1 journal_globals_fixed)) _ _ _ _ PreCode
(eq_refl:keeps_key(strlit "journal")after_init_name tx_body=true) LocalSite));exact J.
+ split.
* rewrite(proj2(reached_keeps_key _ _ (proj1 builder_key_checks) _ _ _ _ PreCode
(eq_refl:keeps_key builder_key after_builder_name tx_body=true) LocalSite));exact B.
* split;[exact EndB|split;[exact Floor|]].
destruct(AtMessage fence Fence RecipientSeed)as(msg & first_table & Named & WarmTables & Value & Origin).
pose proof(warmed_wrapper_catalog_reach e site bo arr pl rows n bs d tx log buf dir floor fence msg first_table
(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Mid) Env) Data Older Group Scan Fence SB ltac:(lia) Floor WarmTables)as(SiteGroup & Bounded).
pose proof(warmed_wrapper_scan_seed e site bs pl rows n bo arr tx log buf d dir floor fence
(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Mid) Env) Data Older Group Scan Fence SB ltac:(lia) Floor)as Registration.
assert(SenderRegion:message_sender_region site bs tx msg fence first_table).
{ pose proof Data as(_ & _ & Dom & Byte & Globals).
destruct(warmed_admission_sender e site bs pl rows n bo arr tx log buf msg fence first_table _ key L Fence
SenderE SenderQuery Dom Byte ltac:(apply Globals;cbn[List.In decoder_catalog_globals];tauto)
ltac:(apply Globals;left;reflexivity) ltac:(intros x Lo Hi;apply(Older fence x Fence);lia)
WarmTables Origin)as(SenderCell & Query & Owned).
exists key;eexists;exact(conj SenderCell(conj Query(seed_owned_runtime_tables site bs tx msg fence first_table _ Owned))). }
pose proof Origin as(a0 & _ & _ & _ & _ & _ & _ & _ & _ & gas & bank & available & RegWord & BankWord & Free & Sum & Cap).
pose proof(warmed_input_recipient e site msg bs Value InBlock)as Range.
assert(EmptyEnv:gas_cell site msg 24=Word(n2w 0) ->empty_message site msg fence).
{ intro Zero;apply(warmed_creation_environment e site msg first_table fence Fence WarmTables Value Zero Origin).
- intros a PathA TimeA;apply(Count a PathA);pose proof TimeS;lia.
- intros a u PathA Ha OrderA Vis Send MemKeep.
destruct(Hits e a u msg ToE TimeE PathA Ha OrderA Vis Send MemKeep)as(key0 & Name0 & Pair).
exact(resident_lookup_word u key0 (clock site)_ (path_mapped _ _ _ _ (path_mapped _ _ _ _ (path_mapped _ _ _ _ (path_mapped _ _ _ _ M Mid)Env)(cut_path_reaches _ _ _ _ _ PathA)) Vis) Name0 (Pair _)). }
split;[exact SiteGroup|split;[exact Bounded|split;[exact Registration|split;[|exact(ex_intro _ msg(ex_intro _ first_table(conj Named(conj WarmTables(conj (ex_intro _ gas(conj RegWord Cap))(conj SenderRegion(conj EmptyEnv Range)))))))]]]].
pose proof Group as(h0 & os & fs & Hp0 & _ & _ & BT & TxEnd & _).
pose proof(eq_trans(eq_sym Hp0)Fence)as Eq;injection Eq as <-.
pose proof Data as(_ & _ & Dom & Byte & Globals).
assert(Storage0:storage_before site tx h0).
{ eapply(warmed_empty_storage e site bs pl rows n bo arr tx log (BuilderKeyBuffer buf) h0 storage Group Hp0 StorageLo Empty Dom).
- apply Globals;left;reflexivity.
- intros x Lo Hi;apply(Older h0 x Hp0);lia. }
intros mv ft Warming;refine(let R:=warmed_interval_from_rows e site bs pl rows n bo arr tx log buf h0 protected Group
(GapE tx log buf Group) Hp0 LoProtected HiProtected ltac:(lia) Dom Byte _ _ _ mv ft Warming in conj(proj1 R)(conj(proj2 R)Storage0)).
-- apply Globals;cbn[List.In decoder_catalog_globals];tauto.
-- apply Globals;left;reflexivity.
-- intros x Lo Hi;apply(Older h0 x Hp0);lia. }
assert(InvE:forall e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->lower<=clock e ->inv e).
{ intros e EnvPath CutE;exact(ordinary_initialized_environment_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P At Fresh EnvPath CutE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap Digits Nib). }
enough(R:(forall msg,has_word site(strlit "m")msg ->warm_link_at site msg 152 /\warm_link_at site msg 160) /\inv site /\ ((forall e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->
lower<=clock e ->block_receipt_rows e bs bo arr) ->block_receipt_rows site bs bo arr) /\
exists e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m /\ lower<=clock e /\
warming_state_frame e site /\warmed_message_at_environment e site /\forall x,watch e x ->memory site x=memory e x).
{ destruct R as(Lk & I & Rows & e & E & T & KeepE);exact(conj Lk(conj I(conj Rows(ex_intro _ e(conj E(conj T(conj(InvE e E T)KeepE))))))). }
refine(ordinary_environment_warming_frame_links start m site lower bo arr pl rows n bs cells watch
(fun e h _ _ _ H x W=>conj(proj1 W)(proj2 W h H)) M (declaration_base _ _ _ D)
U P Mid ltac:(pose proof TimeS;lia) Path Cells Sponge ltac:(lia) _ _ _).
- intros e EnvPath CutE.
pose proof(InvE e EnvPath CutE)as Ie.
split;[exact Ie|].
pose proof(proj2 Ie c C)as Cat;pose proof Cat as((_ & _ & PlBs & _) & _).
intros row tab Member RowSlot;pose proof(catalog_table_header_floor e bs pl rows n bo arr c Cat row tab Member RowSlot);lia.
- intros e a mv EnvPath CutE EtoA ToA Ta Ha Limit OrderA.
destruct(Warm pre m e a mv At Initial Fresh EnvPath CutE EtoA ToA Ta Ha Limit)as((CountA & RowsA) & Recipient).
split;[exact CountA|];intros sn s1 tab R Edge Tab.
split;[exact(RowsA sn s1 tab R Edge Tab)|].
exact(warming_recipient_from_environment start e a sn s1 mv tab M (declaration_base _ _ _ D)
(reached_trans _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ EnvPath)) EtoA Ha Limit OrderA
Recipient R Edge Tab).
- intros e a u mv EnvPath CutE ToA _ Ha Bound R Send MemKeep.
destruct(Hits e a u mv EnvPath CutE ToA Ha Bound R Send MemKeep)as(key & Named & Pair).
exists key;split;[exact Named|split;[apply Pair|intros;apply Pair]].
Qed.
End Qz2db1.

Module Qz2db2.
Import Qz1e5d.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e08 Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.
Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.
Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz327.
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Import Qz1dea Qz1df4 Qz1ddf Qz4f5 Qzc7c Qz1454 Qz1010 Qz121e Qz64f Qz64e Qz105f Qzef Qz1c6 Qz1c3.
Import Qz1df5 Qz784 Qze7.
Import Qz1df6 Qz1099.
Import Qz1df9 Qzfda Qz876 Qz32a Qz318 Qz1197 Qz1652 Qzf7.
Import Qz2d7a Qz2d8e Qz2d90 Qz1de1 Qz17c Qzd54 Qz6ad Qz8c7 Qz13a3 Qz161d Qz1de4.
Import Qz2d91 Qz2d92 Qz11e5 Qzcca.
Import Qz2d93 Qz164a Qz1626 Qz382 Qz175 Qz1750 Qz1638 Qzd59 Qzcc3 Qzcb8 Qz1656.
Import Qz1e07 Qz19d2 Qz1dd6 Qz1dd7 Qz1744.
Import Qz1dfa Qz1def Qz15e6 Qzb04 Qz2d94.
Import Qz1e06.
Import Qz1621 Qz19d1 Qz1fe3 Qz1051 Qzd52.
Import Qz2d95 Qz1767 Qz2d96.
Import Qz2d97 Qzdbd.
Import Qz2d99 Qz1fe2 Qzf0d.
Import Qz1615 Qz1393 Qzd57.
Open Scope N_scope.
Local Opaque guestAst guest_table.

(* Under the guarded request invariant at a transaction entry, the journal global at any later
   invoke_message site of that transaction ends below the output block and the array. *)
Lemma guarded_journal_bound {F}(en site:state 64 F)bo arr pl rows n bs cells c log:
code en=guest_table ->transaction_request_invariant bo arr pl rows n bs cells en ->cells c ->
reached tx_body en invoke_message site ->
FLOOKUP(globals site)(strlit "journal")=Some(ValWord log) ->
w2n log+journal_bytes<=w2n bo /\w2n bo+88<=w2n arr.
Proof.
intros C(_ & All)Cc R Js.
destruct(All c Cc)as(_ & (idx & hp & key & j & owner & tab & _ & _ & Log & _ & _ & _ & End & Gap & _) & _).
rewrite(proj2(reached_keeps_key _ _ (proj2(proj1 journal_globals_fixed)) _ _ _ _ C
(eq_refl:keeps_key(strlit "journal")after_init_name tx_body=true) R))in Js.
rewrite Log in Js;injection Js as <-.
exact(conj End Gap).
Qed.

(* The same, with the site given by the transaction's fresh call and caller path (as in the guarded warming framework). *)
Lemma guarded_journal_bound_at {F}(en mid site:state 64 F)bo arr pl rows n bs cells c log:
code en=guest_table ->transaction_request_invariant bo arr pl rows n bs cells en ->cells c ->
evaluate(Qz8c7.fresh_tx_call,en)=(None,mid) ->
caller_path process_message_binding invoke_message site(transaction_after_fresh false)mid ->
FLOOKUP(globals site)(strlit "journal")=Some(ValWord log) ->
w2n log+journal_bytes<=w2n arr+128.
Proof.
intros C Inv Cc Fresh Path Js.
assert(LocalSite:reached tx_body en invoke_message site)
by(eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|exact(cut_path_reaches _ _ _ _ _ Path)]).
destruct(guarded_journal_bound en site bo arr pl rows n bs cells c log C Inv Cc LocalSite Js)as(E & G);lia.
Qed.
End Qz2db2.

Module Qz2db3.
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


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz2e9 Qz327.
Local Abbreviation mark:=(binding_name "sender").
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Import Qz1dea Qz1df4 Qz1ddf Qz4f5 Qzc7c Qz1454 Qz1010 Qz121e Qz64f Qz64e Qz105f Qzef Qz1c6 Qz1c3.
Import Qz1df5 Qz1de4 Qz784 Qze7.
Local Abbreviation check := (function_body guestFn_check_transaction).

Theorem returning_check_regions input ctxt s0 k out s t lower key rv bs pl rows n bo arr tx log buf cell dir floor (regions:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start output_init out ->reached output_init out check s ->
evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->has_word s(strlit "sender")key ->
w2n sponge_frontier<=w2n bs ->w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,regions b len ->w2n bs<=w2n b) ->
(w2n bs<=w2n(block_key_address bs) ->regions(block_key_address bs)64) ->
query_owned regions key ->ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions t /\withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell dir floor /\
forall b len a,regions b len ->contained_word b len a ->w2n bs<=w2n a ->w2n(block_key_address bs)+52<=w2n a ->memory t a=memory s a.
Proof.
intros D start U P Out Site Run Cut Sender SB Fl Low Buf Key Tx High Own Q L C.
destruct(ordinary_admission_account_regions input ctxt s0 k s t lower key rv D U P (reached_trans _ _ _ _ _ _ Out Site) Run Cut Sender)
as(next & last & Visit & Rest & Exit & Name & Transfer).
destruct(Transfer bs pl rows n bo arr tx log buf cell dir floor regions SB Fl Low Buf ltac:(lia) High Q L C)as(Ln & Cn & First).
destruct(ordinary_admission_suffix_words input ctxt s0 k out next last rv bs pl rows n bo arr tx log buf cell dir floor regions D Out
(reached_trans _ _ _ _ _ _ Site Visit) Fl Low Buf Key Tx Own Rest Ln Cn)as(Lt & Ct & Words).
split;[change(ordinary_mark_layout bs pl rows n bo arr tx log buf regions(state_frame t));rewrite Exit;exact Lt|split].
- exact(withdrawal_scan_catalog_frame last t _ _ _ _ _ _ _ _ _ _ _ _ Exit Ct).
- intros b len a I A Lo Hi;change(memory(state_frame t)a=memory s a);rewrite Exit.
exact(eq_trans(Words b len a I A Lo Hi)(First b len a I A)).
Qed.
End Qz2db3.

Module Qz2db4.
Import Qz159.
Import Qz1d8d.
Import Qzc16 Qz1d89.
Import Qz1d8c.
Import Qz150.
Import Qz4a6.
Import alignment.
Import Qzd76 Qz4f9 Qz3b8.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Import Qz376.
Import Qz377 Qz379 Qz37b.
Import Qz37c Qz37d.
Import Qz37e Qz19a Qz37f Qzfc Qz382.
Import Qz383 Qz1d87 Qz1d8b Qz1d79 Qz69.
Import Qzd76 Qz1d8c Qz1d8a Qz54 Qz88b.
Local Opaque evaluate guest_table guestAst function_body.
Local Definition tag_write:prog 64:=Store(increment(strlit "tx")(n2w 0))(loc "t").
Local Definition check_top:prog 64:=If(Cmp asm.NotEqual(RField 0(loc "top"))(Const(n2w 1)))(Raise(strlit "TxErr")(Const(n2w 3)))Skip.
Theorem slices_transaction_tag {F}(s b:state 64 F) tx tag:
code s=guest_table ->caller_path(binding_name "lst")slices_binding b after_tx_alloc s ->
has_word b(strlit "tx")tx ->has_word b(strlit "t")tag ->gas_cell b tx 0=Word tag.
Proof.
intros C Path Tx Tag;pose proof(caller_follows_spine _ _ _ _ _ Path)as P.
change(follows_route [seq_second;seq_second;seq_second;declaration_tail;declaration_tail;declaration_tail;seq_second;seq_second;seq_second] after_tx_alloc s slices_binding b)in P.
do 7 (let q:=fresh "q" in let u:=fresh "u" in destruct P as(q & u & [= <-] & _ & P)).
change(follows_route [seq_second;seq_second](Seq tag_write(Seq check_top slices_binding)) u5 slices_binding b)in P.
destruct P as(q & after_store & [= <-] & StoreEdge & q' & v & [= <-] & GuardEdge & _ & ->).
inversion StoreEdge;subst;inversion GuardEdge;subst.
match goal with A:evaluate(tag_write,?before)=(None,?post),B:evaluate(check_top,?post)=(None,b) |- _=>
rename A into Put;rename B into Check end.
pose proof(fallthrough_raise_guard _ _ _ _ _ Check)as B.
subst b.
destruct(store_keeps_bindings _ _ _ _ Put)as(Loc & G).
unfold has_word in Tx,Tag;rewrite Loc in Tx,Tag.
destruct(stored_word _ after_store _ (loc "t") _ tag (increment_eval _ _ tx (n2w 0) Tx) Tag Put)as(_ & Cell & _).
exact Cell.
Qed.
End Qz2db4.

Module Qz2db5.
Import Qz2ac.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz69 Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Import Qz376.
Import Qz377 Qz379 Qz37b.
Import Qz37c Qz37d.
Import Qz37e Qz19a Qz37f Qzfc Qz382.
Import Qz383 Qz3b3.
Import Qzab Qz75 Qz2e9 Qz1bf Qz1c1 Qz74 Qzc3 Qz42.
Import alignment.
Import Qzc6c Qz1d87 Qz1d88 Qz192d Qz320 Qz3b8 Qz4f9 Qz1623.
Import Qz1d8a Qz1d8d Qz2e9 Qzd76.
Local Abbreviation choice:=(Seq decode_recipient_choice(Seq write_recipient recipient_suffix)).
Local Opaque evaluate guest_table guestAst.
Local Example choice_scoped:prefix_target recipient_mark [strlit "t"; strlit "tx"]after_slices=Some choice.
Proof. reflexivity. Qed.
Local Lemma tag_before_choice {F}:@record_prefix_frame 8 F(before_mark recipient_mark after_slices).
Proof.
cbv [after_slices slices_binding after_tx_alloc binding_continuation transaction_alloc prefix_target binding_name recipient_mark rlp_decoder function_body guestFn_decode_transaction_rlp body before_mark].
repeat first [apply ProofBatch0086.Qz1d8a.prefix_read;reflexivity|
apply ProofBatch0086.Qz1d8a.prefix_store;split;vm_compute;discriminate ||reflexivity|
apply ProofBatch0086.Qz1d8a.prefix_seq;[reflexivity| |]|apply ProofBatch0086.Qz1d8a.prefix_if|
apply ProofBatch0086.Qz1d8a.prefix_decl;[discriminate|]|
apply ProofBatch0086.Qz1d8a.prefix_framed_call;[lia|first [exact(@scalar_word_frame F)|exact(@scalar_value_frame F)|exact(@fixed_item_frame F)|exact(@to_item_frame F)]]|
apply ProofBatch0086.Qz1d8a.prefix_bind;[lia|discriminate|exact(@bytes_item_frame F)|]].
Qed.
Theorem tag_at_recipient_choice {F}(en b:state 64 F) tx hp fp sp:
mapped en ->has_word en(strlit "tx")tx ->aligned 3 tx ->arena_pointers en hp fp sp ->ordered_arenas hp fp sp ->w2n tx+400<=w2n hp ->
caller_path recipient_mark choice b after_slices en ->
gas_cell b tx 0=gas_cell en tx 0 /\FLOOKUP(locals b)(strlit "t")=FLOOKUP(locals en)(strlit "t").
Proof.
intros M T A P O Fit Route;split.
- destruct(before_mark_state _ _ _ _ _ Route)as(z & E & Data).
destruct(tag_before_choice en z tx hp fp sp M P O T A Fit E)as(_ & Words).
unfold gas_cell;rewrite <-(f_equal fst Data:memory z=memory b),Words;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- exact(checked_path_slots _ _ _ _ _ _ Route choice_scoped _ (or_introl eq_refl)).
Qed.
End Qz2db5.

Module Qz2db6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz3 Qz8c Qz41 Qz1c5 Qzd4 Qz313 Qz50 Qz42 Qz5bc Qz601 Qz606 Qze3 Qz5 Qz3b6 Qz8f Qz81 Qz1.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Qz76e Qz4a Qz15a Qz68 Qz51 Qz67 Qz3a.
Import Qz76f Qz40 Qz1c Qz64 Qz5c Qz150 Qze0 Qz26 Qz5f3 Qz173 Qze6.
Import panProps.
Import Ast.
Import Qz6b Qz1ac Qz69 Qz18 Qzd0 Qzf0 Qz4d.
Import Qz1d78.
Import Qz1d79 Qz392 Qz377 Qzfc Qz2e9 Qz1d86 Qze7 Qz1c6 Qzf7 Qz1c7.
Import Qz1d87.
Local Opaque evaluate guest_table guestAst recipient_suffix.
Lemma setcode_recipient_value {F}(s t:state 64 F) tx arr j count lo hi (tab:word 64):
mapped s ->has_word s(strlit "tx")tx ->has_word s(strlit "arr")arr ->has_word s(strlit "k")(n2w j) ->
has_word s(strlit "t")(n2w 4) ->bounded_descriptors s arr count lo hi ->j<count ->hi+7<=w2n tab ->
evaluate(decode_recipient_choice,s)=(None,t) ->
has_word t(strlit "tx")tx /\exists key,has_word t(strlit "w")key /\lo<=w2n key /\w2n key+27<=w2n tab.
Proof.
intros M Tx A K Tag Rows J End Run.
assert(Guard:eval s recipient_guard=Some(ValWord(n2w 1))).
{ change(eval s(Cmp NotLower (loc "t")(panLang.Const(n2w 3)))=Some(ValWord(n2w 1)));cbn[eval loc];rewrite Tag;reflexivity. }
unfold decode_recipient_choice in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
change(evaluate(read_recipient_arm true,s)=(None,t))in Run.
destruct(width_call_result _ _ _ _ Run)as(vs & pc & ls & sh & val & z & Args & L & Body & ->).
cbn[extra.OPT_MMAP eval loc]in Args;rewrite A,K in Args;injection Args as <-.
split;[apply bind_other;[discriminate|exact Tx]|].
unfold lookup_code in L;rewrite(proj1 M),fixed_bytes_lookup in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(address_from_descriptor_table en z arr count lo hi j tab val M ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity) Rows J End Body)as(key & -> & Range).
exists key;exact(conj(bind_same _ _ _)Range).
Qed.
End Qz2db6.

Module Qz2db7.
Import Qz63.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz3 Qz8c Qz41 Qz1c5 Qzd4 Qz313 Qz50 Qz42 Qz5bc Qz601 Qz606 Qze3 Qz5 Qz3b6 Qz8f Qz81 Qz1.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Qz76e Qz4a Qz15a Qz68 Qz51 Qz67 Qz3a.
Import Qz76f Qz40 Qz1c Qz64 Qz5c Qz150 Qze0 Qz26 Qz5f3 Qz173 Qze6.
Import panProps.
Import Ast.
Import Qz6b Qz1ac Qz69 Qz18 Qzd0 Qzf0 Qz4d.
Import Qz1d78.
Import Qz1d79 Qz392 Qz377 Qzfc Qz2e9 Qz1d86 Qze7 Qz1c6 Qzf7 Qz1c7.
Import Qz1d87 Qz1d8a Qzc6c Qz376 Qz2ac Qz320 Qz3b3 Qz382 Qz378 Qz19a.
Import alignment.
Local Opaque evaluate guest_table guestAst recipient_suffix.
Import Qz2db6 Qz74.
Local Example returns_tx:returns_local(strlit "tx")recipient_suffix=true.
Proof. vm_compute;reflexivity. Qed.
Lemma decoder_recipient_tag {F}(s t:state 64 F):
evaluate(decode_recipient_choice,s)=(None,t) ->exists tag,has_word s(strlit "t")tag.
Proof.
unfold decode_recipient_choice;rewrite evaluate_eqn;cbn[evaluate_body].
change(recipient_guard)with(Cmp NotLower (loc "t")(panLang.Const(n2w 3))).
cbn[eval loc];destruct(FLOOKUP(locals s)(strlit "t"))as[[[w]| |]|]eqn:E;try discriminate.
intros _;exists w;exact E.
Qed.
Theorem typed_recipient_choice_returns {F}(b fin:state 64 F) ret tx arr j count lo hi (tab hp fp sp:word 64):
mapped b ->evaluate(Seq decode_recipient_choice(Seq write_recipient recipient_suffix),b)=(Some(panSem.Return ret),fin) ->
has_word b(strlit "tx")tx ->has_word b(strlit "arr")arr ->has_word b(strlit "k")(n2w j) ->
bounded_descriptors b arr count lo hi ->j<count ->hi+7<=w2n tab ->aligned 3 tx ->
arena_pointers b hp fp sp ->ordered_arenas hp fp sp ->w2n tx+400<=w2n hp ->
(exists tag,has_word b(strlit "t")tag) /\gas_cell fin tx 0=gas_cell b tx 0 /\
(has_word b(strlit "t")(n2w 4) ->exists key,ret=ValWord tx /\gas_cell fin tx 152=panSem.Word key /\lo<=w2n key /\w2n key+27<=w2n tab).
Proof.
intros Mb Exec Tx A K Rows J End Al P O Fit.
destruct(returning_sequence decode_recipient_choice _ b fin ret eq_refl Exec)as(c & Read & Rest).
destruct(returning_sequence write_recipient _ c fin ret eq_refl Rest)as(after & Put & Tail).
assert(Choice:@record_prefix_frame 8 F decode_recipient_choice).
{ unfold decode_recipient_choice;apply ProofBatch0086.Qz1d8a.prefix_if;unfold read_recipient_arm,width_call;
apply ProofBatch0086.Qz1d8a.prefix_framed_call;try lia;[apply fixed_item_frame|apply to_item_frame]. }
destruct(Choice b c tx hp fp sp Mb P O Tx Al Fit Read)as(Pc & Prev).
assert(T:has_word c(strlit "tx")tx)by(unfold has_word;rewrite(Qz42.framed_sound (strlit "tx") decode_recipient_choice eq_refl _ _ _ Read Logic.I);exact Tx).
assert(Ta:has_word after(strlit "tx")tx)by(unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ Put));exact T).
assert(Pa:arena_pointers after hp fp sp)by(unfold arena_pointers;rewrite(proj2(store_keeps_bindings _ _ _ _ Put));exact Pc).
pose proof(recipient_tail_preserves_record after fin tx hp fp sp ret (mapped_preserved _ _ _ _ Put (mapped_preserved _ _ _ _ Read Mb))
Ta Al Pa O Fit Tail)as Keep.
assert(F152:w2n(tx+n2w 152)%w=w2n tx+152)by(apply frame_slot_offset;pose proof(w2n_lt hp);lia).
assert(F0:w2n(tx+n2w 0)%w=w2n tx)by(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia).
split;[exact(decoder_recipient_tag _ _ Read)|split].
- unfold gas_cell;rewrite Keep by lia.
rewrite(store_above c after _ _ (tx+n2w 152)%w (w2n tx+8)(mapped_preserved _ _ _ _ Read Mb)(increment_eval c _ tx (n2w 152) T)ltac:(lia) Put)by lia.
apply Prev;lia.
- intros Tag;destruct(setcode_recipient_value b c tx arr j count lo hi tab Mb Tx A K Tag Rows J End Read)as(_ & key & W & Bounds).
destruct(stored_word c after _ (loc "w") _ key (increment_eval c _ tx (n2w 152) T) W Put)as(_ & Cell & _).
exists key;split;[eapply(returns_local_sound _ _ returns_tx);[exact Ta|exact Tail]|split;[|exact Bounds]].
unfold gas_cell;rewrite Keep by lia;exact Cell.
Qed.
End Qz2db7.

Module Qz2db8.
Import Qz159.
Import Qz1d8d.
Import Qzc16 Qz1d89.
Import Qz1d8c.
Import Qz150.
Import Qz4a6.
Import alignment.
Import Qzd76 Qz4f9 Qz3b8.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Import Qz376.
Import Qz377 Qz379 Qz37b.
Import Qz37c Qz37d.
Import Qz37e Qz19a Qz37f Qzfc Qz382.
Import Qz383 Qz1d87 Qz1d8b Qz1d79 Qz69.
Local Example read_path:prefix_target recipient_mark [strlit "tx";strlit "lst"] after_slices=
Some(Seq decode_recipient_choice(Seq write_recipient recipient_suffix)).
Proof. reflexivity. Qed.
Local Example read_checks:arena_check decoder_arenas(before_mark recipient_mark after_slices)=true /\
call_global_check heap_key(enabled decoder_heap_readers)(before_mark recipient_mark after_slices)=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Definition after_arr:=match after_slices with Dec _ _ _ q=>q|_=>Skip end.
Local Definition at_recipient:=Seq decode_recipient_choice(Seq write_recipient recipient_suffix).
Local Example arr_path:unique_route(spine_route recipient_mark after_arr) recipient_mark after_arr at_recipient.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma slice_binding_array {F}(s t:state 64 F) arr count:
code s=guest_table ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord count]) ->
caller_path recipient_mark at_recipient t after_slices s ->has_word t(strlit "arr")arr.
Proof.
intros C L P;pose proof(caller_follows_spine _ _ _ _ _ P)as Path.
change(follows_route(declaration_tail::spine_route recipient_mark after_arr)after_slices s at_recipient t)in Path.
destruct Path as(q & u & [= <-] & Edge & Tail).
assert(A:has_word u(strlit "arr")arr).
{ inversion Edge;subst;match goal with H:eval s _=Some _|-_=>cbn [eval]in H;rewrite L in H;injection H as <- end;apply bind_same. }
unfold has_word;rewrite(lexical_slot _ _ _ _ (strlit "arr") u t arr_path eq_refl (child_code _ _ _ _ C Edge) Tail);exact A.
Qed.
Lemma slice_binding_count {F}(s t:state 64 F) arr count fields:
FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord count]) ->
has_word s(strlit "nfields")fields ->caller_path recipient_mark at_recipient t after_slices s ->count=fields.
Proof.
intros L N P;pose proof(caller_follows_spine _ _ _ _ _ P)as Path.
destruct Path as(q & u & [= <-] & Edge & q' & v & [= <-] & Check & Tail).
assert(Names:forall name,name<>strlit "arr" ->FLOOKUP(locals u)name=FLOOKUP(locals s)name).
{ inversion Edge;subst;intros name Ne;cbn [set_var set_locals locals]. rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
inversion Check;subst;match goal with H:evaluate(If _ _ _,_)=(None,_)|-_=>rename H into Test end.
rewrite evaluate_eqn in Test;cbn [evaluate_body eval]in Test.
rewrite(Names(strlit "lst")ltac:(discriminate)),(Names(strlit "nfields")ltac:(discriminate)),L,N in Test.
destruct(classical_dec(count=fields))as[Eq|Ne];[exact Eq|].
change((if negb(bool_decide((if negb(bool_decide(count=fields)) then n2w 1 else n2w 0)= (n2w 0:word 64))) then evaluate(Raise(strlit "TxErr")(Const(n2w 4)),u)else evaluate(Skip,u))=(None,v))in Test.
destruct(bool_decide(count=fields))eqn:C in Test;[apply bool_decide_spec in C;contradiction|].
change(evaluate(Raise(strlit "TxErr")(Const(n2w 4)),u)=(None,v))in Test;rewrite evaluate_eqn in Test;cbn [evaluate_body eval]in Test;repeat match type of Test with context[match ?x with _=>_ end]=>destruct x in Test end;discriminate.
Qed.
Local Lemma materialized_args {F}(en:state 64 F) name body pc params sh (p rem:word 64):
FLOOKUP guest_table name=Some([(strlit "p",One);(strlit "len",One)],(body,Comb[One;One])) ->
lookup_code guest_table name [ValWord p;ValWord rem]=Some(pc,(params,sh)) ->
has_word(set_locals params en)(strlit "p")p /\has_word(set_locals params en)(strlit "len")rem.
Proof. intros Fn;unfold lookup_code;rewrite Fn;destruct(_ && _)%bool;[intros [= <- <- <-];split;reflexivity|discriminate]. Qed.
Local Lemma materialized_slices {F}(en mid:state 64 F) args params sh h f sp p rem out:
mapped en ->arena_pointers en h f sp ->ordered_arenas h f sp ->w2n p+w2n rem<=w2n h ->
args=[ValWord p;ValWord rem] ->
lookup_code guest_table slices_name args=Some(function_body guestFn_rlp_list_to_slices,(params,sh)) ->
evaluate(function_body guestFn_rlp_list_to_slices,set_locals params(dec_clock en))=(Some(panSem.Return out),mid) ->
exists count,out=panSem.RStruct[ValWord h;ValWord count] /\bounded_descriptors mid h (w2n count)(w2n p)(w2n p+w2n rem).
Proof.
intros M P O Bound -> Look Run.
assert(Fn:FLOOKUP guest_table slices_name=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
destruct(materialized_args (dec_clock en) _ _ _ _ _ p rem Fn Look)as(Par & Length).
exact(returned_slice_descriptors (set_locals params(dec_clock en)) mid h f sp p rem out M P O Par Length Bound Run).
Qed.
Local Example tx_outer_slots:prefix_target(binding_name "tx")[strlit "p";strlit "len"]rlp_decoder=Some transaction_alloc.
Proof. reflexivity. Qed.
Local Example tx_before_heap:call_global_check heap_key(enabled decoder_heap_readers)(before_mark(binding_name "tx")rlp_decoder)=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz2db4 Qz2db5 Qz2db7.
Theorem allocated_recipient_with_tag {F}(s t:state 64 F)ret:
mapped s ->guest_arenas s ->evaluate(rlp_decoder,s)=(Some(panSem.Return ret),t) ->
exists b pre tx arr count j,reached rlp_decoder s slices_binding b /\reached rlp_decoder s decode_recipient_choice pre /\has_word pre(strlit "tx")tx /\
FLOOKUP(locals pre)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord count]) /\
has_word pre(strlit "arr")arr /\has_word pre(strlit "k")(n2w j) /\3<=j<=5 /\j<w2n count /\(forall p len base,has_word s(strlit "p")p ->has_word s(strlit "len")len ->heap_ptr_at s base ->0<w2n len ->w2n p+w2n len<dimword 64 ->base=tx /\w2n tx+400<=w2n arr /\envelope_top b(w2n p)(w2n p+w2n len)) /\(forall p rem,eval b(RField 1(Var Local(strlit "top")))=Some(ValWord p) ->eval b(RField 2(Var Local(strlit "top")))=Some(ValWord rem) ->w2n p+w2n rem<=w2n arr ->bounded_descriptors pre arr(w2n count)(w2n p)(w2n p+w2n rem)) /\forall lo hi (tab:word 64),
bounded_descriptors pre arr (w2n count) lo hi ->hi+7<=w2n tab ->
exists key,ret=ValWord tx /\gas_cell t tx 152=panSem.Word key /\(key=n2w 0 \/lo<=w2n key /\w2n key+27<=w2n tab) /\
(gas_cell t tx 0=Word(n2w 4) -> lo<=w2n key /\w2n key+27<=w2n tab).
Proof.
intros M Arenas E;destruct decoder_prefix_checks as (First & Second & _ & Heap2 & _);destruct read_checks as(Third & Heap3).
destruct(checked_prefix_path _ _ _ _ tx_alloc_path _ _ _ _ _ (reached_root _ s) E) as (a & z & Path1 & R1 & _ & Bind1).
destruct(caller_path_exit_memory _ _ _ _ _ Path1 _ _ Bind1) as (end1 & End1 & Mem1);rewrite E in End1;injection End1 as <-.
destruct(caller_path_arenas _ _ _ _ _ _ (@decoder_arenas_sound F) Path1 First M Arenas) as (tx & fp & sp & P & O).
assert(Ma:mapped a) by (split;[rewrite(reached_code _ _ _ _ R1);apply M|rewrite(reached_domain _ _ _ _ R1);apply M]).
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ R1 Bind1) as (vs & pc & ls & rt & v & allocated & z1 & Args & L & _ & Alloc & R2 & Tail).
cbn [OPT_MMAP eval] in Args;injection Args as <-;rewrite(proj1 Ma) in L.
destruct(alloc_array_call _ _ _ _ (dec_clock a) allocated tx fp sp v (proj1 Ma) P O L Alloc) as (-> & Room & P1 & O1 & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st) in * end.
assert(M1:mapped first) by exact(mapped_preserved _ (set_locals ls(dec_clock a)) _ _ Alloc Ma).
assert(T1:has_word first(strlit "tx")tx) by (unfold first,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(checked_prefix_path _ _ _ _ slices_decoder_path _ _ _ _ _ R2 Tail) as (b & z2 & Path2 & Rb & Slots & Bind2).
assert(Mb:mapped b) by (split;[rewrite(reached_code _ _ _ _ Rb);apply M|rewrite(reached_domain _ _ _ _ Rb);apply M]).
destruct(caller_path_arenas _ _ _ _ _ _ (@decoder_arenas_sound F) Path2 Second M1 (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ (conj P1 O1))))) as (h & f & sp' & Pb & Ob).
pose proof(prefix_heap_slot _ _ _ _ _ Path2 (proj1 M1) Heap2) as H1.
assert(Hh:h=heap_next tx(n2w 400)).
{ pose proof(proj1 Pb) as H;change(FLOOKUP(globals b)heap_key=Some(ValWord h)) in H;rewrite H1 in H;change(FLOOKUP(globals allocated)(strlit "heap_ptr")=Some(ValWord h)) in H;rewrite(proj1 P1) in H;injection H;auto. }
assert(Tb:has_word b(strlit "tx")tx) by (unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact T1).
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ Rb Bind2) as (args & fn & params & sh & out & mid & z3 & SliceArgs & Look & _ & Slices & R3 & Body).
assert(Fn:FLOOKUP guest_table slices_name=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_list_to_slices,Comb[One;One]))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mb) Fn Look) as ->.
destruct(bounded_slices_frame (set_locals params(dec_clock b)) mid h f sp' out Mb Pb Ob Slices) as (n & -> & _ & SliceRoom & P2 & O2 & (_ & _ & BelowSlice) & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(second:=st) in * end.
assert(M2:mapped second) by exact(mapped_preserved _ (set_locals params(dec_clock b)) _ _ Slices Mb).
destruct(checked_prefix_path _ _ _ _ read_path _ _ _ _ _ R3 Body) as (pre & last & Path3 & R & Slots3 & End).
destruct(caller_path_arenas _ _ _ _ _ _ (@decoder_arenas_sound F) Path3 Third M2 (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ (conj P2 O2))))) as (hp & ff & ss & P3 & O3).
pose proof(prefix_heap_slot _ _ _ _ _ Path3 (proj1 M2) Heap3) as H2.
assert(Hp:hp=heap_next h(n2w(w2n n*16))) by (pose proof(proj1 P3) as H;change(FLOOKUP(globals pre)heap_key=Some(ValWord hp)) in H;rewrite H2 in H;change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord hp)) in H;rewrite(proj1 P2) in H;injection H;auto).
assert(Tp:has_word pre(strlit "tx")tx) by (unfold has_word;rewrite(Slots3 _ (or_introl eq_refl));unfold second;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb).
assert(Mp:mapped pre) by (split;[rewrite(reached_code _ _ _ _ R);apply M|rewrite(reached_domain _ _ _ _ R);apply M]).
assert(Before:w2n tx+400<=w2n hp) by (change(w2n(n2w 400:word 64)) with 400 in Room;subst h hp;lia).
destruct(caller_path_exit_memory _ _ _ _ _ Path2 _ _ Bind2) as (e2 & E2 & MG2);rewrite Tail in E2;injection E2 as <-.
destruct(caller_path_exit_memory _ _ _ _ _ Path3 _ _ End) as (e3 & E3 & MG3);rewrite Body in E3;injection E3 as <-.
(* Recover the exit frames of the two successful declaration calls. *)
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind1) as (vs' & pc' & ls' & rt' & v' & mid' & z' & A' & L' & Call' & Tail' & ->).
cbn [OPT_MMAP eval] in A';injection A' as <-;rewrite(proj1 Ma),L in L';injection L' as <- <- <-;rewrite Alloc in Call';injection Call' as <- <-;fold first in Tail';rewrite Tail in Tail';injection Tail' as <-.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind2) as (args' & fn' & params' & sh' & out' & mid' & z' & A' & L' & Call' & End' & ->).
lazymatch type of Look with lookup_code _ _ ?args=_=>assert(Eq:args'=args) by congruence end;subst args'.
assert(FnEq:fn'=function_body guestFn_rlp_list_to_slices) by congruence;assert(ParamEq:params'=params) by congruence;subst fn' params';rewrite Slices in Call';injection Call' as <- <-;fold second in End';rewrite Body in End';injection End' as <-.
destruct reflected_field_count as(_b & Fields & ->).
destruct(Fields F first b Logic.I Path2)as(nf & Name & NF).
assert(NF2:has_word second(strlit "nfields")nf)by(unfold second,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Name).
assert(Lst:FLOOKUP(locals second)(strlit "lst")=Some(panSem.RStruct[ValWord h;ValWord n]))by(unfold second;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(slice_binding_count second pre h n nf Lst NF2 Path3)as CountEq.
destruct reflected_recipient_index as(_b & Index & ->).
destruct(Index F second pre Logic.I Path3)as(i & Ki & IB).
assert(J:w2n i<w2n n)by(rewrite CountEq;change(9<=w2n nf<=14)in NF;change(3<=w2n i<=5)in IB;lia).
exists b,pre,tx,h,n,(w2n i);split;[exact Rb|];split;[eapply reached_child;[exact R|apply seq_left_run]|split;[exact Tp|split]].
- rewrite(Slots3 _ (or_intror(or_introl eq_refl)));unfold second;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- assert(A:has_word pre(strlit "arr")h).
{ apply(slice_binding_array second pre h n (proj1 M2));[unfold second;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Path3]. }
split;[exact A|split;[rewrite n2w_w2n;exact Ki|split;[exact IB|split;[exact J|split;[|split]]]]].
+ intros src bytes base PS LS Base Pos Bound.
pose proof(checked_path_slots _ _ _ _ _ _ Path1 tx_outer_slots)as Inputs.
assert(PF:has_word first(strlit "p")src)by(unfold first,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,(Inputs (strlit "p")(or_introl eq_refl));exact PS).
assert(LF:has_word first(strlit "len")bytes)by(unfold first,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,(Inputs (strlit "len")(or_intror(or_introl eq_refl)));exact LS).
pose proof(prefix_heap_slot _ _ _ _ _ Path1(proj1 M)tx_before_heap)as Heap.
pose proof(proj1 P)as Cur;change(FLOOKUP(globals a)heap_key=Some(ValWord tx))in Cur;rewrite Heap in Cur;unfold heap_key in Cur;rewrite Base in Cur;injection Cur as Eq.
split;[congruence|split;[rewrite Hh;exact Room|exact(envelope_slice_origin F first b src bytes M1 PF LF Pos Bound Path2)]].
+ intros p rem V1 V2 Range;cbn [extra.OPT_MMAP]in SliceArgs;rewrite V1,V2 in SliceArgs;injection SliceArgs as Arg.
pose proof Look as Known;rewrite(proj1 Mb)in Known.
destruct(materialized_slices b mid args params sh h f sp' p rem _ Mb Pb Ob Range ltac:(congruence) Known Slices)as(num & Num & Rows);injection Num as <-.
apply(read_prefix_descriptors second pre tx h (w2n n) (heap_next h(n2w(w2n n*16))) f sp' _ _ M2 P2 O2);[unfold second,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb|rewrite Hh;exact Room|exact SliceRoom|exact Rows|exact Path3].
+ intros lo hi tab Rows Limit.
assert(Al:aligned 3 tx)by exact(proj1(proj2(proj2(proj2(proj2(proj2 O)))))).
destruct(recipient_choice_returns pre last ret tx h (w2n i) (w2n n) lo hi tab hp ff ss Mp End Tp A ltac:(rewrite n2w_w2n;exact Ki) Rows J Limit Al P3 O3 Before)as(key & Ret & W & Bounds).
pose proof(f_equal fst (eq_trans Mem1(eq_trans MG2 MG3)):memory t=memory last)as EndMem.
exists key;split;[exact Ret|split;[unfold gas_cell;now rewrite EndMem|split;[exact Bounds|]]].
intros Is4.
destruct(typed_recipient_choice_returns pre last ret tx h (w2n i) (w2n n) lo hi tab hp ff ss Mp End Tp A ltac:(rewrite n2w_w2n;exact Ki) Rows J Limit Al P3 O3 Before)
as((tag & NameTag) & Field & Fixed).
assert(Tsecond:has_word second(strlit "tx")tx)by(unfold second,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb).
destruct(tag_at_recipient_choice second pre tx _ _ _ M2 Tsecond Al P2 O2 ltac:(now rewrite <-Hp) Path3)as(Header & Local).
assert(TagB:has_word b(strlit "t")tag).
{ unfold has_word in NameTag|-*;rewrite Local in NameTag;unfold second in NameTag;cbn[set_var set_locals locals]in NameTag;now rewrite FLOOKUP_UPDATE in NameTag. }
pose proof(slices_transaction_tag first b tx tag (proj1 M1) Path2 Tb TagB)as Published.
assert(Eq:tag=n2w 4).
{ unfold gas_cell in Is4;rewrite EndMem in Is4.
change(gas_cell last tx 0=Word(n2w 4))in Is4;rewrite Field,Header in Is4.
change(memory mid(tx+n2w 0)%w=Word(n2w 4))in Is4.
rewrite BelowSlice in Is4 by(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);rewrite Hh;change(w2n(n2w 400:word 64))with 400 in Room;lia).
change(gas_cell b tx 0=Word(n2w 4))in Is4;rewrite Published in Is4;now injection Is4. }
subst tag;destruct(Fixed NameTag)as(key' & _ & W' & Lower & Upper);rewrite W in W';injection W' as <-;auto.
Qed.






Theorem decoder_recipient_with_type {F}(s t:state 64 F) ret src bytes base:
mapped s ->guest_arenas s ->has_word s(strlit "p")src ->has_word s(strlit "len")bytes ->
heap_ptr_at s base ->0<w2n bytes ->w2n src+w2n bytes<=w2n base ->
evaluate(rlp_decoder,s)=(Some(panSem.Return ret),t) ->
exists key,ret=ValWord base /\gas_cell t base 152=panSem.Word key /\
(key=n2w 0 \/w2n src<=w2n key /\w2n key+27<=w2n src+w2n bytes+7) /\
(gas_cell t base 0=Word(n2w 4) ->w2n src<=w2n key).
Proof.
intros M A P L H Pos Fit Run;destruct(allocated_recipient_with_tag s t ret M A Run)as(b & pre & tx & arr & n & j & _ & _ & _ & _ & _ & _ & _ & _ & Origin & Cells & Read).
destruct(Origin src bytes base P L H Pos ltac:(pose proof(w2n_lt base);lia))as(-> & Room & flag & data & sz & tail & Top & Lower & End).
assert(V1:eval b(RField 1(Var Local(strlit "top")))=Some(ValWord data))by(cbn[eval];rewrite Top;reflexivity).
assert(V2:eval b(RField 2(Var Local(strlit "top")))=Some(ValWord sz))by(cbn[eval];rewrite Top;reflexivity).
set(limit:=w2n src+w2n bytes+7).
assert(Small:limit<dimword 64)by(unfold limit;pose proof(w2n_lt arr);lia).
assert(Cast:w2n(n2w limit:word 64)=limit)by(rewrite w2n_n2w,N.mod_small;auto).
destruct(Read _ _ (n2w limit)(Cells data sz V1 V2 ltac:(lia)) ltac:(rewrite End,Cast;reflexivity ||lia))as(key & Ret & W & Bounds & Typed).
exists key;split;[exact Ret|split;[exact W|split;[|intro Tag;destruct(Typed Tag);lia]]];destruct Bounds as[Z|(D & E)];[left;exact Z|right;rewrite Cast in E;split;[lia|exact E]].
Qed.
End Qz2db8.

Module Qz2db9.
Import Qz159.
Import Qz1d8d.
Import Qzc16 Qz1d89.
Import Qz1d8c.
Import Qz150.
Import Qz4a6.
Import alignment.
Import Qzd76 Qz4f9 Qz3b8.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Import Qz376.
Import Qz377 Qz379 Qz37b.
Import Qz37c Qz37d.
Import Qz37e Qz19a Qz37f Qzfc Qz382.
Import Qz383 Qz1d87 Qz1d8b Qz1d79 Qz69.
Import Qz2db8.
Local Lemma transaction_input_locals {F}(en:state 64 F) name body pc params sh (p len:word 64):
FLOOKUP guest_table name=Some([(strlit "p",One);(strlit "len",One)],(body,One)) ->
lookup_code guest_table name [ValWord p;ValWord len]=Some(pc,(params,sh)) ->
has_word(set_locals params en)(strlit "p")p /\has_word(set_locals params en)(strlit "len")len.
Proof. intros Fn;unfold lookup_code;rewrite Fn;destruct(_ && _)%bool;[intros [= <- <- <-];split;reflexivity|discriminate]. Qed.
Lemma returning_envelope_nonempty {F}(s t:state 64 F) len rv:
has_word s(strlit "len")len ->evaluate(rlp_decoder,s)=(Some(panSem.Return rv),t) ->0<w2n len.
Proof.
intros Len Run;destruct(N.eq_dec(w2n len)0)as[Zero|Pos];[|lia].
assert(Eq:len=n2w 0)by(rewrite <-(n2w_w2n len),Zero;reflexivity);subst len.
lazymatch eval hnf in rlp_decoder with Seq ?p ?q=>destruct(seq_return_after p q s t rv (Qzdf.all_returns_sound (fun _=>false)(fun _=>False) ltac:(intros;discriminate) p eq_refl) Run)as(u & Guard & _) end.
rewrite evaluate_eqn in Guard;cbn [evaluate_body eval]in Guard;rewrite Len in Guard.
change(evaluate(Raise(strlit "TxErr")(Const(n2w 1)),s)=(None,u))in Guard;rewrite evaluate_eqn in Guard;cbn[evaluate_body eval]in Guard;
repeat match type of Guard with context[match ?x with _=>_ end]=>destruct x in Guard end;discriminate.
Qed.
Theorem transaction_recipient_with_type {F}(s t:state 64 F)rv p len base:
mapped s ->guest_arenas s ->has_word s(strlit "p")p ->has_word s(strlit "len")len ->
heap_ptr_at s base ->w2n p+w2n len<=w2n base ->evaluate(tx_decoder_body,s)=(Some(panSem.Return rv),t) ->
exists key,rv=ValWord base /\gas_cell t base 152=panSem.Word key /\
(key=n2w 0 \/w2n p<=w2n key /\w2n key+27<=w2n p+w2n len+7) /\
(gas_cell t base 0=Word(n2w 4) ->w2n p<=w2n key).
Proof.
intros M Aren P Len H Fit Run;destruct(returned_decl _ _ _ _ _ _ _ Run) as (tx0 & u & _ & R & ->).
destruct(returned_decl _ _ _ _ _ _ _ R) as (rc & z & _ & T & ->).
lazymatch type of T with evaluate(_,?st)=_=>set(caller:=st) in * end.
rewrite evaluate_eqn in T;cbn [evaluate_body] in T;rewrite fix_clock_evaluate in T.
rewrite (evaluate_eqn (panLang.Call _ _ _)) in T;cbn [evaluate_body] in T.
destruct(OPT_MMAP _ _) as [vs|] eqn:Args;[|discriminate T].
assert(C:code caller=guest_table) by apply M.
destruct(lookup_code _ _ _) as [[pc [ls rt]]|] eqn:L;[|discriminate T].
destruct(clock caller=?0);[discriminate T|];rewrite fix_clock_evaluate in T.
assert(Fn:FLOOKUP guest_table(strlit "decode_transaction_rlp")=Some([(strlit "p",One);(strlit "len",One)],(rlp_decoder,One))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L) as ->.
destruct(evaluate(rlp_decoder,set_locals ls(dec_clock caller))) as [[res|] child] eqn:Call;[destruct res|];try discriminate T.
- destruct(negb _) in T;[discriminate T|];destruct(is_valid_value _ _ _ _) in T;[|discriminate T].
rewrite evaluate_eqn in T;cbn [evaluate_body eval set_kvar set_var set_locals locals] in T;rewrite FLOOKUP_UPDATE in T;destruct(decide(strlit "tx"=strlit "tx"));[|congruence].
destruct(_ <=? _) in T;[injection T as <- <-|discriminate T].
assert(Vs:vs=[ValWord p;ValWord len]).
{ cbn [extra.OPT_MMAP eval caller set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE,P,Len in Args;injection Args;auto. }
subst vs;rewrite C in L.
destruct(transaction_input_locals (dec_clock caller) _ _ _ _ _ p len Fn L)as(Pin & Lin).
destruct(Aren)as(hp & fp & sp & Ptr & Ord).
assert(Ain:guest_arenas(set_locals ls(dec_clock caller)))by(exists hp,fp,sp;exact(conj Ptr Ord)).
exact(decoder_recipient_with_type (set_locals ls(dec_clock caller)) child _ p len base M Ain Pin Lin H (returning_envelope_nonempty _ _ _ _ Lin Call) Fit Call).
- destruct(bool_decide _) in T;[destruct(FLOOKUP _ _) in T|];try discriminate T;destruct(_ && _)%bool in T;[|discriminate T].
rewrite(evaluate_eqn (Raise _ _)) in T;cbn [evaluate_body] in T;destruct(FLOOKUP _ _) in T;[|discriminate T];destruct(eval _ _) in T;[|discriminate T];destruct(_ && _)%bool in T;discriminate T.
Qed.
Theorem transaction_recipient_in_input {F}(s t:state 64 F)rv p len base:
mapped s ->guest_arenas s ->has_word s(strlit "p")p ->has_word s(strlit "len")len ->
heap_ptr_at s base ->w2n p+w2n len<=w2n base ->evaluate(tx_decoder_body,s)=(Some(panSem.Return rv),t) ->
exists key,rv=ValWord base /\gas_cell t base 152=panSem.Word key /\
(key=n2w 0 \/w2n p<=w2n key /\w2n key+27<=w2n p+w2n len+7).
Proof.
intros M Aren P Len H Fit Run;destruct(transaction_recipient_with_type s t rv p len base M Aren P Len H Fit Run)as(key & V & W & B & _);exists key;auto.
Qed.
End Qz2db9.

Module Qz2dba.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1c2 Qz383 Qz3b8 Qz4f9.
Import extra.
Import Qzbbe Qzb63 Qz82c Qz41 Qze7.
Import asm.
Import lemmas.
Definition iteration_pointer_address:exp 64:=Op Add[loc "ptxs";scaled_index].
Definition iteration_length_address:exp 64:=Op Add[loc "ptxs";scaled_index;panLang.Const(n2w 8)].
Lemma iteration_span_arguments {F}(s:state 64 F) arr n j pl vs:
has_word s(strlit "ptxs")arr ->has_word s(strlit "i")(n2w j) ->j<n ->
descriptors_below_payload s arr n pl ->extra.OPT_MMAP(eval s)decode_args=Some vs ->
exists p len,vs=[ValWord p;ValWord len] /\w2n p+w2n len+8<=w2n pl.
Proof.
intros Arr I J Rows Args;destruct(Rows j J)as(p & len & P & L & _ & Range).
assert(Pa:eval s iteration_pointer_address=Some(ValWord(arr+n2w(16*j))%w)).
{ change(eval s(indexed_address(strlit "ptxs")(strlit "i")16)=Some(ValWord(arr+n2w(16*j))%w));rewrite(indexed_eval s _ _ arr (n2w j) 16 Arr I);unfold indexed_word;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
assert(La:eval s iteration_length_address=Some(ValWord(tx_length_cell arr j))).
{ cbn[iteration_length_address scaled_index loc eval extra.OPT_MMAP];rewrite Arr,I;
change(Some(ValWord(arr+(n2w j*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord(tx_length_cell arr j))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;unfold tx_length_cell;rewrite N.mul_comm;reflexivity. }
change(extra.OPT_MMAP(eval s)[panLang.Load One iteration_pointer_address;panLang.Load One iteration_length_address]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One iteration_pointer_address))as[a|]eqn:A;[|discriminate];destruct(eval s(panLang.Load One iteration_length_address))as[b|]eqn:B;[|discriminate].
pose proof(successful_descriptor_load s _ _ _ _ Pa P A)as ->;pose proof(successful_descriptor_load s _ _ _ _ La L B)as ->;injection Args as <-;exists p,len;auto.
Qed.
End Qz2dba.

Module Qz2dbb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1c2 Qz383 Qz3b8 Qz4f9.
Import Qzc57.
Theorem decoder_before_dispatch_binding {F}(start u:state 64 F):mapped start ->reached Qz1e.entry_call start tx_call u ->
exists iter ls rv last,reached Qz1e.entry_call start tx_iteration iter /\reached tx_iteration iter tx_call u /\
Qz81.entry_call iter (strlit "decode_transaction") decode_args tx_decoder_body ls One /\
evaluate(tx_decoder_body,set_locals ls(dec_clock iter))=(Some(panSem.Return rv),last) /\
FLOOKUP(locals u)(strlit "tx")=Some rv /\ globals u=globals last /\memory u=memory last /\memaddrs u=memaddrs last /\
FLOOKUP(locals u)(strlit "i")=FLOOKUP(locals iter)(strlit "i").
Proof.
intros M Site;destruct(recover_route _ _ _ _ start u iteration_dispatch_route (proj1 M) Site)
as(iter & At & p & cont & [= <-] & Bind & q & mid & [= <-] & Sk & q2 & z & [= <-] & Left & _ & <-).
assert(Run:evaluate(panLang.Skip,cont)=(None,mid)) by(inversion Sk;subst;assumption).
rewrite evaluate_eqn in Run;injection Run as <-.
assert(Eq:z=cont) by(inversion Left;subst;reflexivity).
subst z;pose proof(path_mapped _ _ _ _ M At) as Mi.
destruct(installed_binding_edge [seq_second;seq_first] tx_dispatch_mark _ _ _ _ _ tx_call iter cont iteration_dispatch_route (proj1 Mi) Bind)
as(pc & ls & rt & rv & last & Enter & Eval & ->).
destruct Enter as(vs & Args & Look & Tick).
assert(Fn:FLOOKUP guest_table(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(tx_decoder_body,One))) by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 Mi),Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
exists iter,ls,rv,last;split;[exact At|split;[|split;[exists vs;auto|split;[exact Eval|]]]].
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact Bind]|exact Sk]|exact Left]. }
repeat split;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz2dbb.

Module Qz2dbc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1c2 Qz383 Qz3b8 Qz4f9.
Import extra.
Import Qz44f Qzc70 Qz2db9 Qzc57 Qz2dba Qzbbe.
Import Qz174a Qz2dbb.
Theorem dispatch_decoder_recipient_with_type {F}(start u:state 64 F):
mapped start ->reached Qz1e.entry_call start tx_call u ->
(forall iter,reached Qz1e.entry_call start tx_iteration iter ->reached tx_iteration iter tx_call u ->iteration_input_bounded iter) ->
exists iter p len base key,reached tx_iteration iter tx_call u /\reached Qz1e.entry_call start tx_iteration iter /\
extra.OPT_MMAP (eval iter) decode_args=Some[ValWord p;ValWord len] /\heap_ptr_at iter base /\
has_word u(strlit "tx")base /\gas_cell u base 152=panSem.Word key /\
(key=n2w 0 \/w2n p<=w2n key /\w2n key+27<=w2n base /\w2n key+20<=w2n p+w2n len) /\
(gas_cell u base 0=Word(n2w 4) ->w2n p<=w2n key) /\w2n sponge_frontier<=w2n base /\exists next fp sp,arena_pointers u next fp sp /\ordered_arenas next fp sp /\w2n base+400<=w2n next.
Proof.
intros M R Bounds;destruct(Qz2dbb.decoder_before_dispatch_binding start u M R)as(iter & ls & rv & last & At & Path & Enter & Run & Tx & G & Mem & Dom & I).
destruct(Bounds iter At Path)as(arr & n & j & pl & base & Arr & Ord & J & Rows & Aren & Hp & Fit).
pose proof(path_mapped _ _ _ _ M At)as Mi.
destruct Enter as(vs & Args & L & Tick);destruct(iteration_span_arguments iter arr n j pl vs Arr Ord J Rows Args)as(p & len & -> & End).
assert(Fn:FLOOKUP guest_table(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(tx_decoder_body,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mi)in L.
destruct(Qz2db9.transaction_input_locals (dec_clock iter) _ _ _ _ _ p len Fn L)as(P & Len).
assert(Ain:guest_arenas(set_locals ls(dec_clock iter)))by(destruct Aren as(h & f & sp & Gs & Regions);exists h,f,sp;exact(conj Gs Regions)).
destruct(transaction_recipient_with_type (set_locals ls(dec_clock iter)) last rv p len base Mi Ain P Len Hp ltac:(lia) Run)as(key & -> & Cell & Safe & Typed).
destruct Aren as(old & fp & sp & Ptr & OrdA);unfold heap_ptr_at in Hp;rewrite(proj1 Ptr)in Hp;injection Hp as <-.
destruct(Rows j J)as(q & bytes & _ & _ & Low & High).
destruct(decoder_prior_word (set_locals ls(dec_clock iter)) last old fp sp _ (n2w 0) Mi Ptr OrdA ltac:(change(0+8<=w2n old);lia) Run)
as(next & Last & OrdN & Room & _).
exists iter,p,len,old,key;split;[exact Path|];split;[exact At|split;[exact Args|split;[apply Ptr|split;[exact Tx|split;[unfold gas_cell in *;rewrite Mem;exact Cell|]]]]].
split;[destruct Safe as[Zero|Range];[left;exact Zero|right;split;[lia|split;lia]]|split;[unfold gas_cell;rewrite Mem;exact Typed|split;[lia|]]].
exists next,fp,sp;split;[unfold arena_pointers;rewrite G;exact Last|auto].
Qed.

Theorem dispatch_decoder_recipient_span_on_path {F}(start u:state 64 F):
mapped start ->reached Qz1e.entry_call start tx_call u ->
(forall iter,reached Qz1e.entry_call start tx_iteration iter ->reached tx_iteration iter tx_call u ->iteration_input_bounded iter) ->
exists iter p len base key,reached tx_iteration iter tx_call u /\reached Qz1e.entry_call start tx_iteration iter /\
extra.OPT_MMAP (eval iter) decode_args=Some[ValWord p;ValWord len] /\heap_ptr_at iter base /\
has_word u(strlit "tx")base /\gas_cell u base 152=panSem.Word key /\
(key=n2w 0 \/w2n p<=w2n key /\w2n key+27<=w2n base /\w2n key+20<=w2n p+w2n len) /\
w2n sponge_frontier<=w2n base /\exists next fp sp,arena_pointers u next fp sp /\ordered_arenas next fp sp /\w2n base+400<=w2n next.
Proof.
intros M R Bounds;destruct(dispatch_decoder_recipient_with_type start u M R Bounds)
as(iter & p & len & base & key & Path & At & Args & Hp & Tx & Cell & K & _ & Rest).
exists iter,p,len,base,key;exact(conj Path(conj At(conj Args(conj Hp(conj Tx(conj Cell(conj K Rest))))))).
Qed.

Theorem dispatch_decoder_recipient_on_path {F}(start u:state 64 F):
mapped start ->reached Qz1e.entry_call start tx_call u ->
(forall iter,reached Qz1e.entry_call start tx_iteration iter ->reached tx_iteration iter tx_call u ->iteration_input_bounded iter) ->
exists iter p len base key,reached tx_iteration iter tx_call u /\reached Qz1e.entry_call start tx_iteration iter /\
extra.OPT_MMAP (eval iter) decode_args=Some[ValWord p;ValWord len] /\heap_ptr_at iter base /\
has_word u(strlit "tx")base /\gas_cell u base 152=panSem.Word key /\
(key=n2w 0 \/w2n p<=w2n key /\w2n key+27<=w2n base) /\
w2n sponge_frontier<=w2n base /\exists next fp sp,arena_pointers u next fp sp /\ordered_arenas next fp sp /\w2n base+400<=w2n next.
Proof.
intros M R Bounds;destruct(dispatch_decoder_recipient_span_on_path start u M R Bounds)
as(iter & p & len & base & key & Path & At & Args & Hp & Tx & Cell & K & Rest).
exists iter,p,len,base,key;split;[exact Path|split;[exact At|split;[exact Args|split;[exact Hp|split;[exact Tx|split;[exact Cell|]]]]]].
split;[destruct K as[Zero|(Low & High & _)];auto|exact Rest].
Qed.
End Qz2dbc.

Module Qz2dbd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1c2 Qz383 Qz3b8 Qz4f9.
Import extra.
Import Qzc59 Qze7.
Import Qz376 Qz44f Qz159 Qz4a.
Definition process_recipient_layout {F}(s:state 64 F) tx key:=
has_word s(strlit "tx")tx /\gas_cell s tx 152=panSem.Word key /\
(key=n2w 0 \/w2n key+27<=w2n tx) /\w2n sponge_frontier<=w2n tx /\
exists hp fp sp,arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\w2n tx+400<=w2n hp.
End Qz2dbd.

Module Qz2dbe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1c2 Qz383 Qz3b8 Qz4f9.
Import extra.
Import Qzc59 Qze7.
Lemma process_call_transaction {F}(s en:state 64 F) tx:
code s=guest_table ->has_word s(strlit "tx")tx ->child_run tx_call s tx_body en ->has_word en(strlit "tx")tx.
Proof.
intros C Tx Edge;unfold tx_call in Edge;inversion Edge;subst.
match goal with H:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & A & L & _)end.
cbn [extra.OPT_MMAP loc eval]in A;rewrite Tx in A;destruct(FLOOKUP(locals s)(strlit "i"))as[i|]in A;[injection A as <-|discriminate].
assert(Fn:FLOOKUP guest_table(strlit "process_transaction")=Some([(strlit "tx",One);(strlit "index",One)],(tx_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <-|discriminate L].
reflexivity.
Qed.
End Qz2dbe.

Module Qz2dbf.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1c2 Qz383 Qz3b8 Qz4f9.
Import extra.
Import Qzbbe Qzb63 Qz82c Qz41 Qze7.
Import asm.
Import lemmas.
Import Qz31b Qz2dbc Qz2dba Qz174a Qzc59 Qz2dbd Qz2dbe Qz44f.

Lemma bounded_iteration_pointer {F}(s:state 64 F)p len:
iteration_input_bounded s ->extra.OPT_MMAP(eval s)decode_args=Some[ValWord p;ValWord len] ->
w2n sponge_frontier<=w2n p.
Proof.
intros(arr & n & j & pl & base & Arr & I & J & Rows & _) Args.
destruct(Rows j J)as(ptr & size & P & L & Floor & Range).
assert(Pa:eval s iteration_pointer_address=Some(ValWord(arr+n2w(16*j))%w)).
{ change(eval s(indexed_address(strlit "ptxs")(strlit "i")16)=Some(ValWord(arr+n2w(16*j))%w));rewrite(indexed_eval s _ _ arr (n2w j) 16 Arr I);unfold indexed_word;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
change(extra.OPT_MMAP(eval s)[panLang.Load One iteration_pointer_address;panLang.Load One iteration_length_address]=Some[ValWord p;ValWord len])in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One iteration_pointer_address))as[a|]eqn:A;[|discriminate].
destruct(eval s(panLang.Load One iteration_length_address))as[b|];[|discriminate].
rewrite(successful_descriptor_load s _ _ _ _ Pa P A)in Args;injection Args as -> _;exact Floor.
Qed.

Theorem process_recipient_warming_origin {F}(start en:state 64 F) lower (floor:N):
mapped start ->reached Qz1e.entry_call start tx_body en ->
lower<=clock en ->
(forall iter,lower<=clock iter ->reached Qz1e.entry_call start tx_iteration iter ->iteration_input_bounded iter /\forall hp,heap_ptr_at iter hp ->floor<=w2n hp) ->
exists tx key,floor<=w2n tx /\process_recipient_layout en tx key /\aligned 3 tx /\(key=n2w 0 \/w2n sponge_frontier<=w2n key).
Proof.
intros M R Cut Bounds;destruct(reached_transaction_caller_edge start en M R)as(u & At & Edge & G & Mem & Dom & I).
pose proof(path_clock_bound _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Edge))as Tu.
assert(OnPath:forall iter,reached Qz1e.entry_call start tx_iteration iter ->reached tx_iteration iter tx_call u ->
iteration_input_bounded iter /\forall hp,heap_ptr_at iter hp ->floor<=w2n hp).
{ intros iter Site To;apply Bounds;[pose proof(path_clock_bound _ _ _ _ To);lia|exact Site]. }
destruct(dispatch_decoder_recipient_on_path start u M At (fun iter Site To=>proj1(OnPath iter Site To)))
as(iter & p & len & tx & key & To & Site & Args & Hp & Tx & Cell & K & Low & hp & fp & sp & Ptr & Ord & Fit).
destruct(OnPath iter Site To)as(Bd & Size).
pose proof(bounded_iteration_pointer iter p len Bd Args)as Floor.
assert(Al:aligned 3 tx).
{ destruct Bd as(arr & n & j & pl & base & _ & _ & _ & _ & (h & f & sp0 & P & O) & _).
unfold heap_ptr_at in Hp;rewrite(proj1 P)in Hp;injection Hp as <-;exact(proj1(proj2(proj2(proj2(proj2(proj2 O)))))). }
exists tx,key;split;[exact(Size tx Hp)|];split;[|split;[exact Al|]];[|destruct K as[Zero|Range];[left;exact Zero|right;lia]].
split;[exact(process_call_transaction u en tx (proj1(path_mapped _ _ _ _ M At)) Tx Edge)|].
split;[unfold gas_cell in *;rewrite Mem;exact Cell|split;[destruct K;[now left|right;lia]|split;[exact Low|]]].
exists hp,fp,sp;split;[unfold arena_pointers;rewrite G;exact Ptr|auto].
Qed.



Theorem creation_recipient_excludes_setcode {F}(start en:state 64 F) lower tx:
mapped start ->reached Qz1e.entry_call start tx_body en ->lower<=clock en ->
(forall iter,lower<=clock iter ->reached Qz1e.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
has_word en(strlit "tx")tx ->gas_cell en tx 152=panSem.Word(n2w 0) ->gas_cell en tx 0<>panSem.Word(n2w 4).
Proof.
intros M R Cut Input Name Zero Is4.
destruct(reached_transaction_caller_edge start en M R)as(u & At & Edge & G & Mem & Dom & I).
pose proof(path_clock_bound _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Edge))as Tu.
assert(Bounds:forall iter,reached Qz1e.entry_call start tx_iteration iter ->reached tx_iteration iter tx_call u ->iteration_input_bounded iter).
{ intros iter Site To;apply Input;[pose proof(path_clock_bound _ _ _ _ To);lia|exact Site]. }
destruct(dispatch_decoder_recipient_with_type start u M At Bounds)as(iter & p & len & base & key & To & Site & Args & Hp & Tx & Cell & _ & Typed & _).
pose proof(process_call_transaction u en base (proj1(path_mapped _ _ _ _ M At))Tx Edge)as Bound.
unfold has_word in Name,Bound;rewrite Name in Bound;injection Bound as <-.
unfold gas_cell in Zero,Is4,Cell,Typed;rewrite Mem in Zero,Is4.
rewrite Zero in Cell;injection Cell as <-.
specialize(Typed Is4);pose proof(bounded_iteration_pointer iter p len (Bounds iter Site To)Args)as Floor.
change(w2n p<=0)in Typed;change(w2n sponge_frontier)with 2701132496 in Floor;lia.
Qed.
End Qz2dbf.

Module Qz2dc0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1c2 Qz383 Qz3b8 Qz4f9.
Import Qzc57 Qzc5c Qzc56 Qzc59 Qz1392 Qze3 Qzf Qz32b Qz8b8 Qz54 Qz31b.
Import Qz5d5 Qz1766 Qz1656 Qz164a Qz1615 Qz1767 Qz1614 Qz1393.
Import alignment.
Import Qz1768 Qzd50 Qzd1f Qz3ab Qz2dbf Qz2dbd Qz174a Qz44f.
Section Guarded.
Context {F:Type}(start first:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64).
Local Abbreviation guard:=(guarded_transaction_state first bo arr pl rows n bs ws).
Hypothesis M:mapped start.
Hypothesis B:base_addr start=n2w sourceBase.
Hypothesis U:unpaired_releases_from Qz1e.entry_call start lower.
Hypothesis P:saved_pair_words Qz1e.entry_call start lower.
Hypothesis Seed:forall init,reached Qz1e.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init.
Hypothesis Body:forall u v rv,reached Qz1e.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guard u ->guard v.

Lemma guarded_iteration iter:reached Qz1e.entry_call start tx_iteration iter ->lower<=clock iter ->guard iter.
Proof.
intros At Cut;destruct(recover_sole_parent _ _ _ _ _ (proj1 transaction_loop_origins)(proj1 M)At eq_refl)as(head & Loop & Edge).
inversion Edge;subst.
destruct(reached_loop_prefix start head M Loop)as(init & j & R & Hist).
apply(guarded_transaction_frame first bo arr pl rows n bs ws head (dec_clock head) eq_refl).
refine(prior_iteration_invariant start lower guard (guarded_transaction_frame first bo arr pl rows n bs ws) _ Body init head j M R Hist _ (Seed init R)).
- intros u v rv Site Run T (Mu & [Out Cat] & Word & Rows).
pose proof(evaluate_clock _ _ _ _ Run)as Time.
destruct(decoder_receipt_rows start u v lower bs pl rows n bo arr ws rv M B U P T Site Run (Cat ws eq_refl) Rows)as(E & End).
split;[exact(mapped_preserved _ _ _ _ Run Mu)|split;[split|exact(conj(eq_trans E Word)End)]].
+ exact(decoder_preserves_output start u v lower rv bo arr (n2w 0) M B U P ltac:(lia) Site Run Out).
+ intros c C;exact(decoder_prior_withdrawal_catalog start u v lower rv bo arr pl rows n bs c M B U P T Site Run (Cat c C)).
- change(lower<=clock head-1)in Cut;lia.
Qed.

Theorem guarded_decoder_origin en:
reached Qz1e.entry_call start tx_body en ->lower<=clock en ->
(forall iter,lower<=clock iter ->reached Qz1e.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
exists tx key,w2n arr+128<=w2n tx /\process_recipient_layout en tx key /\aligned 3 tx /\
(key=n2w 0 \/w2n sponge_frontier<=w2n key).
Proof.
intros At Cut Input;apply(process_recipient_warming_origin start en lower _ M At Cut).
intros iter Time Site;split;[exact(Input iter Time Site)|].
destruct(guarded_iteration iter Site Time)as(_ & [Out _] & _).
destruct Out as(h & buf & block & tab & _ & _ & _ & _ & (_ & _ & (top & Ptr & Bound) & _) & _).
intros hp H;unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-;lia.
Qed.
End Guarded.
End Qz2dc0.

Module Qz2dc1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1c2 Qz383 Qz3b8 Qz4f9.
Import Qzc57 Qzc5c Qzc56 Qzc59 Qz1392 Qze3 Qzf Qz32b Qz8b8 Qz54 Qz31b.
Import Qz5d5 Qz1766 Qz1656 Qz164a Qz1615 Qz1767 Qz1614 Qz1393.
Import alignment.
Import Qz1768 Qzd50 Qzd1f Qz3ab Qz2dbf Qz2dbd Qz174a Qz44f.
Import Qz2dc0 Qz1655 Qzb04 Qz1623 Qz4fa Qzbb4 Qz2322.
Section Guarded.
Context {F:Type}(start first:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64).
Local Abbreviation guard:=(guarded_transaction_state first bo arr pl rows n bs ws).
Hypothesis M:mapped start.
Hypothesis B:base_addr start=n2w sourceBase.
Hypothesis U:unpaired_releases_from Qz1e.entry_call start lower.
Hypothesis P:saved_pair_words Qz1e.entry_call start lower.
Hypothesis Seed:forall init,reached Qz1e.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init.
Hypothesis Body:forall u v rv,reached Qz1e.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guard u ->guard v.



End Guarded.
End Qz2dc1.

Module Qz2dc2.
Import Qz17a.
Import Qz2ac.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz69 Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Import Qz376.
Import Qz377 Qz379 Qz37b.
Import Qz37c Qz37d.
Import Qz37e Qz19a Qz37f Qzfc Qz382.
Import Qz383 Qz3b3.
Import Qzab Qz75 Qz2e9 Qz1bf Qz1c1 Qz74 Qzc3 Qz42.
Import alignment.
Import Qzc6c Qz1d87 Qz1d88 Qz192d Qz320 Qz3b8 Qz4f9 Qz1623.
Import Qz1d2c Qz1024 Qz1022 Qz37b.
Import Qz1d89 Qz1b57 Qza1 Qz1c0.
Definition clear_tx:=Call(Some(None,None))(strlit "memzero")[Var Local tx_key;Const(n2w 400)]:prog 64.
Definition save_input off k:=Store(increment tx_key(n2w off))(Var Local k):prog 64.
Example clear_to_extent:after_tx_alloc=Seq clear_tx(Seq(save_input 384(strlit "p"))(Seq(save_input 392(strlit "len"))after_source_extent)).
Proof. reflexivity. Qed.

Theorem clear_access_fields {F}(s t:state 64 F) tx hp fp sp:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s tx_key tx ->aligned 3 tx ->
w2n tx+400<=w2n hp ->evaluate(clear_tx,s)=(None,t) ->
globals t=globals s /\locals t=locals s /\zero_words_before t tx 50.
Proof.
intros M A O T Al Fit E.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & v & mid & Args & Look & Run & _ & ->).
cbn[OPT_MMAP eval]in Args;rewrite T in Args;injection Args as <-.
destruct(clear_word_call s mid 400 tx pc ls sh v ltac:(vm_compute;reflexivity) eq_refl (proj1 M) Look Al ltac:(pose proof(w2n_lt hp);lia) Run)as(G & _).
split;[exact G|split;[reflexivity|]].
unfold lookup_code in Look;rewrite(proj1 M),memzero_lookup_region in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
refine(zeroed_word_range 400 (set_locals (FEMPTY |++ [(strlit "dst",ValWord tx);(strlit "n",ValWord(n2w 400))])(dec_clock s)) mid tx v ltac:(vm_compute;reflexivity) eq_refl _ _ Al ltac:(pose proof(w2n_lt hp);lia) Run).
Unshelve. all:unfold has_word;change(locals(set_locals _ _))with(FEMPTY |+ (strlit "dst",ValWord tx) |+ (strlit "n",ValWord(n2w 400)));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem envelope_access_fields {F}(s b:state 64 F) tx hp fp sp ptr len:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s tx_key tx ->aligned 3 tx ->
w2n tx+400<=w2n hp ->has_word s(strlit "p")ptr ->has_word s(strlit "len")len ->
caller_path(binding_name "lst")slices_binding b after_tx_alloc s ->
forall off,off=208 \/off=216 ->gas_cell b tx off=panSem.Word(n2w 0).
Proof.
intros M A O T Al Fit Ptr Len Path off Which;rewrite clear_to_extent in Path.
destruct(path_seq _ _ _ _ _ _ Path eq_refl)as(u & Clear & Q).
destruct(path_seq _ _ _ _ _ _ Q eq_refl)as(v & PutP & Q1).
destruct(path_seq _ _ _ _ _ _ Q1 eq_refl)as(w & PutN & Tail).
destruct(clear_access_fields s u tx hp fp sp M A O T Al Fit Clear)as(Gu & Lu & Zero).
assert(Tu:has_word u tx_key tx)by(unfold has_word;rewrite Lu;exact T).
assert(Pu:has_word u(strlit "p")ptr)by(unfold has_word;rewrite Lu;exact Ptr).
destruct(stored_word u v _ (Var Local(strlit "p")) _ ptr (increment_eval _ _ _ (n2w 384) Tu) Pu PutP)as(_ & _ & Kp).
destruct(store_keeps_bindings _ _ _ _ PutP)as(Lv & Gv).
assert(Tv:has_word v tx_key tx)by(unfold has_word;rewrite Lv;exact Tu).
assert(Nv:has_word v(strlit "len")len)by(unfold has_word;rewrite Lv,Lu;exact Len).
destruct(stored_word v w _ (Var Local(strlit "len")) _ len (increment_eval _ _ _ (n2w 392) Tv) Nv PutN)as(_ & _ & Kn).
destruct(store_keeps_bindings _ _ _ _ PutN)as(Lw & Gw).
assert(Tw:has_word w tx_key tx)by(unfold has_word;rewrite Lw;exact Tv).
assert(Aw:arena_pointers w hp fp sp)by(unfold arena_pointers;rewrite Gw,Gv,Gu;exact A).
assert(Mw:mapped w)by exact(mapped_preserved _ _ _ _ PutN(mapped_preserved _ _ _ _ PutP(mapped_preserved _ _ _ _ Clear M))).
destruct(before_mark_state _ _ _ _ _ Tail)as(z & Run & Same).
destruct(checked_envelope_header_cells w z tx hp fp sp Mw Aw O Tw ltac:(intros x sh Bad;discriminate) Fit Run)as(_ & Keep).
assert(Off:w2n(tx+n2w off)%w=w2n tx+off)by(apply frame_slot_offset;pose proof(w2n_lt hp);lia).
unfold gas_cell;rewrite<-(f_equal fst Same:memory z=memory b),(Keep (tx+n2w off)%w ltac:(lia) ltac:(lia)),Kn,Kp.
- destruct Which as[->| ->];[exact(Zero 26 ltac:(lia))|exact(Zero 27 ltac:(lia))].
- intro E;apply(f_equal w2n)in E;rewrite Off,frame_slot_offset in E by(pose proof(w2n_lt hp);lia);lia.
- intro E;apply(f_equal w2n)in E;rewrite Off,frame_slot_offset in E by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz2dc2.

Module Qz2dc3.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Import Qz376.
Import Qz377 Qz379 Qz37b.
Import Qz37c Qz37d.
Import Qz37e Qz19a Qz37f Qzfc Qz382.
Import Qz383 Qz6c Qz69 Qzc16 Qz101f Qz42 Qz1b57 Qz1b58.
Example nfields_range:pvrange(strlit "nfields")(binding_name "lst")after_tx_alloc 0 18446744073709551615=Some(9,14).
Proof. vm_compute;reflexivity. Qed.

Import Qz2dc2.
Theorem decoder_list_fields_cleared {F}(s t:state 64 F) rv hp0 fp0 sp0 src n:
mapped s ->arena_pointers s hp0 fp0 sp0 ->ordered_arenas hp0 fp0 sp0 ->
has_word s(strlit "p")src ->has_word s(strlit "len")n ->w2n src+w2n n<=w2n hp0 ->
evaluate(rlp_decoder,s)=(Some(panSem.Return rv),t) ->
exists(second last:state 64 F) tx h cnt fp sp,(forall off,off=208 \/off=216 ->gas_cell second tx off=panSem.Word(n2w 0)) /\reached rlp_decoder s after_slices second /\
evaluate(after_slices,second)=(Some(panSem.Return rv),last) /\memory_globals t=memory_globals last /\mapped second /\
has_word second(strlit "tx")tx /\w2n tx+400<=w2n h /\
FLOOKUP(locals second)(strlit "lst")=Some(panSem.RStruct[ValWord h;ValWord cnt]) /\
bounded_descriptors second h(w2n cnt)(w2n src)(w2n src+w2n n) /\w2n src+w2n n<=w2n h /\
arena_pointers second(heap_next h(n2w(w2n cnt*16)))fp sp /\ordered_arenas(heap_next h(n2w(w2n cnt*16)))fp sp /\
w2n h+w2n cnt*16<=w2n(heap_next h(n2w(w2n cnt*16))) /\
(forall w,has_word second(strlit "nfields")w ->9<=w2n w<=14).
Proof.
intros M P0 O0 Ps Ls Room E.
assert(Arenas:guest_arenas s)by(exists hp0,fp0,sp0;split;[exact P0|exact O0]).
assert(Nz:n<>n2w 0).
{ destruct rlp_decoder_shape as(er & ea & shb & eb & Sh);pose proof E as E0;rewrite Sh in E0.
destruct(after_raise_guard _ _ _ _ _ _ _ E0)as(G0 & _);intro Z;subst n.
cbn[eval]in G0;unfold has_word in Ls;rewrite Ls in G0;cbn[ValWord asm.word_cmp]in G0.
rewrite bool_decide_eq_true_2 in G0 by reflexivity;injection G0 as G0;vm_compute in G0;discriminate G0. }
destruct decoder_prefix_checks as (First & Second & Third & Heap2 & Heap3).
destruct(checked_prefix_path _ _ _ _ tx_alloc_keys _ _ _ _ _ (reached_root _ s) E) as (a & z & Path1 & R1 & Slots1 & Bind1).
destruct(caller_path_exit_memory _ _ _ _ _ Path1 _ _ Bind1) as (end1 & End1 & Mem1);rewrite E in End1;injection End1 as <-.
destruct(caller_path_arenas _ _ _ _ _ _ (@decoder_arenas_sound F) Path1 First M Arenas) as (tx & fp & sp & P & O).
pose proof(prefix_heap_slot _ _ _ _ _ Path1 (proj1 M) tx_alloc_heap) as H0.
assert(Htx:tx=hp0).
{ pose proof(proj1 P) as H;change(FLOOKUP(globals a)heap_key=Some(ValWord tx)) in H;rewrite H0 in H;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord tx)) in H;rewrite(proj1 P0) in H;injection H;auto. }
subst tx.
assert(Ma:mapped a) by (split;[rewrite(reached_code _ _ _ _ R1);apply M|rewrite(reached_domain _ _ _ _ R1);apply M]).
assert(Pa:has_word a(strlit "p")src)by(unfold has_word;rewrite(Slots1 _ (or_introl eq_refl));exact Ps).
assert(La:has_word a(strlit "len")n)by(unfold has_word;rewrite(Slots1 _ (or_intror(or_introl eq_refl)));exact Ls).
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ R1 Bind1) as (vs & pc & ls & rt & v & allocated & z1 & Args & L & _ & Alloc & R2 & Tail).
cbn [OPT_MMAP eval] in Args;injection Args as <-;rewrite(proj1 Ma) in L.
destruct(alloc_array_call _ _ _ _ (dec_clock a) allocated hp0 fp sp v (proj1 Ma) P O L Alloc) as (-> & RoomT & P1 & O1 & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st) in * end.
assert(M1:mapped first) by exact(mapped_preserved _ (set_locals ls(dec_clock a)) _ _ Alloc Ma).
assert(T1:has_word first(strlit "tx")hp0) by (unfold first,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(P1p:has_word first(strlit "p")src) by (unfold first,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pa).
assert(L1p:has_word first(strlit "len")n) by (unfold first,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact La).
destruct(checked_prefix_path _ _ _ _ slices_decoder_path _ _ _ _ _ R2 Tail) as (b & z2 & Path2 & Rb & Slots & Bind2).
assert(Zero:forall off,off=208 \/off=216 ->gas_cell b hp0 off=panSem.Word(n2w 0)).
{ refine(envelope_access_fields first b hp0 (heap_next hp0(n2w 400)) fp sp src n M1 P1 O1 T1
(proj1(proj2(proj2(proj2(proj2(proj2 O)))))) _ P1p L1p Path2).
exact RoomT. }
assert(Mb:mapped b) by (split;[rewrite(reached_code _ _ _ _ Rb);apply M|rewrite(reached_domain _ _ _ _ Rb);apply M]).
destruct(caller_path_arenas _ _ _ _ _ _ (@decoder_arenas_sound F) Path2 Second M1 (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ (conj P1 O1))))) as (h & f & sp' & Pb & Ob).
pose proof(prefix_heap_slot _ _ _ _ _ Path2 (proj1 M1) Heap2) as H1.
assert(Hh:h=heap_next hp0(n2w 400)).
{ pose proof(proj1 Pb) as H;change(FLOOKUP(globals b)heap_key=Some(ValWord h)) in H;rewrite H1 in H;change(FLOOKUP(globals allocated)(strlit "heap_ptr")=Some(ValWord h)) in H;rewrite(proj1 P1) in H;injection H;auto. }
assert(Tb:has_word b(strlit "tx")hp0) by (unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact T1).
pose proof(pvrange_sound(strlit "nfields")_ _ _ _ _ Path2 0 18446744073709551615 9 14 nfields_range
ltac:(intros w _;pose proof(w2n_lt w);change(dimword 64)with 18446744073709551616 in *;lia))as NFb.
(* the decoded top item at the slices binding *)
destruct after_tx_alloc_shape as(mr & ma & s1a & s1b & s2a & s2b & e1 & sh1 & sh2 & e2 & sh3 & e3 & g1 & rest1 & g2 & er & ea & st3a & st3b & eg & ega & Sh2 & Fp & Fl & Fr & _).
pose proof Path2 as Q;rewrite Sh2 in Q.
destruct(path_seq _ _ _ _ _ _ Q eq_refl)as(u1 & Mz & Q1).
destruct(path_seq _ _ _ _ _ _ Q1 eq_refl)as(u2 & St1 & Q2).
destruct(path_seq _ _ _ _ _ _ Q2 eq_refl)as(u3 & St2 & Q3).
destruct(path_dec _ _ _ _ _ _ _ _ Q3 eq_refl)as(v1 & _ & Q4).
destruct(path_dec _ _ _ _ _ _ _ _ Q4 eq_refl)as(v2 & _ & Q5).
destruct(path_dec _ _ _ _ _ _ _ _ Q5 eq_refl)as(v3 & _ & Q6).
destruct(path_seq _ _ _ _ _ _ Q6 eq_refl)as(y & Disp & Q7).
destruct(path_seq _ _ _ _ _ _ Q7 eq_refl)as(y2 & St3 & Q8).
destruct(path_seq _ _ _ _ _ _ Q8 eq_refl)as(y3 & Gd & Q9).
pose proof(path_at _ _ _ _ Q9 slices_marked)as ->.
pose proof(guard_skip _ _ _ _ _ Gd)as ->.
assert(Pu1:has_word u1(strlit "p")src)by(unfold has_word;rewrite(Qz42.framed_sound _ _ Fp _ _ _ Mz Logic.I);exact P1p).
assert(Lu1:has_word u1(strlit "len")n)by(unfold has_word;rewrite(Qz42.framed_sound _ _ Fl _ _ _ Mz Logic.I);exact L1p).
destruct(store_keeps_bindings _ _ _ _ St1)as(K1 & _);destruct(store_keeps_bindings _ _ _ _ St2)as(K2 & _).
destruct(store_keeps_bindings _ _ _ _ St3)as(K3 & _).
assert(Mu3:mapped u3)by exact(mapped_preserved _ _ _ _ St2(mapped_preserved _ _ _ _ St1(mapped_preserved _ _ _ _ Mz M1))).
lazymatch type of Disp with evaluate(_,?st)=_=>set(x:=st)in Disp end.
assert(Px:has_word x(strlit "p")src)by(unfold x,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,K2,K1;exact Pu1).
assert(Lx:has_word x(strlit "len")n)by(unfold x,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,K2,K1;exact Lu1).
destruct(dispatch_top x y src n g1 rest1 g2 er ea Mu3 Px Lx Fr Disp)as(st & rm & tv & Ty & Fs & Cases).
assert(Tb2:FLOOKUP(locals y2)(strlit "top")=Some tv)by(rewrite K3;exact Ty).
pose proof(w2n_lt hp0)as Hfit.
assert(Ends:w2n st+w2n rm=w2n src+w2n n /\w2n src<=w2n st).
{ assert(N1:1<=w2n n)by(destruct(N.eq_dec(w2n n)0)as[Z|];[exfalso;apply Nz;rewrite<-(n2w_w2n n),Z;reflexivity|lia]).
destruct Cases as[(-> & ->)|(-> & ->)];[|split;lia].
rewrite frame_slot_offset by lia.
rewrite word_sub_w2n by(apply WORD_LS;change(w2n(n2w 1:word 64))with 1;lia);change(w2n(n2w 1:word 64))with 1;split;lia. }
destruct(full_slice_endpoint st rm tv Fs ltac:(lia))as(flag & ta & tm & -> & Lo & Sum).
(* the field table *)
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ Rb Bind2) as (args & fn & params & sh & out & mid & z3 & SliceArgs & Look & _ & Slices & R3 & Body).
cbn[extra.OPT_MMAP eval]in SliceArgs;rewrite Tb2 in SliceArgs;cbn in SliceArgs;injection SliceArgs as <-.
pose proof Look as Look';change slices_name with(strlit "rlp_list_to_slices")in Look';unfold lookup_code in Look';rewrite(proj1 Mb),slices_lookup in Look'.
destruct(_ && _)%bool in Look';[injection Look' as <- <- <-|discriminate Look'].
lazymatch type of Slices with evaluate(_,?st)=_=>set(c:=st)in Slices end.
assert(Pc:has_word c(strlit "p")ta)by(unfold c,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Lc:has_word c(strlit "len")tm)by(unfold c,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
subst h;change(w2n(n2w 400:word 64))with 400 in RoomT.
destruct(returned_slice_descriptors c mid _ f sp' ta tm out Mb Pb Ob Pc Lc ltac:(lia) Slices)as(cnt & -> & D).
destruct(bounded_slices_frame c mid _ f sp' _ Mb Pb Ob Slices) as (cnt' & Eq & _ & SliceRoom & P2 & O2 & (_ & _ & Old) & _).
injection Eq as <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(second:=st) in * end.
assert(M2:mapped second) by exact(mapped_preserved _ c _ _ Slices Mb).
destruct(caller_path_exit_memory _ _ _ _ _ Path2 _ _ Bind2) as (ex2 & E2 & MG2);rewrite Tail in E2;injection E2 as <-.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind1) as (vs' & pc' & ls' & rt' & v' & mid' & z' & A' & L' & Call' & Tail' & ->).
cbn [OPT_MMAP eval] in A';injection A' as <-;rewrite(proj1 Ma),L in L';injection L' as <- <- <-;rewrite Alloc in Call';injection Call' as <- <-;fold first in Tail';rewrite Tail in Tail';injection Tail' as <-.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind2) as (args' & fn' & params' & sh' & out' & mid' & z' & A' & L' & Call' & End' & ->).
cbn[extra.OPT_MMAP eval]in A';rewrite Tb2 in A';cbn in A';injection A' as <-.
rewrite(proj1 Mb)in L',Look;rewrite Look in L';injection L' as <- <- <-.
pose proof(eq_trans(eq_sym Call')Slices)as Same;injection Same as -> ->;fold second in End';rewrite Body in End';injection End' as <-.
exists second,z3,hp0,(heap_next hp0(n2w 400)),cnt,f,sp';split.
{ intros off Qoff;change(memory mid(hp0+n2w off)%w=panSem.Word(n2w 0)).
rewrite Old;[exact(Zero off Qoff)|rewrite frame_slot_offset by(pose proof(w2n_lt(heap_next hp0(n2w 400)));lia);lia]. }
split;[exact R3|split;[exact Body|split;[exact(eq_trans Mem1 MG2)|split;[exact M2|]]]].
split;[unfold second,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb|].
split;[lia|split;[unfold second;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|]].
assert(W1:w2n src<=w2n ta)by lia;assert(W2:w2n ta+w2n tm<=w2n src+w2n n)by lia.
split;[exact(descriptors_widen second _ _ _ _ _ _ D W1 W2)|split;[lia|split;[exact P2|split;[exact O2|split;[exact SliceRoom|]]]]].
intros w W;apply NFb;unfold second,has_word in W;cbn[set_var set_locals locals]in W;rewrite FLOOKUP_UPDATE in W;exact W.
Qed.
End Qz2dc3.

Module Qz2dc4.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz375 Qz376 Qz379.

Lemma record_cells_distinct p i:w2n p+w2n i*24+24<=dimword 64 ->
(indexed_word p i 24+n2w 8)%w<>(indexed_word p i 24+n2w 0)%w /\(indexed_word p i 24+n2w 16)%w<>(indexed_word p i 24+n2w 0)%w.
Proof.
intros Room;pose proof(record_after_base p i 0 Room ltac:(lia))as A0;pose proof(record_after_base p i 8 Room ltac:(lia))as A8;
pose proof(record_after_base p i 16 Room ltac:(lia))as A16.
split;intro Eq;[rewrite Eq in A8|rewrite Eq in A16];lia.
Qed.

(* finish_record stores the address local in the offset-0 cell of row i *)
Lemma finish_record_address {F} (s t:state 64 F) p i addr keys count:
has_word s(strlit "recs")p ->has_word s(strlit "i")i ->has_word s(strlit "addr")addr ->
has_word s(strlit "keys")keys ->eval s slot_count=Some(ValWord count) ->w2n p+w2n i*24+24<=dimword 64 ->
evaluate(finish_record,s)=(None,t) ->memory t(indexed_word p i 24+n2w 0)%w=panSem.Word addr.
Proof.
intros P I Address Keys Count Room E;destruct(normal_decl _ _ _ _ _ _ E) as (base & last & A & Rest & ->).
change(eval s(indexed_address(strlit "recs")(strlit "i")24)=Some base) in A;rewrite(indexed_eval _ _ _ _ _ _ P I) in A;injection A as <-.
lazymatch type of Rest with evaluate(_,?st)=_=>set(start:=st) in * end.
destruct(seq_done _ _ _ _ Rest) as (u & First & T);destruct(seq_done _ _ _ _ T) as (v & Second & Remaining).
destruct(seq_done _ _ _ _ Remaining) as (z & Third & End).
assert(R:has_word start(strlit "rec")(indexed_word p i 24)) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Addr:has_word start(strlit "addr")addr) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Address).
pose proof(proj1(store_keeps_bindings _ _ _ _ First)) as Lu;pose proof(proj1(store_keeps_bindings _ _ _ _ Second)) as Lv.
assert(Ru:has_word u(strlit "rec")(indexed_word p i 24)) by (unfold has_word;rewrite Lu;exact R).
assert(Rv:has_word v(strlit "rec")(indexed_word p i 24)) by (unfold has_word;rewrite Lv;exact Ru).
assert(K:has_word u(strlit "keys")keys) by (unfold has_word;rewrite Lu;unfold start;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Keys).
assert(Ct:eval v slot_count=Some(ValWord count)) by (rewrite(same_count_field v s ltac:(rewrite Lv,Lu;unfold start;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity));exact Count).
destruct(stored_word _ _ _ (loc "addr") _ addr (increment_eval _ _ _ (n2w 0) R) Addr First) as (_ & W0 & _).
destruct(stored_word _ _ _ (loc "keys") _ keys (increment_eval _ _ _ (n2w 8) Ru) K Second) as (_ & _ & F8).
destruct(stored_word _ _ _ _ _ _ (increment_eval _ _ _ (n2w 16) Rv) Ct Third) as (_ & _ & F16).
destruct(assignment_state _ _ _ _ End) as (new & _ & ->).
destruct(record_cells_distinct p i Room)as(D8 & D16).
change(memory z(indexed_word p i 24+n2w 0)%w=panSem.Word addr).
rewrite F16 by(intro Eq;apply D16;symmetry;exact Eq);rewrite F8 by(intro Eq;apply D8;symmetry;exact Eq);exact W0.
Qed.

Theorem keys_bind_address {F} (s t:state 64 F) p i addr:
mapped s ->has_word s(strlit "recs")p ->has_word s(strlit "i")i ->has_word s(strlit "addr")addr ->
w2n p+w2n i*24+24<=dimword 64 ->
evaluate(keys_bind,s)=(None,t) ->memory t(indexed_word p i 24+n2w 0)%w=panSem.Word addr.
Proof.
intros M P I Address Room E.
destruct(normal_bind _ _ _ _ _ _ _ E) as (args & pc & ls & sh & val & mid & last & Args & Look & Call & Body & ->).
change(OPT_MMAP(eval s)[Panop Mul[slot_count;Const(n2w 32)]]=Some args) in Args;cbn [OPT_MMAP eval] in Args.
destruct(eval s slot_count) as [[[count]| |]|] eqn:Count;try discriminate Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(child:=st) in * end.
assert(Size:has_word child(strlit "n")(count*n2w 32)%w) by (unfold child,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(heap_alloc_return child mid _ _ (proj1 M) Size Call) as (base & _ & _ & _ & -> & _ & _).
rewrite keys_shape in Body;destruct(normal_decl _ _ _ _ _ _ Body) as (v & u & [= <-] & Both & ->).
lazymatch type of Both with evaluate(_,?st)=_=>set(start:=st) in * end.
destruct(seq_done _ _ _ _ Both) as (z & Loop & Finish).
assert(K:has_word start(strlit "keys")base) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Ns:eval start slot_count=Some(ValWord count)) by (rewrite(same_count_field start s ltac:(unfold start;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity));exact Count).
assert(Kept:forall k,Qz42.framed k copy_keys=true ->FLOOKUP(locals z)k=FLOOKUP(locals start)k) by (intros k Ok;exact(Qz42.framed_sound k copy_keys Ok _ _ _ Loop Logic.I)).
change(memory u(indexed_word p i 24+n2w 0)%w=panSem.Word addr);apply(finish_record_address z u p i addr base count);try assumption.
- unfold has_word;rewrite(Kept (strlit "recs") eq_refl);unfold start;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P.
- unfold has_word;rewrite(Kept (strlit "i") eq_refl);unfold start;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact I.
- unfold has_word;rewrite(Kept (strlit "addr") eq_refl);unfold start;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Address.
- unfold has_word;rewrite(Kept (strlit "keys") eq_refl);exact K.
- rewrite(same_count_field z start (Kept slot_key eq_refl));exact Ns.
Qed.

Import Qz6b Qz69 Qzc16 Qz1d78 Qz63.

Lemma raise_guard_none {F} g eid arg tail (s t:state 64 F):
evaluate(Seq (If g (Raise eid arg) panLang.Skip) tail,s)=(None,t) ->
eval s g=Some(ValWord(n2w 0)) /\ evaluate(tail,s)=(None,t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body] in E.
destruct (eval s g) as [[[w]|fs|nm fs]|] eqn:G;try discriminate E.
destruct (bool_decide (w=n2w 0)) eqn:Z;cbn [negb] in E.
- apply bool_decide_spec in Z;subst w;rewrite (evaluate_eqn panLang.Skip) in E;auto.
- rewrite (evaluate_eqn (Raise _ _)) in E;cbn [evaluate_body] in E.
destruct (FLOOKUP _ _),(eval s arg);try discriminate E;destruct (_ && _)%bool;discriminate E.
Qed.

Definition lst_slice_cell (off:N):exp 64:=
if off=?0 then Op asm.Add[RField 0(Var Local(strlit "lst"));Panop Mul[Var Local(strlit "i");panLang.Const(n2w 16)]]
else Op asm.Add[RField 0(Var Local(strlit "lst"));Panop Mul[Var Local(strlit "i");panLang.Const(n2w 16)];panLang.Const(n2w off)].
Definition lst_item_args:list(exp 64):=[panLang.Load One(lst_slice_cell 0);panLang.Load One(lst_slice_cell 8)].
Example outer_shape:exists sh1 e1 a1 sh2 e2 a2 sh4 sla sh5 soa,access_outer=
DecCall(strlit "it")sh1(strlit "rlp_item")lst_item_args
(Seq(If(Cmp asm.NotEqual(RField 0(Var Local(strlit "it")))(panLang.Const(n2w 1)))(Raise e1 a1)panLang.Skip)
(DecCall(strlit "ent")sh2(strlit "rlp_list_to_slices")[RField 1(Var Local(strlit "it"));RField 2(Var Local(strlit "it"))]
(Seq(If(Cmp asm.NotEqual(RField 1(Var Local(strlit "ent")))(panLang.Const(n2w 2)))(Raise e2 a2)panLang.Skip)
(DecCall(strlit "addr")One(strlit "tx_fixed_bytes")[RField 0(Var Local(strlit "ent"));panLang.Const(n2w 0);panLang.Const(n2w 20)]
(DecCall(strlit "sl")sh4(strlit "tx_list_item")sla
(DecCall(strlit "slots")sh5(strlit "rlp_list_to_slices")soa keys_bind)))))).
Proof. do 10 eexists;reflexivity. Qed.

Lemma slices_lookup:FLOOKUP guest_table(strlit "rlp_list_to_slices")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_list_to_slices,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.

(* the address stored at row i of decode_access_list lies inside the list item's descriptor range *)
Theorem outer_row_address {F}(s t:state 64 F) hp fp sp p i arr cnt lo hi:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "recs")p ->has_word s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->
bounded_descriptors s arr(w2n cnt)lo hi ->w2n i<w2n cnt ->hi<=w2n hp ->w2n p+w2n i*24+24<=dimword 64 ->
evaluate(access_outer,s)=(None,t) ->
exists k,memory t(indexed_word p i 24+n2w 0)%w=panSem.Word k /\lo<=w2n k /\w2n k+20<=hi.
Proof.
intros M Ptr O P I Lst Desc Ic Hi Room E.
destruct outer_shape as(sh1 & e1 & a1 & sh2 & e2 & a2 & sh4 & sla & sh5 & soa & Shape);rewrite Shape in E.
pose proof(w2n_lt hp)as Hfit.
destruct(normal_bind _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & z & u & Args & Look & Call & Body & ->).
destruct(Desc(w2n i)Ic)as(src & bytes & (Ps & Ls) & Low & _ & Span);rewrite n2w_w2n in Ps,Ls.
assert(E0:eval s(lst_slice_cell 0)=Some(ValWord(slice_address arr i))).
{ cbn[lst_slice_cell N.eqb eval extra.OPT_MMAP];rewrite Lst,I;unfold slice_address,indexed_word.
change(Some(ValWord(arr+(i*n2w 16+n2w 0))%w)=Some(ValWord(arr+i*n2w 16)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(E8:eval s(lst_slice_cell 8)=Some(ValWord(slice_address arr i+n2w 8)%w)).
{ cbn[lst_slice_cell N.eqb eval extra.OPT_MMAP];rewrite Lst,I;unfold slice_address,indexed_word.
change(Some(ValWord(arr+(i*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord((arr+i*n2w 16)+n2w 8)%w));rewrite(proj1 WORD_ADD_0),WORD_ADD_ASSOC;reflexivity. }
unfold lst_item_args in Args;cbn[extra.OPT_MMAP]in Args.
destruct(eval s(panLang.Load One(lst_slice_cell 0)))as[va|]eqn:R in Args;[|discriminate].
destruct(eval s(panLang.Load One(lst_slice_cell 8)))as[vb|]eqn:S in Args;[injection Args as <-|discriminate].
destruct(scalar_load_word _ _ _ R)as(a0 & ->);destruct(scalar_load_word _ _ _ S)as(b0 & ->).
pose proof(read_cell_word _ _ _ _ E0 R)as W;rewrite Ps in W;injection W as <-.
pose proof(read_cell_word _ _ _ _ E8 S)as W;rewrite Ls in W;injection W as <-.
rewrite(proj1 M)in Look.
destruct(item_slice_contained src bytes val hi(guest_item_slice src bytes pc ls rt(dec_clock s)z val M Look Call)Span ltac:(lia))
as(tag & payload & size & total & -> & Above & _ & _ & _ & Fit).
assert(Low0:w2n(n2w 0:word 64)+8<=w2n hp)by(change(8<=w2n hp);pose proof(proj1 O)as H;unfold sourceBase in H;lia).
destruct(protected_callee(strlit "rlp_item")_ pc ls rt(set_locals ls(dec_clock s))z _ (n2w 0) ltac:(vm_compute;reflexivity) Look M Call _ _ _ Ptr O Low0)as(n1 & P1 & O1 & G1 & _).
pose proof(mapped_preserved _ _ _ _ Call M)as M1.
lazymatch type of Body with evaluate(_,?st)=_=>set(st1:=st)in Body end.
destruct(raise_guard_none _ _ _ _ _ _ Body)as(_ & Body1).
destruct(normal_bind _ _ _ _ _ _ _ Body1)as(vs2 & pc2 & ls2 & rt2 & val2 & z2 & u2 & Args2 & Look2 & Call2 & Body2 & ->).
assert(Ia:FLOOKUP(locals st1)(strlit "it")=Some(panSem.RStruct[ValWord tag;ValWord payload;ValWord size;ValWord total]))
by(unfold st1;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[extra.OPT_MMAP eval]in Args2;rewrite Ia in Args2;cbn in Args2;injection Args2 as <-.
assert(C1:code st1=guest_table)by exact(proj1 M1).
unfold lookup_code in Look2;rewrite C1,slices_lookup in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as <- <- <-|discriminate Look2].
lazymatch type of Call2 with evaluate(_,?st)=_=>set(c2:=st)in Call2 end.
assert(Pp:has_word c2(strlit "p")payload)by(unfold c2,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Pl:has_word c2(strlit "len")size)by(unfold c2,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(returned_slice_descriptors c2 z2 n1 fp sp payload size val2 M1 P1 O1 Pp Pl ltac:(lia)Call2)as(cnt2 & -> & D2).
pose proof(mapped_preserved _ _ _ _ Call2 M1)as M2.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(st2:=st)in Body2 end.
destruct(raise_guard_none _ _ _ _ _ _ Body2)as(G2 & Body3).
assert(Ea:FLOOKUP(locals st2)(strlit "ent")=Some(panSem.RStruct[ValWord n1;ValWord cnt2]))
by(unfold st2;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Two:cnt2=n2w 2).
{ cbn[eval]in G2;rewrite Ea in G2;cbn[ValWord asm.word_cmp]in G2;destruct(decide(cnt2=n2w 2))as[Eq|Ne];[exact Eq|].
change(Some(ValWord(if negb(bool_decide(cnt2=n2w 2)) then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G2.
destruct(bool_decide(cnt2=n2w 2))eqn:Z in G2;[apply bool_decide_spec in Z;contradiction|discriminate G2]. }
subst cnt2.
destruct(D2 0 ltac:(change(w2n(n2w 2:word 64))with 2;lia))as(p0 & n0 & Dz & L0 & _ & S0).
destruct(normal_bind _ _ _ _ _ _ _ Body3)as(vs3 & pc3 & ls3 & rt3 & val3 & z3 & u3 & Args3 & Look3 & Call3 & Body4 & ->).
cbn[extra.OPT_MMAP eval]in Args3;rewrite Ea in Args3;cbn in Args3;injection Args3 as <-.
assert(C2:code st2=guest_table)by exact(proj1 M2).
unfold lookup_code in Look3;rewrite C2,fixed_bytes_lookup in Look3;destruct(_ && _)%bool in Look3;[injection Look3 as <- <- <-|discriminate Look3].
lazymatch type of Call3 with evaluate(_,?st)=_=>set(c3:=st)in Call3 end.
assert(Ar:has_word c3(strlit "arr")n1)by(unfold c3,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ix:has_word c3(strlit "i")(n2w 0))by(unfold c3,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Wd:has_word c3(strlit "width")(n2w 20))by(unfold c3,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Dc:descriptor c3 n1(n2w 0)p0 n0)by exact Dz.
destruct(fixed_address_slice c3 z3 n1(n2w 0)p0 n0(n2w 20)(w2n payload+w2n size)val3 M2 Ar Ix Wd Dc S0 ltac:(lia)Call3)as(key & -> & K0 & K20).
pose proof(mapped_preserved _ _ _ _ Call3 M2)as M3.
lazymatch type of Body4 with evaluate(_,?st)=_=>set(st3:=st)in Body4 end.
destruct(normal_bind _ _ _ _ _ _ _ Body4)as(vs4 & pc4 & ls4 & rt4 & val4 & z4 & u4 & _ & Look4 & Call4 & Body5 & ->).
assert(M4:mapped z4).
{ rewrite(proj1 M3:code st3=guest_table)in Look4;unfold lookup_code in Look4;destruct(FLOOKUP guest_table _)as[[? [? ?]]|]in Look4;[|discriminate].
destruct(_ && _)%bool in Look4;[injection Look4 as <- _ _|discriminate];exact(mapped_preserved _ _ _ _ Call4 M3). }
lazymatch type of Body5 with evaluate(_,?st)=_=>set(st4:=st)in Body5 end.
destruct(normal_bind _ _ _ _ _ _ _ Body5)as(vs5 & pc5 & ls5 & rt5 & val5 & z5 & u5 & _ & Look5 & Call5 & Keys & ->).
assert(M5:mapped z5).
{ rewrite(proj1 M4:code st4=guest_table)in Look5;unfold lookup_code in Look5;destruct(FLOOKUP guest_table _)as[[? [? ?]]|]in Look5;[|discriminate].
destruct(_ && _)%bool in Look5;[injection Look5 as <- _ _|discriminate];exact(mapped_preserved _ _ _ _ Call5 M4). }
lazymatch type of Keys with evaluate(_,?st)=_=>set(st5:=st)in Keys end.
assert(P5:has_word st5(strlit "recs")p)by(unfold st5,st4,st3,st2,st1,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P).
assert(I5:has_word st5(strlit "i")i)by(unfold st5,st4,st3,st2,st1,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact I).
assert(A5:has_word st5(strlit "addr")key)by(unfold st5,st4,st3,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(keys_bind_address st5 u5 p i key M5 P5 I5 A5 Room Keys)as Wk.
change(w2n(n2w 20:word 64))with 20 in K20;exists key;split;[exact Wk|split;lia].
Qed.
End Qz2dc4.

Module Qz2dc5.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz375 Qz376 Qz379.
Import Qz6b Qz69 Qzc16 Qz1d78 Qz63 Qz2dc4.

Lemma descriptors_frame {F}(s t:state 64 F) arr cnt lo hi:
bounded_descriptors s arr cnt lo hi ->w2n arr+cnt*16<dimword 64 ->
(forall a,w2n arr<=w2n a ->w2n a+8<=w2n arr+cnt*16 ->memory t a=memory s a) ->bounded_descriptors t arr cnt lo hi.
Proof.
intros D Fit Keep j J;destruct(D j J)as(p0 & n0 & (Pd & Nd) & R);exists p0,n0;split;[|exact R].
destruct(descriptor_offset arr j 8)as(A0 & A8).
assert(W0:w2n(slice_address arr(n2w j))=w2n arr+j*16)by(rewrite A0;apply frame_slot_offset;lia).
assert(W8:w2n(slice_address arr(n2w j)+n2w 8)%w=w2n arr+(j*16+8))by(rewrite A8;apply frame_slot_offset;lia).
split;[rewrite Keep by lia;exact Pd|rewrite Keep by lia;exact Nd].
Qed.

Lemma row_cell_number p j:w2n p+j*24+24<=dimword 64 ->w2n(indexed_word p(n2w j)24+n2w 0)%w=w2n p+j*24.
Proof.
intro Room;assert(Jw:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w;apply N.mod_small;lia).
pose proof(record_after_base p(n2w j)0 ltac:(rewrite Jw;lia) ltac:(lia))as B;rewrite Jw in B;lia.
Qed.

Theorem decoded_rows_keys {F} p(s t:state 64 F) i ws:
decoded_rows p s i ws t ->forall hp fp sp arr cnt lo hi limit,
mapped s ->has_word s(strlit "recs")p ->has_word s(strlit "i")i ->
FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->
arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
bounded_descriptors s arr(w2n cnt)lo hi ->hi<=w2n hp ->
w2n i+list.LENGTH ws<=limit ->limit<=w2n cnt ->limit<=window_budget 16 ->w2n p+limit*24<=w2n hp ->
w2n arr+w2n cnt*16<=w2n p ->
(forall j,w2n i<=j ->j<w2n i+list.LENGTH ws ->exists k,memory t(indexed_word p(n2w j)24+n2w 0)%w=panSem.Word k /\lo<=w2n k /\w2n k+20<=hi) /\
(forall j,j<w2n i ->memory t(indexed_word p(n2w j)24+n2w 0)%w=memory s(indexed_word p(n2w j)24+n2w 0)%w).
Proof.
intro History;induction History;intros hp fp sp arr cnt lo hi limit M P I Lst Ptr O Desc Hi Size Lc Cap Region Below.
- split;[cbn[list.LENGTH];intros j A B;lia|reflexivity].
- cbn [list.LENGTH] in Size;pose proof(w2n_lt hp)as Fit.
assert(Small:window_budget 16<dimword 64) by (vm_compute;reflexivity).
assert(Inc:w2n(i+n2w 1)%w=w2n i+1) by (apply frame_slot_offset;lia).
assert(RoomI:w2n p+w2n i*24+24<=dimword 64)by lia.
destruct(outer_row_address(dec_clock s)u hp fp sp p i arr cnt lo hi M Ptr O P I Lst Desc ltac:(lia)Hi RoomI H)as(key & Wk & Kl & Kh).
destruct(outer_arenas(dec_clock s) _ _ _ _ M Ptr O H) as (next & At & Ord & Grow).
assert(Pu:has_word u(strlit "recs")p) by (unfold has_word;rewrite(Qz42.framed_sound (strlit "recs") access_outer eq_refl _ _ _ H Logic.I);exact P).
assert(Lu:FLOOKUP(locals u)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]))
by(rewrite(Qz42.framed_sound (strlit "lst") access_outer eq_refl _ _ _ H Logic.I);exact Lst).
pose proof(nested_stride_sound (strlit "i") access_outer 1 eq_refl (dec_clock s) i I) as Next;rewrite H in Next.
assert(Sep:forall cell,w2n cell<w2n p+w2n i*24 ->forall off,In off [0;8;16] ->cell<>(indexed_word p i 24+n2w off)%w).
{ intros cell L off Off Eq;assert(Sm:off<24)by(destruct Off as [<-|[<-|[<-|[]]]];lia).
pose proof(record_after_base p i off RoomI Sm)as B;rewrite<-Eq in B;lia. }
assert(Du:bounded_descriptors u arr(w2n cnt)lo hi).
{ apply(descriptors_frame(dec_clock s)u arr(w2n cnt)lo hi Desc ltac:(lia)).
intros a A B;apply(access_row_disjoint_cell(dec_clock s)u hp fp sp p i a M Ptr O P I);[apply Sep;lia|lia|exact H]. }
destruct(IHHistory next fp sp arr cnt lo hi limit(mapped_preserved _ (dec_clock s) _ _ H M) Pu Next Lu At Ord Du ltac:(lia) ltac:(lia) Lc Cap ltac:(lia) Below)
as(Tail & Earlier).
rewrite Inc in Tail,Earlier;split.
+ intros j A B;cbn[list.LENGTH]in B;destruct(N.eq_dec j(w2n i))as[->|Ne];[|apply Tail;lia].
pose proof(Earlier(w2n i) ltac:(lia))as Ei;rewrite n2w_w2n in Ei.
exists key;rewrite n2w_w2n,Ei;exact(conj Wk(conj Kl Kh)).
+ intros j J;rewrite(Earlier j ltac:(lia)).
apply(access_row_disjoint_cell(dec_clock s)u hp fp sp p i _ M Ptr O P I);[|rewrite row_cell_number by lia;lia|exact H].
apply Sep;rewrite row_cell_number by lia;lia.
Qed.

Import Qz231a Qz374 Qz9f Qz9e Qz6a Qz73 Qz70 Qz5e Qz8f Qz8e Qz90 Qzef.

(* decode_access_list: every decoded row address lies inside the list payload (p,len) it was decoded from *)
Theorem decoded_access_keys {F} (s t:state 64 F) ret hp fp sp src len:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "p")src ->has_word s(strlit "len")len ->w2n src+w2n len<=w2n hp ->
evaluate(access_decoder,s)=(Some(panSem.Return ret),t) ->
exists p count,ret=panSem.RStruct[ValWord p;ValWord count] /\
keyed_rows t p(w2n count)(fun k=>w2n src<=w2n k /\w2n k+20<=w2n src+w2n len).
Proof.
intros M P0 O0 Ps Ls Lim E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & slices & mid & last & A & L & Call & Body & ->).
assert(Fn:FLOOKUP guest_table slices_name=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_list_to_slices,Comb[One;One]))) by (vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in A;unfold has_word in Ps,Ls;rewrite Ps,Ls in A;injection A as <-.
pose proof L as L';unfold lookup_code in L';rewrite(proj1 M),slices_lookup in L';destruct(_ && _)%bool in L';[injection L' as <- <- <-|discriminate L'].
lazymatch type of Call with evaluate(_,?st)=_=>set(c0:=st) in Call end.
assert(Pc:has_word c0(strlit "p")src)by(unfold c0,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Lc:has_word c0(strlit "len")len)by(unfold c0,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(returned_slice_descriptors c0 mid hp fp sp src len slices M P0 O0 Pc Lc Lim Call)as(n' & Sl & D0).
destruct(bounded_slices_frame c0 mid _ _ _ _ M P0 O0 Call) as (n & -> & Bnd & Start & At & Ord & (_ & _ & SlicesLow) & _).
injection Sl as <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st) in * end.
assert(C:code bound=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body) as (args & pc' & ls' & sh & array & allocated & last' & Args & Look & Alloc & Tail & ->).
change(extra.OPT_MMAP(eval bound)[Panop Mul[list_count_expr;panLang.Const(n2w 24)]]=Some args) in Args;cbn [extra.OPT_MMAP eval] in Args;destruct(eval bound list_count_expr) as [[[count]| |]|] eqn:Cnt;try discriminate Args;injection Args as <-.
assert(Eq:eval bound list_count_expr=Some(ValWord n)) by (unfold bound,list_count_expr;cbn [eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Cnt in Eq;injection Eq as <-.
rewrite C in Look;set(p:=heap_next hp(n2w(w2n count*16))) in *.
destruct(alloc_array_call _ _ _ _ (dec_clock bound) allocated p fp sp array C At Ord Look Alloc) as (-> & Room & Ptr & Ok & AllocMem).
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (v & end_ & [= <-] & B & ->).
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st) in * end.
change(evaluate(Seq access_loop decoder_return,entry)=(Some(panSem.Return ret),end_)) in B.
assert(No:@return_spec F (fun _=>False) access_loop) by (intros st fin val Q;exact(ordinary_or_raise_sound access_loop eq_refl _ _ _ Q)).
destruct(seq_return_after access_loop decoder_return entry end_ ret No B) as (finish & Loop & Done).
assert(P:has_word entry(strlit "recs")p) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I:has_word entry(strlit "i")(n2w 0)) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Lst:FLOOKUP(locals entry)(strlit "lst")=Some(panSem.RStruct[ValWord hp;ValWord count]))
by (unfold entry,bound;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Hp:heap_at entry(heap_next p(count*n2w 24)%w)) by (split;[apply Ptr|apply Ok]).
assert(MapB:mapped bound) by exact(mapped_preserved _ c0 _ _ Call M).
assert(Map:mapped entry) by exact(mapped_preserved _ (set_locals ls'(dec_clock bound)) _ _ Alloc MapB).
assert(Ne:eval entry list_count_expr=Some(ValWord count)) by (unfold list_count_expr in *;unfold entry;cbn [eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Cnt).
destruct(decoded_keys_budget entry finish _ _ _ Map P I Hp count Ne (N.le_0_l _) Loop) as (ws & q & Rows & _ & _ & Length).
assert(Size:w2n(count*n2w 24)%w=w2n count*24).
{ unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(w2n count*24<18446744073709551616);change(w2n count<=1944059872) in Bnd;lia. }
rewrite Size in Room.
assert(De:bounded_descriptors entry hp(w2n count)(w2n src)(w2n src+w2n len)).
{ unfold bounded_descriptors,descriptor in *;change(memory entry)with(memory allocated);rewrite AllocMem;exact D0. }
pose proof(w2n_lt(heap_next p(count*n2w 24)%w))as Fit.
destruct(decoded_rows_keys _ _ _ _ _ Rows _ _ _ hp count(w2n src)(w2n src+w2n len)(w2n count) Map P I Lst Ptr Ok De ltac:(lia)
ltac:(rewrite Length;cbn;lia) ltac:(lia) Bnd ltac:(lia) ltac:(lia))as(Keys & _).
assert(Mem:memory_globals end_=memory_globals finish).
{ rewrite evaluate_eqn in Done;cbn [decoder_return evaluate_body] in Done;destruct(eval finish _) in Done;[|discriminate Done];destruct(_ <=? _) in Done;[injection Done as _ <-;reflexivity|discriminate Done]. }
pose proof(returned_expression _ _ _ _ Done) as V.
assert(Pf:has_word finish(strlit "recs")p) by (unfold has_word;rewrite(Qz42.framed_sound (strlit "recs") access_loop eq_refl _ _ _ Loop Logic.I);exact P).
assert(Nf:eval finish list_count_expr=Some(ValWord count)).
{ unfold list_count_expr in *;cbn [eval] in Cnt |- *;rewrite(Qz42.framed_sound (strlit "lst") access_loop eq_refl _ _ _ Loop Logic.I);unfold entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Cnt. }
cbn [decoder_return eval extra.OPT_MMAP] in V;fold(eval finish list_count_expr) in V;rewrite Pf,Nf in V;injection V as <-.
exists p,count;split;[reflexivity|].
change(w2n(n2w 0:word 64))with 0 in Keys,Length.
intros j J;destruct(Keys j ltac:(lia) ltac:(lia))as(k & W & K).
exists k;split;[|exact K].
change(memory end_(indexed_word p(n2w j)24)=panSem.Word k);rewrite(f_equal fst Mem:memory end_=memory finish).
rewrite<-(proj1 WORD_ADD_0(indexed_word p(n2w j)24));exact W.
Qed.
End Qz2dc5.

Module Qz2dc6.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz375 Qz376 Qz379.
Import Qz6b Qz69 Qzc16 Qz1d78 Qz63 Qz2dc4.

Lemma descriptors_frame {F}(s t:state 64 F) arr cnt lo hi:
bounded_descriptors s arr cnt lo hi ->w2n arr+cnt*16<dimword 64 ->
(forall a,w2n arr<=w2n a ->w2n a+8<=w2n arr+cnt*16 ->memory t a=memory s a) ->bounded_descriptors t arr cnt lo hi.
Proof.
intros D Fit Keep j J;destruct(D j J)as(p0 & n0 & (Pd & Nd) & R);exists p0,n0;split;[|exact R].
destruct(descriptor_offset arr j 8)as(A0 & A8).
assert(W0:w2n(slice_address arr(n2w j))=w2n arr+j*16)by(rewrite A0;apply frame_slot_offset;lia).
assert(W8:w2n(slice_address arr(n2w j)+n2w 8)%w=w2n arr+(j*16+8))by(rewrite A8;apply frame_slot_offset;lia).
split;[rewrite Keep by lia;exact Pd|rewrite Keep by lia;exact Nd].
Qed.

Lemma row_cell_number p j:w2n p+j*24+24<=dimword 64 ->w2n(indexed_word p(n2w j)24+n2w 0)%w=w2n p+j*24.
Proof.
intro Room;assert(Jw:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w;apply N.mod_small;lia).
pose proof(record_after_base p(n2w j)0 ltac:(rewrite Jw;lia) ltac:(lia))as B;rewrite Jw in B;lia.
Qed.

Theorem decoded_rows_keys {F} p(s t:state 64 F) i ws:
decoded_rows p s i ws t ->forall hp fp sp arr cnt lo hi limit,
mapped s ->has_word s(strlit "recs")p ->has_word s(strlit "i")i ->
FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->
arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
bounded_descriptors s arr(w2n cnt)lo hi ->hi<=w2n hp ->
w2n i+list.LENGTH ws<=limit ->limit<=w2n cnt ->limit<=window_budget 16 ->w2n p+limit*24<=w2n hp ->
w2n arr+w2n cnt*16<=w2n p ->
(forall j,w2n i<=j ->j<w2n i+list.LENGTH ws ->exists k,memory t(indexed_word p(n2w j)24+n2w 0)%w=panSem.Word k /\lo<=w2n k /\w2n k+20<=hi) /\
(forall j,j<w2n i ->memory t(indexed_word p(n2w j)24+n2w 0)%w=memory s(indexed_word p(n2w j)24+n2w 0)%w).
Proof.
intro History;induction History;intros hp fp sp arr cnt lo hi limit M P I Lst Ptr O Desc Hi Size Lc Cap Region Below.
- split;[cbn[list.LENGTH];intros j A B;lia|reflexivity].
- cbn [list.LENGTH] in Size;pose proof(w2n_lt hp)as Fit.
assert(Small:window_budget 16<dimword 64) by (vm_compute;reflexivity).
assert(Inc:w2n(i+n2w 1)%w=w2n i+1) by (apply frame_slot_offset;lia).
assert(RoomI:w2n p+w2n i*24+24<=dimword 64)by lia.
destruct(outer_row_address(dec_clock s)u hp fp sp p i arr cnt lo hi M Ptr O P I Lst Desc ltac:(lia)Hi RoomI H)as(key & Wk & Kl & Kh).
destruct(outer_arenas(dec_clock s) _ _ _ _ M Ptr O H) as (next & At & Ord & Grow).
assert(Pu:has_word u(strlit "recs")p) by (unfold has_word;rewrite(Qz42.framed_sound (strlit "recs") access_outer eq_refl _ _ _ H Logic.I);exact P).
assert(Lu:FLOOKUP(locals u)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]))
by(rewrite(Qz42.framed_sound (strlit "lst") access_outer eq_refl _ _ _ H Logic.I);exact Lst).
pose proof(nested_stride_sound (strlit "i") access_outer 1 eq_refl (dec_clock s) i I) as Next;rewrite H in Next.
assert(Sep:forall cell,w2n cell<w2n p+w2n i*24 ->forall off,In off [0;8;16] ->cell<>(indexed_word p i 24+n2w off)%w).
{ intros cell L off Off Eq;assert(Sm:off<24)by(destruct Off as [<-|[<-|[<-|[]]]];lia).
pose proof(record_after_base p i off RoomI Sm)as B;rewrite<-Eq in B;lia. }
assert(Du:bounded_descriptors u arr(w2n cnt)lo hi).
{ apply(descriptors_frame(dec_clock s)u arr(w2n cnt)lo hi Desc ltac:(lia)).
intros a A B;apply(access_row_disjoint_cell(dec_clock s)u hp fp sp p i a M Ptr O P I);[apply Sep;lia|lia|exact H]. }
destruct(IHHistory next fp sp arr cnt lo hi limit(mapped_preserved _ (dec_clock s) _ _ H M) Pu Next Lu At Ord Du ltac:(lia) ltac:(lia) Lc Cap ltac:(lia) Below)
as(Tail & Earlier).
rewrite Inc in Tail,Earlier;split.
+ intros j A B;cbn[list.LENGTH]in B;destruct(N.eq_dec j(w2n i))as[->|Ne];[|apply Tail;lia].
pose proof(Earlier(w2n i) ltac:(lia))as Ei;rewrite n2w_w2n in Ei.
exists key;rewrite n2w_w2n,Ei;exact(conj Wk(conj Kl Kh)).
+ intros j J;rewrite(Earlier j ltac:(lia)).
apply(access_row_disjoint_cell(dec_clock s)u hp fp sp p i _ M Ptr O P I);[|rewrite row_cell_number by lia;lia|exact H].
apply Sep;rewrite row_cell_number by lia;lia.
Qed.

Import Qz231a Qz374 Qz9f Qz9e Qz6a Qz73 Qz70 Qz5e Qz8f Qz8e Qz90 Qzef.
Import Qz2dc5 Qz1d78 Qz37c Qz231d.

(* tx_list_item returns a payload inside its descriptor *)
Lemma list_item_slice {F}(s t:state 64 F) arr idx p n hi ret:
mapped s ->has_word s(strlit "arr")arr ->has_word s(strlit "i")idx ->
descriptor s arr idx p n ->w2n p+w2n n<=hi ->hi<dimword 64 ->
evaluate(function_body guestFn_tx_list_item,s)=(Some(panSem.Return ret),t) ->
exists a m,ret=panSem.RStruct[ValWord a;ValWord m] /\w2n p<=w2n a /\w2n a+w2n m<=hi.
Proof.
intros M A I (P & N) Fit High Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & val & z & fin & Args & Look & Call & Body & ->).
change(extra.OPT_MMAP(eval s)[panLang.Load One(indexed_address(strlit "arr")(strlit "i")16);panLang.Load One fixed_len_cell]=Some vs) in Args.
cbn [extra.OPT_MMAP] in Args;destruct(eval s(panLang.Load One(indexed_address(strlit "arr")(strlit "i")16))) as[v|] eqn:R in Args;[|discriminate Args].
destruct(eval s(panLang.Load One fixed_len_cell)) as[w|] eqn:S in Args;[injection Args as <-|discriminate Args].
destruct(scalar_load_word _ _ _ R) as(a & ->);destruct(scalar_load_word _ _ _ S) as(b & ->).
pose proof(read_cell_word _ _ _ _ (indexed_eval s _ _ _ _ 16 A I) R) as W;change(memory s(slice_address arr idx)=panSem.Word a) in W;rewrite P in W;injection W as <-.
pose proof(read_cell_word _ _ _ _ (fixed_len_address s arr idx A I) S) as W;rewrite N in W;injection W as <-.
rewrite(proj1 M) in Look;destruct(item_slice_contained p n val hi (guest_item_slice p n pc ls rt (dec_clock s) z val M Look Call) Fit High)
as(flag & addr & size & total & -> & Low & Size & Pos & End & Range).
destruct(after_raise_guard _ _ _ _ _ _ _ Body) as(_ & Done).
lazymatch type of Done with evaluate(_,?st)=_ =>set(en:=st) in * end.
assert(It:FLOOKUP(locals en)(strlit "it")=Some(panSem.RStruct[ValWord flag;ValWord addr;ValWord size;ValWord total]))
by(unfold en;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(returned_expression _ _ _ _ Done) as V;cbn [eval extra.OPT_MMAP] in V;rewrite It in V;cbn in V;injection V as <-.
exists addr,size;split;[reflexivity|split;lia].
Qed.

Lemma list_item_lookup:FLOOKUP guest_table(strlit "tx_list_item")=Some([(strlit "arr",One);(strlit "i",One)],(function_body guestFn_tx_list_item,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma access_decoder_lookup:FLOOKUP guest_table(strlit "decode_access_list")=Some([(strlit "p",One);(strlit "len",One)],(access_decoder,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.

(* the access-list arm: the installed rows' addresses lie inside the transaction field descriptor range [lo,hi] *)
Theorem access_arm_keys {F}(s t:state 64 F) hp fp sp tx arr kk cnt lo hi:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s(strlit "tx")tx ->w2n tx+400<=w2n hp ->
has_word s(strlit "arr")arr ->has_word s(strlit "k")kk ->bounded_descriptors s arr cnt lo hi ->w2n kk<cnt ->hi<=w2n hp ->
evaluate(access_list_arm,s)=(None,t) ->
exists p count,gas_cell t tx 208=panSem.Word p /\gas_cell t tx 216=panSem.Word count /\
keyed_rows t p(w2n count)(fun k=>lo<=w2n k /\w2n k+20<=hi).
Proof.
intros M Ptr O Tx Before A K Desc Kc Hi E.
pose proof(w2n_lt hp)as Hfit.
destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & ret & mid & last & Args & L & Call & Body & ->).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in A,K;rewrite A,K in Args;injection Args as <-.
rewrite(proj1 M)in L;pose proof L as L';unfold lookup_code in L';rewrite list_item_lookup in L';destruct(_ && _)%bool in L';[injection L' as <- <- <-|discriminate L'].
lazymatch type of Call with evaluate(_,?st)=_=>set(c1:=st)in Call end.
assert(Ac:has_word c1(strlit "arr")arr)by(unfold c1,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ic:has_word c1(strlit "i")kk)by(unfold c1,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Desc(w2n kk)Kc)as(p0 & n0 & Dd & L0 & _ & S0);rewrite n2w_w2n in Dd.
destruct(list_item_slice c1 mid arr kk p0 n0 hi ret M Ac Ic Dd S0 ltac:(lia)Call)as(a & m & -> & Pa & Am).
assert(Low0:w2n(n2w 0:word 64)+8<=w2n hp) by (change(8<=w2n hp);pose proof(proj1 O) as H;unfold sourceBase in H;lia).
destruct(protected_callee(strlit "tx_list_item")_ _ _ _ c1 mid _ (n2w 0) ltac:(vm_compute;reflexivity) L M Call _ _ _ Ptr O Low0)as(n1 & P1 & O1 & G1 & _).
pose proof(mapped_preserved _ _ _ _ Call M)as M1.
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in Body end.
destruct(normal_bind _ _ _ _ _ _ _ Body) as (vs2 & pc2 & ls2 & sh2 & ret2 & mid2 & last2 & Args2 & L2 & Call2 & Body2 & ->).
assert(Al:FLOOKUP(locals bound)(strlit "al")=Some(panSem.RStruct[ValWord a;ValWord m]))
by(unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[extra.OPT_MMAP eval]in Args2;rewrite Al in Args2;cbn in Args2;injection Args2 as <-.
rewrite(proj1 M1:code bound=guest_table)in L2;pose proof L2 as L2';unfold lookup_code in L2';rewrite access_decoder_lookup in L2';destruct(_ && _)%bool in L2';[injection L2' as <- <- <-|discriminate L2'].
lazymatch type of Call2 with evaluate(_,?st)=_=>set(c2:=st)in Call2 end.
assert(Pc:has_word c2(strlit "p")a)by(unfold c2,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Lc:has_word c2(strlit "len")m)by(unfold c2,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(decoded_access_keys c2 mid2 ret2 n1 fp sp a m M1 P1 O1 Pc Lc ltac:(lia)Call2)as(p & count & -> & Keys).
destruct(decoded_access_layout c2 mid2 _ n1 fp sp M1 P1 O1 Call2)as(p' & count' & ws & Eq & _ & _ & _ & (next & _ & _ & (Hp1 & _) & Rows)).
injection Eq as <- <-.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(bound2:=st)in Body2 end.
assert(Tb:has_word bound2(strlit "tx")tx)by(unfold bound2,bound,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tx).
assert(Pair:FLOOKUP(locals bound2)(strlit "acc")=Some(panSem.RStruct[ValWord p;ValWord count]))
by(unfold bound2;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(install_access_result bound2 last2 tx p count Tb Pair Body2)as(Base & Count & _ & Clean).
exists p,count;split;[exact Base|split;[exact Count|]].
intros j J;destruct(Keys j J)as(k & W & Kb);exists k;split;[|lia].
assert(Jw:w2n(n2w j:word 64)<w2n count)by(rewrite w2n_n2w,N.mod_small;[exact J|pose proof(w2n_lt count);lia]).
destruct(Rows _ Jw)as(Rl & Rh).
pose proof(row_start_before_width p(n2w j) ltac:(pose proof(proj1 O1)as H;unfold sourceBase in H;lia))as RS.
assert(T208:w2n(tx+n2w 208)%w=w2n tx+208)by(apply frame_slot_offset;lia).
assert(T216:w2n(tx+n2w 216)%w=w2n tx+216)by(apply frame_slot_offset;lia).
change(memory last2(indexed_word p(n2w j)24)=panSem.Word k).
rewrite Clean;[exact W|intro X;rewrite X in RS;lia|intro X;rewrite X in RS;lia].
Qed.
End Qz2dc6.

Module Qz2dc7.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz4f Qz67 Qze6 Qz36e Qz2b5 Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Import Qz376.
Import Qz377 Qz379.
Import Qz37c.
Import Qz1fe Qz16a Qz156 Qzfd Qz9d Qz41 ProtectedGlobal Qz42 Qz1 Qz26.
Import Qzc67 Qz37e Qz37b Qz17a.
Import Qzc69 Qzc68.
Import Qzc6a Qz231a Qz231e Qz2dc6 Qz231d Qz69.

(* the decoder suffix after the access arm keeps every cell below the arena outside the blob, authorization and signature fields *)
Lemma after_access_keeps {F}(post last:state 64 F) ret tx tag next fp sp cell:
mapped post ->has_word post(strlit "tx")tx ->has_word post(strlit "t")tag ->arena_pointers post next fp sp ->ordered_arenas next fp sp ->
w2n cell+8<=w2n next ->(forall d,224<=d<384 ->cell<>(tx+n2w d)%w) ->
evaluate(after_access,post)=(Some(panSem.Return ret),last) ->memory last cell=memory post cell.
Proof.
intros M Tx Tag Ptr O Low Out Run.
rewrite following_access in Run;destruct(returning_sequence blob_arm _ _ _ _ eq_refl Run) as (b & Blob & Tail).
assert(Tb:has_word b(strlit "tx")tx) by (unfold has_word;rewrite(Qz42.framed_sound (strlit "tx") blob_arm eq_refl _ _ _ Blob Logic.I);exact Tx).
assert(Tagb:has_word b(strlit "t")tag) by (unfold has_word;rewrite(Qz42.framed_sound (strlit "t") blob_arm eq_refl _ _ _ Blob Logic.I);exact Tag).
assert(Kb:exists q,arena_pointers b q fp sp /\ordered_arenas q fp sp /\w2n next<=w2n q /\memory b cell=memory post cell).
{ destruct(classical_dec(tag=n2w 3)) as [->|Other].
- exact(blob_arm_preserves post b cell tx M Tx Tag ltac:(intros d D;apply Out;lia) Blob next fp sp Ptr O Low).
- assert(SkipB:evaluate(blob_arm,post)=(None,post)) by (apply(other_tag_skips post tag (n2w 3));assumption);rewrite SkipB in Blob;injection Blob as <-.
exists next;split;[exact Ptr|split;[exact O|split;[lia|reflexivity]]]. }
destruct Kb as(q & Q & Oq & Gq & Mb).
pose proof(mapped_preserved _ _ _ _ Blob M) as Mb'.
destruct(returning_sequence tagged_arm _ _ _ _ eq_refl Tail) as (z & Auth & Done).
assert(Tz:has_word z(strlit "tx")tx) by (unfold has_word;rewrite(Qz42.framed_sound (strlit "tx") tagged_arm eq_refl _ _ _ Auth Logic.I);exact Tb).
assert(Mz:memory z cell=memory b cell).
{ destruct(classical_dec(tag=n2w 4)) as [->|Other].
- destruct(authorizations_preserve_cell b z cell tx Mb' Tb Tagb ltac:(apply Out;lia) ltac:(apply Out;lia) Auth q fp sp Q Oq ltac:(lia))as(_ & _ & _ & _ & E);exact E.
- assert(SkipA:evaluate(tagged_arm,b)=(None,b)) by (apply(other_tag_skips b tag (n2w 4));assumption);rewrite SkipA in Auth;injection Auth as <-;reflexivity. }
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Auth)(proj1 Mb')) as Cz.
destruct(signature_record_outside z last tx ret cell ltac:(intros d D;apply Out;lia) Cz Tz Done)as(_ & Ml).
rewrite Ml,Mz,Mb;reflexivity.
Qed.

(* the typed decoder exit with the access-list row keys inside the tx field descriptor range *)
Theorem typed_exit_keys {F}(pre post last:state 64 F) ret hp fp sp tx tag arr kk cnt lo hi:
mapped pre ->arena_pointers pre hp fp sp ->ordered_arenas hp fp sp ->
has_word pre(strlit "tx")tx ->has_word pre(strlit "t")tag ->tag<>n2w 0 ->w2n tx+400<=w2n hp ->
has_word pre(strlit "arr")arr ->has_word pre(strlit "k")kk ->bounded_descriptors pre arr cnt lo hi ->w2n kk<cnt ->hi<=w2n hp ->
evaluate(optional_access,pre)=(None,post) ->evaluate(after_access,post)=(Some(panSem.Return ret),last) ->
ret=ValWord tx /\located_keys last tx(fun k=>lo<=w2n k /\w2n k+20<=hi).
Proof.
intros M P O Tx Tag Typed Size A K Desc Kc Hi Arm Run.
destruct(typed_exit_located pre post last ret hp fp sp tx tag M P O Tx Tag Typed Size Arm Run)as(Val & Widths).
split;[exact Val|split;[exact Widths|]].
pose proof(nonzero_access_arm _ _ _ _ _ _ _ M P O Tx Tag Typed Size Arm) as Table.
pose proof Arm as Arm';unfold optional_access in Arm';rewrite evaluate_eqn in Arm';cbn [evaluate_body eval] in Arm';rewrite Tag in Arm'.
cbn [ValWord asm.word_cmp] in Arm';rewrite (bool_decide_eq_false_2 _ Typed) in Arm'.
change(evaluate(access_list_arm,pre)=(None,post)) in Arm'.
destruct(access_arm_keys pre post hp fp sp tx arr kk cnt lo hi M P O Tx Size A K Desc Kc Hi Arm')as(p & count & B & C & Keys).
destruct Table as(p0 & n0 & ws0 & B0 & N0 & _ & _ & _ & (next & Ptr & Ord & (Start & Pn) & Region)).
rewrite B in B0;injection B0 as <-;rewrite C in N0;injection N0 as <-.
pose proof(mapped_preserved _ _ _ _ Arm M) as Mp.
assert(Tp:has_word post(strlit "tx")tx) by (unfold has_word;rewrite(Qz42.framed_sound (strlit "tx") optional_access eq_refl _ _ _ Arm Logic.I);exact Tx).
assert(Tagp:has_word post(strlit "t")tag) by (unfold has_word;rewrite(Qz42.framed_sound (strlit "t") optional_access eq_refl _ _ _ Arm Logic.I);exact Tag).
pose proof(w2n_lt next)as Nfit;pose proof(w2n_lt hp)as Hfit.
assert(Keep:forall cell,w2n tx+384<=w2n cell ->w2n cell+8<=w2n next ->memory last cell=memory post cell).
{ intros cell L1 L2;apply(after_access_keeps post last ret tx tag next fp sp cell Mp Tp Tagp Ptr Ord L2);[|exact Run].
intros d D Eq;rewrite Eq in L1;rewrite frame_slot_offset in L1 by lia;lia. }
assert(Hd:forall d,d=208 \/ d=216 ->gas_cell last tx d=gas_cell post tx d).
{ intros d D;unfold gas_cell;assert(Dd:d<224)by lia.
apply(after_access_keeps post last ret tx tag next fp sp _ Mp Tp Tagp Ptr Ord);[rewrite frame_slot_offset by lia;lia| |exact Run].
intros d' D' Eq;assert(X:w2n(tx+n2w d)%w=w2n(tx+n2w d')%w)by(rewrite Eq;reflexivity).
rewrite !frame_slot_offset in X by lia;lia. }
intros p' n' Bp Bn;rewrite Hd in Bp,Bn by auto;rewrite B in Bp;injection Bp as <-;rewrite C in Bn;injection Bn as <-.
intros j J;destruct(Keys j J)as(k & W & Kb);exists k;split;[|exact Kb].
assert(Jw:w2n(n2w j:word 64)<w2n count)by(rewrite w2n_n2w,N.mod_small;[exact J|pose proof(w2n_lt count);lia]).
destruct(Region _ Jw)as(Rl & Rh).
pose proof(row_start_before_width p(n2w j) ltac:(pose proof(proj1 O)as H;unfold sourceBase in H;lia))as RS.
rewrite Keep by lia;exact W.
Qed.
End Qz2dc7.

Module Qz2dc8.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz4f Qz67 Qze6 Qz36e Qz2b5 Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Import Qz376.
Import Qz377 Qz379.
Import Qz37c.
Import Qz1fe Qz16a Qz156 Qzfd Qz9d Qz41 ProtectedGlobal Qz42 Qz1 Qz26.
Import Qzc67 Qz37e Qz37b Qz17a.
Import Qzc69 Qzc68 Qzc6a Qz383.
Import Qzc6b.

Import Qz231e Qzbb5 Qz38a Qz3b8 Qz385 Qzbb3 Qzbb4 Qz69.
Local Opaque guest_table.

Import Qz231a Qzc67.
Theorem legacy_exit_keys {F}(pre post last:state 64 F) rv tx hp fp sp (P:word 64->Prop):
mapped pre ->arena_pointers pre hp fp sp ->ordered_arenas hp fp sp ->w2n tx+400<=w2n hp ->
has_word pre(strlit "tx")tx ->has_word pre(strlit "t")(n2w 0) ->
gas_cell pre tx 208=panSem.Word(n2w 0) ->gas_cell pre tx 216=panSem.Word(n2w 0) ->
evaluate(optional_access,pre)=(None,post) ->evaluate(after_access,post)=(Some(panSem.Return rv),last) ->
rv=ValWord tx /\located_keys last tx P.
Proof.
intros M A O Room Tx Tag Base Count Arm Run.
assert(Skip:evaluate(optional_access,pre)=(None,pre)).
{ unfold optional_access;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite Tag.
change(evaluate(panLang.Skip,pre)=(None,pre));rewrite evaluate_eqn;reflexivity. }
rewrite Skip in Arm;injection Arm as <-;rewrite following_access in Run.
destruct(returning_sequence blob_arm _ _ _ _ eq_refl Run)as(b & Blob & Tail).
assert(S3:evaluate(blob_arm,pre)=(None,pre))by(apply(other_tag_skips pre (n2w 0)(n2w 3));[exact Tag|discriminate]);rewrite S3 in Blob;injection Blob as <-.
destruct(returning_sequence tagged_arm _ _ _ _ eq_refl Tail)as(z & Auth & Done).
assert(S4:evaluate(tagged_arm,pre)=(None,pre))by(apply(other_tag_skips pre (n2w 0)(n2w 4));[exact Tag|discriminate]);rewrite S4 in Auth;injection Auth as <-.
assert(Keep:forall k,k<288 ->rv=ValWord tx /\gas_cell last tx k=gas_cell pre tx k).
{ intros k K;refine(signature_record_outside pre last tx rv (tx+n2w k)%w _ (proj1 M) Tx Done).
Unshelve. intros d D E;apply(proj1(offset_equal tx k d ltac:(change(k<18446744073709551616);lia) ltac:(change(d<18446744073709551616);lia)))in E;lia. }
destruct(Keep 208 ltac:(lia))as(R & B);destruct(Keep 216 ltac:(lia))as(_ & Nn);rewrite Base in B;rewrite Count in Nn.
split;[exact R|split].
- exists (n2w 0),(n2w 0),[];split;[exact B|split;[exact Nn|split;[reflexivity|split;[exact(N.le_0_l _)|split;[exact Logic.I|]]]]].
split;[|intros j J;change(w2n j<0)in J;lia].
exists hp,fp,sp;split;[unfold arena_pointers;rewrite(signature_globals _ _ _ _ (proj1 M) Tx Done);exact A|].
split;[exact O|split;[exact Room|intros j J;change(w2n j<0)in J;lia]].
- intros p n _ C;rewrite Nn in C;injection C as <-;intros j J;change(j<0)in J;lia.
Qed.
End Qz2dc8.

Module Qz2dc9.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Import Qz376.
Import Qz377 Qz379 Qz37b.
Import Qz37c Qz37d.
Import Qz37e Qz19a Qz37f Qzfc Qz382.
Import Qz383 Qz6c Qz69 Qzc16 Qz101f Qz42 Qz1b57 Qz1b58.
Import Qz2dc3 Qz1d2c Qz2dc5 Qz2dc7 Qz231e Qz2dc6 Qze79 Qz2e9 Qzc68 Qzc6a Qzc6b.

Example after_slices_shape:exists sh er ea rest2,after_slices=
Dec(strlit "arr")sh(RField 0(Var Local(strlit "lst")))
(Seq(If(Cmp asm.NotEqual(RField 1(Var Local(strlit "lst")))(Var Local(strlit "nfields")))(Raise er ea)panLang.Skip)rest2) /\
spine_framed(strlit "arr")mark_access(Seq(If(Cmp asm.NotEqual(RField 1(Var Local(strlit "lst")))(Var Local(strlit "nfields")))(Raise er ea)panLang.Skip)rest2)=true.
Proof. do 4 eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Example k_range:pvrange(strlit "k")mark_access after_slices 0 18446744073709551615=Some(6,8).
Proof. vm_compute;reflexivity. Qed.
Example after_slices_keys:prefix_target mark_access[strlit "tx"]after_slices=Some(Seq optional_access after_access).
Proof. reflexivity. Qed.
Example decoder_small:decls_good small rlp_decoder=true.
Proof. vm_compute;reflexivity. Qed.

Lemma guard_zero {F} g eid arg(s t:state 64 F):evaluate(If g(Raise eid arg)panLang.Skip,s)=(None,t) ->eval s g=Some(ValWord(n2w 0)).
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s g) as [[[w]|fs|nm fs]|];try discriminate E;destruct (bool_decide (w=n2w 0)) eqn:Z;cbn[negb]in E.
- apply bool_decide_spec in Z;subst;reflexivity.
- rewrite (evaluate_eqn (Raise _ _)) in E;cbn [evaluate_body] in E.
destruct (FLOOKUP _ _),(eval s arg);try discriminate E;destruct (_ && _)%bool;discriminate E.
Qed.

(* the access arm reads a word index k *)
Lemma arm_index {F}(pre post:state 64 F) tag:mapped pre ->has_word pre(strlit "t")tag ->tag<>n2w 0 ->
evaluate(optional_access,pre)=(None,post) ->exists kk,has_word pre(strlit "k")kk.
Proof.
intros M Tag Nz Arm;unfold optional_access in Arm;rewrite evaluate_eqn in Arm;cbn [evaluate_body eval] in Arm;rewrite Tag in Arm.
cbn [ValWord asm.word_cmp] in Arm;rewrite (bool_decide_eq_false_2 _ Nz) in Arm.
change(evaluate(access_list_arm,pre)=(None,post)) in Arm.
destruct(normal_bind _ _ _ _ _ _ _ Arm) as (vs & pc & ls & sh & ret & mid & last & Args & L & _).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals pre)(strlit "arr"))as[va|];[|discriminate Args].
destruct(FLOOKUP(locals pre)(strlit "k"))as[vk|]eqn:K;[|discriminate Args];injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),list_item_lookup in L.
destruct(_ && _)%bool eqn:B in L;[|discriminate L].
apply andb_true_iff in B as(_ & B);apply bool_decide_spec in B.
inversion B as[|? ? ? ? _ R1];subst;inversion R1 as[|? ? ? ? Sk _];subst.
cbn in Sk;destruct(shaped_one vk(eq_sym Sk))as(kk & ->);exists kk;exact K.
Qed.

(* the access-list field descriptor at the actual optional_access state of a returning decoder *)
Import Qz2dc8 Qz1d89.
Theorem decoder_access_field_cleared {F}(s t:state 64 F) rv hp0 fp0 sp0 src n:
mapped s ->arena_pointers s hp0 fp0 sp0 ->ordered_arenas hp0 fp0 sp0 ->good_locals small s ->
has_word s(strlit "p")src ->has_word s(strlit "len")n ->w2n src+w2n n<=w2n hp0 ->
evaluate(rlp_decoder,s)=(Some(panSem.Return rv),t) ->
exists(pre post last:state 64 F) tx hp fp sp,(forall off,off=208 \/off=216 ->gas_cell pre tx off=panSem.Word(n2w 0)) /\reached rlp_decoder s optional_access pre /\mapped pre /\
has_word pre(strlit "tx")tx /\arena_pointers pre hp fp sp /\ordered_arenas hp fp sp /\w2n tx+400<=w2n hp /\
evaluate(optional_access,pre)=(None,post) /\evaluate(after_access,post)=(Some(panSem.Return rv),last) /\
memory_globals t=memory_globals last /\
exists arr(cnt:word 64),has_word pre(strlit "arr")arr /\bounded_descriptors pre arr(w2n cnt)(w2n src)(w2n src+w2n n) /\
w2n src+w2n n<=w2n hp /\9<=w2n cnt /\(forall kk,has_word pre(strlit "k")kk ->w2n kk<w2n cnt).
Proof.
intros M P0 O0 W0 Ps Ls Room E.
destruct(decoder_list_fields_cleared s t rv hp0 fp0 sp0 src n M P0 O0 Ps Ls Room E)
as(second & last & tx & h & cnt & fp & sp & Zero & R3 & Body & Mem & M2 & Tx & TxRoom & Lst & D & SrcH & P2 & O2 & SliceRoom & NF).
set(hp:=heap_next h(n2w(w2n cnt*16)))in *.
pose proof(w2n_lt hp)as Hfit.
destruct(checked_prefix_path _ _ _ _ after_slices_keys _ _ _ _ _ R3 Body) as (pre & last' & Path3 & R & Slots3 & End).
destruct(reached_good_locals small guest_small rlp_decoder s after_slices second(proj1 M)decoder_small W0 R3)as(W2 & _).
destruct(before_mark_state _ _ _ _ _ Path3)as(z & Run & Same).
destruct(checked_field_region second z tx hp fp sp M2 W2 P2 O2 Tx ltac:(lia) Run)as(Pz & Keep).
assert(Pp:arena_pointers pre hp fp sp)by(unfold arena_pointers in *;rewrite<-(f_equal snd Same:globals z=globals pre);exact Pz).
assert(Kp:forall a,w2n tx+400<=w2n a ->w2n a+8<=w2n hp ->memory pre a=memory second a)
by(intros a L1 L2;rewrite<-(f_equal fst Same:memory z=memory pre);exact(Keep a L1 L2)).
assert(Mp:mapped pre) by (split;[rewrite(reached_code _ _ _ _ R);apply M|rewrite(reached_domain _ _ _ _ R);apply M]).
assert(Tp:has_word pre(strlit "tx")tx) by (unfold has_word;rewrite(Slots3 _ (or_introl eq_refl));exact Tx).
(* arr, the field-count guard, and k *)
destruct after_slices_shape as(sh & er & ea & rest2 & Sh & Fa).
pose proof Path3 as Q;rewrite Sh in Q.
destruct(path_dec _ _ _ _ _ _ _ _ Q eq_refl)as(va & Eva & Q1).
cbn[eval]in Eva;rewrite Lst in Eva;cbn in Eva;injection Eva as <-.
pose proof(path_framed _ _ _ _ _ _ Q1 Fa)as Ap.
assert(Arr:has_word pre(strlit "arr")h)by(unfold has_word;rewrite Ap;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(path_seq _ _ _ _ _ _ Q1 eq_refl)as(x2 & G & _).
pose proof(guard_zero _ _ _ _ _ G)as G0.
cbn[eval]in G0;cbn[set_var set_locals locals]in G0;rewrite !FLOOKUP_UPDATE in G0;cbn in G0;rewrite Lst in G0;cbn in G0.
destruct(FLOOKUP(locals second)(strlit "nfields"))as[[[nf]| |]|]eqn:Nf in G0;try discriminate G0.
cbn[ValWord asm.word_cmp]in G0.
assert(Cn:cnt=nf).
{ destruct(decide(cnt=nf))as[Eq|Ne];[exact Eq|].
change(Some(ValWord(if negb(bool_decide(cnt=nf)) then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G0.
destruct(bool_decide(cnt=nf))eqn:Z in G0;[apply bool_decide_spec in Z;contradiction|injection G0 as G0;vm_compute in G0;discriminate G0]. }
subst nf;pose proof(NF cnt Nf)as Cr.
pose proof(pvrange_sound(strlit "k")_ _ _ _ _ Path3 0 18446744073709551615 6 8 k_range
ltac:(intros w _;pose proof(w2n_lt w);change(dimword 64)with 18446744073709551616 in *;lia))as Kr.
(* the descriptors survive the field prefix *)
assert(Dp:bounded_descriptors pre h(w2n cnt)(w2n src)(w2n src+w2n n)).
{ apply(descriptors_frame second pre h(w2n cnt)_ _ D ltac:(lia)).
intros a A1 A2;apply Kp;lia. }
destruct(caller_path_exit_memory _ _ _ _ _ Path3 _ _ End) as (e3 & E3 & MG3);rewrite Body in E3;injection E3 as <-.
destruct(returning_sequence optional_access after_access pre last' rv eq_refl End) as (post & Arm & Rest).
exists pre,post,last',tx,hp,fp,sp;split.
{ intros off Qoff;unfold gas_cell;rewrite<-(f_equal fst Same:memory z=memory pre).
destruct(checked_access_header_cells second z tx hp fp sp M2 P2 O2 Tx ltac:(intros xx shape0 Bad;discriminate) ltac:(lia) Run)as(_ & W).
rewrite(W (tx+n2w off)%w);[exact(Zero off Qoff)| |];rewrite frame_slot_offset by lia;lia. }
split;[eapply reached_child;[exact R|apply seq_left_run]|].
split;[exact Mp|split;[exact Tp|split;[exact Pp|split;[exact O2|split;[lia|split;[exact Arm|split;[exact Rest|split;[exact(eq_trans Mem MG3)|]]]]]]]].
exists h,cnt;split;[exact Arr|split;[exact Dp|split;[lia|split;[lia|]]]].
intros kk K;pose proof(Kr kk K);lia.
Qed.




(* a returning typed decode_transaction_rlp installs row keys inside the decoded input (p,len) *)


Theorem rlp_all_keys {F}(s t:state 64 F) rv hp0 fp0 sp0 src n:
mapped s ->arena_pointers s hp0 fp0 sp0 ->ordered_arenas hp0 fp0 sp0 ->good_locals small s ->
has_word s(strlit "p")src ->has_word s(strlit "len")n ->w2n src+w2n n<=w2n hp0 ->
evaluate(rlp_decoder,s)=(Some(panSem.Return rv),t) ->
exists tx,rv=ValWord tx /\located_keys t tx(fun k=>w2n src<=w2n k /\w2n k+20<=w2n src+w2n n).
Proof.
intros M P0 O0 W0 Ps Ls Room E.
destruct(decoder_access_field_cleared s t rv hp0 fp0 sp0 src n M P0 O0 W0 Ps Ls Room E)
as(pre & post & last & tx & hp & fp & sp & Zero & R & Mp & Tx & P & O & Before & Arm & Tail & Mem & arr & cnt & Ar & D & Hi & _ & Kc).
destruct(access_dispatch_word _ _ Arm)as(tag & Tag);exists tx.
assert(K:rv=ValWord tx /\located_keys last tx(fun k=>w2n src<=w2n k /\w2n k+20<=w2n src+w2n n)).
{ destruct(classical_dec(tag=n2w 0))as[->|Nonzero].
- exact(legacy_exit_keys pre post last rv tx hp fp sp _ Mp P O Before Tx Tag (Zero 208(or_introl eq_refl))(Zero 216(or_intror eq_refl)) Arm Tail).
- destruct(arm_index pre post tag Mp Tag Nonzero Arm)as(kk & Id).
exact(typed_exit_keys pre post last rv hp fp sp tx tag arr kk(w2n cnt)(w2n src)(w2n src+w2n n) Mp P O Tx Tag Nonzero Before Ar Id D(Kc kk Id)Hi Arm Tail). }
split;[exact(proj1 K)|exact(same_located_keys _ _ _ _ Mem(proj2 K))].
Qed.
End Qz2dc9.

Module Qz2dca.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Import Qz376.
Import Qz377 Qz379 Qz37b.
Import Qz37c Qz37d.
Import Qz37e Qz19a Qz37f Qzfc Qz382.
Import Qz383 Qz6c Qz69 Qzc16 Qz101f Qz42 Qz1b57 Qz1b58.
Import Qz2dc3 Qz1d2c Qz2dc5 Qz2dc7 Qz231e Qz2dc6 Qze79 Qz2e9 Qzc68 Qzc6a Qzc6b.
Import Qz2dc9 Qz1c2.

(* decode_transaction forwards its (p,len) to decode_transaction_rlp *)
Theorem transaction_decoder_entry {F}(s t:state 64 F) rv src n:
mapped s ->has_word s(strlit "p")src ->has_word s(strlit "len")n ->evaluate(tx_decoder_body,s)=(Some(panSem.Return rv),t) ->
exists(entry finish:state 64 F),evaluate(rlp_decoder,entry)=(Some(panSem.Return rv),finish) /\
mapped entry /\memory_globals entry=memory_globals s /\memory_globals t=memory_globals finish /\
has_word entry(strlit "p")src /\has_word entry(strlit "len")n /\good_locals small entry.
Proof.
intros M Ps Ls Run;destruct(returned_decl _ _ _ _ _ _ _ Run) as (tx0 & u & _ & R & ->).
destruct(returned_decl _ _ _ _ _ _ _ R) as (rc & z & _ & T & ->).
lazymatch type of T with evaluate(_,?st)=_=>set(caller:=st) in * end.
rewrite evaluate_eqn in T;cbn [evaluate_body] in T;rewrite fix_clock_evaluate in T.
rewrite (evaluate_eqn (panLang.Call _ _ _)) in T;cbn [evaluate_body] in T.
destruct(OPT_MMAP _ _) as [vs|] eqn:Args;[|discriminate T].
assert(C:code caller=guest_table) by apply M.
destruct(lookup_code _ _ _) as [[pc [ls rt]]|] eqn:L;[|discriminate T].
destruct(clock caller=?0);[discriminate T|];rewrite fix_clock_evaluate in T.
assert(Fn:FLOOKUP guest_table(strlit "decode_transaction_rlp")=Some([(strlit "p",One);(strlit "len",One)],(rlp_decoder,One))) by (vm_compute;reflexivity).
pose proof L as L';unfold lookup_code in L';rewrite C,Fn in L';destruct(_ && _)%bool in L';[injection L' as <- <- <-|discriminate L'].
pose proof(entry_good_locals small guest_small caller _ _ _ _ _ C L)as(Gl & _).
assert(Av:vs=[ValWord src;ValWord n]).
{ cbn[OPT_MMAP eval]in Args;unfold caller,has_word in *;cbn[set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE in Args;cbn in Args;rewrite Ps,Ls in Args;injection Args as <-;reflexivity. }
subst vs.
destruct(evaluate(rlp_decoder,set_locals _(dec_clock caller))) as [[res|] child] eqn:Call;[destruct res|];try discriminate T.
- destruct(negb _) in T;[discriminate T|];destruct(is_valid_value _ _ _ _) in T;[|discriminate T].
rewrite evaluate_eqn in T;cbn [evaluate_body eval set_kvar set_var set_locals locals] in T;rewrite FLOOKUP_UPDATE in T;destruct(decide(strlit "tx"=strlit "tx"));[|congruence].
destruct(_ <=? _) in T;[injection T as <- <-|discriminate T].
eexists _,child;split;[exact Call|split;[exact M|split;[reflexivity|split;[reflexivity|]]]].
split;[unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|].
split;[unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact Gl].
- destruct(bool_decide _) in T;[destruct(FLOOKUP _ _) in T|];try discriminate T;destruct(_ && _)%bool in T;[|discriminate T].
rewrite(evaluate_eqn (Raise _ _)) in T;cbn [evaluate_body] in T;destruct(FLOOKUP _ _) in T;[|discriminate T];destruct(eval _ _) in T;[|discriminate T];destruct(_ && _)%bool in T;discriminate T.
Qed.

(* the keyed row table of a returning typed decode_transaction over the input (p,len) *)



(* at the transaction iteration's decode_transaction call, with the decoded slice read from the transaction table *)
End Qz2dca.

Module Qz2dcb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1c2 Qz383 Qz3b8 Qz4f9.
Import extra.
Import Qzbbe Qzb63 Qz82c Qz41 Qze7.
Import asm.
Import lemmas.
Import Qz31b Qz2dbc Qz2dba Qzc59 Qz2dbd Qz2dbe Qz44f.

Import Qz2dbf Qz2dbb Qz2db9 Qz2dca Qz2dc9 Qz231e Qz231a Qz174a Qz55 Qz376.
Import Qz1767 Qz1393 Qzc70 Qze50.
Theorem process_decoder_boundary_range {F}(start en:state 64 F)lower tx:
mapped start ->reached Qz1e.entry_call start tx_body en ->lower<=clock en ->
(forall iter,lower<=clock iter ->reached Qz1e.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
has_word en(strlit "tx")tx ->
(exists iter,reached Qz1e.entry_call start tx_iteration iter /\lower<=clock iter /\
forall bo arr pl rows n bs c,prior_withdrawal_catalog iter bo arr pl rows n bs c ->represented_rows en bs(segments_below tx)) /\
located_keys en tx(fun key=>w2n sponge_frontier<=w2n key /\w2n key+20<=w2n tx).
Proof.
intros M R Cut Input Name.
destruct(reached_transaction_caller_edge start en M R)as(u & At & Edge & G & Mem & Dom & I).
destruct(decoder_before_dispatch_binding start u M At)as(iter & ls & rv & last & Site & Path & Enter & Run & Tx & Gu & Mu & _).
assert(Time:lower<=clock iter)by(pose proof(path_clock_bound _ _ _ _ Path);pose proof(child_clock_bound _ _ _ _ Edge);lia).
pose proof(Input iter Time Site)as Bd;pose proof Bd as(arr & n & j & pl & hp & Arr & Id & J & Rows & (old & fp & sp & Ap & O) & H & Fit).
pose proof(proj1 Ap)as Hp;unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
pose proof(path_mapped _ _ _ _ M Site)as Mi.
destruct Enter as(vs & Args & Look & Tick);destruct(iteration_span_arguments iter arr n j pl vs Arr Id J Rows Args)as(src & len & -> & End).
pose proof(bounded_iteration_pointer iter src len Bd Args)as Floor.
assert(Fn:FLOOKUP guest_table(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(tx_decoder_body,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mi)in Look.
destruct(Qz2db9.transaction_input_locals (dec_clock iter) _ _ _ _ _ src len Fn Look)as(Ps & Ls).
destruct(transaction_decoder_entry (set_locals ls(dec_clock iter)) last rv src len Mi Ps Ls Run)
as(rlp & finish & Dec & Mr & MG0 & MG1 & P & L & Good).
assert(A:arena_pointers rlp old fp sp)by(unfold arena_pointers;rewrite(f_equal snd MG0:globals rlp=globals iter);exact Ap).
destruct(rlp_all_keys rlp finish rv old fp sp src len Mr A O Good P L ltac:(lia) Dec)as(out & -> & K).
pose proof(process_call_transaction u en out (proj1(path_mapped _ _ _ _ M At)) Tx Edge)as Etx.
unfold has_word in Name,Etx;rewrite Etx in Name;injection Name as <-.
assert(EndMG:memory_globals en=memory_globals last)by(unfold memory_globals;rewrite G,Mem,Gu,Mu;reflexivity).
destruct(same_located_keys finish en out _ (eq_trans EndMG MG1) K)as(Widths & Keys).
assert(Ar:guest_arenas(set_locals ls(dec_clock iter)))by(exists old,fp,sp;exact(conj Ap O)).
destruct(transaction_recipient_in_input (set_locals ls(dec_clock iter)) last (ValWord out) src len old Mi Ar Ps Ls (proj1 Ap) ltac:(lia) Run)
as(_ & Eq & _);injection Eq as ->.
split.
{ exists iter;split;[exact Site|split;[exact Time|]];intros bo array payload rows count bs c Catalog.
apply(decoder_block_floor iter en bs payload rows count bo array c old Catalog (proj1 Ap)).
- rewrite(proj2(path_mapped _ _ _ _ M R)),(proj2 Mi);reflexivity.
- rewrite(reached_byte_order _ _ _ _ R),(reached_byte_order _ _ _ _ Site);reflexivity.
- intros a Lo Hi;rewrite Mem,Mu.
destruct(decoder_prior_word (set_locals ls(dec_clock iter)) last old fp sp (ValWord old) a Mi Ap O Hi Run)
as(next & _ & _ & _ & Keep);exact Keep. }
split;[exact Widths|intros p count Pn Cn i Bound].
destruct(Keys p count Pn Cn i Bound)as(key & Word & Bnd);exists key;split;[exact Word|split;lia].
Qed.
End Qz2dcb.

Module Qz2dcc.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1c2 Qz383 Qz3b8 Qz4f9.
Import extra.
Import Qzbbe Qzb63 Qz82c Qz41 Qze7.
Import asm.
Import lemmas.
Import Qz31b Qz2dbc Qz2dba Qzc59 Qz2dbd Qz2dbe Qz44f.

Import Qz2dbf Qz2dbb Qz2db9 Qz2dca Qz2dc9 Qz231e Qz231a Qz174a Qz55 Qz376.
Import Qz1767 Qz1393 Qzc70 Qze50.
Import Qz2dcb.
Theorem process_decoder_boundary {F}(start en:state 64 F)lower tx:
mapped start ->reached Qz1e.entry_call start tx_body en ->lower<=clock en ->
(forall iter,lower<=clock iter ->reached Qz1e.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
has_word en(strlit "tx")tx ->
(exists iter,reached Qz1e.entry_call start tx_iteration iter /\lower<=clock iter /\
forall bo arr pl rows n bs c,prior_withdrawal_catalog iter bo arr pl rows n bs c ->represented_rows en bs(segments_below tx)) /\
located_keys en tx(fun key=>w2n sponge_frontier<=w2n key).
Proof.
intros M R Cut Input Name.
destruct(process_decoder_boundary_range start en lower tx M R Cut Input Name)as(Origin & Width & Keys).
split;[exact Origin|split;[exact Width|]];intros p n Pn Cn j Bound.
destruct(Keys p n Pn Cn j Bound)as(key & Word & Low & High);exists key;auto.
Qed.
Theorem process_access_row_keys {F}(start en:state 64 F)lower tx:
mapped start ->reached Qz1e.entry_call start tx_body en ->lower<=clock en ->
(forall iter,lower<=clock iter ->reached Qz1e.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
has_word en(strlit "tx")tx ->located_keys en tx(fun key=>w2n sponge_frontier<=w2n key).
Proof.
intros M R Cut Input Name;exact(proj2(process_decoder_boundary start en lower tx M R Cut Input Name)).
Qed.
End Qz2dcc.

Module Qz2dcd.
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


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz2e9 Qz327.
Local Abbreviation mark:=(binding_name "sender").
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qzce0 Qz8cb Qzd63 Qz10e3 Qz10e0 Qz1393 Qz8c7.
Import Qz1656 Qz1767.
Definition decoded_region (base top b:word 64)(bytes:N):=b=base /\bytes=w2n top-w2n base.
Theorem fresh_decoded_layout {F}(start pre m:state 64 F) lower bs pl rows n bo arr c base tx log buf:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->lower<=clock pre ->
reached Qz1e.entry_call start Qz8c7.fresh_tx_call pre ->
evaluate(Qz8c7.fresh_tx_call,pre)=(None,m) ->
prior_withdrawal_catalog pre bo arr pl rows n bs c ->represented_rows pre bs (segments_below base) ->
88<=w2n base ->(forall hp,heap_ptr_at pre hp ->w2n base+400<=w2n hp) ->
active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
ordinary_mark_layout bs pl rows n bo arr tx log buf(decoded_region base tx)m.
Proof.
intros M B U P Cut At Run C Sep Floor Room Group.
destruct(ordinary_fresh_table_partition start pre m lower bs pl rows n bo arr c M B U P Cut At Run C)as(_ & Part).
pose proof Group as(h & os & fs & Hp & _ & _ & _ & TxEnd & _ & _ & Bl & Tr & _ & G & _).
destruct(Part tx log buf Group h os fs Bl Tr G)as(Old & _ & _);pose proof(Room tx Old)as Fit.
split;[exact Group|split].
- intros hp H b bytes [-> ->];unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-;lia.
- intros hp old fresh H Bl' Tr' G' r I b bytes addr len [-> ->] Seg.
destruct(Part tx log buf Group hp old fresh Bl' Tr' G')as(_ & _ & Bind & Ready & New).
apply in_app_or in I as[I|I];unfold segment_apart.
+ right;exact(Sep tx old Bind Ready r I addr len Seg).
+ left;pose proof(New r I addr len Seg);lia.
Qed.
End Qz2dcd.

Module Qz2dce.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1c2 Qz383 Qz3b8 Qz4f9.
Import Qzc57 Qzc5c Qzc56 Qzc59 Qz1392 Qze3 Qzf Qz32b Qz8b8 Qz54 Qz31b.
Import Qz5d5 Qz1766 Qz1656 Qz164a Qz1615 Qz1767 Qz1614 Qz1393.
Import alignment.
Import Qz1768 Qzd50 Qzd1f Qz3ab Qz2dbf Qz2dbd Qz174a Qz44f.
Import Qz2dc0 Qz1655 Qzb04 Qz1623 Qz4fa Qzbb4 Qz2322.
Import Qz2dc1 Qz2dcc Qz231e Qz1253 Qz1252 Qzbb3.
Import Qz2dcd Qz8c7 Qz15c7 Qzd64 Qz8b7 Qz376.
Section Guarded.
Context {F:Type}(start first:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64).
Local Abbreviation guard:=(guarded_transaction_state first bo arr pl rows n bs ws).
Hypothesis M:mapped start.
Hypothesis B:base_addr start=n2w sourceBase.
Hypothesis U:unpaired_releases_from Qz1e.entry_call start lower.
Hypothesis P:saved_pair_words Qz1e.entry_call start lower.
Hypothesis Seed:forall init,reached Qz1e.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init.
Hypothesis Body:forall u v rv,reached Qz1e.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guard u ->guard v.


Theorem guarded_fresh_decoded en m decoded ts log buf:
(forall iter,lower<=clock iter ->reached Qz1e.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
reached Qz1e.entry_call start tx_body en ->lower<=clock en ->has_word en(strlit "tx")decoded ->
evaluate(Qz8c7.fresh_tx_call,en)=(None,m) ->
active_block_transaction_tables m bs pl rows n bo arr ts log(BuilderKeyBuffer buf) ->
ordinary_mark_layout bs pl rows n bo arr ts log buf(decoded_region decoded ts)m.
Proof.
intros Input At Cut Name Fresh Group.
destruct(guarded_decoder_origin start first lower bo arr pl rows n bs ws M B U P Seed Body en At Cut Input)
as(obj & key & End & (Tx & Cell & K & Floor & h & fp & sp & Ap & Ord & Room) & _).
unfold has_word in Name,Tx;rewrite Name in Tx;injection Tx as <-.
destruct(process_decoder_boundary start en lower decoded M At Cut Input Name)as((it & Seen & Time & Blocks) & _).
destruct(guarded_iteration start first lower bo arr pl rows n bs ws M B U P Seed Body it Seen Time)as(_ & [_ Catalog] & _).
destruct(guarded_transaction_entry start first lower bo arr pl rows n bs ws en M B U P Seed Body At Cut)as(_ & [_ Current] & _).
assert(Site:reached Qz1e.entry_call start Qz8c7.fresh_tx_call en)
by(eapply reached_child;[exact At|apply seq_left_run]).
apply(fresh_decoded_layout start en m lower bs pl rows n bo arr ws decoded ts log buf M B U P Cut Site Fresh (Current ws eq_refl)
(Blocks bo arr pl rows n bs ws (Catalog ws eq_refl))).
- change (2701132496<=w2n decoded) in Floor;lia.
- intros hp H;unfold heap_ptr_at in H;rewrite(proj1 Ap)in H;injection H as <-;exact Room.
- exact Group.
Qed.
End Guarded.
End Qz2dce.

Module Qz2dcf.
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


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz2e9 Qz327.
Local Abbreviation mark:=(binding_name "sender").
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qzce0 Qz8cb Qzd63 Qz10e3 Qz10e0 Qz1393 Qz8c7.
Import Qz1656 Qz1de3.
Lemma active_gap_block_rows {F}(s:state 64 F)bs pl rows n bo arr tx log builder:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
active_receipt_gap s bs pl rows n bo arr tx log builder ->block_receipt_rows s bs bo arr.
Proof.
intros(top & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & ND & Gr & Range) Sep h items Bind Ready.
assert(Eq:items=old).
{ apply(bound_instance_list_unique s h top bs _ items old Bind Bl Ready).
intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl I)))). }
subst items;intros item I b len Seg;exact(Sep top old fresh Bl Tr Gr item(in_or_app _ _ _ (or_introl I)) b len Seg).
Qed.
Definition include_receipt (extra:word 64->N->Prop) (bo arr b:word 64)(len:N):=
extra b len \/ (b=bo /\len=receipt_region_size bo arr).
Lemma include_receipt_layout {F}(s:state 64 F)bs pl rows n bo arr tx log buf extra:
ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
w2n bo<=w2n arr ->active_receipt_gap s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
ordinary_mark_layout bs pl rows n bo arr tx log buf (include_receipt extra bo arr) s.
Proof.
intros(G & Bounds & Apart) Order Gap.
destruct(receipt_gap_layout s bs pl rows n bo arr tx log buf G Order Gap)as(_ & Fits & Sep).
split;[exact G|split].
- intros h H b len [I|I];[exact(Bounds h H b len I)|exact(Fits h H b len I)].
- intros h old fresh H Bl Tr Gr item I b len c k [Q|Q] Seg;
[exact(Apart h old fresh H Bl Tr Gr item I b len c k Q Seg)|exact(Sep h old fresh H Bl Tr Gr item I b len c k Q Seg)].
Qed.
End Qz2dcf.

Module Qz2dd0.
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


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz2e9 Qz327.
Local Abbreviation mark:=(binding_name "sender").
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Local Abbreviation price := (binding_name "price").

Import Qz1de5 Qz2dce Qz2dcd Qz1768 Qz1656 Qz8c7 Qz174a Qz1c2 Qz383 Qzc57 Qz1393 Qzd68.
Definition decoded_account_regions bs pl rows n bo arr ts log buf decoded b len :=
high_account_regions bs pl rows n bo arr ts log buf b len \/decoded_region decoded ts b len.

Lemma decoded_account_layout {F}(s:state 64 F)bs pl rows n bo arr ts log buf decoded:
ordinary_mark_layout bs pl rows n bo arr ts log buf(decoded_region decoded ts)s ->
ordinary_mark_layout bs pl rows n bo arr ts log buf(decoded_account_regions bs pl rows n bo arr ts log buf decoded)s.
Proof.
intros(G & Range & Sep).
destruct(high_account_layout s bs pl rows n bo arr ts log buf G)as(_ & RangeH & SepH).
split;[exact G|split].
- intros h H b len [I|I];[exact(RangeH h H b len I)|exact(Range h H b len I)].
- intros h os fs H Bl Tr Gr item I b len x k [A|A];
[exact(SepH h os fs H Bl Tr Gr item I b len x k A)|exact(Sep h os fs H Bl Tr Gr item I b len x k A)].
Qed.

Import Qz2d90 Qz1de1 Qzfda Qz17c Qzd54 Qz6ad Qzce0 Qz2dc0 Qz2dbd.
Import Qz1dc1.
Import Qz2dcf.
Definition receipt_decoded_regions bs pl rows n bo arr ts log buf decoded :=
include_receipt(decoded_account_regions bs pl rows n bo arr ts log buf decoded)bo arr.
End Qz2dd0.

Module Qz2dd1.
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


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz327.
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Import Qz1dea Qz1df4 Qz1ddf Qz4f5 Qzc7c Qz1454 Qz1010 Qz121e Qz64f Qz64e Qz105f Qzef Qz1c6 Qz1c3.
Import Qz1df5 Qz1de4 Qz784 Qze7.
Import Qz1df6 Qz1099.
Import Qz1df9 Qz2325 Qz1de1.
Import Qz2d8a Qz2db3 Qz2dd0 Qz2dcd Qz2d83.
Import Qz2dcf Qz1620.
Theorem price_environment_region input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf c dir floor key decoded storage:
let reg:=sender_regions(receipt_decoded_regions bs pl rows n bo arr ts log buf decoded)key in
let small:=sender_regions(high_account_regions bs pl rows n bo arr ts log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start output_init out ->reached output_init out admission_binding p ->
caller_path environment_mark environment_allocation e admission_binding p ->lower<=clock e ->
FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals p)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=w2n decoded ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n ts ->
w2n c+8<=w2n bs ->w2n buf+64<=w2n ts ->w2n bs+80<=w2n key ->has_word p(strlit "sender")key ->
query_owned reg key ->ordinary_mark_layout bs pl rows n bo arr ts log buf reg p ->
query_owned small key ->ordinary_mark_layout bs pl rows n bo arr ts log buf small p ->
withdrawal_scan_catalog p bs pl rows n bo arr ts log buf c dir floor ->
w2n ts+72<=w2n storage ->storage_root_cells ts storage p ->
ordinary_mark_layout bs pl rows n bo arr ts log buf reg e /\
forall b len a,reg b len ->contained_word b len a ->w2n bo<=w2n a ->
w2n(block_key_address bs)+52<=w2n a ->memory e a=memory p a.
Proof.
intros reg small D start U P Out Site Path Cut Bo J SB Bs Arr Dec Code Fl Ts Low Buf Fit Sender Q L Qs Ls C Order Empty.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(High:forall b len,reg b len ->w2n bs<=w2n b)by(intros b len [[[[_ H]|[-> _]]|[-> _]]|[-> _]];lia).
assert(Own:w2n bs<=w2n(block_key_address bs) ->reg(block_key_address bs)64).
{ intro H;left;left;left;split;[apply Qzdef.active_key_region|exact H]. }
destruct(price_check_path input ctxt s0 k out p e lower D Out Site Path Cut)
as(bound & en & z & rv & Edge & Tail & Visit & Run & Time & InFrame & OutFrame & Name & BoundName).
assert(Se:has_word en(strlit "sender")key)by(unfold has_word;rewrite Name;exact Sender).
assert(Le:ordinary_mark_layout bs pl rows n bo arr ts log buf reg en)
by(change(ordinary_mark_layout bs pl rows n bo arr ts log buf reg(state_frame en));rewrite InFrame;exact L).
assert(Lse:ordinary_mark_layout bs pl rows n bo arr ts log buf small en)
by(change(ordinary_mark_layout bs pl rows n bo arr ts log buf small(state_frame en));rewrite InFrame;exact Ls).
pose proof(withdrawal_scan_catalog_frame p en _ _ _ _ _ _ _ _ _ _ _ _ InFrame C)as Ce.
destruct(returning_check_regions input ctxt s0 k out en z lower key rv bs pl rows n bo arr ts log buf c dir floor reg D U P Out Visit Run Time Se SB
ltac:(lia) Low Buf Code Ts High Own Q Le Ce)as(Lz & Cz & CheckWords).
assert(Ee:storage_root_cells ts storage en)by(change(storage_root_cells ts storage(state_frame en));rewrite InFrame;exact Empty).
destruct(ordinary_check_storage input ctxt s0 k out en z lower bs pl rows n bo arr ts log buf c dir floor key storage rv D U P Out Visit Run Time SB
ltac:(lia) Code Fl Ts Buf Low Fit Qs Se Lse Ce Order Ee)as(_ & _ & Ez).
assert(Lb:ordinary_mark_layout bs pl rows n bo arr ts log buf reg bound)
by(change(ordinary_mark_layout bs pl rows n bo arr ts log buf reg(state_frame bound));rewrite OutFrame;exact Lz).
assert(Eb:storage_root_cells ts storage bound)by(change(storage_root_cells ts storage(state_frame bound));rewrite OutFrame;exact Ez).
pose proof(withdrawal_scan_catalog_frame z bound _ _ _ _ _ _ _ _ _ _ _ _ OutFrame Cz)as Cb.
pose proof(reached_child _ _ _ _ _ _ Site Edge)as Rb.
assert(Sb:has_word bound(strlit "sender")key)by(unfold has_word;rewrite BoundName;exact Sender).
destruct(second_account_regions input ctxt s0 k out bound e lower key D U P Out Rb Tail Cut Sb)
as(q & Seen & End & Sq & Second).
destruct(Second bs pl rows n bo arr ts log buf c dir floor reg SB ltac:(lia) Low Buf ltac:(lia) High Q Lb Cb)as(Lq & Cq & LookupWords & Saved).
pose proof(reached_trans _ _ _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root admission_binding p) Edge) Seen)as Rq.
destruct(price_journal_and_key start p lower bo M (declaration_base _ _ _ D) U P (reached_trans _ _ _ _ _ _ Out Site)
ltac:(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia) Bo)as(sk & log0 & _ & _ & Names).
destruct(Names _ _ (reached_root admission_binding p))as(J0 & _);rewrite J in J0;injection J0 as <-.
destruct(ordinary_edits_preserve_region input ctxt s0 k out p q e lower bs pl rows n bo arr ts log buf c dir floor key storage reg
D U P Out Site Rq End Cut Bo (proj1(Names _ _ Rq)) SB ltac:(lia) Arr Fl Ts Low Buf ltac:(lia) Fit Q Sq Order High
(conj Lq(conj Cq(Saved storage ltac:(lia) Order Eb))))as((LeNd & _ & _) & EditWords).
split;[exact LeNd|].
intros b len a R A Lo Hi.
rewrite(EditWords _ _ a R A ltac:(lia)),(LookupWords _ _ a R A).
change(memory(state_frame bound)a=memory p a);rewrite OutFrame;change(memory z a=memory p a).
rewrite(CheckWords _ _ a R A ltac:(lia) ltac:(lia));exact(f_equal(fun st=>memory st a)InFrame).
Qed.
End Qz2dd1.

Module Qz2dd2.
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
Import Qz1e Qz81 Qz13a3 Qze3 Qz1 Qz173 Qz1014 Qzb04 Qz161d Qz1623 Qze0 Qz3b8 Qz4fa Qz1253 Qzbb4 Qz2316 Qzd2a Qz44f Qz31b Qz5d5 Qz63 Qzc6a Qz231a Qz231e Qz41 Qz18 Qz5 Qz3 Qz450 Qzd4 Qz37e Qz23 Qz2ac Qz159 Qz4a Qzbb5 Qzbb3.
Open Scope N_scope.
Local Opaque guestAst guest_table.


(* The row addresses come from the decoder. Keep their original heap ceiling
   even when transaction setup advances the heap pointer. *)
Definition decoded_key_band {F}(s:state 64 F) (tx top:word 64) :=
w2n tx+400<=w2n top /\
forall p n,gas_cell s tx 208=panSem.Word p ->gas_cell s tx 216=panSem.Word n ->
forall j,j<w2n n ->w2n(indexed_word p(n2w j)24)+8<=w2n top.

Lemma entry_key_band {F}(s:state 64 F) tx top P :
heap_ptr_at s top ->w2n tx+400<=w2n top ->located_keys s tx P ->decoded_key_band s tx top.
Proof.
intros Hp Fit (L & _);split;[exact Fit|].
intros p n B C j J;destruct(row_key_cell_bounds s tx p n j L B C J)as(h & fp & sp & (H & _) & _ & _ & End).
unfold heap_ptr_at in Hp;rewrite Hp in H;injection H as <-;exact End.
Qed.

Lemma key_band_headers {F}(s t:state 64 F) tx top :
decoded_key_band s tx top ->
(forall d,d=208 \/ d=216 ->gas_cell t tx d=gas_cell s tx d) ->decoded_key_band t tx top.
Proof.
intros(Fit & Bound) Same;split;[exact Fit|].
intros p n B C;rewrite(Same 208 (or_introl eq_refl))in B;rewrite(Same 216 (or_intror eq_refl))in C;exact(Bound p n B C).
Qed.
End Qz2dd2.

Module Qz2dd3.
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
Import Qz1e Qz81 Qz13a3 Qze3 Qz1 Qz173 Qz1014 Qzb04 Qz161d Qz1623 Qze0 Qz3b8 Qz4fa Qz1253 Qzbb4 Qz2316 Qzd2a Qz44f Qz31b Qz5d5 Qz63 Qzc6a Qz231a Qz231e Qz41 Qz18 Qz5 Qz3 Qz450 Qzd4 Qz37e Qz23 Qz2ac Qz159 Qz4a Qzbb5 Qzbb3.
Open Scope N_scope.
Local Opaque guestAst guest_table.



Import Qz2dd2 Qz37c Qz375 Qz36f.
Lemma relocated_decoder_keys {F}(s t:state 64 F) decoded top next fp sp P:
located_keys s decoded P ->heap_ptr_at s top ->arena_pointers t next fp sp ->ordered_arenas next fp sp ->
w2n top<=w2n next ->(forall a,w2n decoded<=w2n a ->w2n a+8<=w2n top ->memory t a=memory s a) ->
located_keys t decoded P /\decoded_key_band t decoded top.
Proof.
intros(L & Keys) Hp At Ord Grow Words.
pose proof L as(p & n & widths & B & Count & Len & Sum & Stored & (h & f & st & Ap & _ & Fit & Bound) & Above).
unfold heap_ptr_at in Hp;rewrite(proj1 Ap)in Hp;injection Hp as <-.
assert(Header:forall d,d<=216 ->gas_cell t decoded d=gas_cell s decoded d).
{ intros d H;apply Words;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
assert(Width:forall j,j<w2n n ->memory t(row_field p(n2w j))=memory s(row_field p(n2w j))).
{ intros j J;assert(N:w2n(n2w j:word 64)<w2n n)by(rewrite w2n_n2w,N.mod_small;[exact J|pose proof(w2n_lt n);lia]).
apply Words;[specialize(Above _ N);lia|exact(Bound _ N)]. }
split;[split|].
- exists p,n,widths;split;[rewrite Header by lia;exact B|split;[rewrite Header by lia;exact Count|]].
split;[exact Len|split;[exact Sum|split]].
+ eapply transport_widths;[exact Stored|intros j J;apply Width;lia].
+ split;[|exact Above];exists next,fp,sp;split;[exact At|split;[exact Ord|split;[lia|intros j J;specialize(Bound j J);lia]]].
- intros q count Q N j J;rewrite Header in Q,N by lia.
destruct(Keys q count Q N j J)as(key & Cell & K);exists key;split;[|exact K].
destruct(row_key_cell_bounds s decoded q count j L Q N J)as(h' & _ & _ & (H & _) & _ & Lo & Hi).
rewrite(proj1 Ap)in H;injection H as <-;rewrite Words by lia;exact Cell.
- apply(key_band_headers s t decoded h (entry_key_band s decoded h P (proj1 Ap) Fit (conj L Keys))).
intros d [->| ->];apply Header;lia.
Qed.
End Qz2dd3.

Module Qz2dd4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4f Qz67 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Local Opaque evaluate.
Import Qz365 Qz8f Qz175.
Import Ast.
Import Qzd0 Qzdf Qz393.
Import lemmas.
Import Qz42.
Import alist.
Import panProps.
Import Qz64 Qz35d Qz364 Qz51 Qz65 Qz2.
Import asm.
Import Qz394 Qz8c Qz50 Qzde Qz9d.
Import Qz395 Qz396.
Import Qz82 Qz1c Qz7 Qz7b Qz26 Qz1c5 Qz38b Qz55 Qz30a.
Import Qz68 Qz4a.
Import Qzc3 Qz399 Qz79 Qz398.
Import Parameters.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Local Opaque guest_table.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Local Opaque guest_table.
Import Qz3a4 ProtectedGlobal Qz3a5 Qz35c.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz318 Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz2f2 Qz319.
Import Qze3 Qz455 Qz456 Qz458 Qz459 Qz313 Qz2f4 Qz2dc Qz2e0 Qz2ef Qz2df Qz17c.
Import Qz45a Qz45b Qz45f Qz45c Qz31b Qz454.
Import Qze1 Qz1b3 Qz1b4.
Import Qz5d7 Qz5d5 Qz32d Qz330.
Import Qz5f7 Qz6f8 Qz8ad Qz173.
Import Qz159 Qz1c3 Qzc5b Qz1c2 Qzc5e Qz2ac Qz3b8 Qz4f9 Qzc5a Qz50 Qz51 Qz1 Qz8c Qz2b5 Qzd4 Qze7 Qz9f.
Import Qzc5f.
Import Qz13a3 Qz38a.
Import Qz784.
Local Example transaction_environment_observer:
forallb(excluded_entry environment_mark arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem environment_allocation_arenas {F}(start e:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->reached Qz1e.entry_call start environment_allocation e ->
lower<=clock e ->guest_arenas e.
Proof.
intros M B U P At Cut.
refine(paired_source_arena environment_mark start e environment_allocation lower transaction_environment_observer env_init_exclusion
eq_refl eq_refl _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End Qz2dd4.

Module Qz2dd5.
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


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz327.
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Import Qz1dea Qz1df4 Qz1ddf Qz4f5 Qzc7c Qz1454 Qz1010 Qz121e Qz64f Qz64e Qz105f Qzef Qz1c6 Qz1c3.
Import Qz1df5 Qz1de4 Qz784 Qze7.
Import Qz1df6 Qz1099.
Import Qz1df9 Qz2325 Qz1de1.
Import Qz2d8a Qz2db3 Qz2dd0 Qz2dcd Qz2d83.
Import Qz2dd1 Qz2dc0 Qz2dbd Qz1768 Qz1c2 Qz383 Qzc57 Qz174a Qz8c7 Qz1e06 Qz8f Qz2d7a Qzfda Qz32a Qz318 Qz1197 Qz876.
Import Qz2dd3 Qz2dd4 Qz2dcc Qz231e Qz2dd2.

Local Example environment_path_slots:
first_before(binding_name "price")environment_mark(transaction_after_fresh false)=Some admission_binding /\
spine_slot environment_mark(strlit "tx")(transaction_after_fresh false)=true.
Proof. vm_compute;split;reflexivity. Qed.

Import Qz1dc1 Qz2dcf Qz1620 Qz1656 Qz1de3 Qz1621 Qz15e6.
Import Qz10e4.
Definition environment_receipt_gap {F}(s:state 64 F)bs pl rows n bo arr:=
forall tx log buf,active_block_transaction_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap s bs pl rows n bo arr tx log(BuilderKeyBuffer buf).

Lemma environment_receipt_gap_intro {F}(s:state 64 F)bs pl rows n bo arr tx log buf:
active_block_transaction_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
environment_receipt_gap s bs pl rows n bo arr.
Proof.
intros (h & old & fresh & _ & _ & _ & _ & _ & _ & Ts & Bl & Tr & _ & Gr & _) Gap
tx' log' buf' (h' & os & fs & _ & _ & _ & _ & _ & _ & Ts' & _) top xs ys B T G.
rewrite Ts in Ts';injection Ts' as <-.
destruct(record_groups_agree s h top bs tx _ _ old fresh xs ys _ _ Bl Tr Gr B T G)as(<- & <-).
exact(Gap h old fresh Bl Tr Gr).
Qed.
End Qz2dd5.

Module Qz2dd6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Import Qz1c2 Qz383 Qz3b8 Qz4f9.
Import Qzc57 Qzc5c Qzc56 Qzc59 Qz1392 Qze3 Qzf Qz32b Qz8b8 Qz54 Qz31b.
Import Qz5d5 Qz1766 Qz1656 Qz164a Qz1615 Qz1767 Qz1614 Qz1393.
Import Qz784 Qz19bd Qz19d2 Qz19c0 Qze1 Qz19bf Qz19cd Qz2e9 Qz31e Qz19be Qz161e Qz1dca Qz479 Qz4f5 Qze0 Qz1197 Qz1623 Qz19ce Qze50 Qz10ff Qzfc.
Import alignment.
Import Qz1dcb Qz4a.
Import Qz1010 Qzc14 Qz3ac Qz333 Qz5bf Qz318 Qz74 Qz170 Qz4f Qz67 Qz2ef Qzded Qz770 Qz479 Qz615 Qz60c Qz17c Qz1068 Qz10cb Qz378 Qz414 Qz416 Qz697 Qz41a Qz19cb Qzfd Qz9d Qz44f Qz7.
Import Qz19cc Qz1dcc Qz1643 Qz1393.
Import Qz1dcf Qz1dcd Qz1dce Qz55 Qze50 Qz19bf Qz1623 Qz19bd Qz1dca.
Import Qz4f5 Qzfc Qz161e Qz19be Qz19c0 Qz19ce Qz19cd Qz2e9 Qze0 Qz600 Qz3ad Qz784.
Import finite_map alist.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Import asm.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz8f Qz158 Qz50e Qz5b2 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz50c Qz50f Qz514 Qz184.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Import Qz5bc Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781 Qz782 Qz1010 Qz5f3 Qz101c Qz1011 Qz1019 Qz32a Qz18b6 Qz19cc Qz19c0 Qz1197 Qz15e8 Qz161b Qzfe5 Qz42 Qz150.
Import Qz13a3 Qzf7 Qz19cd Qz161e Qz1e Qz1393 Qz600 Qz159 Qz144e Qzc5b Qz19ce Qz479.
Import Qz1dc8 Qz1dcb Qz1dcc Qz1dcd Qz1dce Qz19d2 Qz784.
Import Qz1643 Qz1626 Qz1615 Qz19bd Qz19bf Qz1623 Qze50.
Import extra.
Import Qz1e Qz81 Qz318 Qz44a Qz18 Qz608 Qz453 Qz44d Qz44b Qz1253 Qz1014 Qz1254 Qz3b8 Qz4f9 Qz1 Qz5 Qz3 Qz67 Qz4f Qz2ef Qz8f Qz2ac.
Import Qz7 Qz624 Qz625 Qz927 Qz1c3 Qzfdf Qz3ab Qz7c1 Qz31e Qz3ae Qz3ac Qz2db Qz23 Qz450 Qze1 Qze3 Qz55 Qz382 Qz31b.
Import Qz13a3 Qz1256 Qz44f Qz41a Qz44e.
Import Qz784 Qz1dd0 Qz1dd7 Qz1dd6 Qz19d2 Qz159 Qz670 Qz1dd9 Qz15e7 Qz1615 Qze50 Qzf7 Qz19ce Qz161e Qz161d Qze0 Qzfc Qz150 Qz1744 Qz63 Qz5d5.
Import Qz15c7 Qz15e6 Qz1df1 Qz1df2 Qz1def Qzad2 Qzb04 Qz1dec Qz1df9 Qz17c Qz1623.
Import Qz173 Qz1dfb Qz1dfe Qz6fb Qz1dfc Qz19be Qz19bf Qz5a4 Qz6a4 Qz148f Qz4a.
Import Qz1ddb Qz1dcd Qz1dcf Qz1dcc Qz1dcb Qz1e05 Qz1e07 Qz1010 Qz77d Qz101e Qzc14 Qze79 Qz50 Qz1d2c.

(* the al_addrs slots are older words from the al_keys binding to msg_new: the suffix stores only te+96..te+192, and its memcpy/keccak/allocator writes land above the heap at al_keys *)
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Definition listed_cut:=Eval vm_compute in before_mark mark_msg after_listed_rows.
Definition listed_sites:=Eval vm_compute in spine_sites prefix_leaf mark_msg listed_cut.
Definition word_local(x:varname):bool:=existsb(fun n=>bool_decide(n=x))(map strlit ["al_addrs";"nal";"al_keys";"nkeys";"index";"txh"]).
Definition is_one(sh:shape):bool:=match sh with One=>true|_=>false end.
Definition pair_head(sh:shape):bool:=match sh with Comb(One::One::_)=>true|_=>false end.
Definition store_good(x:varname)(sh:shape):bool:=(negb(word_local x) || is_one sh) && (negb(bool_decide(x=strlit "intrinsic")) || pair_head sh).
Example guest_store_good:forallb(function_good store_good)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition value_one(v:exp 64):bool:=match v with
|Var Local x=>word_local x
|Op _ _ |panLang.Const _=>true
|panLang.Load One _=>true
|RField i(Var Local x)=>bool_decide(x=strlit "intrinsic") &&(i<?2)
|_=>false end.
Definition te_store(q:prog 64):=match q with
|panLang.Store(Op asm.Add[Var Local k;panLang.Const c])v=>bool_decide(k=strlit "te") &&(w2n c<?193) &&value_one v
|_=>false end.
Example listed_checks:
forallb(piece_ok prefix_leaf(fun f=>prefix_reader f || environment_writer f))(spine_pieces mark_msg listed_cut)=true /\
forallb(fun q=>negb(residual_leaf q) || te_store q)listed_sites=true /\
forallb site_shape listed_sites=true /\
excludes_site no_mark call_clean listed_cut=true /\fw [] listed_cut=true /\output_tail_floor_check listed_cut=true /\
excludes_site no_mark clean listed_cut=true /\
forallb(excluded_entry te_store clean)(functions guestAst)=true /\
forallb(fun k=>forallb(Qz17c.entry_ok k sponge_allow)(functions guestAst) &&
keeps_key k sponge_allow listed_cut)(map strlit ["keccak_st";"keccak_pad"])=true /\
keeps_local(strlit "te")listed_cut && nobind(strlit "te")listed_cut=true /\
filter memcpy_site listed_sites=[copy_site false;copy_site true] /\
first_mark mark_msg after_listed_rows=Some msg_node /\
forallb tracked_allocator_site listed_sites=true /\decls_good store_good listed_cut=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example listed_binding:exists args,listed_cut=DecCall(strlit "al_keys")One(strlit "alloc")args cut_key_tail.
Proof. eexists;vm_compute;reflexivity. Qed.

Lemma one_val(v:panSem.v 64):is_one(shape_of v)=true ->exists w,v=Val w.
Proof. destruct v;cbn;[eauto|discriminate|discriminate]. Qed.

Lemma pair_head_vals(vs:list(panSem.v 64)):pair_head(shape_of(RStruct vs))=true ->exists w0 w1 rest,vs=Val w0::Val w1::rest.
Proof.
destruct vs as[|v0[|v1 rest]];cbn;try discriminate.
- destruct v0;cbn;discriminate.
- destruct v0,v1;cbn;try discriminate;eauto.
Qed.

Lemma value_one_len {F}(u:state 64 F) v val:good_locals store_good u ->value_one v=true ->eval u v=Some val ->list.LENGTH(flatten val)<=1.
Proof.
intros G Vo E.
destruct v as[w|k x|es|i e|nm fl|fld e|sh ad|ad|ad|op es|op es|cmp e1 e2|sh e1 e2| | |];cbn[value_one]in Vo;try discriminate Vo.
- cbn[eval]in E;injection E as <-;cbn;lia.
- destruct k;[|discriminate Vo].
cbn[eval]in E;pose proof(G _ _ E)as Gx;unfold store_good in Gx;rewrite Vo in Gx;cbn[negb orb andb]in Gx.
apply andb_true_iff in Gx as(One & _);destruct(one_val _ One)as(w & ->);cbn;lia.
- destruct e as[w|k y|es|j e'|nm fl|fld e'|sh' ad|ad|ad|op es|op es|cmp e1 e2|sh' e1 e2| | |];try discriminate Vo.
destruct k;[|discriminate Vo].
apply andb_true_iff in Vo as(Nm & Lt);apply bool_decide_spec in Nm;subst y;apply N.ltb_lt in Lt.
cbn[eval]in E;destruct(FLOOKUP(locals u)(strlit "intrinsic"))as[val0|]eqn:L;[|discriminate E].
pose proof(G _ _ L)as Gx;unfold store_good in Gx;rewrite(proj2(bool_decide_spec _)eq_refl)in Gx.
apply andb_true_iff in Gx as(_ & Ph);cbn[negb orb]in Ph.
destruct val0 as[w|vs|nm fl];try discriminate E.
destruct(pair_head_vals vs Ph)as(w0 & w1 & rest & ->).
destruct(_ <? _)%N in E;[|discriminate E];injection E as <-.
assert(I:i=0 \/i=1)by lia;destruct I as[->| ->];cbn;lia.
- destruct sh;try discriminate Vo;cbn[eval]in E.
destruct(is_wf_shape _ _);[|discriminate E];destruct(eval u ad)as[vv|];[|discriminate E];destruct vv as[wl| |];try discriminate E;destruct wl;try discriminate E.
unfold mem_load in E;cbn[mem_load_f]in E;destruct(classical_dec _);[injection E as <-;cbn;lia|discriminate E].
- cbn[eval]in E;destruct(extra.OPT_MMAP _ _);[|discriminate E];match type of E with context[if ?c then _ else _]=>destruct c end;[|discriminate E].
destruct(wordLang.word_op _ _);cbn in E;[injection E as <-;cbn;lia|discriminate E].
Qed.

Lemma te_store_shape q:te_store q=true ->exists c v,q=panLang.Store(Op asm.Add[Var Local(strlit "te");panLang.Const c])v /\w2n c<193 /\value_one v=true.
Proof.
intros T;unfold te_store in T.
repeat match type of T with context[match ?z with _=>_ end]=>destruct z;try discriminate T end.
repeat rewrite andb_true_iff in T;destruct T as((Nm & Lt) & Vo).
apply bool_decide_spec in Nm;subst;apply N.ltb_lt in Lt;eexists _,_;split;[reflexivity|auto].
Qed.

Import Qz1d7a.
Section Slots.
Context {F:Type}(t:state 64 F)(h te0 st pad x:word 64).
Hypothesis Mt:mapped t.
Hypothesis Ht:heap_ptr_at t h.
Hypothesis Lt:w2n h<=w2n heap_limit.
Hypothesis Layout:keccak_scratch_layout t st pad sponge_frontier.
Hypothesis Te:has_word t(strlit "te")te0.
Hypothesis Above:w2n sponge_frontier<=w2n x.
Hypothesis TeBelow:w2n te0+200<=w2n x.
Hypothesis Below:w2n x+8<=w2n h.
Hypothesis Good:good_locals store_good t.
Local Abbreviation body:=listed_cut.
Local Abbreviation P:=(fun u:state 64 F=>memory u x=memory t x).

Lemma slot_same(u v:state 64 F):memory_globals v=memory_globals u ->P u ->P v.
Proof. clear TeBelow. intros E;cbv beta;rewrite(f_equal fst E:memory v=memory u);auto. Qed.

Lemma listed_call_in_root q u:reached body t q u ->call_mark q=true ->lreach body t q u.
Proof. clear TeBelow.
destruct listed_checks as(_ & _ & _ & Root & _).
intros R Mk;destruct(activation_split _ _ _ _ R)as[Lr|(p & s & f & args & b & ls & rt & Rp & Here & Enter & Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark call_clean p=true).
{ clear -Rp Mt Root;induction Rp;[exact Root|].
exact(exclusion_step no_mark call_clean call_clean_calls _ _ _ _(path_code _ _(proj1 Mt)_ _ Rp)H IHRp). }
assert(Cl:call_clean f=true).
{ destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[excludes_site no_mark negb andb]in Cp;
try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst [[tag [k hh]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(path_code _ _(proj1 Mt)_ _ Rp)as Cs.
pose proof(excluded_body call_mark call_clean call_clean_marks s f args b ls rt Cs Enter Cl)as Eb.
pose proof(excluded_reach call_mark call_clean call_clean_marks b(set_locals ls(dec_clock s))_ _ Cs Eb(lreach_reached _ _ _ _ Lb))as Mk'.
congruence.
Qed.

Lemma listed_dest_fresh q f args u y:reached body t q u ->calls_here q f args ->dest_base f args=Some y ->memb y call_names=true ->
exists p,FLOOKUP(locals u)y=Some(ValWord p) /\w2n h<=w2n p<=w2n heap_limit.
Proof. clear TeBelow.
destruct listed_checks as(_ & _ & _ & _ & Fw & Fl & _).
intros R Here Db My.
assert(Mk:call_mark q=true)by(destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[call_mark];rewrite Db;exact My).
pose proof(listed_call_in_root q u R Mk)as Lr.
assert(HA:forall z sh f args tl(s:state 64 F),lreach body t(DecCall z sh f args tl)s ->tracked_alloc f=true ->
exists hp,heap_ptr_at s hp /\w2n h<=w2n hp<=w2n heap_limit).
{ intros z sh f0 args0 tl s Ls Tf.
destruct(observed_output_floor tracked_observer body t s(DecCall z sh f0 args0 tl)(w2n h)tracked_observer_checked(proj1 Mt)
Fl ltac:(exists h;split;[exact Ht|split;[lia|exact Lt]])(lreach_reached _ _ _ _ Ls)Tf)as(hp & Hp & Span).
exists hp;split;[exact Hp|exact Span]. }
destruct(writer_sound body t(w2n h)(proj1 Mt)HA [] q u Fw(fun z I=>match I with end)Lr)as(env & Fq & Ok).
assert(D:dest_ok env f args=true).
{ destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[fw]in Fq;apply andb_true_iff in Fq;tauto. }
unfold dest_ok in D;rewrite Db,My in D;cbn[negb orb]in D.
unfold memb in D;apply existsb_exists in D as(k & In & E);apply bool_decide_spec in E;subst k.
exact(Ok y In).
Qed.

Lemma listed_sponge q u:reached body t q u ->keccak_scratch_layout u st pad sponge_frontier.
Proof. clear TeBelow.
destruct listed_checks as(_ & _ & _ & _ & _ & _ & _ & _ & K & _).
intros At;cbn[map forallb]in K;repeat rewrite Bool.andb_true_iff in K.
destruct K as((Cs & Bs) & (Cp & Bp) & _).
destruct(reached_keeps_key _ _ Cs body t q u(proj1 Mt)Bs At)as(_ & Gs).
destruct(reached_keeps_key _ _ Cp body t q u(proj1 Mt)Bp At)as(_ & Gp).
destruct Layout as(Ks & Kp & Rest);split;[rewrite Gs;exact Ks|split;[rewrite Gp;exact Kp|exact Rest]].
Qed.

(* the memcpy destinations into al_keys, which is the allocation at t *)
Lemma listed_copy_cursor u high:reached body t(copy_site high)u ->
exists keys k,has_word u(strlit "al_keys")keys /\has_word u(strlit "k")(n2w k) /\key_cursor_room keys k.
Proof. clear TeBelow.
intros At.
assert(Mark:call_mark(copy_site high)=true)by(destruct high;reflexivity).
pose proof(listed_call_in_root _ u At Mark)as Lex.
destruct listed_binding as(args & B).
rewrite B in Lex.
destruct(lreach_deccall _ _ _ _ _ _ _ _ Lex)as[(Bad & _)|(pc & ls & rt & val & last & Enter & Run & _ & Tail)];[destruct high;discriminate Bad|].
pose proof(tracked_return t last(strlit "alloc")args pc ls rt val h(proj1 Mt)eq_refl Enter Run Ht)as ->.
exists h;apply(installed_copy_site(set_var(strlit "al_keys")(ValWord h)(set_locals(locals t)last))u h high);
[exact(mapped_preserved _ _ _ _ Run Mt)|apply bind_same|exact Lt|exact Tail].
Qed.

Lemma slot_te_in_root a v u:reached body t(panLang.Store a v)u ->te_store(panLang.Store a v)=true ->lreach body t(panLang.Store a v)u.
Proof. clear TeBelow.
destruct listed_checks as(_ & _ & _ & _ & _ & _ & Root & TeClean & _).
intros R Ft;destruct(activation_split _ _ _ _ R)as[Lr|(p & s & f & args & b & ls & rt & Rp & Here & Enter & Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark clean p=true).
{ clear -Rp Mt Root;induction Rp;[exact Root|].
exact(exclusion_step no_mark clean clean_calls _ _ _ _(path_code _ _(proj1 Mt)_ _ Rp)H IHRp). }
assert(Cl:clean f=true).
{ destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[excludes_site no_mark negb andb]in Cp;
try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst [[tag [k hh]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(path_code _ _(proj1 Mt)_ _ Rp)as Cs.
pose proof(excluded_body te_store clean TeClean s f args b ls rt Cs Enter Cl)as Eb.
pose proof(excluded_reach te_store clean TeClean b(set_locals ls(dec_clock s))_ _ Cs Eb(lreach_reached _ _ _ _ Lb))as Mk.
congruence.
Qed.

Lemma slot_store_apart q:te_store q=true ->
(forall c v,q=panLang.Store(Op asm.Add[Var Local(strlit "te");panLang.Const c])v ->
w2n c<193 ->w2n te0+w2n c<dimword 64 /\
(w2n te0+w2n c+8<=w2n x \/ w2n x<w2n te0+w2n c)) ->
preserves_phrase body t P q.
Proof. clear Ht Lt Layout Above Below TeBelow.
destruct listed_checks as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Keep & _ & _ & _ & Decls).
intros Ts Apart;destruct(te_store_shape q Ts)as(c & v & -> & Lc & Vo).
destruct(Apart c v eq_refl Lc)as(Fit & Where).
intros u r w At Pu Run _.
pose proof(path_mapped _ _ _ _ Mt At)as Mu.
pose proof(slot_te_in_root _ _ u At Ts)as Lr.
pose proof(lreach_lkeep _ _ _ _ _ Keep Lr)as Lte.
assert(Tu:has_word u(strlit "te")te0)by(unfold has_word in *;rewrite Lte;exact Te).
assert(Off:fixed_offset(strlit "te")(Op asm.Add[Var Local(strlit "te");panLang.Const c])=Some(w2n c))
by(cbn[fixed_offset];destruct(decide _)as[_|N];[reflexivity|contradiction N;reflexivity]).
pose proof(fixed_address _ _ _ u te0 Off Tu)as A.
destruct(reached_good_locals store_good guest_store_good body t _ u(proj1 Mt)Decls Good At)as(Gu & _).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A in Run.
destruct(eval u v)as[val|]eqn:V;[|injection Run as _ <-;exact Pu].
pose proof(value_one_len u v val Gu Vo V)as Len.
cbn[ValWord]in Run;rewrite(proj2 Mu)in Run.
destruct(mem_stores _ _ _ _)as[mem|]eqn:W;injection Run as _ <-;[|exact Pu].
assert(Ad:w2n(te0+n2w(w2n c))%w=w2n te0+w2n c).
{ rewrite n2w_w2n;unfold word_add;rewrite w2n_n2w,N.mod_small;[reflexivity|exact Fit]. }
cbn[memory set_memory];destruct Where as[Left|Right].
- rewrite(stores_below _ _ _ _ W x ltac:(rewrite Ad;lia));exact Pu.
- rewrite(mapped_stores_before _ _ _ _ x W ltac:(rewrite Ad;lia));exact Pu.
Qed.

Lemma slot_store q:te_store q=true ->preserves_phrase body t P q.
Proof.
intros Site;apply(slot_store_apart q Site);intros c v Eq LtC.
pose proof(w2n_lt x);split;[lia|left;lia].
Qed.

Lemma slot_memcpy q args:List.In q listed_sites ->site_shape q=true ->calls_here q(strlit "memcpy")args ->
preserves_invocation body t P q(strlit "memcpy")args.
Proof. clear TeBelow.
destruct listed_checks as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Copies & _).
intros Member In Here u b ls rt r v At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mt At)as Mu.
assert(On:memcpy_site q=true)by(destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
assert(E:List.In q(filter memcpy_site listed_sites))by(apply filter_In;auto).
rewrite Copies in E;assert(Hq:exists high,q=copy_site high)by(destruct E as[<-|[<-|[]]];[exists false|exists true];reflexivity).
destruct Hq as(high & ->).
assert(Ea:args=Qz1dc8.copy_args high)by(destruct high;exact(eq_sym(proj2 Here))).
destruct(writer_returns u v(strlit "memcpy")args b ls rt r(proj1 Mu)ltac:(cbn[fresh_writers map List.In];tauto)Enter Run Flow)as(ret & ->).
destruct(listed_copy_cursor u high At)as(keys & k & Keys & K & Room).
pose proof(proj1(writer_site_shape _ _ args In Here)eq_refl)as Sh.
destruct args as[|d rest];[discriminate Sh|];unfold memcpy_shape in Sh;destruct(exp_base d)as[y|]eqn:Ex;[|discriminate Sh].
assert(Db:dest_base(strlit "memcpy")(d::rest)=Some y)by(unfold dest_base;rewrite(proj2(bool_decide_spec _)eq_refl);exact Ex).
destruct(listed_dest_fresh _ _ _ u y At Here Db Sh)as(p & Ly & Lo & Hi).
pose proof(memcpy_keep u v(d::rest)b ls rt ret(w2n h)(proj1 Mu)Enter
ltac:(intros vs dv nv Av D0 N2;rewrite Ea in Av;destruct(copy_bounds_from_cursor u keys k high vs dv nv Keys K Room Av D0 N2)as(Base & Room' & Fit);
split;[pose proof(Base d rest y p(eq_sym Ea)Ex Ly);lia|exact(conj Room' Fit)])Run)as Keep.
cbv beta;rewrite(Keep x Below);exact Pu.
Qed.

Lemma slot_keccak q args:site_shape q=true ->calls_here q(strlit "keccak256")args ->
preserves_invocation body t P q(strlit "keccak256")args.
Proof. clear TeBelow.
intros In Here u b ls rt r v At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mt At)as Mu.
destruct(writer_returns u v(strlit "keccak256")args b ls rt r(proj1 Mu)ltac:(cbn[fresh_writers map List.In];tauto)Enter Run Flow)as(ret & ->).
pose proof(proj2(writer_site_shape q _ args In Here)(or_introl eq_refl))as Sh.
destruct args as[|a1[|a2[|a3[|a4 rest]]]];try discriminate Sh;destruct a3 as[|[] y| | | | | | | | | | | | | |];try discriminate Sh.
assert(Db:dest_base(strlit "keccak256")[a1;a2;Var Local y]=Some y)by(vm_compute;reflexivity).
destruct(listed_dest_fresh q _ _ u y At Here Db Sh)as(p & Ly & Lo & Hi).
pose proof(listed_sponge q u At)as(Ks & Kp & As & Ap & Sp1 & Sp2).
change(w2n sponge_frontier)with 2701132496 in Sp2.
pose proof(keccak_keep u v _ b ls rt ret st pad(fun a=>a=x)(proj1 Mu)Enter Ks Kp As Ap
ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)
ltac:(intros a ->;change(w2n sponge_frontier)with 2701132496 in Above;lia)
ltac:(intros vs o Av N2;rewrite(out_dest u y a1 a2 p vs o Ly Av N2);
split;[change(w2n heap_limit)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia|intros a ->;lia])
Run)as Keep.
cbv beta;rewrite(Keep x eq_refl);exact Pu.
Qed.

Theorem listed_slot_spine:
(forall q,List.In q listed_sites ->te_store q=true ->preserves_phrase body t P q) ->
spine_ok body t P mark_msg body.
Proof. clear TeBelow.
intros Stores.
destruct listed_checks as(Check & Only & Shapes & _ & _ & Fl & _ & _ & _ & _ & _ & _ & Tracked & _).
apply(spine_check_sound body t P slot_same prefix_leaf _ mark_msg _ Check).
- intros q In Leaf;unfold prefix_leaf in Leaf;destruct(arithmetic_read_only prefix_reader q)eqn:Ro.
+ intros u r v A Pu E _;apply(slot_same u v);[|exact Pu].
exact(arithmetic_read_only_sound prefix_reader prefix_read_env q Ro u v r(path_code _ _(proj1 Mt)_ _ A)E).
+ apply(Stores q In);apply List.forallb_forall with(x:=q)in Only;[|exact In];cbn beta in Only;cbn [orb] in Leaf;rewrite Leaf in Only;exact Only.
- intros q f args In Cal Here;cbn beta in Cal;destruct(prefix_reader f)eqn:Rd.
+ intros u b ls rt r v A Pu(vs & Args & Look & Tick)E _.
pose proof(path_code _ _(proj1 Mt)_ _ A)as Cu;rewrite Cu in Look.
apply(slot_same u v);[|exact Pu].
exact(prefix_read_env f Rd vs b ls rt Look(set_locals ls(dec_clock u))v r Cu E).
+ unfold environment_writer in Cal;destruct(allocator_site f)eqn:Alloc.
* intros u b ls rt r v Rloc Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mt Rloc)as Mu.
assert(Family:List.In f factory_names).
{ unfold allocator_site in Alloc;repeat rewrite Bool.orb_true_iff in Alloc;rewrite !bool_decide_spec in Alloc.
destruct Alloc as[[[->| ->]| ->]| ->];cbn[factory_names map List.In];tauto. }
destruct(factory_returns u v f args b ls rt r(proj1 Mu)Family Enter Run Flow)as(ret & ->).
assert(Tr:tracked_observer q=true).
{ apply List.forallb_forall with(x:=q)in Tracked;[|exact In].
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];
cbn[tracked_allocator_site]in Tracked;rewrite Alloc in Tracked;exact Tracked. }
destruct(observed_output_floor tracked_observer body t u q(w2n h)tracked_observer_checked(proj1 Mt)
Fl ltac:(exists h;split;[exact Ht|lia]) Rloc Tr)as(hu & Hu & Low & High).
destruct(allocator_effect u v f args b ls rt ret hu Alloc Mu Enter Run Hu High)as(_ & Keep & _).
cbv beta;rewrite(Keep x ltac:(lia));exact Pu.
* pose proof Shapes as Shq;apply List.forallb_forall with(x:=q) in Shq;[|exact In].
cbn in Cal;apply Bool.orb_true_iff in Cal;rewrite !bool_decide_spec in Cal;destruct Cal as[->| ->].
-- exact(slot_memcpy q args In Shq Here).
-- exact(slot_keccak q args Shq Here).
Qed.
Theorem listed_slot_frame_at a:
(forall q,List.In q listed_sites ->te_store q=true ->preserves_phrase body t P q) ->
caller_path mark_msg msg_node a after_listed_rows t ->memory a x=memory t x.
Proof.
intros Stores Path;pose proof(listed_slot_spine Stores)as Ok.
apply(cut_path_preserves_head body t P mark_msg
ltac:(intros s0 t0 E;cbv beta;rewrite(f_equal(@memory _ _)E:memory t0=memory s0);auto)
(fun _ _ _ _ _=>eq_refl)(fun _ _ _=>eq_refl)(fun _ _ _ _ _ _=>eq_refl) msg_node a _ t Path (reached_root _ _) Ok);reflexivity.
Qed.
Theorem listed_slot_frame a:caller_path mark_msg msg_node a after_listed_rows t ->memory a x=memory t x.
Proof. apply listed_slot_frame_at;intros q _;apply slot_store. Qed.
End Slots.
End Qz2dd6.

Module Qz2dd7.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz1c5 Qz2.
Import Qz36a Qze6 Qz50 Qzd4 Qz17d Qz1c6 Qzf0 Qz67 Qz41 Qz16 Qz1c7.
Definition copy_count:prog 64:=Store(increment (strlit "te")(n2w 152))(tx_field 280).
Definition copy_array:prog 64:=Store(increment (strlit "te")(n2w 144))(tx_field 272).
Definition enable_copy:exp 64:=Cmp asm.NotEqual (Var Local(strlit "issc"))(Const(n2w 0)).
Definition install_auth:=If enable_copy (Seq copy_array copy_count) Skip.
Definition after_install:=match find_binding(strlit "issc") tx_body with Some(DecCall _ _ _ _ (Seq _ q))=>q|_=>Skip end.




Local Opaque guest_table evaluate after_install.
Lemma setcode_tag {F} (s t:state 64 F) ret:
evaluate(function_body guestFn_tx_is_setcode,s)=(Some(panSem.Return ret),t) ->
exists tag,eval s (tx_field 0)=Some(ValWord tag) /\ret=ValWord(if decide(tag=n2w 4) then n2w 1 else n2w 0).
Proof.
intro E;
change(evaluate(Seq(If(Cmp asm.Equal(tx_field 0)(Const(n2w 4))) (panLang.Return(Const(n2w 1))) Skip)(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t)) in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body eval] in E.
fold(eval s (tx_field 0)) in E;destruct(eval s (tx_field 0)) as [[[tag]| |]|] eqn:Tag;try discriminate E.
exists tag;split;[reflexivity|];cbn [asm.word_cmp ValWord] in E;destruct(decide(tag=n2w 4)) as [->|Neq].
- change(evaluate(panLang.Return(Const(n2w 1)),s)) with (evaluate(panLang.Return(Const(n2w 1)),s)) in E.
rewrite (evaluate_eqn (panLang.Return _)) in E;injection E as <- _;reflexivity.
- assert(Off:bool_decide(tag=n2w 4)=false) by (destruct(bool_decide(tag=n2w 4)) eqn:O;[apply bool_decide_spec in O;contradiction|reflexivity]).
rewrite Off in E;rewrite (evaluate_eqn Skip) in E;cbn [evaluate_body] in E;rewrite (evaluate_eqn (panLang.Return _)) in E;injection E as <- _;reflexivity.
Qed.

Import Qz1c Qzd0.
End Qz2dd7.

Module Qz2dd8.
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
Import Qz81 Qz1e Qz5 Qz3 Qze1 Qzfc Qz40 Qz1.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz161d.
Import Qz1d7a Qz18 Qz4a Qz1c Qze0 Qze3.
Import alist.
Import Qz2dd7 Qz36a Qzd4 Qz55 Qz1c Qz1771 Qz37e.

Lemma creation_setcode_test {F}(s t:state 64 F) tx pc ls rt v:
code s=guest_table ->has_word s(strlit "tx")tx ->gas_cell s tx 0<>panSem.Word(n2w 4) ->
Qz81.entry_call s(strlit "tx_is_setcode")[Var Local(strlit "tx")]pc ls rt ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->
v=ValWord(n2w 0) /\memory t=memory s.
Proof.
intros C Tx Diff (vs & Args & L & _) Run.
cbn[extra.OPT_MMAP eval]in Args;rewrite Tx in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "tx_is_setcode")=Some([(strlit "tx",One)],(function_body guestFn_tx_is_setcode,One)))by(vm_compute;reflexivity).
destruct(mapped_call_signature s _ _ _ _ _ _ _ _ C Fn L)as(-> & -> & ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(T:has_word en(strlit "tx")tx)by(unfold has_word,en;cbn [set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(setcode_tag en t v Run)as(tag & Read & ->).
assert(Tag:gas_cell s tx 0=panSem.Word tag)by(exact(table_field_read en tx 0 tag T Read)).
split;[destruct(decide(tag=n2w 4))as[->|];[contradiction|reflexivity]|].
exact(f_equal fst(read_only_sound (fun _=>false)ltac:(intros f Bad;discriminate Bad)
(function_body guestFn_tx_is_setcode) eq_refl en t _ C Run)).
Qed.
End Qz2dd8.

Module Qz2dd9.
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
Import Qz1 Qz2dd6 Qz2dd7 Qz2dd8 Qz1218 Qzfc Qz173 Qz18b6 Qz1010 Qz1011 Qz1623 Qze0 Qz18 Qze3 Qz81 Qze1 Qzd4 Qz5 Qz170 Qz19d2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition auth_cut_tail:=before_mark mark_msg after_install.
Definition listed_auth_test:=DecCall(strlit "issc")One(strlit "tx_is_setcode")[Var Local(strlit "tx")]
(Seq install_auth auth_cut_tail).
Definition count_write(q:prog 64):bool:=match q with
|panLang.Store dst _=>match fixed_offset(strlit "te")dst with Some n=>n=?152|None=>false end
|_=>false end.
Example listed_guard_sites:
binding_before_sites(binding_name "issc")count_write listed_cut=Some listed_auth_test /\
forallb(fun q=>negb(count_write q))(subs auth_cut_tail)=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem creation_copy_unreachable {F}(t:state 64 F):
mapped t ->
(forall s,caller_path(binding_name "issc")listed_auth_test s listed_cut t ->
exists tx,has_word s(strlit "tx")tx /\gas_cell s tx 0<>panSem.Word(n2w 4)) ->
forall u,~reached listed_cut t copy_count u.
Proof.
intros M NonType u At.
assert(Lex:lreach listed_cut t copy_count u)by(exact(slot_te_in_root t M _ _ u At eq_refl)).
destruct listed_guard_sites as(Find & NoLater).
destruct(binding_before_sites_sound _ _ _ _ t u _ Find Lex eq_refl)as(s & Path & Tail).
destruct(NonType s Path)as(tx & Name & Diff).
destruct(lreach_deccall _ _ _ _ _ _ _ _ Tail)as[(Bad & _)|(pc & ls & rt & val & z & Ent & Run & _ & Way)];[discriminate Bad|].
pose proof(path_code _ _ (proj1 M) _ _ (cut_path_reaches _ _ _ _ _ Path))as C.
destruct(creation_setcode_test s z tx pc ls rt val C Name Diff Ent Run)as(-> & _).
destruct(lreach_seq _ _ _ _ _ Way)as[(Bad & _)|[Inside|(last & _ & Later)]];[discriminate Bad| |].
- destruct(lreach_if _ _ _ _ _ _ Inside)as[(Bad & _)|(w & Guard & Child)];[discriminate Bad|].
assert(Off:w=n2w 0).
{ unfold enable_copy in Guard;cbn [eval set_var set_locals locals]in Guard;rewrite FLOOKUP_UPDATE in Guard;injection Guard;auto. }
subst w;change(lreach panLang.Skip (set_var (strlit "issc")(ValWord(n2w 0))(set_locals(locals s)z)) copy_count u)in Child.
pose proof(lreach_sub _ _ _ _ Child)as Bad;destruct Bad as[Bad|[]];discriminate Bad.
- pose proof(lreach_sub _ _ _ _ Later)as Member.
apply List.forallb_forall with(x:=copy_count)in NoLater;[discriminate NoLater|exact Member].
Qed.
End Qz2dd9.

Module Qz2dda.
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
Import Qz1 Qz2dd6 Qz2dd7 Qze0 Qz44f Qz41a Qz18 Qz159 Qz4f Qz4a Qz77d Qz19d2 Qze79 Qzd4 Qz81 Qze1 Qz5 Qz170.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition count_neighbor q:=match q with
|panLang.Store dst _=>match fixed_offset(strlit "te")dst with
|Some off=> (off+8<=?152) || (152<?off)|None=>true end
|_=>true end.
Example listed_count_writers:filter(fun q=>te_store q && negb(count_neighbor q))listed_sites=[copy_count].
Proof. vm_compute;reflexivity. Qed.

Theorem listed_authorization_count {F}(t a:state 64 F)h te st pad:
mapped t ->heap_ptr_at t h ->w2n h<=w2n heap_limit ->keccak_scratch_layout t st pad sponge_frontier ->
has_word t(strlit "te")te ->w2n sponge_frontier<=w2n te ->w2n te+200<=w2n h ->
good_locals store_good t ->(forall u,~reached listed_cut t copy_count u) ->
caller_path mark_msg msg_node a after_listed_rows t ->gas_cell a te 152=gas_cell t te 152.
Proof.
intros M H Lim Layout Te Low Room Good No Path;set(x:=(te+n2w 152)%w).
assert(Pos:w2n x=w2n te+152)by(unfold x;apply frame_slot_offset;pose proof(w2n_lt h);lia).
change(memory a x=memory t x).
apply(listed_slot_frame_at t h st pad x M H Lim Layout ltac:(lia) ltac:(lia) a);[|exact Path].
intros q InQ Site;destruct(count_neighbor q)eqn:Other.
- apply(slot_store_apart t te x M Te Good q Site);intros c v -> Size.
cbn[count_neighbor fixed_offset]in Other;destruct(decide _)in Other;[|contradiction].
apply Bool.orb_true_iff in Other as[A|B];[apply N.leb_le in A|apply N.ltb_lt in B];
pose proof(w2n_lt h);split;[lia|left;lia|lia|right;lia].
- assert(InBad:List.In q(filter(fun q=>te_store q && negb(count_neighbor q))listed_sites)).
{ apply filter_In;split;[exact InQ|rewrite Site,Other;reflexivity]. }
rewrite listed_count_writers in InBad;destruct InBad as[<-|[]].
intros u r z At _ _ _;exact(False_rect _ (No u At)).
Qed.
End Qz2dda.

Module Qz2ddb.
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
Import Qz161e Qz161d Qz479 Qz44f Qz41a Qz159 Qz4f Qz4a Qze79 Qzb04 Qz1 Qz2dd6 Qz2dd7 Qz2dd8 Qz1218 Qzfc Qz173 Qz18b6 Qz1010 Qz1011 Qz1623 Qze0 Qz18 Qze3 Qz81 Qze1 Qzd4 Qz5 Qz170 Qz19d2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz2dd9 Qz2dda Qz77d.
Lemma earlier_spine_ok {F} root(start:state 64 F) P early late p q:
first_before early late p=Some q ->spine_ok root start P late p ->spine_ok root start P early p.
Proof.
induction p;cbn[first_before spine_ok];intros Found Ok;
lazymatch type of Found with context[if early ?node then _ else _]=>destruct(early node)eqn:Hit end;try exact I;
lazymatch type of Found with context[if late ?node then _ else _]=>destruct(late node)eqn:Stop end;try discriminate Found.
all:try solve[apply IHp;assumption].
all:destruct Ok as[Head Tail];split;[exact Head|first[eapply IHp2|eapply IHp];eassumption].
Qed.
Example listed_tag_prefix:
first_before(binding_name "issc")mark_msg listed_cut=Some listed_auth_test /\
spine_slot(binding_name "issc")(strlit "tx")listed_cut=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem listed_creation_tag {F}(t s:state 64 F) h te tx st pad:
mapped t ->heap_ptr_at t h ->w2n h<=w2n heap_limit ->keccak_scratch_layout t st pad sponge_frontier ->
good_locals store_good t ->has_word t(strlit "te")te ->has_word t(strlit "tx")tx ->
w2n sponge_frontier<=w2n tx ->w2n tx+8<=w2n te ->w2n te+200<=w2n h ->
caller_path(binding_name "issc")listed_auth_test s listed_cut t ->
has_word s(strlit "tx")tx /\gas_cell s tx 0=gas_cell t tx 0.
Proof.
intros M H Lim Lay Good Te Tx Low Older Room Path.
destruct listed_tag_prefix as(Find & Slots).
split;[unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Path Slots);exact Tx|].
unfold gas_cell;rewrite(proj1 WORD_ADD_0).
set(P:=fun u:state 64 F=>memory u tx=memory t tx).
assert(Ok:spine_ok listed_cut t P mark_msg listed_cut).
{ apply(listed_slot_spine t h st pad tx M H Lim Lay Low ltac:(lia)).
intros q Member Site;apply(slot_store_apart t te tx M Te Good q Site);intros c v Eq Size.
pose proof(w2n_lt h);split;[lia|right;lia]. }
apply(path_preserves listed_cut t P ltac:(intros u v Eq Pu;unfold P in *;rewrite(f_equal(@memory _ _)Eq:memory v=memory u);exact Pu)
_ _ _ _ _ Path (reached_root _ _)(earlier_spine_ok _ _ P _ _ _ _ Find Ok));reflexivity.
Qed.
Theorem creation_count_at_message {F}(t a:state 64 F) h te tx st pad:
mapped t ->heap_ptr_at t h ->w2n h<=w2n heap_limit ->keccak_scratch_layout t st pad sponge_frontier ->
good_locals store_good t ->has_word t(strlit "te")te ->has_word t(strlit "tx")tx ->
w2n sponge_frontier<=w2n tx ->w2n tx+8<=w2n te ->w2n te+200<=w2n h ->
gas_cell t tx 0<>panSem.Word(n2w 4) ->gas_cell t te 152=panSem.Word(n2w 0) ->
caller_path mark_msg msg_node a after_listed_rows t ->gas_cell a te 152=panSem.Word(n2w 0).
Proof.
intros M H Lim Lay Good Te Tx Low Older Room Different Zero Path.
transitivity(gas_cell t te 152);[apply(listed_authorization_count t a h te st pad M H Lim Lay Te ltac:(lia) Room Good);[|exact Path]|exact Zero].
apply(creation_copy_unreachable t M);intros s Way.
destruct(listed_creation_tag t s h te tx st pad M H Lim Lay Good Te Tx Low Older Room Way)as(Name & Same).
exists tx;rewrite Same;auto.
Qed.
End Qz2ddb.

Module Qz2ddc.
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
Import Qz81 Qz1e Qz5 Qz3 Qze1 Qzfc Qz40 Qz1.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz161d.
Import Qz1d7a Qz18 Qz4a Qz1c Qze0 Qze3.
Import Qz1dfc Qz1024 Qze7d Qz1d2c Qze79 Qz51 Qz2321 Qz784 Qz173 Qz2323 Qz783 Qz1d7c Qz2e9 Qz230f Qz64e Qz898 Qz17c Qz55.
Definition stored_words(e:exp 64):option N:=
match vsize [] e with Some n=>Some n | None=>value_bound e end.
Lemma stored_words_bound {F}(s:state 64 F)e v n:good_locals size_good s ->
stored_words e=Some n ->eval s e=Some v ->list.LENGTH(flatten v)<=n.
Proof.
intros Good Bound E;unfold stored_words in Bound;destruct(vsize [] e)eqn:Static.
- injection Bound as <-;rewrite(vsize_sound [] s e v n0 ltac:(intros x sh Bad;discriminate Bad) E Static);lia.
- rewrite Qze7d.LENGTH_length;exact(value_bound_length s e n v Good Bound E).
Qed.
Fixpoint bounded_record_prefix(n:nat)(key:mlstring)(limit:N)(mark:prog 64->bool)(p:prog 64)
:option(prog 64):=match n with O=>Some p|S rest=>match p with Seq put tail=>
if mark p then None else match record_store_offset key put with Some(off,e)=>
match stored_words e with Some count=>if w2n off+8*count<=?limit then bounded_record_prefix rest key limit mark tail else None
|None=>None end|None=>None end|_=>None end end.
Theorem bounded_record_prefix_frame {F} n key limit mark p tail:
bounded_record_prefix n key limit mark p=Some tail ->forall(s cut:state 64 F)base a,
mapped s ->good_locals size_good s ->has_word s key base ->
w2n base+limit<=w2n a ->evaluate(before_mark mark p,s)=(None,cut) ->
exists u,reached p s tail u /\evaluate(before_mark mark tail,u)=(None,cut) /\
locals u=locals s /\globals u=globals s /\memory u a=memory s a.
Proof.
revert p;induction n as[|n IH];intros p;cbn [bounded_record_prefix];intros Found s cut base a M Good K High Run.
- injection Found as ->;exists s;repeat split;try assumption;apply reached_root.
- destruct p;try discriminate Found;destruct(mark(Seq p1 p2))eqn:Off in Found;[discriminate Found|].
destruct(record_store_offset key p1)as[[w rhs]|]eqn:Id in Found;[|discriminate Found].
destruct(stored_words rhs)as[count|]eqn:Width in Found;[|discriminate Found].
destruct(w2n w+8*count<=?limit)eqn:Bound in Found;[apply N.leb_le in Bound|discriminate Found].
cbn [before_mark]in Run;rewrite Off in Run;destruct(seq_done _ _ _ _ Run)as(mid & Put & Rest).
pose proof(record_store_offset_sound _ _ _ _ Id)as ->.
destruct(store_value _ _ _ _ Put)as(v & Val).
pose proof(stored_words_bound s rhs v count Good Width Val)as Len.
destruct(store_region s mid _ rhs (base+w)%w v M (increment_eval s _ _ w K) Val Put)as(G & W).
assert(D:w2n(base+w)%w=w2n base+w2n w)by(rewrite <-(n2w_w2n w)at 1;apply frame_slot_offset;pose proof(w2n_lt a);lia).
specialize(W a ltac:(rewrite D;lia)).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put))as L.
assert(Km:has_word mid key base)by(unfold has_word;rewrite L;exact K).
assert(Gm:good_locals size_good mid)by(unfold good_locals;rewrite L;exact Good).
destruct(IH _ Found mid cut base a (mapped_preserved _ _ _ _ Put M) Gm Km High Rest)as(u & Site & E & Lu & Gu & Wu).
exists u;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Put]|exact Site]|].
split;[exact E|];rewrite Lu,Gu,Wu;auto.
Qed.
Example environment_authorization_fields:
bounded_record_prefix 6(strlit "te")152 array_mark environment_tail=Some access_count_binding.
Proof. vm_compute;reflexivity. Qed.
Theorem environment_count_at_address_array {F}(s u:state 64 F)te:
mapped s ->good_locals size_good s ->has_word s(strlit "te")te ->w2n te+152<dimword 64 ->
caller_path array_mark address_array_allocation u environment_tail s ->
memory u(te+n2w 152)%w=memory s(te+n2w 152)%w.
Proof.
intros M Good Te Fit Path;set(a:=(te+n2w 152)%w).
assert(Pos:w2n a=w2n te+152)by(unfold a;apply frame_slot_offset;lia).
destruct(before_mark_state _ _ _ _ _ Path)as(cut & Run & Same).
destruct(bounded_record_prefix_frame _ _ _ _ _ _ environment_authorization_fields s cut te a M Good Te ltac:(lia) Run)
as(mid & Visit & Tail & _ & _ & Words).
destruct array_cut_shapes as(_ & _ & _ & Find & _ & _ & Mark).
destruct(normal_cut_prefix _ _ _ _ Find mid cut Tail)as(at_array & last & Way & Rem & Mem & _).
rewrite(before_target _ _ Mark),evaluate_eqn in Rem;injection Rem as <-.
assert(C:code mid=guest_table)by(exact(path_code _ _ (proj1 M) _ _ Visit)).
destruct environment_count_cut as(_ & _ & Check).
assert(No:returning_cell_calls access_count_binding mid a(fun _=>false))by(intros f vs pc ls rt Bad;discriminate Bad).
pose proof(normal_prefix_word _ _ _ mid a _ _ _ _ C (returning_tree_sound _ _ mid a C No 8) Way (reached_root _ _) Check)as Word.
change(memory u a=memory s a);rewrite <-(f_equal fst Same:memory cut=memory u),Mem,Word;exact Words.
Qed.
Import Qz1d7b Qz77d Qz3b8 Qz2ac Qz1623 Qz159 Qz4f.
Theorem environment_count_after_addresses {F}(s u t:state 64 F)te array n:
mapped s ->good_locals size_good s ->has_word s(strlit "te")te ->
w2n te+200<=w2n array ->
caller_path array_mark address_array_allocation u environment_tail s ->
heap_ptr_at u array ->w2n array<=w2n heap_limit ->has_word u(strlit "nal")(n2w n) ->
(n+1)*8<dimword 64 ->
follows_route(binding_tail::address_copy_path)address_array_allocation u after_listed_rows t ->
memory t(te+n2w 152)%w=memory s(te+n2w 152)%w.
Proof.
intros M Good Te Gap Path Hu Limit Nal Fit (q & b & [= <-] & Edge & Build).
pose proof(path_mapped _ _ _ _ M(cut_path_reaches _ _ _ _ _ Path))as Mu.
destruct(address_array_reserved u b array n(proj1 Mu)Hu Limit Nal Fit Edge)as(Arr & _ & _ & Mem & _).
assert(Off:w2n(te+n2w 152)%w=w2n te+152)by(apply frame_slot_offset;pose proof(w2n_lt array);lia).
assert(Mb:mapped b)by(exact(path_mapped _ _ _ _ Mu(reached_child _ _ _ _ _ _ (reached_root _ _) Edge))).
rewrite(mapped_address_builder b t array (te+n2w 152)%w Mb Arr ltac:(lia) Build),Mem.
exact(environment_count_at_address_array s u te M Good Te ltac:(pose proof(w2n_lt array);lia) Path).
Qed.
Import Qz8cd Qzd4.
Example environment_allocation_sizes:decls_good size_good environment_allocation=true.
Proof. vm_compute;reflexivity. Qed.
Theorem initialized_count_after_addresses {F}(e u t:state 64 F)te array n:
mapped e ->good_locals size_good e ->heap_ptr_at e te ->aligned 3 te ->
w2n te+200<=w2n array ->
caller_path array_mark address_array_allocation u environment_allocation e ->
heap_ptr_at u array ->w2n array<=w2n heap_limit ->has_word u(strlit "nal")(n2w n) ->
(n+1)*8<dimword 64 ->
follows_route(binding_tail::address_copy_path)address_array_allocation u after_listed_rows t ->
gas_cell t te 152=Word(n2w 0).
Proof.
intros M Good Hp Al Room Path Hu Limit Nal Fit Route.
pose proof(proj2 after_edit_shape)as Shape;rewrite Shape in Path.
destruct(cut_binding_edge array_mark address_array_allocation u e (strlit "te") One (strlit "te_new") [] environment_tail eq_refl Path)as(pc & ls & rt & val & z & Ent & Run & Edge & Tail).
destruct Ent as(vs & _ & L & _).
assert(Fn:FLOOKUP guest_table(strlit "te_new")=Some([],(function_body guestFn_te_new,One)))by(vm_compute;reflexivity).
pose proof(mapped_body e _ _ _ _ _ _ _ _ (proj1 M) Fn L)as ->.
destruct(fresh_environment_authorizations (set_locals ls(dec_clock e)) z te val(proj1 M)Hp Al
ltac:(pose proof(w2n_lt array);lia) Run)as(-> & Zero).
lazymatch type of Tail with caller_path _ _ _ _ ?state=>set(b:=state)in * end.
rewrite <-Shape in Edge.
pose proof(reached_child _ _ _ _ _ _ (reached_root _ _) Edge)as At.
pose proof(proj1(reached_good_locals size_good guest_sizes_good _ _ _ _ (proj1 M) environment_allocation_sizes Good At))as Gb.
assert(Tb:has_word b(strlit "te")te)by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold gas_cell;rewrite(environment_count_after_addresses b u t te array n(path_mapped _ _ _ _ M At)Gb Tb Room Tail Hu Limit Nal Fit Route);exact Zero.
Qed.
End Qz2ddc.

Module Qz2ddd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz3 Qz8c Qz41 Qz1c5 Qzd4 Qz313 Qz50 Qz42 Qz5bc Qz601 Qz606 Qze3 Qz5 Qz3b6 Qz8f Qz81 Qz1.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Qz76e Qz4a Qz15a Qz68 Qz51 Qz67 Qz3a.
Import Qz76f Qz40 Qz1c Qz64 Qz5c Qz150 Qze0 Qz26 Qz5f3 Qz173 Qze6.
Import panProps.
Import Qz778 Qz779 Qz376 Qz36f Qz37c Qz2cb.
Local Opaque evaluate guest_table.
Lemma counted_address_row {F}(s t:state 64 F) tx records array tab n j total width tail:
has_word s(strlit "tx")tx ->has_word s(strlit "al_addrs")array ->has_word s warm_index(n2w j) ->
has_word s(strlit "nkeys")(n2w total) ->decoded_address_inputs s tx records array tab n ->
bounded_address_array s tab array(j+1) ->j<n ->w2n array+(n+1)*8<=w2n tab ->
stored_widths(memory s)records j(width::tail) ->
(forall i,j<=i<j+1+list.LENGTH tail ->w2n(row_field records(n2w i))+8<=w2n array) ->
evaluate(address_row_body,s)=(None,t) ->
has_word t(strlit "nkeys")(n2w(total+width)) /\stored_widths(memory t)records(j+1)tail.
Proof.
intros T A I Count Rows Old J Room [(wordwidth & WordCell & <-) Widths] Region Run.
rewrite address_row_code in Run;destruct(normal_decl _ _ _ _ _ _ Run) as(v & last & V & Body & ->).
destruct Rows as(C & Low & All);pose proof(address_record_selected s tx records j v T I C V) as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in * end.
destruct(seq_done _ _ _ _ Body) as(u & Put & Tail);destruct(seq_done _ _ _ _ Tail) as(z & Bump & Next).
destruct(assignment_state _ _ _ _ Bump) as(w & Sum & ->);destruct(assignment_state _ _ _ _ Next) as(w2 & _ & ->).
pose proof(All j J) as(_ & key & Cell & KeyLow).
assert(Ae:has_word en(strlit "al_addrs")array) by(apply bind_other;[discriminate|exact A]).
assert(Ie:has_word en warm_index(n2w j)) by(apply bind_other;[discriminate|exact I]).
assert(Re:has_word en(strlit "acc")(indexed_word records(n2w j)24)) by apply bind_same.
assert(Dst:eval en listed_address_slot=Some(ValWord(indexed_word array(n2w(j+1))8))).
{ cbn [listed_address_slot eval extra.OPT_MMAP];rewrite Ae,(increment_eval en _ _ _ Ie),word_add_n2w.
unfold indexed_word;change(Some(ValWord(array+((n2w(j+1)*n2w 8)+n2w 0))%w)=Some(ValWord(array+n2w(j+1)*n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(increment_eval en _ _ (n2w 0) Re) as Src;rewrite(proj1 WORD_ADD_0) in Src.
destruct(copy_address_value en u _ _ _ _ _ Dst Src Cell Put) as(_ & Frame).
assert(Below:forall a,w2n a+8<=w2n array ->memory u a=memory s a).
{ intros a L;apply Frame;intro Eq;rewrite Eq in L;rewrite array_slot_number in L by(pose proof(w2n_lt tab);lia);lia. }

assert(WidthCell:memory u(indexed_word records(n2w j)24+n2w 16)%w=panSem.Word wordwidth).
{ unfold indexed_word;rewrite <-WORD_ADD_ASSOC;change(memory u(row_field records(n2w j))=panSem.Word wordwidth);rewrite Below by(apply Region;lia);exact WordCell. }
destruct(store_keeps_bindings _ _ _ _ Put) as(Lu & _).
assert(Acc:has_word u(strlit "acc")(indexed_word records(n2w j)24)) by(unfold has_word;rewrite Lu;exact Re).
assert(Nu:has_word u(strlit "nkeys")(n2w total)) by(unfold has_word;rewrite Lu;apply bind_other;[discriminate|exact Count]).
destruct(addition_inputs _ _ _ _ Sum) as(p & q & Left & Right & ->).
change(FLOOKUP(locals u)(strlit "nkeys")=Some(ValWord p)) in Left;rewrite Nu in Left;injection Left as <-.
pose proof(read_cell_word _ _ _ _ (increment_eval _ _ _ (n2w 16) Acc) Right) as Observed;rewrite WidthCell in Observed;injection Observed as <-.
split.
- unfold has_word;rewrite leave_other_local by discriminate;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
rewrite <-word_add_n2w,n2w_w2n;reflexivity.
- apply(transport_widths(memory s));[exact Widths|intros i B;apply Below,Region;lia].
Qed.
End Qz2ddd.

Module Qz2dde.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz3 Qz8c Qz41 Qz1c5 Qzd4 Qz313 Qz50 Qz42 Qz5bc Qz601 Qz606 Qze3 Qz5 Qz3b6 Qz8f Qz81 Qz1.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Qz76e Qz4a Qz15a Qz68 Qz51 Qz67 Qz3a.
Import Qz76f Qz40 Qz1c Qz64 Qz5c Qze0 Qz26 Qz5f3 Qz173 Qze6.
Import panProps.
Import Qz778 Qz42.
Import Qz779 Qz2ddd Qz376 Qz36f.
Local Opaque evaluate guest_table.
Theorem counted_address_loop {F} tx records array tab n:forall ws j total(s t:state 64 F),
has_word s(strlit "tx")tx ->has_word s(strlit "al_addrs")array ->has_word s warm_index(n2w j) ->
has_word s(strlit "nal")(n2w n) ->has_word s(strlit "nkeys")(n2w total) ->
j+list.LENGTH ws=n ->w2n array+(n+1)*8<=w2n tab ->
decoded_address_inputs s tx records array tab n ->bounded_address_array s tab array(j+1) ->
stored_widths(memory s)records j ws ->(forall i,j<=i<n ->w2n(row_field records(n2w i))+8<=w2n array) ->
evaluate(listed_address_loop,s)=(None,t) ->has_word t(strlit "nkeys")(n2w(total+slots ws)).
Proof.
induction ws as[|width tail IH];intros j total s t T A I Nl Count Len Room Rows Old Widths Region Run;
assert(J:j<=n) by lia;
assert(Fit:w2n tab<18446744073709551616) by exact(w2n_lt tab);
assert(Small:n<INT_MIN 64) by(change(INT_MIN 64) with 9223372036854775808;lia);
assert(Cast:forall i,i<=n ->w2n(n2w i:word 64)=i) by(intros i Le;rewrite w2n_n2w;apply N.mod_small;change(dimword 64) with 18446744073709551616;lia);
change(evaluate(While listed_address_guard address_row_body,s)=(None,t)) in Run;
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite (listed_address_test s j n (Cast _ J)(Cast n ltac:(lia)) J Small I Nl) in Run;
[assert(Nj:j=n) by(cbn [list.LENGTH] in Len;lia);rewrite Nj,N.ltb_irrefl in Run;cbn in Run;injection Run as <-;cbn [slots fold_right];rewrite N.add_0_r;exact Count|].
cbn [list.LENGTH] in Len;assert(Lt:j<n) by lia;rewrite(proj2(N.ltb_lt _ _) Lt) in Run.
cbn [ValWord negb] in Run;change(bool_decide((n2w 1:word 64)=n2w 0)) with false in Run;cbn [negb] in Run.
destruct(clock s=?0) eqn:Tick in Run;[discriminate|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(address_row_body,dec_clock s)) as[[r|]u] eqn:Row in Run.
{ pose proof(byte_flow_sound address_row_body eq_refl _ _ _ Row) as Ex;destruct r;try discriminate;contradiction. }
destruct(counted_address_row (dec_clock s) u tx records array tab n j total width tail T A I Count Rows Old Lt Room Widths ltac:(intros;apply Region;lia) Row) as(Nk & Wr).
destruct(address_row_copies (dec_clock s) u tx records array tab n j T A I Rows Old Lt Room Row) as(Ru & Bu & Iu).
assert(Tu:has_word u(strlit "tx")tx) by(unfold has_word;rewrite(Qz42.framed_sound (strlit "tx") address_row_body eq_refl _ _ _ Row Logic.I);exact T).
assert(Au:has_word u(strlit "al_addrs")array) by(unfold has_word;rewrite(Qz42.framed_sound (strlit "al_addrs") address_row_body eq_refl _ _ _ Row Logic.I);exact A).
assert(Nu:has_word u(strlit "nal")(n2w n)) by(unfold has_word;rewrite(Qz42.framed_sound (strlit "nal") address_row_body eq_refl _ _ _ Row Logic.I);exact Nl).

replace(total+slots(width::tail)) with((total+width)+slots tail) by(unfold slots;cbn [fold_right];lia).
apply(IH (j+1)(total+width) u t Tu Au Iu Nu Nk ltac:(lia) Room Ru);[replace(j+1+1) with(j+2) by lia;exact Bu|exact Wr|intros i B;apply Region;lia|exact Run].
Qed.
End Qz2dde.

Module Qz2ddf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz3 Qz8c Qz41 Qz1c5 Qzd4 Qz313 Qz50 Qz42 Qz5bc Qz601 Qz606 Qze3 Qz5 Qz3b6 Qz8f Qz81 Qz1.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Qz76e Qz4a Qz15a Qz68 Qz51 Qz67 Qz3a.
Import Qz76f Qz40 Qz1c Qz64 Qz5c Qz150 Qze0 Qz26 Qz5f3 Qz173 Qze6.
Import panProps.
Import Qz778 Qz779 Qz3b8 Qz81 Qz150.
Import Qz77d Qz2dde Qz376 Qz36f Qz37c.
Theorem count_before_key_allocation {F}(s t:state 64 F) tx records array tab n be key ws:
has_word s(strlit "tx")tx ->has_word s(strlit "al_addrs")array ->has_word s(strlit "nal")(n2w n) ->
FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->memory s(be+n2w 32)%w=panSem.Word key ->
w2n key+27<=w2n tab ->w2n array+(n+1)*8<=w2n tab ->decoded_address_inputs s tx records array tab n ->
list.LENGTH ws=n ->stored_widths(memory s)records 0 ws ->
(forall i,i<n ->w2n(row_field records(n2w i))+8<=w2n array) ->
follows_route address_copy_path address_output_builder s after_listed_rows t ->has_word t(strlit "nkeys")(n2w(slots ws)).
Proof.
intros T A Nl Be Cell Low Room Rows Len Widths Region Path;rewrite address_builder_code in Path.
destruct Path as(q & u & [= <-] & Edge & q2 & v & [= <-] & D1 & q3 & w & [= <-] & D2 & q4 & z & [= <-] & Loop & _ & ->).
assert(Nwidth:list.LENGTH ws<=n) by lia;revert Len;inversion Edge;subst.
match goal with E:evaluate(first_address_store,s)=(None,u) |- _=>pose proof E as Put end.
pose proof(first_address_initialized s u tab array be key A Be Cell ltac:(lia) Low Put) as First.
assert(Ptr:eval s(Op asm.Add[Var Global(strlit "be");panLang.Const(n2w 32)])=Some(ValWord(be+n2w 32)%w)) by(cbn [eval extra.OPT_MMAP];rewrite Be;reflexivity).
destruct(copy_address_value s u (Var Local(strlit "al_addrs")) _ array _ key A Ptr Cell Put) as(_ & Keep).
assert(Ru:decoded_address_inputs u tx records array tab n) by(apply(decoded_address_frame s u tx records array tab n Rows);intros a L;apply Keep;intro Eq;rewrite Eq in L;lia).
assert(Wu:stored_widths(memory u)records 0 ws).
{ apply(transport_widths(memory s));[exact Widths|intros j Bound;apply Keep;intro Eq;specialize(Region j ltac:(lia));rewrite Eq in Region;lia]. }
destruct(store_keeps_bindings _ _ _ _ Put) as(Lu & _).
inversion D1;subst;match goal with E:eval _ (panLang.Const _) = Some _ |- _ =>cbn [eval] in E;injection E as <- end.
inversion D2;subst;match goal with E:eval _ (panLang.Const _) = Some _ |- _ =>cbn [eval] in E;injection E as <- end.
inversion Loop;subst;intro Len.
lazymatch goal with E:evaluate(listed_address_loop,?st)=(None,?last) |- _ =>
apply(counted_address_loop tx records array tab n ws 0 0 st last);[apply bind_other;[discriminate|apply bind_other;[discriminate|unfold has_word;rewrite Lu;exact T]]|
apply bind_other;[discriminate|apply bind_other;[discriminate|unfold has_word;rewrite Lu;exact A]]|apply bind_same|
apply bind_other;[discriminate|apply bind_other;[discriminate|unfold has_word;rewrite Lu;exact Nl]]|
apply bind_other;[discriminate|apply bind_same]|exact Len|exact Room|exact Ru|exact First|exact Wu|intros;apply Region;lia|exact E] end.
Qed.

Import Qz783 Qzc6a Qz63 Qz4f Qz159.
Theorem reservation_key_count {F}(s t:state 64 F) tx records array n be key:
code s=guest_table ->heap_ptr_at s array ->w2n array<=w2n heap_limit ->(n+1)*8<dimword 64 ->
has_word s(strlit "tx")tx ->has_word s(strlit "nal")(n2w n) ->FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->
memory s(be+n2w 32)%w=panSem.Word key ->w2n key+27<=w2n array ->
decoded_address_inputs s tx records array array n ->
(n=0 \/(located_widths s tx /\gas_cell s tx 216=panSem.Word(n2w n))) ->
follows_route(binding_tail::address_copy_path)address_array_allocation s after_listed_rows t ->
exists k,has_word t(strlit "nkeys")(n2w k) /\k<=92274688.
Proof.
intros C Hp Fit Small Tx Nl Be Val Low Rows Source (q & u & [= <-] & Edge & Path).
assert(SourceWidths:exists ws,list.LENGTH ws=n /\slots ws<=92274688 /\stored_widths(memory s)records 0 ws /\
forall i,i<n ->w2n(row_field records(n2w i))+8<=w2n array).
{ destruct Source as[->|[(p & count & ws & P & Q & Len & Bound & Stored & (h & fp & sp & (Heap & _) & _ & _ & Range) & _) Slot]].
- exists [];split;[reflexivity|split;[exact(N.le_0_l _)|split;[exact Logic.I|intros;lia]]].
- unfold gas_cell in P;rewrite(proj1 Rows) in P;injection P as <-.
rewrite Slot in Q;injection Q as <-;unfold heap_ptr_at in Hp;rewrite Hp in Heap;injection Heap as <-.
assert(Cast:w2n(n2w n:word 64)=n) by(rewrite w2n_n2w;apply N.mod_small;lia).
exists ws;rewrite Cast in Len;split;[exact Len|split;[exact Bound|split;[exact Stored|]]].
intros i I;apply Range;rewrite Cast,w2n_n2w,N.mod_small by lia;exact I. }
destruct SourceWidths as(ws & Len & Max & Widths & Region).
destruct(address_array_reserved s u array n C Hp Fit Nl Small Edge) as(A & Room & Limit & Mem & G & L).
exists(slots ws);split;[|exact Max].
apply(count_before_key_allocation u t tx records array (heap_next array(n2w((n+1)*8))) n be key ws);try assumption.
- unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Tx.
- unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Nl.
- rewrite G,FLOOKUP_UPDATE;exact Be.
- rewrite Mem;exact Val.
- lia.
- unfold decoded_address_inputs in *;rewrite Mem;destruct Rows as(H & R & All);split;[exact H|split;[exact R|]].
intros i I;destruct(All i I) as(B & k & Cell & K);split;[exact B|exists k;split;[exact Cell|lia]].
- rewrite Mem;exact Widths.
Qed.
End Qz2ddf.

Module Qz2de0.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb.
Import Qz781.
Import Qz782 Qz5c.
Import Qz778 Qz783.
Import Qz779 Qz76f.
Import Qz2317.
Lemma empty_key_count {F}(s t:state 64 F):
has_word s(strlit "nal")(n2w 0) ->follows_route address_copy_path address_output_builder s after_listed_rows t ->
has_word t(strlit "nkeys")(n2w 0).
Proof.
intros Nl Path;rewrite address_builder_code in Path.
destruct Path as(q & u & [= <-] & Edge & q2 & v & [= <-] & D1 & q3 & w & [= <-] & D2 & q4 & z & [= <-] & Loop & _ & ->).
inversion Edge;subst;match goal with E:evaluate(first_address_store,s)=(None,u) |- _=>pose proof E as Put end.
destruct(store_keeps_bindings _ _ _ _ Put) as(Lu & _).
inversion D1;subst;match goal with E:eval _ (panLang.Const _) = Some _ |- _=>cbn [eval] in E;injection E as <- end.
inversion D2;subst;match goal with E:eval _ (panLang.Const _) = Some _ |- _=>cbn [eval] in E;injection E as <- end.
inversion Loop;subst;lazymatch goal with E:evaluate(listed_address_loop,?st)=(None,?last)|-_=>assert(N:has_word st(strlit "nal")(n2w 0)) by(apply bind_other;[discriminate|apply bind_other;[discriminate|unfold has_word;rewrite Lu;exact Nl]]);rewrite(no_list_iterations st last (bind_same _ _ _) N E);apply bind_other;[discriminate|apply bind_same] end.
Qed.
Lemma empty_reservation_count {F}(s t:state 64 F) array:
code s=guest_table ->heap_ptr_at s array ->w2n array<=w2n heap_limit ->has_word s(strlit "nal")(n2w 0) ->
follows_route(binding_tail::address_copy_path)address_array_allocation s after_listed_rows t ->
has_word t(strlit "nkeys")(n2w 0).
Proof.
intros C Hp Fit Nl (q & u & [= <-] & Edge & Path).
destruct(address_array_reserved s u array 0 C Hp Fit Nl eq_refl Edge) as(_ & _ & _ & _ & _ & Lu).
apply(empty_key_count u t);[unfold has_word;rewrite Lu,FLOOKUP_UPDATE;exact Nl|exact Path].
Qed.
End Qz2de0.

Module Qz2de1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Import Qz1c2 Qz383 Qz3b8 Qz4f9.
Import Qzc57 Qzc5c Qzc56 Qzc59 Qz1392 Qze3 Qzf Qz32b Qz8b8 Qz54 Qz31b.
Import Qz5d5 Qz1766 Qz1656 Qz164a Qz1615 Qz1767 Qz1614 Qz1393.
Import Qz784 Qz19bd Qz19d2 Qz19c0 Qze1 Qz19bf Qz19cd Qz2e9 Qz31e Qz19be Qz161e Qz1dca Qz479 Qz4f5 Qze0 Qz1197 Qz1623 Qz19ce Qze50 Qz10ff Qzfc.
Import alignment.
Import Qz1dcb Qz4a.
Import Qz1010 Qzc14 Qz3ac Qz333 Qz5bf Qz318 Qz74 Qz170 Qz4f Qz67 Qz2ef Qzded Qz770 Qz479 Qz615 Qz60c Qz17c Qz1068 Qz10cb Qz378 Qz414 Qz416 Qz697 Qz41a Qz19cb Qzfd Qz9d Qz44f Qz7.
Import Qz19cc Qz1dcc Qz1643 Qz1393.
Import Qz1dcf Qz1dcd Qz1dce Qz55 Qze50 Qz19bf Qz1623 Qz19bd Qz1dca.
Import Qz4f5 Qzfc Qz161e Qz19be Qz19c0 Qz19ce Qz19cd Qz2e9 Qze0 Qz600 Qz3ad Qz784.
Import finite_map alist.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Import asm.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz8f Qz158 Qz50e Qz5b2 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz50c Qz50f Qz514 Qz184.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Import Qz5bc Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781 Qz782 Qz1010 Qz5f3 Qz101c Qz1011 Qz1019 Qz32a Qz18b6 Qz19cc Qz19c0 Qz1197 Qz15e8 Qz161b Qzfe5 Qz42 Qz150.
Import Qz13a3 Qzf7 Qz19cd Qz161e Qz1e Qz1393 Qz600 Qz159 Qz144e Qzc5b Qz19ce Qz479.
Import Qz1dc8 Qz1dcb Qz1dcc Qz1dcd Qz1dce Qz19d2 Qz784.
Import Qz1643 Qz1626 Qz1615 Qz19bd Qz19bf Qz1623 Qze50.
Import extra.
Import Qz1e Qz81 Qz44a Qz18 Qz608 Qz453 Qz44b Qz1253 Qz1014 Qz1254 Qz4f9 Qz1 Qz5 Qz3 Qz67 Qz4f Qz2ef Qz8f Qz2ac.
Import Qz7 Qz624 Qz625 Qz927 Qz1c3 Qzfdf Qz3ab Qz31e Qz3ac Qz23 Qz450 Qze1 Qze3 Qz55 Qz382 Qz31b.
Import Qz13a3 Qz1256 Qz44f Qz41a Qz44e.
Import Qz1dd7 Qz1dd6 Qz159 Qz1dd9 Qz15e7 Qz1615 Qze50 Qzf7 Qz19ce Qz161e Qze0 Qzfc Qz150 Qz1744 Qz5d5.
Import Qz15c7 Qz15e6 Qz1df1 Qz1df2 Qz1def Qzad2 Qz1dec Qz1df9 Qz1623.
Import Qz1dfe Qz6fb Qz1dfc Qz19be Qz19bf Qz5a4 Qz6a4.
Import Qz1ddb Qz1dcd Qz1dcf Qz1dcc Qz1dcb Qz1e07 Qz1010 Qz101e Qzc14 Qz50 Qz1d2c.

Import Qz2ddf Qz2de0 Qz2dd6 Qz2323 Qz2322 Qz2324 Qz231a Qz76f Qz76e Qz2319 Qz2318 Qz1dd0 Qz5be Qz5bd Qz2db Qz319 Qz3ae Qz17c Qz783 Qz77d Qz784 Qz3b8 Qz161d Qzb04 Qz318 Qz3ad Qze79 Qz173 Qz19d2 Qz41 Qz1e05 Qz1dfb Qz5f7 Qz148f Qz7c1 Qz670 Qz1941 Qz15e5 Qz459 Qz454 Qz32d Qz330 Qz44d Qz8ad Qz231e Qzc6a Qz37e Qz63 Qzd4 Qz4a.
Open Scope N_scope.
Fixpoint route_marks_off(ds:list lexical_edge)(mark:prog 64->bool)(p:prog 64):bool:=match ds with
|[]=>true
|d::rest=>negb(mark p) &&(match d with seq_second|binding_tail|declaration_tail=>true|_=>false end) &&
match descend d p with Some q=>route_marks_off rest mark q|None=>false end end.
Example lr_checks:
first_before array_mark mark_msg environment_allocation=Some address_array_allocation /\
first_before(binding_name "al_keys")mark_msg address_array_allocation=Some after_listed_rows /\
route_marks_off(binding_tail::address_copy_path)(binding_name "al_keys")address_array_allocation=true /\
spine_slot mark_msg(strlit "al_addrs")after_listed_rows=true /\spine_slot mark_msg(strlit "nal")after_listed_rows=true /\
spine_slot(binding_name "al_keys")(strlit "te")address_array_allocation=true /\
check_marks [] after_listed_rows=true /\writes_other_heap after_listed_rows=true /\
excludes_site mem_init_mark after_fork_routine after_listed_rows=true /\
forallb(excluded_entry(binding_name "m")Qz3ad.writer_family)(functions guestAst)=true /\
binding_name "m" msg_node=true /\
keeps_key(strlit "heap_ptr")(fun _=>false)listed_address_loop=true /\
decls_good store_good Qz1e.entry_call=true /\
spine_slot mark_msg(strlit "nkeys")after_listed_rows=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma after_dec_path {F} mark target(u s:state 64 F) k sh e b:mark(Dec k sh e b)=false ->
caller_path mark target u(Dec k sh e b)s ->exists v,eval s e=Some v /\sh=shape_of v /\caller_path mark target u b(set_var k v s).
Proof. intros No Path;inversion Path;subst;try congruence;eauto. Qed.

Lemma caller_route {F} ds mark goal(t:state 64 F):forall p s,route_marks_off ds mark p=true ->unique_route ds mark p goal ->
caller_path mark goal t p s ->follows_route ds p s goal t.
Proof.
induction ds as[|d rest IH];intros p s Off U Path.
- cbn[unique_route]in U;destruct U as[-> Mk].
inversion Path;subst;first[split;reflexivity|congruence].
- cbn[route_marks_off]in Off;repeat rewrite andb_true_iff in Off;destruct Off as((Nm & Kd) & Rest).
apply negb_true_iff in Nm.
cbn[unique_route]in U;destruct(descend d p)as[q|]eqn:D;[|contradiction].
destruct d;try discriminate Kd;destruct p;try discriminate D;cbn[descend]in D;injection D as <-.
+ destruct(after_seq_path _ _ _ _ _ _ Nm Path)as(mid & E & P').
exists p2,mid;split;[reflexivity|split;[exact(seq_right_run _ _ _ _ E)|exact(IH _ _ Rest(proj2 U)P')]].
+ destruct(after_dec_path _ _ _ _ _ _ _ _ Nm Path)as(v & Ev & Sh & P').
eexists _,_;split;[reflexivity|split;[exact(dec_run _ _ _ _ _ _ Ev Sh)|exact(IH _ _ Rest(proj2 U)P')]].
+ destruct(cut_binding_edge _ _ _ _ _ _ _ _ _ Nm Path)as(pc & ls & rt & val & z & _ & _ & Edge & P').
eexists _,_;split;[reflexivity|split;[exact Edge|exact(IH _ _ Rest(proj2 U)P')]].
Qed.

Definition array_alloc_mark(p:prog 64):=match p with
|DecCall k One f _ _=>bool_decide(k=strlit "al_addrs") &&bool_decide(f=strlit "alloc")
|_=>false end.
Example array_alloc_closed:
forallb(excluded_entry array_alloc_mark arena_family)(functions guestAst)=true /\
forallb(excluded_entry array_alloc_mark init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem array_allocation_heap {F}(start u:state 64 F)lower hp:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->reached Qz1e.entry_call start address_array_allocation u ->
lower<=clock u ->heap_ptr_at u hp ->aligned 3 hp /\w2n hp<=w2n heap_limit.
Proof.
intros M B U P At Cut Ptr.
destruct array_alloc_closed as(C & I).
assert(A:guest_arenas u).
{ refine(paired_source_arena array_alloc_mark start u address_array_allocation lower C I eq_refl eq_refl _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct A as(h & fp & sp & (H & _) & _ & Lim & _ & _ & _ & Al & _).
unfold heap_ptr_at in Ptr;rewrite Ptr in H;injection H as <-;exact(conj Al Lim).
Qed.

Lemma warm_binding_locals {F}(a sn s1:state 64 F) mv tab:
mapped a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->reached msg_node a aa_node sn ->
child_run aa_node sn aa_cont s1 ->heap_ptr_at sn tab ->
(forall k,k<>strlit "aa" ->k<>strlit "m" ->FLOOKUP(locals s1)k=FLOOKUP(locals a)k) /\w2n mv+176<=w2n tab<=w2n heap_limit /\
forall x,w2n x+8<=w2n mv ->memory s1 x=memory a x.
Proof.
intros M H Lim At Edge Htab.
destruct(reached_address_table a sn(proj1 M)At)as(cont & bound & [= <-] & Binds & Tail).
change(follows_route (List.repeat seq_second 7)msg_cont bound aa_node sn)in Tail.
change(child_run(DecCall(strlit "m")One(strlit "msg_new")[]msg_cont)a msg_cont bound)in Binds.
assert(Fn:FLOOKUP guest_table(strlit "msg_new")=Some([],(function_body guestFn_msg_new,One)))by(vm_compute;reflexivity).
assert(Diff:forall ls rt,~Qz81.entry_call a(strlit "msg_new")[]msg_cont ls rt).
{ intros ls rt(vs & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as E;vm_compute in E;discriminate. }
destruct(constructor_tail_effect a bound (strlit "m")(strlit "msg_new")[]msg_cont mv M H Lim eq_refl Diff Binds)
as(pc & ls & rt & ret & z & (vs & Args & Look & Tick) & Run & -> & Older & top & Top & Grow & Max).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(msg_new_heap(set_locals ls(dec_clock a))z ret mv(proj1 M)H Run)as(Nxt & ->).
set(b:=set_var(strlit "m")(ValWord mv)(set_locals(locals a)z))in *.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Run M)).
destruct(record_stores_keep_older_cells 7 (strlit "m")176(fun _=>false) msg_cont aa_node message_stores_checked b sn mv Tail Mb
ltac:(apply bind_same) ltac:(change(w2n heap_limit)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia))
as(Lsn & Gsn & _ & _ & Low).
unfold heap_ptr_at in Htab;rewrite Gsn in Htab;change(heap_ptr_at z tab)in Htab.
unfold heap_ptr_at in Nxt,Htab;rewrite Htab in Nxt;injection Nxt as Eq.
assert(Room:w2n mv+176<=w2n tab).
{ rewrite Eq;apply(heap_next_ge mv (n2w 176));change(w2n(n2w 176:word 64))with 176;
change(w2n heap_limit)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia. }
change(heap_ptr_at z top)in Top;unfold heap_ptr_at in Top;rewrite Htab in Top;injection Top as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Faa:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))by(vm_compute;reflexivity).
assert(Daa:forall ls rt,~Qz81.entry_call sn(strlit "htab_new")(constructor_operands 20 32)aa_cont ls rt).
{ intros ll rr(vv & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Faa L)as E;vm_compute in E;discriminate. }
rewrite aa_node_shape in Edge.
destruct(constructor_tail_effect sn s1 (strlit "aa")(strlit "htab_new")(constructor_operands 20 32)aa_cont tab Ms ltac:(unfold heap_ptr_at;rewrite Gsn;exact Htab) Max eq_refl Daa Edge)
as(pc2 & ls2 & rt2 & ret2 & z2 & _ & _ & E2 & Old2 & _).
split;[intros k Ka Km;rewrite E2,set_var_key by(intro Q;apply Ka;exact(eq_sym Q));change(FLOOKUP(locals sn)k=FLOOKUP(locals a)k);rewrite Lsn;unfold b;rewrite set_var_key by(intro Q;apply Km;exact(eq_sym Q));reflexivity|].
split;[lia|intros x X;rewrite(Old2 x ltac:(lia)),(Low x ltac:(lia));exact(Older x X)].
Qed.

Example loop_keeps:
Qzc14.keeps_local(strlit "al_addrs")listed_address_loop=true /\Qzc14.keeps_local(strlit "nal")listed_address_loop=true /\
forallb(Qz17c.entry_ok(strlit "heap_ptr")(fun _=>false))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

(* the al_keys binding state: heap at the end of the address array, al_addrs and nal unchanged *)
Lemma listed_entry_state {F}(u t:state 64 F) array n:
code u=guest_table ->heap_ptr_at u array ->w2n array<=w2n heap_limit ->has_word u(strlit "nal")(n2w n) ->(n+1)*8<dimword 64 ->
follows_route(binding_tail::address_copy_path)address_array_allocation u after_listed_rows t ->
heap_ptr_at t(heap_next array(n2w((n+1)*8))) /\has_word t(strlit "al_addrs")array /\has_word t(strlit "nal")(n2w n) /\
w2n array+(n+1)*8<=w2n(heap_next array(n2w((n+1)*8))) /\w2n(heap_next array(n2w((n+1)*8)))<=w2n heap_limit.
Proof.
intros C H Fit Nl Small(q & u1 & [= <-] & Edge & Path).
destruct(address_array_reserved u u1 array n C H Fit Nl Small Edge)as(A & Room & Limit & _ & G & L).
destruct loop_keeps as(Ka & Kn & Closed).
assert(Kloop:Qz17c.keeps_key(strlit "heap_ptr")(fun _=>false)listed_address_loop=true)by(vm_compute;reflexivity).
rewrite address_builder_code in Path.
destruct Path as(q2 & w1 & [= <-] & E1 & q3 & w2 & [= <-] & E2 & q4 & w3 & [= <-] & E3 & q5 & w4 & [= <-] & E4 & _ & ->).
inversion E1;subst;match goal with S:?l=(None,_)|- _=>lazymatch l with context[first_address_store]=>
destruct(store_keeps_bindings _ _ _ _ S)as(L1 & G1) end end.
inversion E2;subst;inversion E3;subst.
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root address_array_allocation u)Edge)E1)E2)E3)as Rst.
pose proof(path_code _ _ C _ _ Rst)as Cst.
inversion E4;subst;match goal with R:?f(listed_address_loop,?st)=(None,?fin)|- _=>
pose proof(run_keeps_key(strlit "heap_ptr")(fun _=>false)Closed(listed_address_loop,st)Cst Kloop _ _ R)as Kh;
pose proof(keeps_local_sound(strlit "al_addrs")(listed_address_loop,st)Ka _ _ R(or_introl eq_refl))as La;
pose proof(keeps_local_sound(strlit "nal")(listed_address_loop,st)Kn _ _ R(or_introl eq_refl))as Ln end.
cbn[snd]in Kh,La,Ln.
split;[|split;[|split;[|split;[exact Room|exact Limit]]]].
- unfold heap_ptr_at;rewrite Kh;change(FLOOKUP(globals w1)(strlit "heap_ptr")=Some(ValWord(heap_next array(n2w((n+1)*8)))));
rewrite G1,G,FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|contradiction No;reflexivity].
- unfold has_word;rewrite La,!set_var_key by(unfold warm_index;discriminate);rewrite L1,L,FLOOKUP_UPDATE.
destruct(decide _)as[_|No];[reflexivity|contradiction No;reflexivity].
- unfold has_word;rewrite Ln,!set_var_key by(unfold warm_index;discriminate);rewrite L1,L,FLOOKUP_UPDATE.
destruct(decide _)as[Q|_];[discriminate Q|exact Nl].
Qed.


Lemma slot_offset(array:word 64) j:w2n array+8*j+8<dimword 64 ->w2n(indexed_word array(n2w j)8)=w2n array+8*j.
Proof. intros B;unfold indexed_word;rewrite word_mul_n2w,frame_slot_offset;lia. Qed.

(* what the reached address-array allocation must supply: the count, the beneficiary key (above the sponge
   frontier, below the array) and, for a positive count, the decoded rows and the tx+216 count cell *)
Definition allocation_inputs {F}(u:state 64 F)(array:word 64):=exists n be key,
has_word u(strlit "nal")(n2w n) /\(n+1)*8<dimword 64 /\
FLOOKUP(globals u)(strlit "be")=Some(ValWord be) /\memory u(be+n2w 32)%w=panSem.Word key /\
w2n key+27<=w2n array /\w2n sponge_frontier<=w2n key /\
(0<n ->exists tx records,has_word u(strlit "tx")tx /\decoded_address_inputs u tx records array array n /\
gas_cell u tx 216=panSem.Word(n2w n) /\located_widths u tx).

(* warming_listed_rows at the msg_new binding, from the located decoded keys at the te_new binding *)
Theorem environment_listed_rows {F}(start e a:state 64 F) lower mv tx:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
good_locals store_good start ->
reached Qz1e.entry_call start environment_allocation e ->
caller_path mark_msg msg_node a environment_allocation e ->lower<=clock a ->
heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->
has_word e(strlit "tx")tx ->located_keys e tx(fun k=>w2n sponge_frontier<=w2n k) ->
(forall u array,caller_path array_mark address_array_allocation u environment_allocation e ->heap_ptr_at u array ->
allocation_inputs u array) ->
warming_listed_rows a /\exists k,has_word a(strlit "nkeys")(n2w k) /\k<=92274688.
Proof.
intros M B U Sv Gs Re Path Ta Ha Hl Tx K Inputs.
set(P0:=fun k:word 64=>w2n sponge_frontier<=w2n k).
destruct lr_checks as(F1 & F2 & Off & SlA & SlN & SlTe & Marks & Pure & NoMem & ExM & ObsM & _ & Decls & SlK).
destruct output_floor_checks as(_ & Closed & _).
destruct(split_caller_path _ _ _ _ _ _ _ Path F1)as(u & PE & PU).
pose proof(reached_trans _ _ _ _ _ _ Re(cut_path_reaches _ _ _ _ _ PE))as Ru.
pose proof(path_code _ _(proj1 M)_ _ Ru)as Cu.
assert(Tu:lower<=clock u)by(pose proof(path_clock_bound _ _ _ _(cut_path_reaches _ _ _ _ _ PU));lia).
destruct(transaction_permanent_floor start u address_array_allocation M B eq_refl Ru)as(array & H & ArrLo & _).
assert(Hu:heap_ptr_at u array)by exact H.
destruct(array_allocation_heap start u lower array M B U Sv Ru Tu Hu)as(Al & Lim).
destruct(Inputs u array PE Hu)as(n & be & key & Nl & Small & Be & Cell & Low & BeneK & Rows).
(* keyed rows at al_addrs *)
pose proof K as(L & _).
pose proof L as(p' & n' & ws & _ & _ & _ & _ & _ & (hp & fp & sp & Ptr & Ok & Room & Region) & _).
assert(Band:row_key_band e tx hp).
{ split;[exact Room|].
intros q nn Bq Bn j J;destruct(row_key_cell_bounds e tx q nn j L Bq Bn J)as(hp' & fp' & sp' & Ptr' & _ & _ & Hi).
destruct Ptr as(Hp & _);destruct Ptr' as(Hp' & _);rewrite Hp in Hp';injection Hp' as <-;exact Hi. }
assert(He:exists h,heap_ptr_at e h /\w2n hp<=w2n h /\w2n h<=w2n heap_limit).
{ exists hp;split;[exact(proj1 Ptr)|split;[lia|destruct Ok as(_ & Up & _);change(w2n hp<=2952790016)in Up;change(w2n hp<=2952790016);lia]]. }
destruct(environment_array_keys start e u tx hp P0 M Re PE Tx(proj2 K)Band He)as(Txu & Ku).
set(stop:=heap_next array(n2w((n+1)*8))).
(* through the copy loop to the al_keys binding *)
destruct(split_caller_path _ _ _ _ _ _ _ PU F2)as(t & PUT & PTA).
pose proof(caller_route _ _ _ t address_array_allocation u Off address_array_route PUT)as Route.
destruct(listed_entry_state u t array n Cu Hu Lim Nl Small Route)as(Ht & Aat & Nat & RoomS & LimS).
fold stop in Ht,RoomS,LimS.
assert(ArrStop:w2n array<=w2n stop)by lia.
assert(Rows':n=0 \/exists records,has_word u(strlit "tx")tx /\decoded_address_inputs u tx records array stop n /\keyed_rows u records n P0).
{ destruct(N.eq_dec n 0)as[Z|NZ];[left;exact Z|right].
destruct(Rows ltac:(lia))as(tx' & records & Tx' & Ins & G216 & _).
unfold has_word in Tx',Txu;rewrite Txu in Tx';injection Tx' as <-.
exists records;split;[exact Txu|split;[exact(decoded_inputs_mono u tx records array array stop n Ins ArrStop)|]].
destruct Ins as(B208 & _ & _).
pose proof(Ku records(n2w n)B208 G216)as Kr.
rewrite w2n_n2w,N.mod_small in Kr by(change(dimword 64)with 18446744073709551616 in *;lia);exact Kr. }
assert(KeyStop:w2n key+27<=w2n stop)by lia.
assert(Ss:w2n(heap_next array(n2w((n+1)*8)))<=w2n stop)by(unfold stop;lia).
assert(Arr:bounded_address_array t stop array(n+1) /\keyed_slots t array(n+1)P0).
{ destruct Rows' as[Z|(records & Txr & Ins & Kr)].
- exact(keyed_reserved_addresses u t tx(n2w 0)array stop n be key P0 Cu Hu Lim Small Nl Be Cell KeyStop BeneK Ss(or_introl Z)Route).
- exact(keyed_reserved_addresses u t tx records array stop n be key P0 Cu Hu Lim Small Nl Be Cell KeyStop BeneK Ss(or_intror(conj Txr(conj Ins Kr)))Route). }
destruct Arr as(Bounded & Keyed).
(* te, sponge layout and local shapes at the al_keys binding *)
destruct(transaction_environment_precedes_addresses start u array M B Ru Hu)as(te0 & Teu & TeR).
assert(Tet:has_word t(strlit "te")te0)by(unfold has_word in *;rewrite(spine_slot_sound _ _ _ _ _ _ PUT SlTe);exact Teu).
pose proof(reached_trans _ _ _ _ _ _ Ru(cut_path_reaches _ _ _ _ _ PUT))as Rt.
pose proof(path_mapped _ _ _ _ M Rt)as Mt.
pose proof(initialized_environment_sponge_after start e after_listed_rows t M B Re
(reached_trans _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ PE)(cut_path_reaches _ _ _ _ _ PUT)))as Lay.
destruct(reached_good_locals store_good guest_store_good Qz1e.entry_call start after_listed_rows t(proj1 M)Decls Gs Rt)as(Gt & _).
(* the heap at msg_new is above the array *)
assert(NoInit:forall q st args,reached after_listed_rows t q st ->calls_here q(strlit "mem_init")args ->False).
{ intros q st args R Here;pose proof(excluded_reach _ _ Closed _ _ _ _(proj1 Mt)NoMem R)as Absent.
destruct q;cbn [calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Absent. }
assert(Ft:pointer_property(above_floor(w2n stop))t)by(exists stop;split;[exact Ht|lia]).
destruct(runtime_heap_floor after_listed_rows t(w2n stop)(proj1 Mt)NoInit(binding_name "m")ExM Marks Pure Ft msg_node a
(cut_path_reaches _ _ _ _ _ PTA)ObsM)as(ha & Hha & Lha & _).
unfold heap_ptr_at in Ha;rewrite Ha in Hha;injection Hha as <-.
pose proof(path_mapped _ _ _ _ Mt(cut_path_reaches _ _ _ _ _ PTA))as Ma.
assert(Aa:has_word a(strlit "al_addrs")array)by(unfold has_word in *;rewrite(spine_slot_sound _ _ _ _ _ _ PTA SlA);exact Aat).
assert(Na:has_word a(strlit "nal")(n2w n))by(unfold has_word in *;rewrite(spine_slot_sound _ _ _ _ _ _ PTA SlN);exact Nat).
(* the nkeys count *)
assert(Nk:exists k,has_word t(strlit "nkeys")(n2w k) /\k<=92274688).
{ destruct(N.eq_dec n 0)as[Z|NZ].
- subst n;exists 0;split;[exact(empty_reservation_count u t array Cu Hu Lim Nl Route)|lia].
- destruct(Rows ltac:(lia))as(tx' & records & Tx' & Ins & G216 & Lw).
exact(reservation_key_count u t tx' records array n be key Cu Hu Lim Small Tx' Nl Be Cell Low Ins(or_intror(conj Lw G216))Route). }
split;[|destruct Nk as(k & Nkt & Kb);exists k;split;[unfold has_word in *;rewrite(spine_slot_sound _ _ _ _ _ _ PTA SlK);exact Nkt|exact Kb]].
(* the listed rows *)
intros sn s1 tab Rsn Edge Htab.
destruct(warm_binding_locals a sn s1 mv tab Ma Ha Hl Rsn Edge Htab)as(Loc & Room2 & Older).
pose proof(path_mapped _ _ _ _ Ma(reached_child _ _ _ _ _ _ Rsn Edge))as M1.
exists(n2w n);split;[rewrite Loc by discriminate;exact Na|].
split;[rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616 in *;lia);change(dimword 64)with 18446744073709551616 in Small;lia|].
intros s j Ls Ms Ds Is J.
rewrite w2n_n2w,N.mod_small in J by(change(dimword 64)with 18446744073709551616 in *;lia).
destruct(Bounded j J)as(SlotRoom & key0 & Mt0 & K27).
destruct(Keyed j J)as(k0 & Mk & Pk).
rewrite Mt0 in Mk;injection Mk as <-.
set(slot:=indexed_word array(n2w j)8)in *.
assert(SlotOff:w2n slot=w2n array+8*j).
{ apply slot_offset;change(dimword 64)with 18446744073709551616;change(w2n heap_limit)with 2952790016 in LimS;lia. }
assert(As:has_word s(strlit "al_addrs")array).
{ unfold has_word;rewrite(Ls(strlit "al_addrs")ltac:(discriminate)),Loc by discriminate;exact Aa. }
unfold P0 in Pk;change(w2n sponge_frontier)with 2701132496 in Pk.
exists key0;split;[|split;[change(w2n(n2w 88:word 64))with 88;lia|lia]].
change(eval s(panLang.Load One(indexed_address(strlit "al_addrs")(strlit "i")8))=Some(ValWord key0)).
cbn[eval];rewrite(indexed_eval s _ _ array(n2w j)8 As Is).
unfold mem_load;cbn[mem_load_f].
assert(Dom:pred_set.IN slot(memaddrs s)).
{ rewrite Ds,(proj2 M1).
unfold slot,indexed_word;rewrite word_mul_n2w.
apply(fresh_word_domain array(j*8));[change(w2n sponge_frontier)with 2701132496 in ArrLo;unfold sourceBase;lia|apply N.mod_mul;discriminate|
change scratchStart with 2952790016;change(w2n heap_limit)with 2952790016 in LimS;lia|exact Al]. }
assert(Wf:is_wf_shape(structs s)One=true)by reflexivity.
rewrite Wf;cbn[ValWord];fold slot.
destruct(classical_dec(pred_set.IN slot(memaddrs s)))as[_|No];[|contradiction].
assert(Mid:memory s slot=memory s1 slot).
{ apply Ms;unfold contained_word;change(w2n(n2w 88:word 64))with 88;change(w2n sponge_frontier)with 2701132496 in ArrLo;lia. }
assert(Fr:memory a slot=memory t slot).
{ apply(listed_slot_frame t stop te0 sponge_state_address sponge_pad_address slot Mt Ht LimS Lay Tet ltac:(lia) ltac:(lia) ltac:(lia) Gt a PTA). }
rewrite Mid,(Older slot ltac:(lia)),Fr,Mt0;reflexivity.
Qed.
End Qz2de1.

Module Qz2de2.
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
Import Qz161e Qz161d Qz479 Qz44f Qz41a Qz159 Qz4f Qz4a Qze79 Qzb04 Qz1 Qz2dd6 Qz2dd7 Qz2dd8 Qz1218 Qzfc Qz173 Qz18b6 Qz1010 Qz1011 Qz1623 Qze0 Qz18 Qze3 Qz81 Qze1 Qzd4 Qz5 Qz170 Qz19d2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz2ddb Qz2ddc Qz784 Qz2de1 Qz2324 Qz2323 Qz1d7b Qz783 Qz3b8 Qz2318 Qz785 Qz1dd0 Qz7c1 Qz1e Qz5d5 Qz2ac Qz19d2 Qz77d Qze7d Qz31e Qz3ae Qz3ac Qz1010 Qz318 Qz333 Qz5be Qz231a Qz3ad Qz31b Qz3 Qz2f2 Qz197 Qzded.
Example count_pointer_slots:
spine_slot array_mark(strlit "te")environment_tail=true /\
spine_slot(binding_name "al_keys")(strlit "tx")address_array_allocation=true /\
spine_slot mark_msg(strlit "te")after_listed_rows=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma environment_pointer_at_array {F}(e u:state 64 F)te:
mapped e ->heap_ptr_at e te ->
caller_path array_mark address_array_allocation u environment_allocation e ->has_word u(strlit "te")te.
Proof.
intros M H Path;rewrite(proj2 after_edit_shape)in Path.
destruct(cut_binding_edge array_mark address_array_allocation u e (strlit "te") One (strlit "te_new") [] environment_tail eq_refl Path)
as(pc & ls & rt & val & z & (vs & _ & L & _) & Run & _ & Tail).
assert(Fn:FLOOKUP guest_table(strlit "te_new")=Some([],(function_body guestFn_te_new,One)))by(vm_compute;reflexivity).
pose proof(mapped_body e _ _ _ _ _ _ _ _ (proj1 M) Fn L)as ->.
destruct(Qzded.new_environment_heap_prefix(set_locals ls(dec_clock e))z val(proj1 M)Run)as(h & Name & -> & _).
change(heap_ptr_at e h)in Name;unfold heap_ptr_at in H,Name;rewrite H in Name;injection Name as <-.
unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Tail (proj1 count_pointer_slots)).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem ordinary_environment_creation_count {F}(start e a:state 64 F)lower tx te:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
good_locals size_good e ->good_locals store_good start ->
reached Qz1e.entry_call start environment_allocation e ->caller_path mark_msg msg_node a environment_allocation e ->
lower<=clock a ->has_word e(strlit "tx")tx ->heap_ptr_at e te ->w2n sponge_frontier<=w2n tx ->
w2n tx+8<=w2n te ->gas_cell e tx 0<>panSem.Word(n2w 4) ->
(forall u array,caller_path array_mark address_array_allocation u environment_allocation e ->heap_ptr_at u array ->
exists n,has_word u(strlit "nal")(n2w n) /\(n+1)*8<dimword 64) ->
has_word a(strlit "te")te /\(forall mv,heap_ptr_at a mv ->w2n te+200<=w2n mv) /\gas_cell a te 152=panSem.Word(n2w 0).
Proof.
intros M Base U P Ge Gs Re Path Time Tx Hte Low Old Tag Count.
pose proof(path_mapped _ _ _ _ M Re)as Me.
destruct lr_checks as(F1 & F2 & Off & _ & _ & SlTe & Marks & Pure & NoMem & ExM & ObsM & _ & Decls & _).
destruct(split_caller_path _ _ _ _ _ _ _ Path F1)as(u & PE & PU).
destruct(split_caller_path _ _ _ _ _ _ _ PU F2)as(t & PT & PA).
pose proof(reached_trans _ _ _ _ _ _ Re(cut_path_reaches _ _ _ _ _ PE))as Ru.
pose proof(reached_trans _ _ _ _ _ _ Ru(cut_path_reaches _ _ _ _ _ PT))as Rt.
pose proof(path_mapped _ _ _ _ M Ru)as Mu.
pose proof(path_mapped _ _ _ _ M Rt)as Mt.
pose proof(caller_route _ _ _ t address_array_allocation u Off address_array_route PT)as Route.
destruct(transaction_permanent_floor start u address_array_allocation M Base eq_refl Ru)as(array & Hu & _).
assert(Tu:lower<=clock u)by(pose proof(path_clock_bound _ _ _ _(cut_path_reaches _ _ _ _ _ PU));lia).
destruct(array_allocation_heap start u lower array M Base U P Ru Tu Hu)as(_ & Limit).
destruct(Count u array PE Hu)as(n & Nal & Fit).
pose proof(environment_pointer_at_array e u te Me Hte PE)as Teu.
destruct(transaction_environment_precedes_addresses start u array M Base Ru Hu)as(te' & Te' & Room).
unfold has_word in Te';rewrite Teu in Te';injection Te' as <-.
destruct(transaction_environment_heap start e environment_allocation M Base eq_refl Re)as(h0 & H0 & _ & Limit0 & Al).
unfold heap_ptr_at in Hte;rewrite Hte in H0;injection H0 as <-.
assert(Hlim:w2n te<=w2n heap_limit)by exact Limit0.
pose proof(initialized_count_after_addresses e u t te array n Me Ge Hte Al Room PE Hu Limit Nal Fit Route)as Zero.
destruct(listed_entry_state u t array n(proj1 Mu)Hu Limit Nal Fit Route)as(Ht & _ & _ & End & EndLim).
assert(Tet:has_word t(strlit "te")te)by(unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ PT SlTe);exact Teu).
destruct count_pointer_slots as(_ & TxS & TeS).
assert(Txt:has_word t(strlit "tx")tx).
{ unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ PT TxS),(spine_slot_sound _ _ _ _ _ _ PE Qz2324.environment_tx_slot);exact Tx. }
assert(Head:gas_cell t tx 0=gas_cell e tx 0).
{ unfold gas_cell;rewrite(proj1 WORD_ADD_0).
destruct Route as(q & b & [= <-] & Edge & Build).
destruct(address_array_reserved u b array n(proj1 Mu)Hu Limit Nal Fit Edge)as(Arr & _ & _ & Mem & _).
pose proof(path_mapped _ _ _ _ Mu(reached_child _ _ _ _ _ _ (reached_root _ _) Edge))as Mb.
rewrite(mapped_address_builder b t array tx Mb Arr ltac:(lia) Build),Mem.
exact(environment_to_array_cell start e u tx te M Re PE Hte Old Hlim). }
pose proof(initialized_environment_sponge_after start e after_listed_rows t M Base Re
(reached_trans _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ PE)(cut_path_reaches _ _ _ _ _ PT)))as Lay.
pose proof(proj1(reached_good_locals store_good guest_store_good _ _ _ _(proj1 M)Decls Gs Rt))as Gt.
split;[unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ PA TeS);exact Tet|].
split.
{ intros mv Ha.
destruct output_floor_checks as(_ & Closed & _).
assert(NoInit:forall q st args,reached after_listed_rows t q st ->calls_here q(strlit "mem_init")args ->False).
{ intros q st args R Here;pose proof(excluded_reach _ _ Closed _ _ _ _(proj1 Mt)NoMem R)as Absent.
destruct q;cbn [calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Absent. }
set(stop:=heap_next array(n2w((n+1)*8)))in *.
assert(Ft:pointer_property(above_floor(w2n stop))t)by(exists stop;split;[exact Ht|lia]).
destruct(runtime_heap_floor after_listed_rows t(w2n stop)(proj1 Mt)NoInit(binding_name "m")ExM Marks Pure Ft msg_node a
(cut_path_reaches _ _ _ _ _ PA)ObsM)as(h & Hha & Lha & _).
unfold heap_ptr_at in Ha;rewrite Ha in Hha;injection Hha as <-;lia. }
exact(creation_count_at_message t a _ te tx _ _ Mt Ht EndLim Lay Gt Tet Txt Low Old ltac:(lia) ltac:(rewrite Head;exact Tag) Zero PA).
Qed.
End Qz2de2.

Module Qz2de3.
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
Import Qz1e Qz81 Qz13a3 Qze3 Qz1 Qz173 Qz1014 Qzb04 Qz161d Qz1623 Qze0 Qz3b8 Qz4fa Qz1253 Qzbb4 Qz2316 Qzd2a Qz44f Qz31b Qz5d5 Qz63 Qzc6a Qz231a Qz231e Qz41 Qz18 Qz5 Qz3 Qz450 Qzd4 Qz37e Qz23 Qz2ac Qz159 Qz4a Qzbb5 Qzbb3.
Open Scope N_scope.
Local Opaque guestAst guest_table.



Import Qz2dd2 Qz37c Qz375 Qz36f.
Import Qz2dd3 Qz2324 Qz2dcb Qz231c Qz231d Qz778 Qz783 Qz784 Qz2318 Qz2323 Qz785 Qz77f Qz231a Qz2322 Qz2dd4 Qz5f7 Qz318 Qzf7 Qz31b Qz174a Qz1c2 Qz2dc9 Qze7.
Import Qz459 Qz454 Qz150 Qze1 Qz4f.
Local Example array_arena_exclusions:
forallb(excluded_entry array_mark arena_family)(functions guestAst)=true /\
forallb(excluded_entry array_mark init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma environment_array_heap_order {F}(start e u:state 64 F)hp array:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start environment_allocation e ->
caller_path array_mark address_array_allocation u environment_allocation e ->
heap_ptr_at e hp ->heap_ptr_at u array ->w2n hp+200<=w2n array.
Proof.
intros M B Re Path H A.
pose proof(reached_trans _ _ _ _ _ _ Re (cut_path_reaches _ _ _ _ _ Path))as Ru.
destruct(transaction_environment_precedes_addresses start u array M B Ru A)as(te & Named & Order).
pose proof(path_code _ _ (proj1 M) _ _ Re)as Ce.
rewrite(proj2 after_edit_shape)in Path.
destruct(cut_binding_edge array_mark _ u e (strlit "te") One (strlit "te_new") [] environment_tail eq_refl Path)as(pc & ls & rt & rv & z & Ent & Run & Edge & Tail).
destruct Ent as(vs & Args & Look & Tick).
assert(Fn:FLOOKUP guest_table(strlit "te_new")=Some([],(function_body guestFn_te_new,One)))by(vm_compute;reflexivity).
pose proof(mapped_body e _ _ _ _ _ _ _ _ Ce Fn Look)as ->.
destruct(new_transaction_environment (set_locals ls(dec_clock e))z rv Ce Run)as(ptr & G & -> & _).
change(heap_ptr_at e ptr)in G;unfold heap_ptr_at in G;rewrite H in G;injection G as <-.
assert(Keep:spine_slot array_mark(strlit "te")environment_tail=true)by(vm_compute;reflexivity).
unfold has_word in Named;rewrite(spine_slot_sound _ _ _ _ _ _ Tail Keep)in Named.
rewrite(bind_same _ _ _)in Named;injection Named as <-;exact Order.
Qed.

Lemma reached_array_ordered {F}(start u:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->reached Qz1e.entry_call start address_array_allocation u ->
lower<=clock u ->guest_arenas u.
Proof.
intros M B U P At Cut;destruct array_arena_exclusions as(A & I).
refine(paired_source_arena array_mark start u address_array_allocation lower A I eq_refl eq_refl _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.

Theorem allocation_listed_rows {F}(start pre e u:state 64 F) lower tx ts array:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
(forall iter,lower<=clock iter ->reached Qz1e.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
reached Qz1e.entry_call start tx_body pre ->lower<=clock pre ->has_word pre(strlit "tx")tx ->heap_ptr_at pre ts ->
reached Qz1e.entry_call start environment_allocation e ->has_word e(strlit "tx")tx ->
located_widths e tx ->decoded_key_band e tx ts ->
(forall a,w2n tx<=w2n a ->w2n a+8<=w2n ts ->memory e a=memory pre a) ->
caller_path array_mark address_array_allocation u environment_allocation e ->lower<=clock u ->heap_ptr_at u array ->
has_word u(strlit "tx")tx /\located_keys u tx(fun key=>w2n sponge_frontier<=w2n key /\w2n key+20<=w2n tx) /\
exists n,has_word u(strlit "nal")(n2w n) /\(n+1)*8<dimword 64 /\
(0<n ->exists records,gas_cell u tx 216=Word(n2w n) /\decoded_address_inputs u tx records array array n).
Proof.
intros M B U P Input R Cut Named H Re Te Width Band Words Path Time A.
destruct(process_decoder_boundary_range start pre lower tx M R Cut Input Named)as(_ & Pre & Keys).
assert(Header:forall off,off<=216 ->gas_cell e tx off=gas_cell pre tx off).
{ intros off Bound;pose proof(proj1 Band)as High;unfold gas_cell;apply Words;rewrite frame_slot_offset by(pose proof(w2n_lt ts);lia);lia. }
assert(Ke:located_keys e tx(fun key=>w2n sponge_frontier<=w2n key /\w2n key+20<=w2n tx)).
{ split;[exact Width|];intros q n Q N j J;rewrite Header in Q,N by lia.
destruct(Keys q n Q N j J)as(key & K & Span);exists key;split;[|exact Span].
destruct(row_key_cell_bounds pre tx q n j Pre Q N J)as(h & f & st & (Hh & _) & _ & Lo & Hi).
unfold heap_ptr_at in Hh;rewrite H in Hh;injection Hh as <-;rewrite Words by lia;exact K. }
pose proof(reached_trans _ _ _ _ _ _ Re (cut_path_reaches _ _ _ _ _ Path))as Ru.
destruct(reached_array_ordered start u lower M B U P Ru Time)as(h & fp & sp & Ap & Ord).
unfold heap_ptr_at in A;rewrite(proj1 Ap)in A;injection A as <-.
pose proof Width as(q & count & widths & _ & _ & _ & _ & _ & (old & f & stack & Ptr & OrdE & Fit & _) & _).
assert(Old:w2n old<=w2n heap_limit)by exact(proj1(proj2 OrdE)).
pose proof(environment_array_heap_order start e u old h M B Re Path (proj1 Ptr)(proj1 Ap))as Before.
destruct(relocated_decoder_keys e u tx old h fp sp _ Ke (proj1 Ptr) Ap Ord ltac:(lia)
(fun a _ End=>environment_to_array_cell start e u a old M Re Path (proj1 Ptr) End Old))as(Ku & _).
assert(Tu:has_word u(strlit "tx")tx)by(unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Path environment_tx_slot);exact Te).
split;[exact Tu|split;[exact Ku|]].
destruct(reached_access_count start u (proj1 M) Ru)as[Zero|(other & n & Name & Nal & Field)].
- exists 0;split;[exact Zero|split;[vm_compute;reflexivity|intros;lia]].
- unfold has_word in Name;rewrite Tu in Name;injection Name as <-.
exists(w2n n);rewrite n2w_w2n;split;[exact Nal|].
destruct(N.eq_dec(w2n n)0)as[->|Nonzero];[split;[vm_compute;reflexivity|intros;lia]|].
destruct(located_access_geometry u tx n h (proj1 Ku)(proj1 Ap)Field ltac:(lia))as(records & Rows & Addr & Max & Bounds).
split;[change(dimword 64)with 18446744073709551616;lia|].
intros Pos;exists records;split;[exact Field|split;[exact Rows|split;[exact Addr|]]].
intros j J;assert(Cast:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w,N.mod_small;[reflexivity|pose proof(w2n_lt n);lia]).
split;[apply Bounds;lia|].
destruct(proj2 Ku records n Rows Field j J)as(key & K & Low & High).
exists key;split;[exact K|lia].
Qed.
End Qz2de3.

Module Qz2de4.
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
Import Qz1e Qz81 Qz13a3 Qze3 Qz1 Qz173 Qz1014 Qzb04 Qz161d Qz1623 Qze0 Qz3b8 Qz4fa Qz1253 Qzbb4 Qz2316 Qzd2a Qz44f Qz31b Qz5d5 Qz63 Qzc6a Qz231a Qz231e Qz41 Qz18 Qz5 Qz3 Qz450 Qzd4 Qz37e Qz23 Qz2ac Qz159 Qz4a Qzbb5 Qzbb3.
Open Scope N_scope.
Local Opaque guestAst guest_table.



Import Qz2dd2 Qz37c Qz375 Qz36f.
Import Qz2dd3 Qz2324 Qz2dcb Qz231c Qz231d Qz778 Qz783 Qz784 Qz2318 Qz2323 Qz785 Qz77f Qz231a Qz2322 Qz2dd4 Qz5f7 Qz318 Qzf7 Qz31b Qz174a Qz1c2 Qz2dc9 Qze7.
Import Qz459 Qz454 Qz150 Qze1 Qz4f.
Import Qz2de3 Qz2de1 Qz2dd6 Qz1e07 Qz19d2 Qz142c Qze79 Qz17b.

Lemma declaration_preserves_locals {F} ds(s t:state 64 F):
evaluate_decls s ds=Some t ->locals t=locals s.
Proof.
revert s t;induction ds as[|d ds IH];intros s t E;[injection E as <-;reflexivity|].
destruct d;rewrite evaluate_decls_cons_cases in E;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:?;cbn beta iota zeta in E end;
try discriminate E;apply IH in E;exact E.
Qed.
Lemma initialized_store_locals input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->good_locals store_good(set_clock k s0).
Proof.
intros D;change(gl_map store_good(locals s0));rewrite(declaration_preserves_locals _ _ _ D);apply gl_empty.
Qed.

Definition reservation_beneficiary {F}(s:state 64 F)(array:word 64):=exists be key,
FLOOKUP(globals s)(strlit "be")=Some(ValWord be) /\memory s(be+n2w 32)%w=Word key /\
w2n sponge_frontier<=w2n key /\w2n key+27<=w2n array.

Theorem guarded_allocation_inputs {F}(start pre e a:state 64 F) lower tx ts:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
(forall iter,lower<=clock iter ->reached Qz1e.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
reached Qz1e.entry_call start tx_body pre ->lower<=clock pre ->has_word pre(strlit "tx")tx ->heap_ptr_at pre ts ->
reached Qz1e.entry_call start environment_allocation e ->has_word e(strlit "tx")tx ->
located_widths e tx ->decoded_key_band e tx ts ->
(forall x,w2n tx<=w2n x ->w2n x+8<=w2n ts ->memory e x=memory pre x) ->
caller_path mark_msg msg_node a environment_allocation e ->lower<=clock a ->
forall u array,caller_path array_mark address_array_allocation u environment_allocation e ->heap_ptr_at u array ->
reservation_beneficiary u array ->allocation_inputs u array /\located_widths u tx /\has_word u(strlit "tx")tx.
Proof.
intros M B U P Input At Cut Named H Re Te Width Band Words Path Time u array Ou Hp (be & key & Be & Key & Low & High).
destruct(split_caller_path _ _ _ _ _ _ _ Path (proj1 lr_checks))as(other & Early & Tail).
pose proof(caller_path_deterministic _ _ other u _ _ Early Ou)as ->.
assert(Tu:lower<=clock u)by(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail));lia).
destruct(allocation_listed_rows start pre e u lower tx ts array M B U P Input At Cut Named H Re Te Width Band Words Ou Tu Hp)
as(Name & K & n & Nal & Size & Rows).
split;[|exact(conj(proj1 K)Name)].
exists n,be,key;split;[exact Nal|split;[exact Size|split;[exact Be|split;[exact Key|split;[exact High|split;[exact Low|]]]]]].
intros Pos;destruct(Rows Pos)as(records & Field & Data);exists tx,records;exact(conj Name(conj Data(conj Field(proj1 K)))).
Qed.

Theorem initialized_warming_anchor input ctxt s0 k pre e a lower tx ts mv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(forall iter,lower<=clock iter ->reached Qz1e.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
reached Qz1e.entry_call start tx_body pre ->lower<=clock pre ->has_word pre(strlit "tx")tx ->heap_ptr_at pre ts ->
reached Qz1e.entry_call start environment_allocation e ->has_word e(strlit "tx")tx ->
located_keys e tx(fun key=>w2n sponge_frontier<=w2n key) ->decoded_key_band e tx ts ->
(forall x,w2n tx<=w2n x ->w2n x+8<=w2n ts ->memory e x=memory pre x) ->
caller_path mark_msg msg_node a environment_allocation e ->lower<=clock a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->
(forall u array,caller_path array_mark address_array_allocation u environment_allocation e ->
heap_ptr_at u array ->reservation_beneficiary u array) ->warming_anchor_inputs a.
Proof.
intros D start U P Input At Cut Named H Re Te Keys Band Words Path Time Ha Limit Beneficiary.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as B.
assert(Inputs:forall u array,caller_path array_mark address_array_allocation u environment_allocation e ->
heap_ptr_at u array ->allocation_inputs u array).
{ intros u array Ou Hp;exact(proj1(guarded_allocation_inputs start pre e a lower tx ts M B U P Input
At Cut Named H Re Te (proj1 Keys) Band Words Path Time u array Ou Hp (Beneficiary u array Ou Hp))). }
destruct(environment_listed_rows start e a lower mv tx M B U P (initialized_store_locals input ctxt s0 k D)
Re Path Time Ha Limit Te Keys Inputs)as(Rows & Count);exact(conj Count Rows).
Qed.
End Qz2de4.

Module Qz2de5.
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
Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.
Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz327.
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz2dce Qz2dcd Qz1768 Qz1656 Qz8c7 Qz174a Qz1c2 Qz383 Qzc57 Qz1393 Qzd68.
Import Qz2d90 Qz1de1 Qzfda Qz17c Qzd54 Qz6ad Qzce0 Qz2dc0 Qz2dbd.
Import Qz1dc1.
Import Qz2dcf.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Import Qz1dea Qz1df4 Qz1ddf Qz4f5 Qzc7c Qz1454 Qz1010 Qz121e Qz64f Qz64e Qz105f Qzef Qz1c3.
Import Qz1df5 Qz784.
Import Qz1df6 Qz1099.
Import Qz1df9 Qzfda Qz876 Qz32a Qz1197 Qz1652.
Import Qz2d7a Qz2d8e Qz2d90 Qz1de1 Qz17c Qzd54 Qz6ad Qz161d Qz1de4 Qz1626.
Import Qz2d86 Qz2316 Qz1631 Qzd2a Qz11e5 Qzcca Qz2325.
Import Qzb04.
Import Qz1e Qz81 Qz5 Qz3 Qz1 Qz18 Qz2ac Qze3 Qz450 Qz23 Qz44a Qze1 Qz5d5 Qzc14 Qz31b Qz173 Qzcc3 Qz1c2 Qzd1d Qzd1b Qz8c7 Qz1393 Qz1611 Qz1613 Qzd50 Qzd4 Qz159 Qz4f Qz8f5 Qz318.
Import Qz383 Qz54 Qz1392 Qz1614 Qz109c.
Import Qz13a3 Qz1615 Qzd68 Qzd64 Qz8b7 Qz118b Qze0 Qz175 Qzf7 Qzd7f Qz679 Qz67 Qz174 Qze7 Qz382 Qz1c6 Qz8b8 Qz5ff.
Import Parameters.
Import Qz13a2 Qz118b Qzd64 Qz8b7 Qz1e Qz5 Qz3 Qz81 Qze1 Qz18 Qz2ac Qze3 Qz8b8 Qz64 Qz159.

Import Qz2d91 Qz1626.
Import Qz173 Qz13a3 Qz1393 Qz8c7 Qz1c6 Qz8f Qz890 Qz5d5.
Import Qz2dd0 Qz2d9b Qz2d9a Qz1dc1.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Local Abbreviation mark:=(binding_name "sender").
Local Abbreviation price := (binding_name "price").

(* The fresh-record call strictly consumes clock. *)
Lemma fresh_call_strict_clock {F}(en mid:state 64 F):
evaluate(Qz8c7.fresh_tx_call,en)=(None,mid) ->clock mid<clock en.
Proof.
intros Fresh.
pose proof(returned_discard_has_clock _ _ _ _ Fresh)as Positive.
destruct(ordinary_call_exit _ _ _ _ _ Fresh Logic.I)as(vs & pc & ls & rt & val & z & _ & _ & Body & _ & ->).
pose proof(evaluate_clock _ _ _ _ Body)as T;change(clock z<=clock en-1)in T;change(clock z<clock en);lia.
Qed.

(* guarded_price_layout without the current transaction's return. *)
Theorem guarded_price_layout_reach input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=guarded_transaction_state first bo arr pl rows n bs ws in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(forall init,reached Qz1e.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init) ->
(forall u v r,reached Qz1e.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached Qz1e.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
reached Qz1e.entry_call start tx_body en ->has_word en(strlit "tx")decoded ->
evaluate(Qz8c7.fresh_tx_call,en)=(None,m) ->
caller_path price admission_binding p(transaction_after_fresh false)m ->lower<=clock p ->
mapped first ->encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->w2n bs<=w2n arr ->
exists key ts log buf dir floor,
let regions:=sender_regions(receipt_decoded_regions bs pl rows n bo arr ts log buf decoded)key in
has_word p(strlit "sender")key /\w2n bs+80<=w2n key /\query_owned regions key /\
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\w2n buf+64<=w2n ts /\
ordinary_mark_layout bs pl rows n bo arr ts log buf regions p /\withdrawal_scan_catalog p bs pl rows n bo arr ts log buf ws dir floor /\
FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo) /\FLOOKUP(globals p)(strlit "journal")=Some(ValWord log) /\
query_owned(sender_regions(high_account_regions bs pl rows n bo arr ts log buf)key)key /\
ordinary_mark_layout bs pl rows n bo arr ts log buf (sender_regions(high_account_regions bs pl rows n bo arr ts log buf)key)p /\
heap_ptr_at en ts /\(forall a,w2n bs<=w2n a ->(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->w2n a+8<=w2n ts ->memory p a=memory en a) /\
exists storage,w2n ts+72<=w2n storage /\storage_root_cells ts storage p.
Proof.
intros D start guard U P Seed Body Input At Name Fresh Path Time Mf Output Low Sponge Bo Arr.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
assert(Tm:lower<=clock m)by(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia).
assert(Te:lower<=clock en)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(raised_transaction_cut _ _ _ U P)as(Up & Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(fresh_call_strict_clock _ _ Fresh);lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached Qz1e.entry_call start tx_iteration iter ->iteration_input_bounded iter)
by(intros iter T R;exact(Input iter ltac:(lia) R)).
destruct(guarded_transaction_entry start first (lower+1) bo arr pl rows n bs ws en M B Up Spair Seed Body At Earlier)
as(_ & Inv & Word & Rows).
set(cells:=fun c:word 64=>c=ws).
destruct(ordinary_fresh_invariant_reach start lower bo arr pl rows n bs cells en m M B U P At Fresh Tm
ltac:(exists ws;reflexivity) ltac:(intros c ->;exact Low) Inv)as(Im & Tabs).
assert(Seen:reached tx_body en(transaction_after_fresh false)m)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Mid.
assert(Site:reached Qz1e.entry_call start Qz8c7.fresh_tx_call en)
by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(ordinary_fresh_receipt_guards start en m lower bs pl rows n bo arr ws M B U P Te Site Fresh (proj2 Inv ws eq_refl) Rows)as(Old & Gap).
destruct(fresh_transaction_catalog_with_journal start en m false lower bo arr pl rows n bs ws
M B U P At Fresh Tm (proj2 Inv ws eq_refl) Low)as(ts & log & buf & dir & floor & J & _ & _ & Fl & Buf & Al & Size & G & Cat & _).
pose proof(guarded_fresh_decoded start first (lower+1) bo arr pl rows n bs ws M B Up Spair Seed Body en m decoded ts log buf Ip At Earlier Name Fresh G)as Region.
destruct(ordinary_admission_route_layout input ctxt s0 k m p lower D U P Mid Time Path)as(alloc & key & Head & Heap & Sender & Lift).
destruct(ordinary_sender_allocation_layout start first m alloc lower bs pl rows n bo arr cells ts log buf ws dir floor
M B U P Mid Head ltac:(pose proof Tm;lia) Mf Output Im Fl Buf Size G Cat Bo(eq_trans Old Word) Gap)as(Ga & Ca & Words & La).
destruct(Lift bs pl rows n bo arr ts log buf ws dir floor _ Sponge ltac:(lia)
(La _ (include_receipt_layout m bs pl rows n bo arr ts log buf _ (decoded_account_layout m bs pl rows n bo arr ts log buf decoded Region) ltac:(pose proof(proj1 Im)as(_ & _ & _ & _ & _ & _ & _ & Span & _);lia) (Gap ts log buf G))) Ca)as(Fit & Q & L & C & RecoverWords).
destruct(ordinary_admission_storage input ctxt s0 k first en m p lower bs pl rows n bo arr cells ts log buf ws dir floor
D U P Mid Time Path Mf Output Im Fl Buf Size G Cat Sponge Bo (eq_trans Old Word) Gap Site Fresh)
as(other & storage & Sender2 & _ & Qsmall & Lsmall & _ & Sl & Rt & Order).
unfold has_word in Sender,Sender2;rewrite Sender in Sender2;injection Sender2 as <-.
pose proof(cut_path_reaches _ _ _ _ _ Path)as R;pose proof(reached_trans _ _ _ _ _ _ Seen R)as FromPre.
pose proof(path_code _ _ (proj1 M) _ _ At)as Code.
destruct(guarded_decoder_origin start first (lower+1) bo arr pl rows n bs ws M B Up Spair Seed Body en At Earlier Ip)
as(obj & recip & Dlo & (Obj & _) & _).
unfold has_word in Name,Obj;rewrite Name in Obj;injection Obj as <-.
destruct(fresh_call_block_frame start en m lower M B Site U P Te Fresh)as(top & Htop & Tsm & _ & _ & _ & FreshWords).
pose proof G as(h & _ & _ & H & _ & _ & _ & Th & _ & Gt & _);rewrite Tsm in Gt;injection Gt as ->.
pose proof Ga as(ah & _ & _ & Ha & _ & _ & _ & AF & _).
unfold heap_ptr_at in Heap,Ha;rewrite Heap in Ha;injection Ha as <-.
destruct Inv as((oh & sk & block & ref & _ & _ & _ & _ & (Ob & _) & _) & _).
exists key,ts,log,buf,dir,floor;do 8(split;[assumption|]).
split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ Code
(eq_refl:keeps_key(strlit "bo")outside_block_callers tx_body=true) FromPre));exact Ob|].
split;[rewrite(proj2(reached_keeps_key _ _ (proj2(proj1 journal_globals_fixed)) _ _ _ _ Code
(eq_refl:keeps_key(strlit "journal")after_init_name tx_body=true) FromPre));exact J|].
split;[exact Qsmall|split;[exact Lsmall|split;[exact Htop|split]]].
- intros a Lo Side Hi;rewrite(RecoverWords a Lo ltac:(lia)),(Words h a H Side ltac:(lia)).
apply FreshWords;unfold sourceBase;change(2701132496<=w2n bs)in Sponge;lia.
- exists storage;exact(conj Order(conj Sl Rt)).
Qed.
End Qz2de5.

Module Qz2de6.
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
Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.
Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz327.
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Import Qz1dea Qz1df4 Qz1ddf Qz4f5 Qzc7c Qz1454 Qz1010 Qz121e Qz64f Qz64e Qz105f Qzef Qz1c3.
Import Qz1df5 Qz784.
Import Qz1df6 Qz1099.

Import Qz2d8a Qz2db3 Qz2dd0 Qz2d83.
Import Qz2dd1 Qz1e06 Qz8f.
Import Qz2dd3 Qz2dd4 Qz2dcc Qz231e Qz2dd2.
Import Qz1620 Qz1de3 Qz1621 Qz15e6.
Import Qz10e4.
Import Qz1de5 Qz2dce Qz2dcd Qz1768 Qz1656 Qz174a Qzc57.
Import Qzce0 Qz2dc0 Qz2dbd.
Import Qz1dc1.
Import Qz2dcf.
Import Qz1df9 Qzfda Qz876 Qz32a Qz1197 Qz1652.
Import Qz2d7a Qz2d8e Qz2d90 Qz1de1 Qz17c Qzd54 Qz6ad Qz161d Qz1de4 Qz1626.
Import Qz2d86 Qz2316 Qz1631 Qzd2a Qz11e5 Qzcca Qz2325.
Import Qzb04.
Import Qz1e Qz81 Qz5 Qz3 Qz1 Qz18 Qz2ac Qze3 Qz450 Qz23 Qz44a Qze1 Qz5d5 Qzc14 Qz31b Qz173 Qzcc3 Qz1c2 Qzd1d Qzd1b Qz8c7 Qz1393 Qz1611 Qz1613 Qzd50 Qzd4 Qz159 Qz4f Qz8f5 Qz318.
Import Qz383 Qz54 Qz1392 Qz1614 Qz109c.
Import Qz13a3 Qz1615 Qzd68 Qzd64 Qz8b7 Qz118b Qze0 Qz175 Qzf7 Qzd7f Qz679 Qz67 Qz174 Qze7 Qz382 Qz1c6 Qz8b8 Qz5ff.
Import Parameters.
Import Qz13a2 Qz118b Qzd64 Qz8b7 Qz1e Qz5 Qz3 Qz81 Qze1 Qz18 Qz2ac Qze3 Qz8b8 Qz64 Qz159.

Import Qz2d91 Qz1626.
Import Qz173 Qz13a3 Qz1393 Qz8c7 Qz1c6 Qz8f Qz890 Qz5d5.
Import Qz2dd0 Qz2d9b Qz2d9a Qz1dc1.
Import Qz2dd5 Qz2de5.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Local Example environment_path_slots:
first_before(binding_name "price")environment_mark(transaction_after_fresh false)=Some admission_binding /\
spine_slot environment_mark(strlit "tx")(transaction_after_fresh false)=true.
Proof. vm_compute;split;reflexivity. Qed.

(* The guarded environment layout and band without the current transaction's return. *)
Theorem guarded_environment_layout_reach input ctxt s0 k first en m e lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=guarded_transaction_state first bo arr pl rows n bs ws in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(forall init,reached Qz1e.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init) ->
(forall u v r,reached Qz1e.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached Qz1e.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
reached Qz1e.entry_call start tx_body en ->
evaluate(Qz8c7.fresh_tx_call,en)=(None,m) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->lower<=clock e ->
mapped first ->encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(block_key_address bs)+64<=w2n arr+128 ->
environment_receipt_gap e bs pl rows n bo arr /\block_receipt_rows e bs bo arr /\
(forall a,w2n bo<=w2n a ->w2n a<w2n bo+88 ->w2n a+8<=w2n arr+128 ->
w2n(block_key_address bs)+52<=w2n a ->memory e a=memory en a) /\
environment_recipient_seed e /\exists decoded ts,has_word en(strlit "tx")decoded /\has_word e(strlit "tx")decoded /\
heap_ptr_at en ts /\FLOOKUP(globals e)(strlit "ts")=Some(ValWord ts) /\
(forall a,w2n decoded<=w2n a ->w2n a+8<=w2n ts ->memory e a=memory en a) /\
located_keys e decoded(fun key=>w2n sponge_frontier<=w2n key) /\decoded_key_band e decoded ts.
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
assert(Te:lower<=clock en)by(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(raised_transaction_cut _ _ _ U P)as(Up & Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(fresh_call_strict_clock _ _ Fresh);pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached Qz1e.entry_call start tx_iteration iter ->iteration_input_bounded iter)
by(intros iter T R;exact(Input iter ltac:(lia) R)).
destruct(guarded_decoder_origin start first (lower+1) bo arr pl rows n bs ws M B Up Spair Seed Body en At Earlier Ip)
as(decoded & recipient & Dec & (Named & Rc & Rng & RF & hp & fp & sp & Ap & _ & Room) & Al & KR).
destruct(split_caller_path (binding_name "price") environment_mark _ _ _ _ _ Path (proj1 environment_path_slots))as(p & Head & Tail).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct(guarded_price_layout_reach input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded
D U P Seed Body Input At Named Fresh Head ltac:(lia) Mf Output Low Sponge Bo ltac:(lia))
as(key & ts & log & buf & dir & floor & Sender & Fit & Q & Fl & Buf & Size & L & C & BoP & J & Qs & Ls & Hts & PriceWords & storage & Above & Empty).
assert(Rm:reached Qz1e.entry_call start(transaction_after_fresh false)m)
by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ Rm (cut_path_reaches _ _ _ _ _ Head))as Rp.
destruct ProofBatch0117.Qz2d7a.admission_after_output as(Closed & Allowed & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Allowed Bad Rp)as(cmd & out & Marked & Ro & Site).
pose proof(reached_selected alloc_output_mark _ _ _ _ (proj1 M) Ro Marked)as I;destruct block_output_dominates_messages as(_ & _ & _ & Only & _).
rewrite Only in I;destruct I as[<-|[]].
destruct(price_environment_region input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf ws dir floor key decoded storage
D U P Ro Site Tail Time BoP J Sponge Bo Arr Dec Code Fl ltac:(lia) Low Size Fit Sender Q L Qs Ls C Above Empty)
as(Layout & Words).
pose proof(proj1 Layout)as Group.
pose proof Group as(h & _ & _ & H & _ & _ & _ & Hroom & _ & Ts & _).
assert(Range:forall b len,(b=bo /\len=receipt_region_size bo arr) ->
sender_regions(receipt_decoded_regions bs pl rows n bo arr ts log buf decoded)key b len)
by(intros b len I;left;right;exact I).
assert(Gap:active_receipt_gap e bs pl rows n bo arr ts log(BuilderKeyBuffer buf)).
{ apply layout_receipt_gap;split;[exact Group|split].
- intros hh Ph b0 len I;exact(proj1(proj2 Layout) hh Ph b0 len (Range _ _ I)).
- intros hh old fresh Ph Bl Tr Gr item I b0 len x l Own Sg;
exact(proj2(proj2 Layout) hh old fresh Ph Bl Tr Gr item I b0 len x l (Range _ _ Own) Sg). }
split;[exact(environment_receipt_gap_intro e bs pl rows n bo arr ts log buf Group Gap)|].
split;[exact(active_gap_block_rows e bs pl rows n bo arr ts log _ Group Gap)|split].
{ intros a Lo Side Hi After.
rewrite(Words bo (receipt_region_size bo arr) a (Range _ _ (conj eq_refl eq_refl))
ltac:(unfold contained_word,receipt_region_size;lia) Lo After).
apply PriceWords;lia. }
unfold heap_ptr_at in Hts;rewrite(proj1 Ap)in Hts;injection Hts as <-.
assert(Et:has_word e(strlit "tx")decoded).
{ unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Path (proj2 environment_path_slots)).
destruct(ordinary_call_exit _ _ _ _ _ Fresh Logic.I)as(vs & pc & ls & rt & v & post & _ & _ & _ & _ & ->);exact Named. }
assert(Keep:forall a,w2n decoded<=w2n a ->w2n a+8<=w2n hp ->memory e a=memory en a)
by(intros a Lo Hi;exact(eq_trans(Words decoded (w2n hp-w2n decoded) a (or_introl(or_introl(or_intror(conj eq_refl eq_refl))))
ltac:(unfold contained_word;lia) ltac:(lia) ltac:(lia))(PriceWords a ltac:(lia) ltac:(right;lia) Hi))).
split.
- exists decoded,recipient,h;split;[exact Et|split;[exact Al|split;[exact RF|split;[exact H|split;[lia|split]]]]].
+ unfold gas_cell;rewrite Keep;[exact Rc| |];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ destruct KR as[Z|Lo];[now left|destruct Rng as[Z|Hi];[now left|right;lia]].
- exists decoded,hp;split;[exact Named|split;[exact Et|split;[exact(proj1 Ap)|split;[exact Ts|split;[exact Keep|]]]]].
destruct(environment_allocation_arenas start e lower M B U P (reached_trans _ _ _ _ _ _ Rm (cut_path_reaches _ _ _ _ _ Path)) Time)
as(next & ef & esp & Ep & Eo).
unfold heap_ptr_at in H;rewrite(proj1 Ep)in H;injection H as <-.
exact(relocated_decoder_keys en e decoded hp next ef esp _ (process_access_row_keys start en lower decoded M At Te Input Named)
(proj1 Ap) Ep Eo ltac:(lia) Keep).
Qed.

Theorem guarded_environment_band_reach input ctxt s0 k first en m e lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=guarded_transaction_state first bo arr pl rows n bs ws in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(forall init,reached Qz1e.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init) ->
(forall u v r,reached Qz1e.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached Qz1e.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
reached Qz1e.entry_call start tx_body en ->
evaluate(Qz8c7.fresh_tx_call,en)=(None,m) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->lower<=clock e ->
mapped first ->encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(block_key_address bs)+64<=w2n arr+128 ->
environment_recipient_seed e /\exists decoded ts,has_word en(strlit "tx")decoded /\has_word e(strlit "tx")decoded /\
heap_ptr_at en ts /\FLOOKUP(globals e)(strlit "ts")=Some(ValWord ts) /\
(forall a,w2n decoded<=w2n a ->w2n a+8<=w2n ts ->memory e a=memory en a) /\
located_keys e decoded(fun key=>w2n sponge_frontier<=w2n key) /\decoded_key_band e decoded ts.
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code.
exact(proj2(proj2(proj2(guarded_environment_layout_reach input ctxt s0 k first en m e lower bs pl rows n bo arr ws
D U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code)))).
Qed.
End Qz2de6.

Module Qz2de7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e Qz81 Qz5 Qz3 Qz1 Qz18 Qz2ac Qze3 Qz450 Qz23 Qz44a Qze1 Qz5d5 Qzc14 Qz31b Qz173 Qzcc3 Qz1c2 Qzd1d Qzd1b Qz8c7 Qz1393 Qz1611 Qz1613 Qzd50 Qzd4 Qz159 Qz4f Qz8f5 Qz318.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import Qz1644 Qz29c Qz175 Qz17c ProtectedGlobal Qz17b Qz1617 Qz1615 Qz8de Qz67.
Import extra.
Import Qzfe6 Qz109c Qz1645 Qz55 Qz18 Qz31e Qz4f5 Qz56 Qz1e Qzfed Qz615 Qz479 Qz477 Qz1059.

Import Qz1646 Qzfe7 Qz319 Qz2db Qz5be Qz7c1 Qz3ab Qz473 Qz4a.
Import Qz1647 Qz1608 Qz41a Qz44f Qz160b Qz1609 Qz1069.
Import Qz164a Qz164c Qz1626 Qzf7 Qz106c Qz3b3 Qz382 Qz175 Qz5ff Qz1c6.
Import Qz164d.
Import Qz164e.
Section Pipeline.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs cells).


End Pipeline.
End Qz2de7.

Module Qz2de8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e Qz81 Qz5 Qz3 Qz1 Qz18 Qz2ac Qze3 Qz450 Qz23 Qz44a Qze1 Qz5d5 Qzc14 Qz31b Qz173 Qzcc3 Qz1c2 Qzd1d Qzd1b Qz8c7 Qz1393 Qz1611 Qz1613 Qzd50 Qzd4 Qz159 Qz4f Qz8f5 Qz318.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import Qz1644 Qz29c Qz175 Qz17c ProtectedGlobal Qz17b Qz1617 Qz1615 Qz8de Qz67.
Import extra.
Import Qzfe6 Qz109c Qz1645 Qz55 Qz18 Qz31e Qz4f5 Qz56 Qz1e Qzfed Qz615 Qz479 Qz477 Qz1059.

Import Qz1646 Qzfe7 Qz319 Qz2db Qz5be Qz7c1 Qz3ab Qz473 Qz4a.
Import Qz1647 Qz1608 Qz41a Qz44f Qz160b Qz1609 Qz1069.
Import Qz164a Qz164c Qz1626 Qzf7 Qz106c Qz3b3 Qz382 Qz175 Qz5ff Qz1c6.
Import Qz164d.
Import Qz164f Qz164e.
Section Pipeline.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs cells).




End Pipeline.
End Qz2de8.

Module Qz2de9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e Qz81 Qz5 Qz3 Qz1 Qz18 Qz2ac Qze3 Qz450 Qz23 Qz44a Qze1 Qz5d5 Qzc14 Qz31b Qz173 Qzcc3 Qz1c2 Qzd1d Qzd1b Qz8c7 Qz1393 Qz1611 Qz1613 Qzd50 Qzd4 Qz159 Qz4f Qz8f5 Qz318.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import Qz1644 Qz29c Qz175 Qz17c ProtectedGlobal Qz17b Qz1617 Qz1615 Qz8de Qz67.
Import extra.
Import Qzfe6 Qz109c Qz1645 Qz55 Qz18 Qz31e Qz4f5 Qz56 Qz1e Qzfed Qz615 Qz479 Qz477 Qz1059.

Import Qz1646 Qzfe7 Qz319 Qz2db Qz5be Qz7c1 Qz3ab Qz473 Qz4a.
Import Qz1647 Qz1608 Qz41a Qz44f Qz160b Qz1609 Qz1069.
Import Qz164a Qz164c Qz1626 Qzf7 Qz106c Qz3b3 Qz382 Qz175 Qz5ff Qz1c6.
Import Qz164d.
Import Qz164e.
Import Qz2de8 Qz1652 Qz161b Qz105a Qz105d Qz164f.
Import Qz1650.
Section Pipeline.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs cells).




End Pipeline.
End Qz2de9.

Module Qz2dea.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e Qz81 Qz5 Qz3 Qz1 Qz18 Qz2ac Qze3 Qz450 Qz23 Qz44a Qze1 Qz5d5 Qzc14 Qz31b Qz173 Qzcc3 Qz1c2 Qzd1d Qzd1b Qz8c7 Qz1393 Qz1611 Qz1613 Qzd50 Qzd4 Qz159 Qz4f Qz8f5 Qz318.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=prior_withdrawal_catalog.
Local Abbreviation heap_bound s:=(forall hp,heap_ptr_at s hp ->w2n hp<=w2n heap_limit).

Import Qz383 Qz54 Qz1392 Qz1614 Qz109c.
Import Qz13a3 Qz1615 Qzd68 Qzd64 Qz8b7 Qz118b Qze0 Qz175 Qzf7 Qz679 Qz67 Qz174 Qze7 Qz382 Qz1c6 Qz8b8 Qz5ff.
Import Qz1626 Qzd7f Qz2e9 Qzfc Qz5fa.
Import Qz164a Qz1656.
Import Qz1d27.
Import Qz176f.






Section Stages.
Context {F:Type}.
Variables (start:state 64 F) (lower:N) (bo arr pl rows n bs:word 64) (cells:word 64->Prop).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs cells).
Local Abbreviation tables:=(ordinary_fresh_tables bo arr pl rows n bs cells).
Local Abbreviation layout:=(fun s:state 64 F=>inv s /\block_receipt_rows s bs bo arr).

Variables guard entry_facts entry_interval:state 64 F->Prop.
Local Abbreviation cell s:=(gas_cell s bo 24).










End Stages.
End Qz2dea.

Module Qz2deb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1c2 Qz383 Qz3b8 Qz4f9.
Import extra.
Import Qzbbe Qzb63 Qz82c Qz41 Qze7.
Import asm.
Import lemmas.
Import Qzf Qz32b Qzc5c Qzc56 Qzc5d Qzc64 Qz26 Qze3.
Import Qzc70 Qz82c Qzbbe Qz4a.
Theorem decoder_preserves_input_spans {F}(s t:state 64 F)arr n pl hp fp sp rv:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
w2n arr+16*n<=w2n hp ->descriptors_below_payload s arr n pl ->
evaluate(tx_decoder_body,s)=(Some(panSem.Return rv),t) ->
descriptors_below_payload t arr n pl /\exists next,arena_pointers t next fp sp /\ordered_arenas next fp sp /\w2n hp+400<=w2n next.
Proof.
intros M Ptr Ord Extent Rows Run;pose proof(w2n_lt hp)as Dim.
assert(Keep:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Low;destruct(decoder_prior_word s t hp fp sp rv a M Ptr Ord Low Run)as(endp & _ & _ & _ & Cell);exact Cell. }
split.
- intros j J;destruct(Rows j J)as(p & l & P & L & R);exists p,l;unfold tx_length_cell in *;
rewrite !Keep by(rewrite frame_slot_offset by lia;lia);auto.
- pose proof(proj1 Ord)as Lower;unfold sourceBase in Lower.
destruct(decoder_prior_word s t hp fp sp rv (n2w 0) M Ptr Ord ltac:(change(8<=w2n hp);lia) Run)
as(next & P & O & Fit & _);exists next;auto.
Qed.
End Qz2deb.

Module Qz2dec.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1c2 Qz383 Qz3b8 Qz4f9.
Import extra.
Import Qzbbe Qzb63 Qz82c Qz41 Qze7.
Import asm.
Import lemmas.
Import Qzf Qz32b Qzc5c Qzc56 Qzc5d Qzc64 Qz26 Qze3.
Import Qzc70 Qz82c Qzbbe Qz4a.
Import Qz2deb Qz174a Qz55 Qz10 Qzc.
Lemma iterator_table_data {F}(s t:state 64 F) arr n pl:memory_globals t=memory_globals s ->
iterator_table s arr n pl ->iterator_table t arr n pl.
Proof.
intros E (Rows & hp & H & (h & fp & sp & Ptr & Ord) & Pl & Size).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
split;[unfold descriptors_below_payload in *;rewrite Mem;exact Rows|exists hp;split;[unfold heap_ptr_at;rewrite Gl;exact H|]].
split;[exists h,fp,sp;split;[unfold arena_pointers;rewrite Gl;exact Ptr|exact Ord]|auto].
Qed.
End Qz2dec.

Module Qz2ded.
Import Qz44f Qz4f9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc56 Qzc57 Qzc59 Qz1c2 Qz1c7 Qzc5b Qz3b8 Qz32b Qz26 Qz31b Qzf Qzc5a Qz2 Qz383.
Open Scope N_scope.
Import Qzc5c Qz4a6 Qz4f9.
Import Qzc5d Qzc5f Qz8ad Qz378 Qz3ab Qz4a Qz69 Qz4f.
Import Qz1c3 Qz362 Qz1c5.
Import Qz1c6 Qzc60 Qzc61 Qzc62 Qz2e9 Qz4fa Qzfc.
Import Qzc63 Qzc6f Qzc64 Qz837.
Import Qz1c Qze6 Qze0 Qz320 Qz55 Qz56 Qz3b8 Qzf7 Qz1.
Import Qze7 Qz2b5 Qz7 Qzc72 Qzc73 Qz41a Qzc71 Qz9f Qz2ef Qz2ac Qz76.
Import extra.
Import Qz17c Qz6ad Qzc74 Qze3 ProtectedGlobal Qzc77 Qz8f3.
Import Qz5d5 Qz23 Qz162e Qzbbe.
Import SourceSemantics.
Import Qz1634 Qzc62 Qz50 Qzb1d Qzc47.
Import Qz1635 Qzc5f Qz5d5 Qz5d7 Qz458 Qz2dc Qz2e0 Qzc5e Qzd44 Qz450 Qzd43.
Import Qzcb0 Qzcae Qz378 Qzcaf Qz51 Qz74 Qz150.
Import Qzce0 Qz8cb Qzd1b Qz1745 Qz8c7 Qze1 Qzc49 Qze3 Qz385.
Import Qzfda Qzcc1 Qzcb8 Qzcc2 Qzcc3 Qz4ff.
Import Qzc56 Qz1255 Qz160e Qz5f7.
Import Qz876 Qz318 Qz3ad Qz3ac Qz2db Qz323 Qz44a Qz8b8.
Local Example loop_after_output:
(forallb(cut_entry alloc_output_mark installed_tx_loop before_block_output)(functions guestAst)=true /\
before_cut alloc_output_mark installed_tx_loop before_block_output Qz1e.entry_call=true /\
before_cut alloc_output_mark installed_tx_loop before_block_output tx_loop=false /\
forallb(excluded_entry installed_tx_loop Qz3ad.writer_family)(functions guestAst)=true /\
excludes_site installed_tx_loop Qz3ad.writer_family allocate_output=true /\
forallb(excluded_entry installed_tx_loop clear_family)(functions guestAst)=true /\excludes_site installed_tx_loop clear_family clear_output=true /\
installed_tx_loop output_init=false /\installed_tx_loop(Seq clear_output output_tail)=false /\installed_tx_loop tx_loop=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem loop_descriptor_arenas input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start tx_loop head ->lower<=clock head ->
exists bs bo hp,FLOOKUP(globals head)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals head)(strlit "bo")=Some(ValWord bo) /\
w2n bs+80<=w2n bo /\w2n bo+88<=w2n hp /\heap_ptr_at head hp /\guest_arenas head.
Proof.
intros D start U P At Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as B.
destruct(observed_block_allocation _ _ start head lower loop_after_output M B U P At Cut)as(bo & out & Bo & Out & H & Path).
destruct(initialized_state_record_before_output input ctxt s0 k out bo D M Out H)as(bs & Before & Stable).
destruct(block_record_at_observer _ _ start head lower loop_after_output M B U P At Cut)as(bo' & hp & E & Hp & Gap & Limit).
rewrite Bo in E;injection E as <-.
exists bs,bo,hp;split;[exact(Stable _ _ Path)|split;[exact Bo|split;[exact Before|split;[exact Gap|split;[exact Hp|]]]]].
eapply(paired_source_arena installed_tx_loop start head tx_loop lower);try eassumption;try reflexivity.
Qed.
End Qz2ded.

Module Qz2dee.
Import Qz44f Qz4f9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc56 Qzc57 Qzc59 Qz1c2 Qz1c7 Qzc5b Qz3b8 Qz32b Qz26 Qz31b Qzf Qzc5a Qz2 Qz383.
Open Scope N_scope.
Import Qzc5c Qz4a6 Qz4f9.
Import Qzc5d Qzc5f Qz8ad Qz378 Qz3ab Qz4a Qz69 Qz4f.
Import Qz1c3 Qz362 Qz1c5.
Import Qz1c6 Qzc60 Qzc61 Qzc62 Qz2e9 Qz4fa Qzfc.
Import Qzc63 Qzc6f Qzc64 Qz837.
Import Qz1c Qze6 Qze0 Qz320 Qz55 Qz56 Qz3b8 Qzf7 Qz1.
Import Qze7 Qz2b5 Qz7 Qzc72 Qzc73 Qz41a Qzc71 Qz9f Qz2ef Qz2ac Qz76.
Import extra.
Import Qz17c Qz6ad Qzc74 Qze3 ProtectedGlobal Qzc77 Qz8f3.
Import Qz5d5 Qz23 Qz162e Qzbbe.
Import SourceSemantics.
Import Qz1634 Qzc62 Qz50 Qzb1d Qzc47.
Import Qz1635 Qzc5f Qz5f7 Qz5d5 Qz5d7 Qz458 Qz2dc Qz2e0 Qzc5e Qzd44 Qz450 Qzd43.
Import Qzcb0 Qzcae Qz378 Qzcaf Qz51 Qz74 Qz150.
Import Qz4ff Qzce0 Qz8cb Qzd1b Qz1745 Qzcc3 Qz8c7 Qze1 Qzc49 Qze3 Qz385.
Import Qz1746 Qz1638 Qz1747 Qzcc1 Qzcb8 Qzcc2 Qzd46 Qzcb7.
Import Qz1749 Qz174a Qz174b.
Import Qz174c.
Theorem transaction_pointer_ordered_bounds input ctxt s0 k t lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock t ->
reached Qz1e.entry_call start payload_pointer_decl t ->system_call_input_frame start lower ->
exists pl arr count bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\w2n pl+136<=w2n bs /\w2n arr+16*w2n count<=w2n bs /\(0<w2n count ->w2n pl+136<=w2n arr) /\installed_input_array start arr(w2n count)pl /\has_word t(strlit "pl")pl /\
gas_cell t pl 32=Word arr /\has_word t(strlit "ntx")count /\iterator_table t arr(w2n count)pl.
Proof.
intros D start Prior Saved Cut Root Calls.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
destruct(recover_route _ _ _ _ _ _ transaction_pointer_from_history (proj1 M) Root)as(s & Visit & Path).
destruct(initialized_history_spans input ctxt s0 k s lower D Prior Saved ltac:(pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ Path));lia) Visit Calls)as(pl & bs & n & Pl & Ntx & Front & Small & Block & Floor & Count & Rows).
destruct(after_history_transaction_spans start s t pl bs n lower M Base Prior Saved Visit Path Cut Block Front Floor Pl Ntx Count Rows)as(Pl' & N' & C' & R & hp & Ptr & Low & High).
pose proof R as(Room & arr & cnt & A & L & Bound & Order & Size & Values);rewrite C' in L;injection L as E;change(dimword 64)with 18446744073709551616 in E;rewrite !N.mod_small in E by lia;subst cnt.
exists pl,arr,(n2w n),bs;rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
split;[rewrite(proj2(reached_keeps_key _ _ (proj1 Qzc74.block_pointer_after_init) after_history s _ t (path_code _ _ (proj1 M) _ _ Visit) eq_refl (route_reaches _ _ _ _ _ Path)));exact Block|].
split;[exact Room|split;[exact Size|split;[exact Order|]]].
split;[exists t,bs;exact(conj Root(conj Pl'(conj N'(conj A(conj Small(conj Front(conj Room(conj Size R))))))))|split;[exact Pl'|split;[exact A|split;[exact N'|]]]].
split;[exact Values|exists hp;split;[exact Ptr|split;[exact(ProofBatch0073.Qz174c.transaction_pointer_arenas start t lower M Base Prior Saved Root Cut)|lia]]].
Qed.
End Qz2dee.

Module Qz2def.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1c2 Qz383 Qz3b8 Qz4f9.
Import extra.
Import Qzbbe Qzb63 Qz82c Qz41 Qze7.
Import asm.
Import lemmas.
Import Qzf Qz32b Qzc5c Qzc56 Qzc5d Qzc64 Qz26 Qze3.
Import Qzc70 Qz82c Qzbbe Qz4a.
Import Qz2deb Qz174a Qz55 Qz10 Qzc.
Import Qz2dec.
Theorem iteration_rows_from_process {F}(start s t:state 64 F)arr n pl:
mapped start ->reached Qz1e.entry_call start tx_iteration s ->evaluate(tx_iteration,s)=(None,t) ->
iterator_table s arr n pl ->
(forall en z ret,reached tx_iteration s tx_body en ->evaluate(tx_body,en)=(Some(panSem.Return ret),z) ->
iterator_table en arr n pl ->descriptors_below_payload z arr n pl) ->descriptors_below_payload t arr n pl.
Proof.
intros M At Run Inp Process;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(source_work_total statement_steps tx_iteration s)as(k & Work).
destruct(completed_tx_iteration s t k (proj1 Ms) Run Work)as(d & dz & en & z & tx & ret & dc & pc & D & _ & _ & Dom & Code & Begin & Mid & End & Exec & _ & _ & Visit & _).
pose proof(f_equal fst End:memory t=memory z)as Same.
unfold descriptors_below_payload;rewrite Same;fold(descriptors_below_payload z arr n pl).
apply (Process en z ret Visit Exec), (iterator_table_data dz en _ _ _ Mid).
destruct(iterator_table_data s d arr n pl Begin Inp)as(Rows & h & Hp & (hp & fp & sp & Ptr & Ord) & Below & Fit).
unfold heap_ptr_at in Hp;rewrite(proj1 Ptr)in Hp;injection Hp as <-.
assert(Md:mapped d)by(split;[rewrite Code;apply Ms|rewrite Dom;apply Ms]).
destruct(decoder_preserves_input_spans d dz arr n pl hp fp sp tx Md Ptr Ord Fit Rows D)as(After & next & P & O & Room).
split;[exact After|exists next;split;[apply P|split;[exists next,fp,sp;auto|split;lia]]].
Qed.
End Qz2def.

Module Qz2df0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1c2 Qz383 Qz3b8 Qz4f9.
Import extra.
Import Qzbbe Qzb63 Qz82c Qz41 Qze7.
Import asm.
Import lemmas.
Import Qzf Qz32b Qzc5c Qzc56 Qzc5d Qzc64 Qz26 Qze3.
Import Qz174a Qz31b Qz174c Qz1749 Qz2dec Qz8b8 Qz174b Qz4ff Qz450 Qz5d5 Qz23 Qzb63.
Import SourceSemantics.
Import Qz2ded Qz2dee Qz2def Qz17c Qzc74 ProtectedGlobal.
Import Qz1746 Qz1c3 Qz4a Qz378 Qz44f Qzfda Qz174f Qzd2a Qz1631.
Local Lemma timed_pointer_block input ctxt s0 k init lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start (Seq tx_loop tx_loop_tail)init ->lower<=clock init ->system_call_input_frame start lower ->
exists arr count pl bs,FLOOKUP(globals init)(strlit "bs")=Some(ValWord bs) /\w2n pl+136<=w2n bs /\w2n arr+16*w2n count<=w2n bs /\(0<w2n count ->w2n pl+136<=w2n arr) /\digit_workspace_before start pl /\input_nibble_order start pl /\installed_input_array start arr(w2n count)pl /\has_word init(strlit "ptxs")arr /\has_word init(strlit "ntx")count /\iterator_table init arr(w2n count)pl.
Proof.
intros D start Prior Saved Visit Cut Calls.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(recover_route _ _ _ _ _ _ transaction_pointer_path C Visit)as(s & At & Path).
destruct(transaction_pointer_ordered_bounds input ctxt s0 k s lower D Prior Saved ltac:(pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ Path));lia) At Calls)as(pl & arr & count & bs & Bs & PlFit & Size & Order & Track & Pl & Cell & Num & Table).
assert(Time:lower<=clock s)by(pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ Path));lia).
pose proof(pointer_after_digit_workspace input ctxt s0 k s pl lower D Prior Saved At Time Pl)as Digit.
pose proof(pointer_nibble_before_payload input ctxt s0 k s pl lower D Prior Saved At Time Pl)as Nibble.
destruct Path as(p & mid & [= <-] & E1 & q & last & [= <-] & E2 & _ & <-);inversion E1;subst;inversion E2;subst.
lazymatch goal with Read:eval s _=Some ?v |- _=>
assert(Addr:eval s(Op Add[loc "pl";panLang.Const(n2w 32)])=Some(ValWord(pl+n2w 32)%w))by(cbn[eval loc extra.OPT_MMAP];rewrite Pl;reflexivity);
pose proof(successful_descriptor_load s _ _ _ _ Addr Cell Read)as -> end.
exists arr,count,pl,bs;split;[exact Bs|split;[exact PlFit|split;[exact Size|split;[exact Order|split;[exact Digit|split;[exact Nibble|]]]]]];split;[exact Track|];unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|exact(conj Num Table)].
Qed.
Import Qz2dba.
Definition iteration_descriptor_ceiling {F}(iter:state 64 F):Prop:=
forall bs p len,FLOOKUP(globals iter)(strlit "bs")=Some(ValWord bs) ->
extra.OPT_MMAP(eval iter)decode_args=Some[ValWord p;ValWord len] ->
w2n p+w2n len+8<=w2n bs.
End Qz2df0.

Module Qz2df1.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1c2 Qz383 Qz3b8 Qz4f9.
Import extra.
Import Qzbbe Qzb63 Qz82c Qz41 Qze7.
Import asm.
Import lemmas.
Import Qz31b Qz2dbc Qz2dba Qz174a Qzc59 Qz2dbd Qz2dbe Qz44f.

Import Qz2dbf.

Theorem process_recipient_input_range {F}(start en:state 64 F) lower (bs tx:word 64):
mapped start ->reached Qz1e.entry_call start tx_body en ->lower<=clock en ->
(forall iter,lower<=clock iter ->reached Qz1e.entry_call start tx_iteration iter ->
iteration_input_bounded iter /\
forall p len,extra.OPT_MMAP(eval iter)decode_args=Some[ValWord p;ValWord len] ->
w2n p+w2n len<=w2n bs) ->
has_word en(strlit "tx")tx ->
exists key,gas_cell en tx 152=panSem.Word key /\
(key=n2w 0 \/w2n sponge_frontier<=w2n key /\w2n key+20<=w2n bs) /\
forall hp,heap_ptr_at en hp ->w2n tx+400<=w2n hp.
Proof.
intros M R Cut Input Named.
destruct(reached_transaction_caller_edge start en M R)as(u & At & Edge & G & Mem & _).
pose proof(path_clock_bound _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Edge))as Tu.
destruct(dispatch_decoder_recipient_span_on_path start u M At
(fun iter Site To=>proj1(Input iter ltac:(pose proof(path_clock_bound _ _ _ _ To);lia) Site)))
as(iter & p & len & base & key & To & Site & Args & Hp & Tx & Cell & K & Low & top & fp & sp & Ptr & Ord & Fit).
pose proof(process_call_transaction u en base (proj1(path_mapped _ _ _ _ M At)) Tx Edge)as Local.
unfold has_word in Named,Local;rewrite Named in Local;injection Local as <-.
destruct(Input iter ltac:(pose proof(path_clock_bound _ _ _ _ To);lia) Site)as(Bd & Hi).
pose proof(bounded_iteration_pointer iter p len Bd Args)as Floor.
specialize(Hi p len Args).
exists key;split;[unfold gas_cell in *;rewrite Mem;exact Cell|split].
- destruct K as[Zero|Range];[now left|right;lia].
- intros hp H;unfold heap_ptr_at in H;rewrite G,(proj1 Ptr)in H;injection H as <-;exact Fit.
Qed.
End Qz2df1.

Module Qz2df2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1c2 Qz383 Qz3b8 Qz4f9.
Import Qzc57 Qzc5c Qzc56 Qzc59 Qz1392 Qze3 Qzf Qz32b Qz8b8 Qz54 Qz31b.
Import Qz5d5 Qz1766 Qz1656 Qz164a Qz1615 Qz1767 Qz1614 Qz1393.
Import alignment.
Import Qz1768 Qzd50 Qzd1f Qz3ab Qz2dbf Qz2dbd Qz174a Qz44f.
Import Qz2dc0 Qz2df0 Qz2df1 Qz2dba Qzbbe Qz4a.
Import extra.
Section Guarded.
Context {F:Type}(start first:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64).
Local Abbreviation guard:=(guarded_transaction_state first bo arr pl rows n bs ws).
Hypothesis M:mapped start.
Hypothesis B:base_addr start=n2w sourceBase.
Hypothesis U:unpaired_releases_from Qz1e.entry_call start lower.
Hypothesis P:saved_pair_words Qz1e.entry_call start lower.
Hypothesis Seed:forall init,reached Qz1e.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init.
Hypothesis Body:forall u v rv,reached Qz1e.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guard u ->guard v.


Theorem guarded_environment_recipient_range en (e:state 64 F) tx ts:
(forall iter,lower<=clock iter ->reached Qz1e.entry_call start tx_iteration iter ->
iteration_input_bounded iter /\iteration_descriptor_ceiling iter) ->
reached Qz1e.entry_call start tx_body en ->lower<=clock en ->
has_word en(strlit "tx")tx ->heap_ptr_at en ts ->
(forall a,w2n tx<=w2n a ->w2n a+8<=w2n ts ->memory e a=memory en a) ->
exists key,gas_cell e tx 152=panSem.Word key /\
(key=n2w 0 \/w2n sponge_frontier<=w2n key /\w2n key+20<=w2n bs).
Proof.
intros Input At Cut Named Hp Keep.
assert(Span:forall iter,lower<=clock iter ->reached Qz1e.entry_call start tx_iteration iter ->
iteration_input_bounded iter /\forall p len,extra.OPT_MMAP(eval iter)decode_args=Some[ValWord p;ValWord len] ->
w2n p+w2n len<=w2n bs).
{ intros iter Time Site;destruct(Input iter Time Site)as(Bd & Ceiling);split;[exact Bd|].
destruct(guarded_iteration start first lower bo arr pl rows n bs ws M B U P Seed Body iter Site Time)as(_ & [_ Catalog] & _).
pose proof(proj1(proj1(Catalog ws eq_refl)))as Bs.
intros p len Args;pose proof(Ceiling bs p len Bs Args);lia. }
destruct(process_recipient_input_range start en lower bs tx M At Cut Span Named)as(key & Cell & Range & Fit).
specialize(Fit ts Hp);exists key;split;[|exact Range].
unfold gas_cell in *;rewrite Keep;[exact Cell| |];rewrite frame_slot_offset by(pose proof(w2n_lt ts);lia);lia.
Qed.
End Guarded.
End Qz2df2.

Module Qz2df3.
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
Import Qz1c6 Qz232b Qz2329 Qzfda Qz17c Qz4ff Qz450 Qz232d Qz1776 Qz230e Qz44f Qz23 Qz31b Qz6ad Qzd52 Qz2328 Qz18 Qz2ac Qz5d5 Qz81 Qz1050 Qze3 Qz1e Qz6ac Qz159 Qz173.
Open Scope N_scope.
Import Qz5.
Local Opaque evaluate guest_table guestAst.

Import Qzc5c Qz176e.
Theorem entry_beneficiary_geometry input ctxt s0 k lower en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start tx_body en ->lower<=clock en ->
exists be bo key,(returning_environment_word start lower ->system_environment_word start lower ->memory en(be+n2w 32)%w=Word key) /\w2n sponge_frontier<=w2n key /\w2n key+27<=w2n bo /\
w2n(be+n2w 32)%w+8<=w2n bo /\forall q t,reached tx_body en q t ->
FLOOKUP(globals t)(strlit "be")=Some(ValWord be) /\FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\
(forall bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->w2n bs+72<=w2n(be+n2w 32)%w) /\
(forall sk,FLOOKUP(globals t)sk_key=Some(ValWord sk) ->w2n sk+64<=w2n(be+n2w 32)%w) /\
(forall log,FLOOKUP(globals t)(strlit "journal")=Some(ValWord log) ->w2n log+journal_bytes<=w2n(be+n2w 32)%w).
Proof.
intros D start U Pv En Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
destruct(reached_transaction_history_path start en M En)as(initial & head & ordinal & ls & rv & last & Init & ToEn & _).
pose proof(path_clock_bound _ _ _ _ ToEn)as Te.
destruct(systems_loop_word input ctxt s0 k initial lower D M Base U Pv Init ltac:(lia))as(b & Rb & Route & Loop).
pose proof(route_reaches _ _ _ _ _ Route)as ToInit;pose proof(path_clock_bound _ _ _ _ ToInit)as Ti.
destruct(block_entry_word start b lower M Base U Pv Rb ltac:(lia))as(before & Rbefore & ToB & BeB & Entry).
pose proof(path_clock_bound _ _ _ _ ToB)as Tb.
destruct(environment_locations_cut input ctxt s0 k lower D U Pv before Rbefore ltac:(lia))as(be & hp & Be & Hp & Room & Digit & Loc).
pose proof(proj1 Loc)as Sponge.
destruct location_keys_checked as(CSk & CJ & CBs & CNib & CWs).
assert(KeepAt:forall key allowed q t,forallb(Qz17c.entry_ok key allowed)(functions guestAst)=true ->
keeps_key key allowed exec_call=true ->reached first_system_site b q t ->FLOOKUP(globals t)key=FLOOKUP(globals before)key).
{ intros key allowed q t Cl K R;exact(proj2(reached_keeps_key _ _ Cl _ _ _ _ (proj1(path_mapped _ _ _ _ M Rbefore)) K (reached_trans _ _ _ _ _ _ ToB R))). }
pose proof(path_mapped _ _ _ _ M Rbefore)as Mb;pose proof(path_mapped _ _ _ _ M Rb)as Mfs.
assert(KeepBe:forall q t,reached first_system_site b q t ->FLOOKUP(globals t)(strlit "be")=Some(ValWord be)).
{ intros q t R;rewrite(proj2(reached_keeps_key _ _ environment_name_checked _ _ _ _ (proj1 Mfs) (eq_refl:keeps_key(strlit "be")outside_block_callers first_system_site=true) R)),BeB;exact Be. }
destruct(Entry(be+n2w 32)%w hp Hp Room)as(Mfirst & BoB).
assert(KeepBo:forall q t,reached first_system_site b q t ->FLOOKUP(globals t)(strlit "bo")=Some(ValWord hp)).
{ intros q t R;rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ (proj1 Mfs) (eq_refl:keeps_key(strlit "bo")outside_block_callers first_system_site=true) R));exact BoB. }
assert(ToEnF:reached first_system_site b tx_body en)by exact(reached_trans _ _ _ _ _ _ ToInit ToEn).

destruct(execute_block_beneficiary_range_cut input ctxt s0 k before lower D U Pv ltac:(lia) Rbefore)
as(st & raw & env & hdr & _ & _ & _ & _ & EnvName & RawKey & Floor & KeyEnd & cap & Top & Limit & _).
rewrite Be in EnvName;injection EnvName as <-. unfold heap_ptr_at in Hp;rewrite Hp in Top;injection Top as <-.
exists be,hp,(raw+n2w 32)%w;split.
{ intros Ret Sys.
destruct(reached_entry_word input ctxt s0 k en lower D M Base U Pv Ret En Cut)as(earlier & Init2 & _ & _ & Words).
assert(earlier=initial)by(exact(unique_transaction_loop_entry start earlier initial M Init2 Init));subst earlier.
(* the word, from the allocation back to the execute_block call *)
assert(Kloop:memory initial(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ apply(Loop(be+n2w 32)%w hp);[|intros q bs R Bs|exact BoB|exact Room].
- intros p u v E R Ru Run Cv;exact(Sys p u v be E Ru (KeepBe _ _ R) Run Cv).
- rewrite(KeepAt _ _ _ _ CBs (eq_refl:keeps_key(strlit "bs")after_init_name exec_call=true) R)in Bs.
exact(proj2(proj2(proj2(proj2(proj2 Loc)))) bs Bs). }
assert(Kentry:memory en(be+n2w 32)%w=memory initial(be+n2w 32)%w).
{ apply(Words hp be(KeepBo _ _ ToInit)(KeepBe _ _ ToInit) Room). }

now rewrite Kentry,Kloop,Mfirst. }
split;[exact Floor|split;[lia|split;[exact Room|]]].
intros q t Rt;pose proof(reached_trans _ _ _ _ _ _ ToEnF Rt)as R.
split;[exact(KeepBe _ _ R)|split;[exact(KeepBo _ _ R)|]].
destruct Loc as(_ & _ & _ & Skey & Jr & Bslot).
split;[intros bs N|split;[intros sk N|intros log N]].
- rewrite(KeepAt _ _ _ _ CBs (eq_refl:keeps_key(strlit "bs")after_init_name exec_call=true) R)in N;exact(Bslot bs N).
- rewrite(KeepAt _ _ _ _ CSk (eq_refl:keeps_key sk_key after_init_name exec_call=true) R)in N;exact(Skey sk N).
- rewrite(KeepAt _ _ _ _ CJ (eq_refl:keeps_key(strlit "journal")after_init_name exec_call=true) R)in N;exact(Jr log N).
Qed.
End Qz2df3.

Module Qz2df4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz139f Qz118b Qz118e Qzd65 Qzd66 Qzc08 Qz8c3 Qz8d5 Qzd60 Qzd5e Qzd5d Qzc0c Qz6a5 Qz6aa Qz8f2 Qzd4 Qz1 Qz54 Qz184 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz159 Qz662 Qz670.
Import Qz13b7 Qz8d7 Qzcdb Qz1c6 Qz6a8 Qz8c2 Qz6a6 Qzd70 Qz10e4 Qzd5f Qzd6f Qzd71 Qz8c5 Qz378 Qz13a0 Qz118f Qzd64 Qzd5b Qzc06 Qzc09 Qz4f Qz4a.
Import Qz8b7.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import lemmas.
Import Qzd64 Qzd5d Qzd5e Qzd60 Qzc08 Qze97 Qz8c5 Qzc0c Qz6aa Qz159 Qze96 Qzc06 Qz670 Qzd5b Qz873 Qz874 Qzd4f Qzd57 Qz3 Qz1 Qz81 Qzefe Qz18 Qzd4 Qz6a5 Qz23 Qz2ac Qzf7 Qz8c Qz4f.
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
Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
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
Import Qzc0b.
Import Qzd59 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzd5c.
Import Qz8b7.
Import Qzd5d Qzc0c Qzc08 Qz8f2 Qze97 Qz672 Qzc07 Qz670 Qz662 Qz4f.
Import alignment.
Import Qz15c7 Qz1769 Qz1d81 Qz874 Qze97 Qzd64.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* the geometric companion: every grouped table at s avoids the block-key/output gap *)
Definition tables_avoid_gap {F}(s:state 64 F) bs pl rows count bo arr tx log buf:=
forall hp old fresh,heap_ptr_at s hp ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->
instance_group s hp(plus_tx_record(withdrawal_block_regions bs pl rows count log bo arr(BuilderKeyBuffer buf)tx)tx)(old++fresh) ->
forall item,List.In item(old++fresh) ->apart_from(environment_gap bs bo)item.

(* seed at the price binding: the layout over regions extends to regions plus the gap *)
Theorem layout_add_gap {F}(s:state 64 F) bs pl rows count bo arr tx log buf(regions:word 64->N->Prop):
ordinary_mark_layout bs pl rows count bo arr tx log buf regions s ->tables_avoid_gap s bs pl rows count bo arr tx log buf ->
88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+24<=w2n bo ->
ordinary_mark_layout bs pl rows count bo arr tx log buf(fun b n=>regions b n \/environment_gap bs bo b n)s.
Proof.
intros(Active & Ext & Apart) Gap Lo Room.
pose proof Active as(hp & old & fresh & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(BoTop:w2n bo+72<=w2n hp).
{ assert(Owned:plus_tx_record(withdrawal_block_regions bs pl rows count log bo arr(BuilderKeyBuffer buf)tx)tx bo 72)
by(unfold plus_tx_record,withdrawal_block_regions,journal_output_regions,request_output_regions;tauto).
destruct(Bounds _ _ Owned);lia. }
split;[exact Active|split].
- intros h Hh b n[R|(-> & ->)];[exact(Ext h Hh b n R)|].
unfold heap_ptr_at in H,Hh;rewrite H in Hh;injection Hh as <-;lia.
- intros h o f Hh Bl Tr Gr item In b n c k[R|G]S;[exact(Apart h o f Hh Bl Tr Gr item In b n c k R S)|exact(Gap h o f Hh Bl Tr Gr item In b n c k G S)].
Qed.

(* the reader at an actual admission setter entry: its field table is away from the environment record *)
End Qz2df4.

Module Qz2df5.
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
Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.
Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz327.
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz2dce Qz2dcd Qz1768 Qz1656 Qz8c7 Qz174a Qz1c2 Qz383 Qzc57 Qz1393 Qzd68.
Import Qz2d90 Qz1de1 Qzfda Qz17c Qzd54 Qz6ad Qzce0 Qz2dc0 Qz2dbd.
Import Qz1dc1.
Import Qz2dcf.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz1768 Qz383 Qz1769 Qz1767 Qz1766 Qz1393 Qz13a3 Qz670 Qzc08 Qzd4 Qz159 Qz81 Qze1 Qz18 Qz2ac Qze3 Qz5d5 Qz173 Qzc57 Qz1c2 Qz54 Qz4f Qz1614 Qz1615.
Import Qz176a Qzcc1 Qzd59 Qzcb8 Qz1656 Qz8f2 Qzc0b Qz1620 Qzf7 Qz1402 Qz5 Qz3.
Import Qz176b Qz1050 Qz176c Qzd68 Qzce0 Qz8c7 Qz1613 Qzd1b Qz1617 Qz4fa Qz3b8 Qz1400 Qz890 Qz164a Qz1e Qzfc Qz31b Qz8f Qz679 Qz8f5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz139f Qz118b Qz118e Qzd65 Qzd66 Qzc08 Qz8c3 Qz8d5 Qzd60 Qzd5e Qzd5d Qzc0c Qz6a5 Qz6aa Qz8f2 Qzd4 Qz1 Qz54 Qz184 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz159 Qz662 Qz670.
Import Qz13b7 Qz8d7 Qzcdb Qz1c6 Qz6a8 Qz8c2 Qz6a6 Qzd70 Qz10e4 Qzd5f Qzd6f Qzd71 Qz8c5 Qz378 Qz13a0 Qz118f Qzd64 Qzd5b Qzc06 Qzc09 Qz4f Qz4a.
Import Qz8b7.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import lemmas.
Import Qzd64 Qzd5d Qzd5e Qzd60 Qzc08 Qze97 Qz8c5 Qzc0c Qz6aa Qz159 Qze96 Qzc06 Qz670 Qzd5b Qz873 Qz874 Qzd4f Qzd57 Qz3 Qz1 Qz81 Qzefe Qz18 Qzd4 Qz6a5 Qz23 Qz2ac Qzf7 Qz8c Qz4f.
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
Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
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
Import Qzc0b.
Import Qzd59 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzd5c.
Import Qz8b7.
Import Qzd5d Qzc0c Qzc08 Qz8f2 Qze97 Qz672 Qzc07 Qz670 Qz662 Qz4f.
Import alignment.
Import Qz15c7 Qz1d81 Qz874 Qze97 Qzd64.
Import Qz2dd0 Qz176f Qz2df4 Qz1769 Qz1656 Qz1767.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation mark:=(binding_name "sender").
Local Abbreviation price := (binding_name "price").

(* the fresh-call step: block rows avoid the gap before state_fresh_tx (block_environment_rows), and
   the new transaction rows are built at or above ts, past bo *)
Theorem fresh_tables_avoid_gap {F}(start pre m:state 64 F) lower bs pl rows n bo arr c:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->lower<=clock pre ->
reached Qz1e.entry_call start Qz8c7.fresh_tx_call pre ->
evaluate(Qz8c7.fresh_tx_call,pre)=(None,m) ->
prior_withdrawal_catalog pre bo arr pl rows n bs c ->block_environment_rows pre bs bo ->
w2n(block_key_address bs)<=w2n bo ->w2n bo<=w2n arr ->
forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
tables_avoid_gap m bs pl rows n bo arr tx log buf.
Proof.
intros M B U P Cut At Run C Rows KeyBo Order tx log buf Group h os fs _ Bl Tr G item In.
destruct(ordinary_fresh_table_partition start pre m lower bs pl rows n bo arr c M B U P Cut At Run C)as(_ & Part).
destruct(Part tx log buf Group h os fs Bl Tr G)as(Ptr & Bound & Bind & Ready & Fresh).
apply List.in_app_or in In;destruct In as[Io|If].
- exact(Rows tx os Bind Ready item Io).
- intros b k x len(-> & ->)Seg;pose proof(Fresh item If x len Seg);unfold segment_apart;left;lia.
Qed.

(* guarded_price_layout with the gap added to the seeded region set: the mark layout at the price
   binding is over the receipt regions plus environment_gap, which the admission traversal carries
   to every setter entry, where layout_field_away applies *)
End Qz2df5.

Module Qz2df6.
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
Import Qz1c3 Qz1623 Qz118b Qz1 Qz450 Qz784 Qz44f Qz23 Qz31b Qzd52 Qze0 Qz18 Qz15c7 Qz1df6 Qz2d8a Qz2d83 Qz1dde Qz15e6 Qz1df9 Qz1de1 Qz13a0 Qz5d5 Qz81 Qz54 Qz2db3 Qze3 Qz670 Qz2325 Qz1e Qz8f2 Qz173.
Open Scope N_scope.
Import Qz5.
Local Opaque evaluate guest_table guestAst.

Theorem price_environment_gap_regions input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf c dir floor key storage (reg:word 64->N->Prop):
let small:=sender_regions(high_account_regions bs pl rows n bo arr ts log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start output_init out ->reached output_init out admission_binding p ->
caller_path environment_mark environment_allocation e admission_binding p ->lower<=clock e ->
FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals p)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n ts ->
w2n c+8<=w2n bs ->w2n buf+64<=w2n ts ->w2n bs+80<=w2n key ->has_word p(strlit "sender")key ->
(forall b len,reg b len ->w2n bs<=w2n b) ->
(w2n bs<=w2n(block_key_address bs) ->reg(block_key_address bs)64) ->
query_owned reg key ->ordinary_mark_layout bs pl rows n bo arr ts log buf reg p ->
query_owned small key ->ordinary_mark_layout bs pl rows n bo arr ts log buf small p ->
withdrawal_scan_catalog p bs pl rows n bo arr ts log buf c dir floor ->
w2n ts+72<=w2n storage ->storage_root_cells ts storage p ->
ordinary_mark_layout bs pl rows n bo arr ts log buf reg e /\
forall b len a,reg b len ->contained_word b len a ->w2n bs<=w2n a ->(w2n bo<=w2n a \/w2n log+journal_bytes<=w2n a) ->
w2n(block_key_address bs)+52<=w2n a ->memory e a=memory p a.
Proof.
intros small D start U P Out Site Path Cut Bo J SB Bs Arr Code Fl Ts Low Buf Fit Sender High Own Q L Qs Ls C Order Empty.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(price_check_path input ctxt s0 k out p e lower D Out Site Path Cut)
as(bound & en & z & rv & Edge & Tail & Visit & Run & Time & InFrame & OutFrame & Name & BoundName).
assert(Se:has_word en(strlit "sender")key)by(unfold has_word;rewrite Name;exact Sender).
assert(Le:ordinary_mark_layout bs pl rows n bo arr ts log buf reg en)
by(change(ordinary_mark_layout bs pl rows n bo arr ts log buf reg(state_frame en));rewrite InFrame;exact L).
assert(Lse:ordinary_mark_layout bs pl rows n bo arr ts log buf small en)
by(change(ordinary_mark_layout bs pl rows n bo arr ts log buf small(state_frame en));rewrite InFrame;exact Ls).
pose proof(withdrawal_scan_catalog_frame p en _ _ _ _ _ _ _ _ _ _ _ _ InFrame C)as Ce.
destruct(returning_check_regions input ctxt s0 k out en z lower key rv bs pl rows n bo arr ts log buf c dir floor reg D U P Out Visit Run Time Se SB
ltac:(lia) Low Buf Code Ts High Own Q Le Ce)as(Lz & Cz & CheckWords).
assert(Ee:storage_root_cells ts storage en)by(change(storage_root_cells ts storage(state_frame en));rewrite InFrame;exact Empty).
destruct(ordinary_check_storage input ctxt s0 k out en z lower bs pl rows n bo arr ts log buf c dir floor key storage rv D U P Out Visit Run Time SB
ltac:(lia) Code Fl Ts Buf Low Fit Qs Se Lse Ce Order Ee)as(_ & _ & Ez).
assert(Lb:ordinary_mark_layout bs pl rows n bo arr ts log buf reg bound)
by(change(ordinary_mark_layout bs pl rows n bo arr ts log buf reg(state_frame bound));rewrite OutFrame;exact Lz).
assert(Eb:storage_root_cells ts storage bound)by(change(storage_root_cells ts storage(state_frame bound));rewrite OutFrame;exact Ez).
pose proof(withdrawal_scan_catalog_frame z bound _ _ _ _ _ _ _ _ _ _ _ _ OutFrame Cz)as Cb.
pose proof(reached_child _ _ _ _ _ _ Site Edge)as Rb.
assert(Sb:has_word bound(strlit "sender")key)by(unfold has_word;rewrite BoundName;exact Sender).
destruct(second_account_regions input ctxt s0 k out bound e lower key D U P Out Rb Tail Cut Sb)
as(q & Seen & End & Sq & Second).
destruct(Second bs pl rows n bo arr ts log buf c dir floor reg SB ltac:(lia) Low Buf ltac:(lia) High Q Lb Cb)as(Lq & Cq & LookupWords & Saved).
pose proof(reached_trans _ _ _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root admission_binding p) Edge) Seen)as Rq.
destruct(price_journal_and_key start p lower bo M (declaration_base _ _ _ D) U P (reached_trans _ _ _ _ _ _ Out Site)
ltac:(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia) Bo)as(sk & log0 & _ & _ & Names).
destruct(Names _ _ (reached_root admission_binding p))as(J0 & _);rewrite J in J0;injection J0 as <-.
set(watch:=fun v:state 64 HostMemory.HostMemory=>forall b len a,reg b len ->contained_word b len a ->
w2n bs<=w2n a ->(w2n bo<=w2n a \/w2n log+journal_bytes<=w2n a) ->memory v a=memory q a).
destruct(ordinary_edits_regions watch input ctxt s0 k out p q e lower bs pl rows n bo arr ts log buf c dir floor key storage reg
D U P Out Site Rq End Cut Bo (proj1(Names _ _ Rq)) SB ltac:(lia) Arr Fl Ts Low Buf ltac:(lia) Fit Q Sq Order High
ltac:(intros u v Eq W b len a R A Lo Outside;rewrite Eq;exact(W _ _ _ R A Lo Outside))
ltac:(intros balance u v r R Jv Name0 Live RunE TimeE Journal Keep W b len a Reg A Lo Outside;
rewrite(Keep _ _ a Reg A ltac:(destruct Outside;lia));exact(W _ _ _ Reg A Lo Outside))
ltac:(intros u v r R RunE Keep W b len a Reg A Lo Outside;rewrite(Keep a Lo);exact(W _ _ _ Reg A Lo Outside))
(conj Lq(conj Cq(Saved storage ltac:(lia) Order Eb))) ltac:(intros ? ? ? ? ? ? ?;reflexivity))as((LeNd & _ & _) & EditWords).
split;[exact LeNd|].
intros b len a R A Lo Outside Hi.
rewrite(EditWords _ _ a R A Lo Outside),(LookupWords _ _ a R A).
change(memory(state_frame bound)a=memory p a);rewrite OutFrame;change(memory z a=memory p a).
rewrite(CheckWords _ _ a R A ltac:(lia) ltac:(lia));exact(f_equal(fun st=>memory st a)InFrame).
Qed.
End Qz2df6.

Module Qz2df7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1768 Qz2df3 Qz2df5 Qz2df6 Qz2de4 Qz1776 Qz232b Qz176f Qz1655 Qzf7 Qz2324 Qz15e6 Qz2dd0 Qz2dc0 Qz2dd5 Qz1dde Qz1769 Qz8c7 Qz2d7a Qz81 Qze1 Qz1e Qz1 Qz5 Qz3 Qz1dc1 Qz18 Qz2ac Qze3 Qz23 Qz450 Qz784 Qz161d Qze0 Qz1623 Qzfda Qz8f2 Qzdef Qz670 Qz11e5 Qz783 Qzfdf Qz2327 Qz31e Qz4f Qz159 Qz13a3 Qz173 Qz5d5 Qz44f Qz8b1 Qz1c2 Qz2323 Qz2df2 Qzcca Qzd52 Qzd64.
Import Qz31b Qz174a Qz232a Qz327 Qz876 Qz1c3 Qz32a Qz1de5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Example price_before_environment: first_before(binding_name "price")environment_mark(transaction_after_fresh false)=Some admission_binding.
Proof. vm_compute;reflexivity. Qed.

Import Qz2d96 Qz1620 Qzc08 Qz15c7 Qz10e4 Qz1767.
Import List.

Lemma mark_block_rows {F}(s:state 64 F) bs pl rows n bo arr ts log buf reg:
ordinary_mark_layout bs pl rows n bo arr ts log buf reg s ->
represented_rows s bs (fun xs=>forall r,List.In r xs ->apart_from reg r).
Proof.
intros ((h & old & fresh & Ptr & A & Cap & Bs & Ts & B & T & Bl & Tr & ND & Gr & Bounds) & Fit & Apart) hp xs Bind Ready.
assert(Eq:xs=old).
{ apply(bound_instance_list_unique s hp h bs _ xs old Bind Bl Ready).
intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl I)))). }
subst xs;intros r I;exact(Apart h old fresh Ptr Bl Tr Gr r(in_or_app _ _ _ (or_introl I))).
Qed.

Definition beneficiary_position {F}(s:state 64 F)(bs bo:word 64):=
forall env,FLOOKUP(globals s)(strlit "be")=Some(ValWord env) ->
let a:=(env+n2w 32)%w in w2n a+8<=w2n bo /\w2n(block_key_address bs)+64<=w2n a /\
forall log,FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n log+journal_bytes<=w2n a.
End Qz2df7.

Module Qz2df8.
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
Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.
Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz327.
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Import Qz1dea Qz1df4 Qz1ddf Qz4f5 Qzc7c Qz1454 Qz1010 Qz121e Qz64f Qz64e Qz105f Qzef Qz1c3.
Import Qz1df5 Qz784.
Import Qz1df6 Qz1099.

Import Qz2d8a Qz2db3 Qz2dd0 Qz2d83.
Import Qz2dd1 Qz1e06 Qz8f.
Import Qz2dd3 Qz2dd4 Qz2dcc Qz231e Qz2dd2.
Import Qz2dd5 Qz2dbf.
Import Qz2de2 Qz2de4 Qz2de1 Qz2de3 Qz2dd6 Qz2323 Qze7d Qze79 Qz19d2 Qz142c.
Import Qz1620 Qz1de3 Qz1621 Qz15e6.
Import Qz10e4.
Import Qz1de5 Qz2dce Qz2dcd Qz1768 Qz1656 Qz174a Qzc57.
Import Qzce0 Qz2dc0 Qz2dbd.
Import Qz1dc1.
Import Qz2dcf.
Import Qz1df9 Qzfda Qz876 Qz32a Qz1197 Qz1652.
Import Qz2d7a Qz2d8e Qz2d90 Qz1de1 Qz17c Qzd54 Qz6ad Qz161d Qz1de4 Qz1626.
Import Qz2d86 Qz2316 Qz1631 Qzd2a Qz11e5 Qzcca Qz2325.
Import Qzb04.
Import Qz1e Qz81 Qz5 Qz3 Qz1 Qz18 Qz2ac Qze3 Qz450 Qz23 Qz44a Qze1 Qz5d5 Qzc14 Qz31b Qz173 Qzcc3 Qz1c2 Qzd1d Qzd1b Qz8c7 Qz1393 Qz1611 Qz1613 Qzd50 Qzd4 Qz159 Qz4f Qz8f5 Qz318.
Import Qz383 Qz54 Qz1392 Qz1614 Qz109c.
Import Qz13a3 Qz1615 Qzd68 Qzd64 Qz8b7 Qz118b Qze0 Qz175 Qzf7 Qzd7f Qz679 Qz67 Qz174 Qze7 Qz382 Qz1c6 Qz8b8 Qz5ff.
Import Parameters.
Import Qz13a2 Qz118b Qzd64 Qz8b7 Qz1e Qz5 Qz3 Qz81 Qze1 Qz18 Qz2ac Qze3 Qz8b8 Qz64 Qz159.

Import Qz2d91 Qz1626.
Import Qz173 Qz13a3 Qz1393 Qz8c7 Qz1c6 Qz8f Qz890 Qz5d5.
Import Qz2dd0 Qz2d9b Qz2d9a Qz1dc1.
Import Qz2dd5 Qz2de5.
Import Qz2de6.
Open Scope N_scope.
Local Opaque guestAst guest_table.

(* Creation tag and count at the message without the current transaction's return. *)
Theorem guarded_creation_environment_tag_reach input ctxt s0 k first en m e lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=guarded_transaction_state first bo arr pl rows n bs ws in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(forall init,reached Qz1e.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init) ->
(forall u v r,reached Qz1e.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached Qz1e.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
reached Qz1e.entry_call start tx_body en ->
evaluate(Qz8c7.fresh_tx_call,en)=(None,m) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->lower<=clock e ->
mapped first ->encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(block_key_address bs)+64<=w2n arr+128 ->
forall decoded,has_word e(strlit "tx")decoded ->gas_cell e decoded 152=Word(n2w 0) ->gas_cell e decoded 0<>Word(n2w 4).
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code decoded Name Zero Tag.
destruct(guarded_environment_band_reach input ctxt s0 k first en m e lower bs pl rows n bo arr ws
D U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code)
as(_ & tx & top & FirstName & Local & _ & _ & Keep & _ & Size & _).
unfold has_word in Name,Local;rewrite Name in Local;injection Local as <-.
assert(F0:w2n(decoded+n2w 0)%w=w2n decoded+0)by(apply frame_slot_offset;pose proof(w2n_lt top);lia).
assert(F152:w2n(decoded+n2w 152)%w=w2n decoded+152)by(apply frame_slot_offset;pose proof(w2n_lt top);lia).
unfold gas_cell in Zero,Tag;rewrite Keep in Zero,Tag by lia.
refine(creation_recipient_excludes_setcode start en lower decoded _ At _ Input FirstName Zero Tag).
- exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
- pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia.
Qed.

Theorem guarded_creation_count_at_message_reach input ctxt s0 k first en m e a lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=guarded_transaction_state first bo arr pl rows n bs ws in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(forall init,reached Qz1e.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init) ->
(forall u v r,reached Qz1e.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached Qz1e.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
reached Qz1e.entry_call start tx_body en ->
evaluate(Qz8c7.fresh_tx_call,en)=(None,m) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->lower<=clock e ->
mapped first ->encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(block_key_address bs)+64<=w2n arr+128 ->
caller_path mark_msg msg_node a environment_allocation e ->lower<=clock a ->
(forall decoded,has_word e(strlit "tx")decoded ->gas_cell e decoded 152=Word(n2w 0)) ->
exists te,heap_ptr_at e te /\w2n sponge_frontier<=w2n te /\has_word a(strlit "te")te /\(forall mv,heap_ptr_at a mv ->w2n te+200<=w2n mv) /\gas_cell a te 152=Word(n2w 0).
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code Way Ta Null.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as B.
assert(Rm:reached Qz1e.entry_call start(transaction_after_fresh false)m)
by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ Rm(cut_path_reaches _ _ _ _ _ Path))as Re.
destruct(guarded_environment_band_reach input ctxt s0 k first en m e lower bs pl rows n bo arr ws
D U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code)
as((tx & key & te & Tx & _ & Floor & Hp & Room & _)&decoded & top & Named & Te & Htop & _ & Words & Keys & Band).
unfold has_word in Te;rewrite Tx in Te;injection Te as <-.
assert(Different:gas_cell e tx 0<>panSem.Word(n2w 4)).
{ exact(guarded_creation_environment_tag_reach input ctxt s0 k first en m e lower bs pl rows n bo arr ws
D U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code tx Tx(Null tx Tx)). }
assert(Gs:good_locals size_good start)by(change(gl_map size_good(locals s0));rewrite(declaration_preserves_locals _ _ _ D);apply gl_empty).
pose proof(proj1(reached_good_locals size_good guest_sizes_good Qz1e.entry_call start environment_allocation e (proj1 M) eq_refl Gs Re))as Ge.
exists te;split;[exact Hp|split;[lia|]].
apply(ordinary_environment_creation_count start e a lower tx te M B U P Ge (initialized_store_locals input ctxt s0 k D) Re Way Ta Tx Hp Floor ltac:(lia) Different).
intros u array Ou H;destruct(split_caller_path _ _ _ _ _ _ _ Way (proj1 lr_checks))as(u' & First & Rest).
pose proof(caller_path_deterministic _ _ u' u _ _ First Ou)as ->.
assert(Tu:lower<=clock u)by(pose proof(path_clock_bound _ _ _ _(cut_path_reaches _ _ _ _ _ Rest));lia).
destruct(allocation_listed_rows start en e u lower tx top array M B U P Input At ltac:(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia) Named Htop Re Tx (proj1 Keys) Band Words Ou Tu H)
as(_ & _ & naddr & Naddr & Size & _);exists naddr;auto.
Qed.
End Qz2df8.

Module Qz2df9.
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


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz327.
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Import Qz1dea Qz1df4 Qz1ddf Qz4f5 Qzc7c Qz1454 Qz1010 Qz121e Qz64f Qz64e Qz105f Qzef Qz1c6 Qz1c3.
Import Qz1df5 Qz784 Qze7.
Import Qz1df6 Qz1099.
Import Qz1df9 Qzfda Qz876 Qz32a Qz318 Qz1197 Qz1393 Qzf7.
Import Qz2d7a Qz2d8e Qz2d90 Qz1de1 Qz17c Qzd54 Qz6ad Qz8c7 Qz13a3 Qz161d Qz1de4 Qz1615.
Import Qz2d91 Qz2d92 Qz11e5 Qzcca.
Import Qz2d93 Qz164a Qz1626 Qz382 Qz175 Qz1750 Qz1638 Qzd59 Qzcc3 Qzcb8 Qz1656.
Import Qz1e07 Qz19d2 Qz1dd6 Qz1dd7 Qz1744.
Import Qz1dfa Qz1def Qz15e6 Qzb04 Qz2d94.
Import Qz1e06.
Import Qz2dd5 Qz1768 Qz2dc0 Qz2dcc Qz174a Qzc57 Qz383 Qz1c2 Qz231e Qz2dd2.

Import Qz176e Qz2de7 Qz2de9 Qz2de8 Qz1652.
Import Qz1dc1 Qz1d27 Qz2dea.
Import Qz1fe3.
Import Qz2df0 Qz2df2.
Import Qz2d96 Qz1767 Qz176f Qz2df7.
Import Qz2d97.
Definition ordinary_environment_at_message {F}(start site:state 64 F)bo arr pl rows n bs c:=
warmed_catalog_range start site bo arr pl rows n bs c(block_key_address bs) /\beneficiary_position site bs bo.
End Qz2df9.

Module Qz2dfa.
Import Qz1e5d.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e08 Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.
Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.
Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz327.
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Import Qz1dea Qz1df4 Qz1ddf Qz4f5 Qzc7c Qz1454 Qz1010 Qz121e Qz64f Qz64e Qz105f Qzef Qz1c3.
Import Qz1df5 Qz784.
Import Qz1df6 Qz1099.
Import Qz1df9 Qzfda Qz876 Qz32a Qz1197 Qz1652.
Import Qz2d7a Qz2d8e Qz2d90 Qz1de1 Qz17c Qzd54 Qz6ad Qz161d Qz1de4.
Import Qz2d91 Qz2d92.
Import Qz2d93 Qz164a Qz1626 Qz1750 Qz1638 Qzd59 Qzcb8 Qz1656.
Import Qz1e07 Qz19d2 Qz1dd6 Qz1dd7 Qz1744.
Import Qz1dfa Qz1def Qz15e6 Qz2d94.
Import Qz1e06.
Import Qz1621 Qz19d1 Qz1fe3 Qz1051 Qzd52.
Import Qz2d95 Qz1767 Qz2d96.
Import Qz2d97 Qzdbd.
Import Qz2d99 Qz1fe2 Qzf0d.
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz4a Qz184 Qz8d7 Qz378.

Import Qz2d86 Qz2316 Qz1631 Qzd2a Qz11e5 Qzcca Qz2325.
Import Qzb04.
Import Qz1e Qz81 Qz5 Qz3 Qz1 Qz18 Qz2ac Qze3 Qz450 Qz23 Qz44a Qze1 Qz5d5 Qzc14 Qz31b Qz173 Qzcc3 Qz1c2 Qzd1d Qzd1b Qz8c7 Qz1393 Qz1611 Qz1613 Qzd50 Qzd4 Qz159 Qz4f Qz8f5 Qz318.
Import Qz383 Qz54 Qz1392 Qz1614 Qz109c.
Import Qz13a3 Qz1615 Qzd68 Qzd64 Qz8b7 Qz118b Qze0 Qz175 Qzf7 Qzd7f Qz679 Qz67 Qz174 Qze7 Qz382 Qz1c6 Qz8b8 Qz5ff.
Import Parameters.
Import Qz13a2 Qz8c7 Qz173 Qz8b8 Qz64 Qz1c6.
Import Qz13a3.
Import Qz2d91 Qz1626.

Import Qz1de9 Qz2da1 Qz2da2 Qz1dec.
Import Qz2dac Qz1def Qz2d83.
Import Qz2d9b Qz2d9a.
Import Qz1e07 Qz15e4 Qz118e Qzddb Qzd64 Qz8b7 Qz118b Qz44f Qz159 Qz5fa Qz1e Qz81 Qzf7 Qz382 Qz175 Qze3 Qz63 Qz31b Qz5d5 Qz107e Qz1 Qz5 Qz3 Qz18 Qz23 Qze1 Qz2ac.
Import Qz1051 Qz1e08.
Import Qz784 Qz19d2 Qz1e06 Qz4f.
Import Qz1e5d Qz1620 Qzd66 Qzd65.
Import Qzdbd Qzd4.
Import Qz1fe2.
Import Qz1fe3 Qz19d1.
Import Qz2dad Qz2dae Qz2daf.
Import Qz2db0 Qz1345.
Import Qz1615 Qz1393 Qzd57.
Import words.
Import asm.
Import Qz3 Qz5 Qz81 Qzc70 Qz1c2 Qz10 Qzc Qz55 Qzfda Qz318 Qz2ac Qz18 Qz63 Qz5f7 Qz5d5 Qz3ad Qz1c3 Qz4a Qz876 Qz173 Qze3 Qz1e.
Import alignment.
Import Qz1770 Qzc5c Qzc56 Qz8b8 Qz71f Qzf Qz31b Qz17c.
Import Qzc57 Qzc59 Qz3b8 Qz32b Qz383.
Import Qzfc Qz32a Qz281c Qz15eb Qz15ea Qz2e9 Qz175 Qz31e.
Import Qz1626 Qz13a3 Qz8c7 Qzf7 Qze0 Qz4a6 Qz173.

Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Import Qz1c2 Qz383 Qz3b8 Qz4f9.
Import Qzc57 Qzc5c Qzc56 Qzc59 Qz1392 Qze3 Qzf Qz32b Qz8b8 Qz54 Qz31b.
Import Qz5d5 Qz1766 Qz1656 Qz164a Qz1615 Qz1767 Qz1614 Qz1393.
Import Qz2db1 Qz2db2 Qz281d Qz1768 Qz2d9b.
Open Scope N_scope.

(* Shared producer at an arbitrary reached invoke_message site: the warming catalog (protected=bo), the journal bound
   and the warm links, all for the guard's (bo,arr). *)
Theorem guarded_invocation_site input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=transaction_request_invariant bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory) in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start beacon_call_site b ->lower<=clock b ->has_word b(strlit "pl")pl ->
mapped first ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->receipt_catalog_seed start first bs pl rows n bo arr ->
encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr ->
(forall init,reached Qz1e.entry_call start(Seq tx_loop tx_loop_tail)init ->guarded_transaction_state first bo arr pl rows n bs ws init) ->
(forall u v rv,reached Qz1e.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guarded_transaction_state first bo arr pl rows n bs ws u ->guarded_transaction_state first bo arr pl rows n bs ws v) ->
(forall pre mid e a mv,reached Qz1e.entry_call start tx_body pre ->inv pre ->evaluate(Qz8c7.fresh_tx_call,pre)=(None,mid) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->lower<=clock e ->
caller_path mark_msg msg_node a environment_allocation e ->caller_path mark_msg msg_node a(transaction_after_fresh false)mid ->
lower<=clock a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->warming_anchor_inputs a /\environment_recipient_seed e) ->
(forall pre mid e,reached Qz1e.entry_call start tx_body pre ->inv pre ->evaluate(Qz8c7.fresh_tx_call,pre)=(None,mid) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->lower<=clock e ->
environment_protects_interval e bs pl rows n bo arr bo /\environment_recipient_seed e /\environment_input_recipient e bs /\creation_count_source e lower) ->
forall sc,reached Qz1e.entry_call start invoke_message sc ->lower<=clock sc ->
warmed_catalog_range start sc bo arr pl rows n bs ws bo /\
(forall log,FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log) ->w2n log+journal_bytes<=w2n arr+128) /\
(forall msg,has_word sc(strlit "m")msg ->warm_link_at sc msg 152 /\warm_link_at sc msg 160).
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Init Body Warm EnvS sc Site TimeS.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
destruct(invoke_site_origin start sc M Site)as(en & mid & Ren & Fresh & Path).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path))as Tsm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tme.
destruct(guarded_transaction_entry start first lower bo arr pl rows n bs ws en M B U P Init Body Ren ltac:(lia))as(Men & Ien & Word & Rows).
destruct(ordinary_fresh_invariant_reach start lower bo arr pl rows n bs(fun c=>c=ws)en mid M B U P Ren Fresh ltac:(lia)
(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Ien)as(Im & Tables).
destruct(ordinary_prefix_layout_links_reach input ctxt s0 k b first lower bs pl rows n bo arr ws(fun c=>c=ws)D U P Beacon TimeB Name
Mf Catalog Receipt Seed(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Warm en mid sc Ren Ien(conj Word Rows)Fresh Path TimeS Im Tables)
as(Lk & _ & _ & e & PathE & TimeE & _ & _ & _ & _ & Cat).
destruct(EnvS en mid e Ren Ien Fresh PathE TimeE)as(Prot & RS & IR & Cnt).
split;[exact(Cat bo BoLo BoArr(conj Prot(conj RS IR))Cnt ws eq_refl)|split;[|exact Lk]].
intros log Js;exact(guarded_journal_bound_at en mid sc bo arr pl rows n bs(fun c=>c=ws)ws log(proj1 Men)Ien eq_refl Fresh Path Js).
Qed.
End Qz2dfa.

Module Qz2dfb.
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
Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.
Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz327.
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Import Qz1dea Qz1df4 Qz1ddf Qz4f5 Qzc7c Qz1454 Qz1010 Qz121e Qz64f Qz64e Qz105f Qzef Qz1c3.
Import Qz1df5 Qz784.
Import Qz1df6 Qz1099.

Import Qz2d8a Qz2db3 Qz2dd0 Qz2d83.
Import Qz2dd1 Qz1e06 Qz8f.
Import Qz2dd3 Qz2dd4 Qz2dcc Qz231e Qz2dd2.
Import Qz2dd5 Qz2dbf.
Import Qz2de2 Qz2de4 Qz2de1 Qz2de3 Qz2dd6 Qz2323 Qze7d Qze79 Qz19d2 Qz142c.
Import Qz1620 Qz1de3 Qz1621 Qz15e6.
Import Qz10e4.
Import Qz1de5 Qz2dce Qz2dcd Qz1768 Qz1656 Qz174a Qzc57.
Import Qzce0 Qz2dc0 Qz2dbd.
Import Qz1dc1.
Import Qz2dcf.
Import Qz1df9 Qzfda Qz876 Qz32a Qz1197 Qz1652.
Import Qz2d7a Qz2d8e Qz2d90 Qz1de1 Qz17c Qzd54 Qz6ad Qz161d Qz1de4 Qz1626.
Import Qz2d86 Qz2316 Qz1631 Qzd2a Qz11e5 Qzcca Qz2325.
Import Qzb04.
Import Qz1e Qz81 Qz5 Qz3 Qz1 Qz18 Qz2ac Qze3 Qz450 Qz23 Qz44a Qze1 Qz5d5 Qzc14 Qz31b Qz173 Qzcc3 Qz1c2 Qzd1d Qzd1b Qz8c7 Qz1393 Qz1611 Qz1613 Qzd50 Qzd4 Qz159 Qz4f Qz8f5 Qz318.
Import Qz383 Qz54 Qz1392 Qz1614 Qz109c.
Import Qz13a3 Qz1615 Qzd68 Qzd64 Qz8b7 Qz118b Qze0 Qz175 Qzf7 Qzd7f Qz679 Qz67 Qz174 Qze7 Qz382 Qz1c6 Qz8b8 Qz5ff.
Import Parameters.
Import Qz13a2 Qz118b Qzd64 Qz8b7 Qz1e Qz5 Qz3 Qz81 Qze1 Qz18 Qz2ac Qze3 Qz8b8 Qz64 Qz159.


Import Qz173 Qz13a3 Qz1393 Qz8c7 Qz1c6 Qz8f Qz890 Qz5d5.
Import Qz2dd0 Qz2d9b Qz2d9a.


Import Qz2d91 Qz2d92 Qz11e5 Qzcca.
Import Qz2d93 Qz164a Qz1626 Qz382 Qz175 Qz1750 Qz1638 Qzd59 Qzcc3 Qzcb8 Qz1656.
Import Qz1e07 Qz19d2 Qz1dd6 Qz1dd7 Qz1744.
Import Qz1dfa Qz1def Qz15e6 Qzb04 Qz2d94.
Import Qz1e06.
Import Qz2dd5 Qz1768 Qz2dc0 Qz2dcc Qz174a Qzc57 Qz383 Qz1c2 Qz231e Qz2dd2.
Import Qz176e Qz2de7 Qz2de9 Qz2de8 Qz1652.
Import Qz1dc1 Qz1d27 Qz2dea.
Import Qz1fe3.
Import Qz2df0 Qz2df2.
Import Qz2d96 Qz1767 Qz176f Qz2df7.
Import Qz2d97.
Import Qz2df8 Qz2de6 Qz2df9 Qz2de5.
Open Scope N_scope.
Local Opaque guestAst guest_table.

(* The environment seeds at every environment allocation of a guarded transaction, without its return. *)
Theorem guarded_environment_seeds input ctxt s0 k(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=guarded_transaction_state first bo arr pl rows n bs ws in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(forall init,reached Qz1e.entry_call start(Seq tx_loop tx_loop_tail)init ->guard init) ->
(forall u v r,reached Qz1e.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached Qz1e.entry_call start tx_iteration iter ->iteration_input_bounded iter /\iteration_descriptor_ceiling iter) ->
mapped first ->encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(block_key_address bs)+64<=w2n arr+128 ->
forall en m e,reached Qz1e.entry_call start tx_body en ->
evaluate(Qz8c7.fresh_tx_call,en)=(None,m) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->lower<=clock e ->
environment_receipt_gap e bs pl rows n bo arr /\environment_recipient_seed e /\environment_input_recipient e bs /\creation_count_source e lower.
Proof.
intros D start guard U P Init Body Spans Mf Output Low Sponge Bo Arr Code en m e At Fresh Path Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
assert(Input:forall iter,lower<=clock iter ->reached Qz1e.entry_call start tx_iteration iter ->iteration_input_bounded iter)
by(intros iter T0 R0;exact(proj1(Spans iter T0 R0))).
destruct(guarded_environment_layout_reach input ctxt s0 k first en m e lower bs pl rows n bo arr ws
D U P Init Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code)
as(Gap & RowsE & Kept & RecipientSeed & tx & ts & Name & Ne & H & Ts & Keep & _).
destruct(raised_transaction_cut _ _ _ U P)as(Up & Spair).
assert(Earlier:lower+1<=clock en)
by(pose proof(fresh_call_strict_clock _ _ Fresh);pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia).
destruct(guarded_environment_recipient_range start first (lower+1) bo arr pl rows n bs ws M B Up Spair Init Body en e tx ts
(fun iter Time0 At0=>Spans iter ltac:(lia) At0) At Earlier Name H Keep)as(key & Cell & Range).
split;[exact Gap|split;[exact RecipientSeed|split;[exists tx,key;auto|]]].
intro a;exact(guarded_creation_count_at_message_reach input ctxt s0 k first en m e a lower bs pl rows n bo arr ws
D U P Init Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code).
Qed.
End Qz2dfb.

Module Qz2dfc.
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
Theorem timed_beacon_witness_catalog input ctxt s0 k b sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start beacon_call_site b ->reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
exists bo arr pl rows n bs cell,FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) /\has_word b(strlit "pl")pl /\
w2n sponge_frontier<=w2n cell /\w2n cell+8<=w2n bs /\prior_withdrawal_catalog b bo arr pl rows n bs cell.
Proof.
intros D start At Body Cut U P;pose proof(reached_trans _ _ _ _ _ _ At Body)as Sys.
destruct(first_beacon_catalog input ctxt s0 k sys lower D Sys Cut U P)
as(b' & first & bo & arr & pl & rows & n & bs & At' & FirstBody & Same & Which & J & W & Index &
hp & directory & parts & keybuf & Dir & Floor & Range & Key & Views & Block & Buffer & KeyReg & Cell).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(unique_beacon_call_state start b b'(proj1 M)At At')as <-.
destruct(initialized_ordered_replay_block input ctxt s0 k sys lower D Sys Cut U P)
as(b0 & top & ws & lo & hi & base0 & r & Site & _ & H & Layout & O).
pose proof(unique_beacon_call_state start b b0(proj1 M)At Site)as <-.
pose proof Layout as(_ & _ & Front & Early & _ & Ws & _ & Base & _).
destruct W as(Pl & B & Lo & PlEnd & Rlo & Rend & Row & Count).
rewrite B in Base;injection Base as <-.
pose proof O as(Before & _).
pose proof(reached_trans _ _ _ _ _ _ At FirstBody)as First.
assert(Bfirst:FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs))
by(change(FLOOKUP(globals(state_frame first))(strlit "bs")=Some(ValWord bs));rewrite Same;exact B).
destruct(initialized_system_key_address input ctxt s0 k first _ first D First(reached_root _ _))as(owner & Owner & Sk).
rewrite Bfirst in Owner;injection Owner as <-.
assert(KeyEnd:w2n(block_key_address bs)+64<=w2n arr+128).
{ pose proof J as(h0 & key & log & _ & tab & _ & K & _ & _ & _ & LoLog & JEnd & OEnd & _).
rewrite Sk in K;injection K as <-;lia. }
exists bo,arr,pl,rows,n,bs,ws;split;[exact Ws|split;[exact Pl|split;[lia|split;[exact Before|]]]].
apply(prior_withdrawal_catalog_frame first b bo arr pl rows n bs ws (path_mapped _ _ _ _ M First)(eq_sym Same)).
split.
- split;[exact Bfirst|split;[exact Lo|split;[exact PlEnd|split;[exact Rlo|split;[exact Rend|]]]]].
change(gas_cell(state_frame first)pl 48=Word rows /\gas_cell(state_frame first)pl 56=Word n).
rewrite Same;exact(conj Row Count).
- split;[exists(n2w 0);exact J|split;[exact Index|]].
exists hp,directory,parts,(fun _=>False),(fun _ _ _ _=>False),keybuf,(w2n arr+128).
split;[exact Dir|split;[exact Views|split;[exact Floor|split;[lia|split;[exact Key|]]]]].
exact(conj KeyEnd(conj Block(conj(Cell ws ltac:(lia) Before)(conj Buffer KeyReg)))).
Qed.
End Qz2dfc.

Module Qz2dfd.
Import Qz54.
Import Qzfc.
Import Qze0.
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
Import Parameters SourceSemantics.
Import Qz4ff Qz176b Qz2326 Qz1940 Qz4fa Qz17c Qzc5c Qz1050 Qz1c2 Qz3b8 Qz1e Qz18 Qz5 Qz3 Qz81 Qz31b Qz5d5 Qz2ac Qzfda Qze3 Qz55 Qzf7.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzcc1 Qzcc3 Qzcc2 Qz1941 Qze1 Qz56.
Definition history_tail_effect(p:prog 64):=before_loop_effect p &&negb(early_system p).
Fixpoint history_tail_check(p:prog 64):bool:=if block_tx_spine p then true else match p with
|Dec _ _ _ q=>history_tail_check q
|Seq a b=>(read_only no_reads a ||history_tail_effect a) && history_tail_check b
|_=>false end.
Example history_tail_checked:history_tail_check after_history=true.
Proof. vm_compute;reflexivity. Qed.
Lemma history_tail_effects {F} root(start fin:state 64 F) target p s (P:state 64 F->Prop):
(forall a b,memory_globals a=memory_globals b ->P a ->P b) ->
(forall a u v,history_tail_effect a=true ->reached root start a u ->evaluate(a,u)=(None,v) ->clock fin<=clock v ->P u ->P v) ->
caller_path block_tx_spine target fin p s ->history_tail_check p=true ->code s=guest_table ->
reached root start p s ->clock fin<=clock s /\(P s ->P fin).
Proof.
intros Same Effect Way;induction Way;intros Check Code Root.
- split;auto using N.le_refl.
- cbn [history_tail_check]in Check;rewrite H in Check.
destruct(IHWay Check Code (reached_child _ _ _ _ _ _ Root (dec_run _ _ _ _ _ _ H0 H1)))as(Time & Keep).
split;[exact Time|intro Init;apply Keep;exact(Same s (set_var k v s) eq_refl Init)].
- cbn [history_tail_check]in Check;rewrite H in Check;apply andb_true_iff in Check as(Left & Tail).
destruct(IHWay Tail (eq_trans(evaluate_code_invariant _ _ _ _ H0)Code) (reached_child _ _ _ _ _ _ Root (seq_right_run _ _ _ _ H0)))as(Time & Keep).
split;[eapply N.le_trans;[exact Time|exact(evaluate_clock _ _ _ _ H0)]|intro Init;apply Keep].
apply orb_true_iff in Left as[Read|Allowed].
+ eapply Same;[symmetry;exact(read_only_sound _ (@no_reads_sound F) _ Read _ _ _ Code H0)|exact Init].
+ eapply Effect;[exact Allowed|eapply reached_child;[exact Root|apply seq_left_run]|exact H0|exact Time|exact Init].
- cbn [history_tail_check]in Check;rewrite H in Check;discriminate Check.
Qed.

Local Lemma open_declaration {F} mark target (u s:state 64 F)k sh e q:
mark(Dec k sh e q)=false ->caller_path mark target u (Dec k sh e q)s ->
exists v,eval s e=Some v /\sh=shape_of v /\caller_path mark target u q(set_var k v s).
Proof. intros No Path;inversion Path;subst;try congruence;eauto. Qed.
Theorem before_loop_system_returns input ctxt s0 k initial lower bo off:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->reached Qz1e.entry_call start (Seq tx_loop tx_loop_tail)initial ->
lower<=clock initial ->off+8<=88 ->
exists b bret h hret,reached Qz1e.entry_call start first_system_site b /\
follows_route systems_to_loop first_system_site b (Seq tx_loop tx_loop_tail)initial /\
evaluate(beacon_call,b)=(None,bret) /\reached first_system_site b history_call_site h /\
state_frame h=state_frame bret /\clock h<=clock bret /\evaluate(history_call,h)=(None,hret) /\clock initial<=clock hret /\
(FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo) ->memory initial(bo+n2w off)%w=memory hret(bo+n2w off)%w).
Proof.
intros D start M B U P Site Time Small.
destruct(systems_before_loop start initial M Site)as(b & At & Path);pose proof(proj1(path_mapped _ _ _ _ M At))as C.
pose proof(lexical_prefix _ _ _ _ _ b initial systems_loop_route (proj1 system_effects_checked) C Path)as Way.
change(caller_path block_tx_spine (Seq tx_loop tx_loop_tail)initial (Seq beacon_call after_beacon)b)in Way.
destruct(after_seq_path block_tx_spine _ initial b beacon_call after_beacon eq_refl Way)as(bret & Beacon & Next).
pose proof(proj1 history_prefix_shape)as Shape;rewrite Shape in Next.
destruct(open_declaration block_tx_spine _ initial bret (strlit "lasth") One history_hash_init (Seq choose_history_hash history_call_site) eq_refl Next)as(val & Arg & Valid & More).
destruct(after_seq_path block_tx_spine _ initial _ choose_history_hash history_call_site eq_refl More)as(h & Hash & History).
change(caller_path block_tx_spine (Seq tx_loop tx_loop_tail)initial (Seq history_call after_history)h)in History.
destruct(after_seq_path block_tx_spine _ initial h history_call after_history eq_refl History)as(hret & Run & Tail).
assert(Rb:reached first_system_site b after_beacon bret)by(eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Beacon)]).
assert(Rh:reached first_system_site b history_call_site h).
{ rewrite Shape in Rb;eapply reached_child;[eapply reached_child;[exact Rb|apply dec_run; eassumption]|apply seq_right_run;exact Hash]. }
assert(Rt:reached first_system_site b after_history hret)by(eapply reached_child;[exact Rh|apply seq_right_run;exact Run]).
assert(Cut:clock initial<=clock hret)by(exact(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))).
exists b,bret,h,hret;split;[exact At|split;[exact Path|split;[exact Beacon|split;[exact Rh|split;[|split;[|split;[exact Run|split;[exact Cut|]]]]]]]].
- exact(read_only_observation (fun x:state 64 HostMemory.HostMemory=>x) no_reads ltac:(intros f Bad;discriminate Bad) _ (proj2(proj2 history_prefix_shape)) (set_var(strlit "lasth")val bret) h None (eq_trans(evaluate_code_invariant _ _ _ _ Beacon) C) Hash).
- exact(evaluate_clock _ _ _ _ Hash).
- intros Bo;set(addr:=(bo+n2w off)%w).
assert(Same:forall (s t:state 64 HostMemory.HostMemory),memory_globals s=memory_globals t ->memory s addr=memory hret addr ->memory t addr=memory hret addr).
{ intros s t E Old;rewrite <-(f_equal fst E:memory s=memory t);exact Old. }
refine(proj2(history_tail_effects _ b initial _ _ _ (fun s=>memory s addr=memory hret addr) Same _ Tail history_tail_checked (path_code _ _ C _ _ Rt) Rt)eq_refl).
intros p s t Mark R Step ClockBound Old;rewrite <-Old;apply andb_true_iff in Mark as[Class No];apply negb_true_iff in No.
assert(Name:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo))by(rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ C (eq_refl:keeps_key(strlit "bo")outside_block_callers first_system_site=true) R));exact Bo).
pose proof(reached_trans _ _ _ _ _ _ At R)as Visit;pose proof(evaluate_clock _ _ _ _ Step)as T.
destruct(classify_loop_effect p Class)as[->|[->|Bad]];[| |congruence].
+ eapply block_fresh_preserves_record;[exact M|exact B|exact U|exact P|exact Visit|lia|exact Name|exact Small|exact Step].
+ exact(history_ancestor_preserves_block input ctxt s0 k s t lower bo off D M B U P Visit ltac:(lia) Name Small Step).
Qed.
End Qz2dfd.

Module Qz2dfe.
Import Qzd4.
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
Import Qze5c Qz1870 Qz2e5 Qz3de Qz450 Qz326 Qz1da Qz1b4 Qz1b3.
Import Qz1881 Qz1874 Qzf Qzf46 Qz740.
Import Qz1898 Qz18a2 Qz171a Qz18a4 Qz1597 Qze93 Qz5f7 Qz63 Qz1880 Qz6b4 Qz189a Qz771 Qz36e Qz328 Qze6f Qz3d2 Qze34 Qz32b Qz51.
Import Qz18a5 Qzc Qz10 Qz8b4 Qze63 Qz3df Qz55 Qzd78 Qz8f Qz49f.
Import Qz60d Qz60c Qz477 Qz4f5 Qz56 Qz31b Qz479 Qz165f.
Import Qz1f53.
Import Qz1.
Import Qz1b61 Qz2c5 Qze86 Qz50 Qz4a Qz473 Qz2c2 Qz8b1 Qz1010 Qz186f Qze3 Qz718 Qze76 Qzf2.
Import Qz1b62 Qz1971 Qz1240 Qz616 Qz17c Qz3e4 Qz17a Qz1218.
Import Qz18ac Qz329 Qz173 Qz1b60 Qz1ec8.
Import Qz3c9.
Import Qzf56.
Import Qzd4 Qz3 Qz2ec Qzde Qz8c Qz197a Qz5d5 Qz3dc Qz1b5f Qz1ecd Qze1 Qz81 Qz54 Qz321 Qz3e2 Qz5 Qz1e Qz1732 Qz1872 Qz60e Qz1ece.
Import Qz18b1 Qz18b0 Qz60b Qz618 Qz36d Qz4e8 Qz172e Qz172f Qzd0e Qz18b3 Qzf1b Qz621 Qz18 Qz23 Qz2ac Qz31e Qz1ba3.
Import Qz8b3 Qze5f Qz1bea.
Import Qz18bd Qz60f.
Import Base.
Import SourceSemantics.
Import Qz1c4e Qz3 Qz1eb6 Qz1 Qz44f Qz23 Qz1eb9 Qz1ebb Qz1ebf Qzd52 Qz18 Qz186f Qzdf7 Qze89 Qz2ac Qz5d5 Qz123e Qz12a5 Qze1 Qz31e Qz81 Qz479 Qze3 Qz5 Qz12ab Qz1e Qz8f2 Qz6ac Qz173 Qz1ec3.
Import Qz185e Qz1ec7 Qzd4 Qzde Qz3d2 Qz8b1 Qz3dc Qz1ec8 Qz18bd Qz1af Qz150a Qz60f Qz1ec9 Qz8d7 Qz55.
Import Parameters.
Import extra.
Import Qz14f9 Qz12a1 Qze50.
Import Qz1ecd Qz18b3 Qz1ba3.
Import Qz1bd8 Qz1ecf Qzd04 Qzcf9 Qzcf8 Qz150a Qz17a Qzab0 Qzaaf Qzcf7 Qzaae Qz68 Qz450.

Import Qz1ed0.
Import Qz1fe6 Qz1872 Qz1871.
Import Qz123e Qz1b5e Qz18c0 Qz18bc Qz124a Qz2ec Qz60e Qz1232 Qze89 Qzfcf Qze78 Qz318 Qz1732 Qz18bf Qz5d5 Qz6f8 Qz321 Qz3e2 Qz60f Qz60b.
Import Qz54 Qz186f.
Import Qz172e Qz1010.
Import Qz195d Qz1b60 Qz1b5b Qz60d Qz172f Qz4a Qz18bd Qz8b1 Qz18.
Import Qz18ac Qz3c9 Qz2c2 Qzc14 Qz50 Qz8b8 Qzc.
Import Qz60c Qz479 Qz55 Qz3dc Qz4ac Qz1e Qz81 Qze1 Qz5 Qz3 Qz31e Qze3 Qz473 Qz477 Qz616 Qz1971 Qz197a Qzde Qz17c Qz3e4.
Import Qz8c Qze5f Qzd4 Qz1be9.
Import Qz1fe8 Qz1fef.
Import Qz1240.
Import list.
Import Qz195f Qz616 Qz1212 Qz122c Qz122d Qz1960 Qz1961 Qz1962 Qz1963 Qz1965 Qz196a Qz1970 Qz124a Qz1232 Qz1210 Qz1024 Qz1218 Qzfcf SiteEm.
Import Qz1971 Qz1fe8 Qz1fe9 Qz1fea Qz1feb Qz1fec Qz1fed.
Import Qz197a.
Import Qz1b5f Qz1b61 Qz1ff0 Qz1fee Qz18bd Qz1ed0 Qz1732 Qz172f.
Import Qz18a5.
Import Qz3e3 Qz195d Qz12c1 Qze5c Qz12d3.

Import Qz8af Qz8b2 Qz321 Qz895 Qz703 Qz1c6 Qz8f.

Import Qz472 Qz46f Qz40 Qzf03.
Import Qzf3b Qzf3d Qzf21 Qzf26 Qzf39 Qzf42 Qzf2e Qze97.
Import Qzf45.
Import Qz12d4 Qz12d2 Qze70.
Import Qz12d5 Qz12d7.
Import Qz12d9.
Import Qz12da.

Import Qz18ae Qz186f Qz1874.
Import Qz1bb1 Qz1bb2.
Import Qz1bb7.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz8b1 Qz8b5 Qz1da Qz1b3 Qz81 Qz54.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Import Qze92.
Import Qzf07 Qzf02.
Import Qzf0a Qzf44 Qzf43.
Import Qz1596 Qz50 Qz3c9 Qz3e4 Qz8b4 Qze93 Qz704 Qz4e8 Qz3d2.
Import Qz1597 Qz159a Qz1b9 Qz1b0 Qz68.
Import Qz1883 Qz1885 Qz1881.
Import Qz188f Qz188b Qz188a Qz1889 Qz3b9 Qz1374 Qze63 Qz2ec Qz1890 Qz1892.
Import Qz1893 Qz1898 Qz1899 Qz189a Qzf46 Qz1e Qze1 Qz450 Qzf Qz23 Qz2e5 Qz63.
Import Qz157c Qz157e.
Import Qz86b Qz86d Qz1958 Qz466 Qz740 Qz1b4 Qz60b Qz1959 Qz1ba3 Qz1b9b Qz5f7 Qz3d1 Qz1bd Qz759 Qz749 Qz741 Qz89d Qz6f6 Qz3d0 Qz1af Qz3c3 Qz2e2 Qz8ad Qz6f8 Qz74a.
Import Qz1ba4 Qz3be Qz4b6 Qz1957 Qz3ca.
Import Qz1ba5 Qz1ba6 Qz1af9 Qz3de Qz1ba7 Qz1ba9 Qz1baa Qz1af0 Qz1bab Qz1bae.
Import Qz1b72 Qz1aea Qz1582 Qz189e.
Import Qz1bb0 Qz1b07 Qz127b.
Import Qzf47 Qz31b.
Import Qz1fc4 Qz15aa Qz1ff1 Qz1fce Qz1bb4.
Import Qz15a3.
Import Qz1ff2.
Import Qz1ff3 Qz1fd9 Qz1fda Qz1f3e Qz1ff4.
Import Qz18b3 Qz5d5 Qz18ad Qz1bb3 Qz1b73.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qz1fc3 Qz1fbc Qz1882 Qz1881 Qz6f8 Qz1874 Qz89d Qz1ed0 Qz1ecd Qz1ecf Qz1fcf Qz1fd0 Qz60b Qz1fd1 Qz1fcd Qz1898 Qz1959 Qz1fcc Qz1f7 Qz1f0 Qz1f1 Qz208 Qz19fb Qz19fe Qz1454 Qzcb8 Qz8ad.
Import Qz1ff5.
Import Qz1fe6 Qz1ff6 Qz1fe5.

Import Qz1bd8 Qz8af Qz18b1 Qz18ae Qzd04 Qz150a Qz18b3 Qz1e Qz18 Qz3 Qz5 Qz81 Qz4a Qz450 Qz23 Qz1 Qzd4 Qze3 Qz54 Qz3dc Qz618 Qz621 Qzaae Qzcf7 Qzab1 Qzab0 Qzaac Qz1bd7 Qz1bd3 Qzaa5 Qz870 Qzaa4 Qz31e Qzaa6 Qz610 Qz18ad Qz1bb4 Qz1ba3 Qz1bb7 Qz5d5 Qz36d Qz17a Qze1 Qzaaf Qzcf8 Qzcf9 Qz17c Qz3e4 Qz1bb3 Qz1b73.
Import Qz8b1 Qz55 Qz1fc5 Qz15aa Qz15ac Qz8c Qz1b3 Qz1b0 Qz1bd Qz1a9 Qz1b9 Qz189e Qz1893 Qz188a Qz1da Qzc Qz10 Qzde Qz2ec Qz63 Qz2c.
Import Qz1fc7 Qz1fc6 Qz1f3e.

Import Relations.
Import Qzfb4 Qz1b13 Qzf46 Qz1fc6 Qz5d5 Qz6f8 Qz31b Qz189a Qzf47 Qz1b4 Qz1b3 Qz1 Qz8b1 Qz4a Qz6f5 Qz2e2 Qz1bd Qz3b9 Qze3 Qz2ac Qz1fce Qzd4 Qzf Qz2e5 Qz3de Qz1fc7 Qz3cf Qz2eb Qz1da.
Import Qz1ff3.
Import Qz1957 Qz1958 Qz60b Qz1874 Qz1882 Qz71b Qz86b Qz3d1.
Import panSem.
Import Qz6ed Qz6f5 Qz86b Qz71b Qz1374 Qz63 Qz6b4 Qz60f Qze6f Qz1597 Qzde Qz4a Qzd4 Qz3b9 Qz50 Qz54.
Import Qz1890 Qze93.
Import lemmas.
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.
Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Import Qzd2.

Import Qzd3.
Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.


Import Qz148 Qz3e4.
Import Qz462 Qz467 Qz2dc Qz17a Qz16f.
Import Qz325.

Import Qz487 Qz1310 Qze6f Qz1303 Qz12fe Qz8b1 Qzdde.
Import Qz1311 Qz130c Qze92 Qz130b Qz1312 Qzf3d Qz46c Qz2e2 Qz1b3 Qz1b9.
Import Qz2b4 Qz46d Qze6a Qzf0 Qze68 Qze6b Qz477 Qz40 Qz150 Qz1305 Qz478.
Import Qz1314.
Import Qz713 Qz492 Qz494 Qz48c Qz1316 Qz2dd.
Import Qz496 Qz17b Qz2b2 Qz1317.
Import Qz1339 Qz1331 Qz1332 Qz1333 Qz1327 Qz131b Qz1338 Qz1337 Qz1336 Qz489 Qz48e.
Import Qz12c1 Qz133b.
Import Qz133e Qz1347 Qz1348 Qze67 Qz133f.

Import Qz48a.
Import Qz12d2 Qz5d5.
Import Qzc Qz10 Qz3 Qz5 Qz4bf Qz4c4 Qz8c Qz7.
Import Qz1 Qz18 Qzd4 Qzd3 Qz149 Qzde Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz1c Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz8f Qz5c Qz1cb.
Import Qz86c Qz1d1 Qz2e9 Qz56 Qz4ee Qz2c0 Qz3d2 Qzf7 Qz1c7 Qz67 Qz175 Qz3b5 Qz320 Qze4b Qz173.
Import Qze4c.
Import Qze4d Qzd81 Qzd80 Qze1 Qz2ac Qze3 Qz63 Qz6f5 Qzd7b Qz14a Qz23 Qz4a Qz2c4 Qz49e Qz2c2 Qze4a Qz1e Qz3de Qz81.
Import Qze4e Qze49.
Import Qz4e7 Qze4f Qzdbb Qzdb3 Qz159 Qz4e8.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze93 Qze99 Qze50 Qzf01 Qzf52 Qzf53 Qzf21 Qzef6 Qzf0c Qzdbc Qzf55 Qz17c ProtectedGlobal Qzc08 Qzc06 Qze96 Qzebc.
Import Qzf62 Qzf26 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63 Qzf45.
Import Qzf69.
Import Qz54 Qz55.
Import Qzf6d Qz872 Qz480.
Import Qzf6b Qzf57 Qz1cc Qze0 Qzfc Qzf68.
Import Qzf6e Qz2c8 Qzf6f Qzf71 Qz31e Qz479.
Import Qzf73 Qzf8b.
Import Qzf8c Qzf97.
Import Qzf9a Qzf98.
Import Qzf9c.

Import Qzfa2.
Import Qz1958 Qz127b.
Import Qz1f4d Qz1bb4 Qzf46.
Import Qz189e.
Import Qz1959 Qz1957 Qz188f.
Import finite_map alist.
Import Qz5 Qz3 Qz81 Qze1 Qz1.
Import Qz2da.
Import Qz42.
Import Qz2db.
Import Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3 Qz1e.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz31e Qz2dc.
Import Qz323 Qzef Qz35 Qz40 Qzd4.
Import Qzd0 Qzde Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz55 Qz3de.
Import Qz18 Qz3e7 Qz461 Qz2c2.
Import Qz325.
Import Qz148 Qzf2 Qz17b Qz17a Qz16f.
Import Qz463 Qz465.
Import Qz466 Qz468 Qz467 Qz462.
Import Qz326 Qz44a Qze3 Qz1b4 Qz1b3 Qz3e1.
Import Qz469 Qz2ac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qz208 Qz1e Qz63 Qz218 Qz278 Qz281 Qz285 Qz283.
Import Qz287 Qz286 Qz1c2 Qz288 Qz289 Qz27b Qz27d.
Import Qz28a Qz28b Qz28c Qz28d.
Import Qz28e Qz293.
Import Qz2a3 Qz2a2 Qz2a4 Qz29f Qz29c.
Import Qz2a5 Qz2a6.
Import Qz29d Qz1b7 Qz106 Qz290 Qz173.
Import Qzc7 Qz1db Qz1a5 Qz1d7 Qz1ee.
Import Qz1b4 Qz1b3 Qz2c9 Qz2c7 Qzd4 Qz80 Qzf Qz73.
Import Qz2ca.
Import Qz2e2 Qz3b9.
Import Qz2ea Qz3c2 Qz3cf Qz3cb.
Import Qz3d1 Qzcb Qz107 Qz147 Qzb5.
Import Qz60a Qz469 Qz3e0.
Import Qz60b Qz1893.
Import Qz1bb3.
Import Qz1f4e.
Import Qz31e Qze1 Qz319 Qz458 Qz456 Qzd09 Qz61c Qz36d Qz2df ProtectedGlobal Qz31c Qz60f Qz45c Qz45f Qz3e3 Qz318.
Import Qz17b Qze3 Qz31b Qzd0a Qz332 Qz459 Qze78 Qze81.
Import Qz4f Qz67 Qz5 Qz1.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Import Qz365 Qz8f Qz175.
Import Qzd0 Qzdf Qz393.
Import alist.
Import panProps.
Import Qz35d Qz364 Qz65 Qz2.
Import Qz394.
Import Qz395 Qz396.
Import Qz7b Qz26 Qz38b Qz30a.

Import Qzc3 Qz399 Qz79 Qz398.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Import Qz3a1 Qz3a2.
Import Qz3a3.
Import Qz3a4 Qz3a5 Qz35c.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz44e Qz44d Qz44b.
Import Qz2f0 Qz2f1.

Import Qz313 Qz2f4 Qz2dc Qz2e0.
Import Qz45b Qz45f Qz454.
Import Qz1b4.
Import Qz5d7 Qz32d.
Import Qz5d8 Qz5f6 Qz460.



Import Qzd1 Qzf4 Qz5c Qzf5.
Import Qzf6 Qz122.
Import MessageFields Qz4e.
Import Qz1cf Qz1d0.
Import Qz2b7.


Import Qz2e1.


Import Qz13d0.
Import Qz13d1.
Import Qz13d2.
Import Qz36d.
Import Qz13d3 Qz327.
Import Qz9c Qz40 Qz50 Qz51.
Import Qz185 Qz191 Qz1a7 Qz18f.
Import Qz167 Qz18d Qz11.
Import Qz12f2 Qz142d.
Import Qz1ae.
Import Qz1af.
Import Qz1b0 Qz1b2.
Import Qz469.



Import Qz1f4e Qz1ff7 Qz46f.
Import Qz12d5.
Import Qz1959 Qz1ae9.
Import Qz1b70 Qz1afc Qz1af5 Qz1af8 Qz1afa.
Import Qz1b0f Qz1b07 Qz127b.
Import Qz1b16.
Import Qz1b13 Qzfb0.
Import Qz189b Qz1591 Qz491 Qz48e Qz1593.
Import Qz1ff8 Qz1aea Qz1b72 Qz1bb4 Qz1bb3.

Import Qz1ff9 Qz472 Qz1af9.
Import Qz1578 Qz157b.
Import Qz1580 Qz1585.
Import Qze70 Qz157d Qz1595 Qz159f Qz15a0.

Import Qz15af Qz1981 Qz15b0.
Import Qz1afd Qz1982 Qz189f Qz1893 Qz1376 Qz1375 Qz1374 Qz188c Qz1899 Qz188a Qz1377.
Import Qzf02.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qzf05 Qz4f6.
Import Qz74d Qz74e Qz757.
Import Qzf08 Qzf09.
Import Qz1afe Qzf0a Qzf2e Qz189e.
Import Qz1bb2 Qz1b73 Qz5f7 Qz189a.
Import Qz1ffb Qz1ffc Qz1582.
Import BBJump Qz1ffe Qz1594.
Import BBSwap Qz2000.
Import Qz2001 Qz2002 Qz1fc6 Qz15ac.
Import Qz2003 Qz2004.
Import Qz2005 BBPc.
Import Qz2006 Qz2007 Qz1ac2.
Import Qz2008 Qz2009 Qz200a Qz200b Qz1be3 Qz1bb6 Qz1bb7 Qz1b1b Qz1b24.
Import BBCopy Qz2065.
Import Qz1454 Qz64f Qz1238.

Import Qzea0 Qz16f2 Qz60c.
Import Qz1715.
Import Qz167d Qz16f1 Qz16f4 Qz16f5 Qz1681 Qz1576 Qz1ba.
Import Qz1714 Qz1721 Qz1720 Qz16b5 Qz14a Qzd87 Qzdb0 Qz1717 Qz1722 Qz1723.
Import Qz1b39 Qz1218.
Import Qz1b3c Qz1b3a Qz1b3b Qz1263.



Import Qz46e Qz46d Qzf42 Qzf3d Qz46c Qz1bc Qz1c Qz464 Qz46b Qz2e4 Qzf43.
Import Qz15c0 Qzf44.
Import Qz320 Qz325 Qz470 Qz105.
Import Qz15bf Qz15c3 Qzf0d.
Import Qz171e Qz201a Qz1713 Qz150a Qz15c4 Qz1712 Qz1710 Qz170f Qz171a.
Import Qz1719 Qz18c4 Qz2026 Qz2027 Qz1718 Qz1336 Qz123e.
Import Qz18c5 Qz18c9.
Import Qz1716 Qz188f Qz16f3 Qz1483.
Import Qz1231 Qz188b.

Import Qz2029 Qz1ea0 Qz2028 Qz1711 Qz314 Qz1b3d.


Import Qz1e9e Qz1ea1 Qz1bcd Qz1bcc Qz148 Qz467 Qz48c Qz494 Qz2b2 Qz492 Qz131b Qzd2 Qze93 Qz2dd Qz1c5 Qz12c1.
Import Qz89 Qz56 Qz76.
Import Qz1e9f Qz2017 Qz1b6b.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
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

Import Qzdca Qz11fd.

Import Qz41a Qz41b.
Import Qz1386.
Import Qz1381 Qz1380 Qz6aa.
Import Qz152d Qz1528 Qz1387 Qzf0c Qz382 Qz1384 Qzdf7 Qz6ac Qzd52.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qzf83 Qzf13 Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz11ab Qz1540 Qz1524.
Import Qz1382.
Import Qzd65 Qzd62 Qzd5e Qzd5d Qze99.
Import Qzf0d Qzed2.
Import Qz156a.
Import Qz145e Qz679 Qz6a3 Qze97.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz1431 Qz146b Qz143c Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79.
Import Qz156f Qz154a.
Import Qz1663.
Import Qzc0c Qzeed Qzef0.
Import Qz1665.
Import Qz156e Qz1378 Qz153e Qzed5.


Import Qz1669 Qz1667 Qzd60.
Import Qz166a.
Import Qz166b Qz1664 Qz1550.
Import Qz1532 Qz1522 Qz155d.
Import Qz1671 Qz1672.
Import Qz1570 Qz1666 Qz66e.
Import Qz1674 Qzdcd Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qzdcb.
Import Qz1668 Qze9f Qzeb3.
Import Qz1678 Qz1673 Qz166d Qz166c Qz1466.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz167a Qz156b Qz156c Qz1569 Qz1321.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz167b Qz11fb Qz1568 Qz1ba.
Import Qz167d Qz16f1 Qz1680 Qz167f Qz16f4.
Import Qze68 Qzea0.
Import Qzddd.
Import Qze67 Qz4c0.
Import Qz100c.
Import Qze66 Qz16f5.



Import Qz1d0.
Import Qz11 Qz131c Qz712 Qz2b.
Import Qz131d Qz18f Qz1325 Qz18d.
Import Qz5d9.

Import Qz1bca.
Import Qz1326 Qz1bcf Qz202c Qz165e.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz4f9 Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qze77 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz101d Qzfbf Qz1017 Qz17d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz1c6 Qz100d Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1024 Qz1211 Qz11f1 Qz120d Qz1212.
Import Qz122d Qz122e Qz1216 Qz1220 Qz1221 Qz1222 LinDom LinRel Qz1225 Qz389 Qzc8d Qz122f.
Import Qz202b Qz1230.
Import Qz1714 Qz2013.


Import Qz202f Qz2030 Qz2031 Qz2032.
Import Qz2018 Qz2033 Qz2034 Qz1b3d.
Import Qz2035 Qz2036 Qz48b.
Import Qz2ef Qz2037 Qz2039 Qz135a.
Import Qz203a Qz202a.
Import Qz31f Qz32a.
Import Qzf47.
Import Qzf48.
Import Qzf4b Qzef5.

Import Qz64f Qz64e Qz629.

Import Qz45a.



Import Qz203b Qz1884 Qze50 Qz1e84.
Import Qz1e85 Qz1e87 Qz1e89 Qz1ecb Qz1e26 Qz203c.
Import Qz203f.
Import Qz2040 Qz2042 Qz2017.
Import Qz187e Qzf49 Qz187f.
Import Qz3cb Qz86a.


Import Qzf3c.
Import Qz64 Qz46f Qz1b9 Qz472 Qz489.

Import Qz471 Qz1bc Qz46e.
Import Qz48d Qz49.
Import Qz48e.
Import Qz48f Qz491 Qz499.
Import Qz715.
Import Qz2043 Qz1e83 Qz716 Qz1a.
Import Qz1218 Qz1383 Qz2044 Qz6ff Qz1262 Qz7.
Import Qz2046.
Import Qz8b8.

Import Qz458 Qz45c Qze82 Qze78 Qz44f Qz740.
Import Qz60c Qz1068 Qz477 Qz150a.
Import Qz1875 Qze76 Qz46c.
Import Qz1876 Qzf4d Qzf4c Qz1238.
Import Qz46b Qz46a.
Import Qzf51.


Import Qz4eb Qz4e9 Qz4b7.
Import Qz4c4 Qz4be Qz4b9 Qze6d Qze6e Qz4bf Qz4bd Qz4bc.
Import Qz39 Qz3a.

Import Qz1e9e Qz1b6b Qz1e9f Qz1ea0 Qz1010 Qz1bcd Qz1011 Qz1bcc Qz101e Qz148 Qz467 Qz2b4 Qz48c Qz494 Qz2b2 Qz492 Qz131b Qzd2 Qze6b Qz2dd Qz1c5 Qz12c1.
Import Qzef6 Qz1336 Qz131a Qzf4e Qz1338 Qz486 Qzebc Qzc08 Qze9a.
Import Qz10ff Qzf34.
Import Qz1349 Qz127b.
Import Qz12a6 Qz2f2 Qz332 Qz318 Qz44d Qz454 Qz453 Qz44a.
Import Qz1ea2 Qz1ea1 Qz2014 Qz2066.
Import Qz204a Qz2067.
Import Qz8ad.
Import Qz5d5 Qz1873 Qz89d Qz1874 Qz6f8 Qze3 Qzf46 Qzf4a Qzf4f Qz46d Qzf50 Qzf42 Qzf3d Qz3b7 Qz4ff Qz330 Qz316 Qz3b8 Qz31b Qz463 Qz8b1 Qz3e7.
Import Qz6e0 Qz2e0 Qz1877 Qz187d Qz630 Qz1880 Qze5c Qz1870 Qz323 Qz6f9 Qz1732 Qz8b4.
Import Qz1b6d Qz1959.
Import Qze6f.
Import Qz2c3 Qz2c0 Qz1bf Qz2b7.
Import Qz2c4.

Import Qz6b3 Qz6b4.

Import Qz6bd.
Import Qz2bd Qz6af Qz6b0.
Import Qz2be Qz1274 Qzd7a Qz76 Qz6b2 Qz6ae.


Import Qz2e3 Qz2c8 Qz2c7.
Import Qzec Qzeb Qz1b0 Qz2c.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qz2c9 Qz149.
Import Qz3bf.
Import Qz3c0.
Import Qz2ed Qz3c1 Qz3c2 Qz2ca Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9.
Import Qz3d1 Qz3cd.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55.
Import Qz3df Qz3e1.
Import Qz1da Qz321 Qz326 Qz1c7 Qze1 Qz1e.
Import Qz23.
Import Qz17c Qz3e4 Qz17b Qz17a Qz479 Qz31e Qz473.
Import Qz60b Qz60d Qz3e2 Qz327 Qz60a Qz469.
Import Qz60e Qz717 Qz611.
Import Qzd3 Qz4e8 Qz2c2 Qz3de Qz706.
Import Qz6c4 Qz2bf Qz2b6.
Import Qz1276 Qz63.
Import Qz1275 Qz1278 Qz1279 Qz1273 Qz1277 Qz6f5.
Import Qz127a Qz136b Qz1352 Qz718 Qz6b1 Qz1369 Qz1350 Qz134e Qz378 Qz1044.
Import Qz136c Qz136e Qz136f.

Import Qzf21 Qzf22 Qzf25.
Import Qzf64 Qzf26.
Import Qz1596 Qz1598 Qz1599.
Import Qz1887 Qz1888 Qz1886 Qz1882 Qz1885.
Import Qz1889 Qz3ca Qz3be Qz4b6 Qz2ec.
Import Qz704 Qz1b4.
Import Qz1375 Qz1893 Qz188b.
Import Qz202d Qz60f Qz86b Qz71b.
Import Qz324 Qzef Qz173.
Import Qz325.
Import Qz464.
Import Qz2049 Qz202e Qz2045 Qz465 Qz189a Qz2e5 Qzd7b.
Import Qz1881 Qz3d2.
Import Qz1f4d Qz195a Qz1b6e Qz1958 Qz188f Qz3b9 Qz466 Qz1374 Qz1597 Qze93 Qz188a.
Import Qz2068 Qz2006 Qz450 Qz2028.
Import Qz2069.
Import Qzd0 Qza1 Qz67 Qz20 Qz14a Qz42.
Import Qz19 Qzf0.
Import Qz14c Qzf4 Qzd1.
Import Qz14d Qz41.


Import Qz160.
Import Qz14f Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.

Import Qzf2.
Import Qz562 Qz561 Qz51e.
Import Qz159 Qz5b8 Qz4f Qz167 Qz16c Qz156 Qz9d Qz50 Qz51 Qz8c Qz1 Qz8f Qzde Qz16a Qz86 Qz184 Qz670 Qzd4 Qz68 Qz4a Qz152 Qz4d Qz40 Qz5 Qz3 Qz2f5 Qz1270 Qz6c8 Qz151 Qz14e.
Import Qz169 Qz155 Qz639 Qz17e Qz1c Qz6cc.
Import Qz63a Qz502 Qz594 Qz504 Qz6b7 Qz6b6 Qz6b8 Qz6be Qz183 Qz186 Qz6c3 Qz505 Qz150 Qz554 Qz16b Qz18 Qz153 Qz58c Qz584 Qz18c Qz17f Qz182 Qz53d Qz54 Qz6c9 Qz524 Qz14b Qz166 Qz6c7.
Import Qz1272 Qz1271 Qz5ba Qz3ab Qz6b9 Qz158 Qz6c0 Qz6cd Qz52d Qz653 Qz655 Qz2ac Qz6bc Qz6ba Qz6bb.
Import SourceAllocation.
Import Qz135e.
Import Qz1362.
Import Qz1363 Qz1272 Qz1866.
Import Qz64c.



Import Qz4bd.
Import Qz1576 Qze6c.

Import Qzf64.
Import Qzfb1 Qz1886 Qz1882.
Import Qz1887 Qze66 Qze6e Qzf23 Qze6d Qz4c4 Qz4c0 Qzf24.
Import Qz190 Qz4c6.


Import Qz1784.
Import Qz1321.
Import Qz1982.

Import Qz1b28.
Import Qz75.
Import Qz1b34 Qz1b2b Qz1577 Qz2ef Qz19d2 Qz1b33 Qz1b2a Qz18b4 Qzfbb Qz123d Qz1b16 Qz49.
Import Qz4b5 Qz1b1d.
Import Qz1b38 Qz15b0.
Import Qz1b43 Qz1b48.

Import Qze68 Qz1b47 Qz1ca Qz1984.


Import Qz1b27 Qzfcc Qz1a8 Qz1197 Qz1abc Qze6a Qz17d Qz165e Qzf98.
Import Qz1b4b.
Import Qz1b4e.


Import Qz1b4f Qze01 Qz1b50.

Import Qz1af7.
Import Qz1b54.
Import Qz1ae8 Qz1582 Qzf33.

Import Qzf27.
Import Qz12d3 Qze70.
Import Qz12d4.
Import Qz470 Qz899.
Import Qz1d11.
Import Qz206a Qz206b Qz2008 Qz2069.
Import Qz1ac0.
Import Qze89.
Import Qz1011 Qz978 Qz1b58 Qz370.

Import Qz4bc Qzd1 Qzdd Qz4b9 Qz51.
Import Qzf21 Qzf06.
Import Qz1305 Qz1303.
Import Qz1b44 Qz48b Qz3c6 Qz4e8 Qzd0e.
Import Qz1b59 Qz132e.
Import Qzf61 Qzf26.
Import Qz12fe Qz15a6 Qzdde.
Import Qz1b3f Qz1b5c Qzdbc.
Import Qzf59.
Import Qzf57 Qzf5c.
Import Qzf5d.
Import Qz1369 Qz1279 Qz170f.

Import Qz18a4 Qz195a Qz463.

Import Qz18a5 Qz18ad Qz60f Qze82 Qz458 Qz45c Qz12a6 Qz321.
Import Qz195c.
Import Qz195b Qz461 Qz2c5.

Import Qz18ac.
Import Qze91 Qz49e Qz2c4 Qze43 Qz4b6 Qz378 Qz68 Qz2c2 Qz704 Qze72 Qzd7b.

Import Qzd78 Qzf5e Qze75 Qza1 Qzf3 Qz4d.

Import Qzf56.
Import Qz88c.

Import Qz1d1 Qz1d2 Qz3e6 Qz3e7 Qz3e5 MessageFields.


Import Qz1b5d Qz1b62 Qz172f Qze86 Qz136c Qz197f Qz172e.
Import Qz1b63 Qz18bd Qz3dc Qz1980 Qz10ff.
Import Qzf6b Qz86c Qz2c0.
Import Qz8b1.

Import Qz6c0 Qz135f Qz6ba Qz1273 Qz1271 Qz6b7.
Import Qz1895 Qz1897 Qz189b Qz157c Qz1894 Qz1372 Qze6f Qz4b7.
Import Qz189c Qz189d Qz1587 Qz1594 Qz2ee Qz3c8 Qze63 Qz3c9.
Import Qz159b Qz159a Qz1596 Qz1597.
Import Qz1889 Qz1881 Qz6f5.

Import Qz1867.
Import Qz18a0 Qz1899.
Import Qz1b65 Qz1376 Qz188c Qz136f Qz1377 Qz188e.
Import Qz1374.
Import Qz1b64 Qz1be8.
Import Qz1bea Qz1240 Qze5f Qz171a.




Import Qz1b4c Qz491 Qz48e Qz48f Qz490 Qz1cd Qz101f Qzd7f.
Import Qz1b4a Qz1bee Qz1b49 Qz712 Qz1c.
Import Qz188b Qzf46.
Import Qz1981 Qz1b42.
Import Qz1be7 Qz1be6 Qz186f Qz1b67.

Import Qz1c18 Qz1c17 Qz165f.
Import Qz872 Qz479 Qz71b.
Import Qz2e5.
Import Qz1b6c Qzf2 Qz1b9 Qz133e Qzf0c Qz1349 Qz1364.
Import Qz1959 Qz1b6e Qz1311 Qz188a Qz1375.
Import Qz1afe Qz188f Qz1957 Qz189f Qz189e.
Import Qz1aff Qz1aea Qz1ae9.
Import Qz1958 Qz1b66 Qz1893 Qz1b68.
Import Qz1b08 Qz1afc Qz1afa Qz1b4.
Import Qz1b6f Qz1aa2 Qz1af8 Qzf0d Qz1828 Qz1af5.
Import Qz1b10 Qz1ab1.
Import Qz1b71 Qz1b70.
Import Qz1b11 Qz1b0f Qz1b73 Qz5f7.
Import Qz1b1c Qz1b1b Qz1bb7.
Import Qz1b1e Qz1ac2.
Import Qz1b25.
Import Qz1b24.
Import Qz1bbe.
Import Qz1be5 Qz1be4 Qz1be3.
Import Qz1b36 Qz1b35 Qz1b29 Qz1983 Qz1010.
Import Qz1b56.

Import Qz46d.
Import Qz1b0 Qz471 Qz472 Qz46f Qz46c Qz40.

Import Qz473.
Import Qz17b Qz16f Qz17a Qz466.
Import Qz474 Qz469 Qz1b3 Qz2c Qz1a9.
Import Qz475 Qz476.

Import Qz477.
Import Qz478.
Import Qz47c.
Import Qz47d.
Import Qz47e Qz47f.
Import Qz480 Qz482.
Import Qz3b9 Qz2e2.
Import Qz3c3 Qz2c8 Qzd2 Qz149 Qz3be Qz2ec Qz3d2 Qzde.
Import Qz486 Qzd3.
Import Qz488 Qz489 Qz2b4 Qz2b2 Qz462.
Import Qz48a.
Import Qz48c.
Import Qz495 Qz3e4 Qz3df.
Import Qz2b5 Qz496 Qz497 Qz3c0 Qz3c5 Qze4 Qz3bf Qz3d1 Qz2e3.


Import Qz1beb Qz1b51 Qz1b4d Qzf0 Qz3de Qze50.
Import Qz498.
Import Qz12c1 Qze93.
Import Qz1cb Qz178 Qzf9 Qz177 Qz176 Qzc Qz10 Qz11 Qzc7 Qz80 Qzcf Qz106.
Import Qz1cc Qz1c7.

Import Qz1bec Qz1b26.
Import Qz67d.

Import Qz1c29 Qz1bef Qz12d2 Qz1c2a Qz1bed.
Import Qz1c1a Qz1c19 Qz1c1b.
Import Qz1c1c Qz1c1f Qz1c20 Qz1c1e Qz1c1d.
Import Qz1c21.
Import Qz1c2b Qz1c22.
Import Qz8c3 Qz515.
Import Qz5ae Qz50e Qz5b7 Qz640 Qz63e.
Import Qz16b Qz873 Qz50 Qz5b2 Qz5b6 Qz189 Qz54b.
Import Qz679 Qz384 Qz15a Qz5b0.
Import Qz8d5 Qz672 Qz662 Qz8d6.
Import Qz3ba Qz8cc Qz8d8 Qz3b7.
Import Qz66f.
Import Qz150 Qzcde Qzaa1 Qz4f5 Qz16a Qza9f Qz3b5 Qzef Qz906.
Import Qzcdf Qzc01 Qz9d.
Import Qzceb Qzce5.
Import Qzded Qzad2.
Import Qzdee.
Import Qzddb Qzdef Qzdf0.
Import Qzdf1.
Import Qz127b Qz3e3 Qz5f8.
Import Qzf19 Qzf76 Qzdf2 Qz158.
Import Qzeff.

Import Qzf83 Qzebc.
Import Qz127c Qz127d.
Import Qz127e.
Import Qzef0 Qzed2 Qzefe Qzf79 Qzf84 Qzf7b Qzeed.
Import Qz1281.
Import Qz1282.
Import Qz12ae.
Import Qz8b7.
Import Qzd65 Qze99.
Import Qz2f2 Qz197 Qz12ac Qz455 Qz129b Qz12ab Qzd6f Qzdda Qzcee Qzd14.

Import Qzcc9 Qz8d7 Qzd13 Qz8e9 Qze78 Qz8e8 Qzc74 Qzab6.
Import Qz1c4a.
Import Qz6a8.
Import Qzd5d.
Import Qz957.
Import Qz5d5 Qzaff Qzb00 Qzaea.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Import Qz6ad Qz877 Qz330 Qz88f Qz7 Qz18.
Import Qze3 Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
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
Import Qzd59 Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qzd5c Qzd5e Qzd60.
Import Qzd61 Qzd62 Qzc0c Qzd64.
Import Qzd66.
Import Qz670 Qze97 Qze96 Qze98.
Import Qzddd.
Import Ast HostMemory.
Import Qz1c49 Qz12a0 Qzbfc Qz12ab.
Import Qzf6e Qz2c8 Qzf6f Qzf71.
Import Qzebd Qzec2 Qzf76 Qzeed Qzd62 Qz4e8.
Import Qzf7a Qzed2 Qze9c Qze96.
Import Qzed5 Qzf7c.
Import Qzef0 Qzf7d Qzf7b Qzf14 Qzf13 Qzf15.
Import Qzf83.




Import Qz185e.
Import Qz8d5.
Import Qz663 Qzc07.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd64 Qzd6f.
Import Qzd71.
Import Qzdf2 Qzd60.

Import Qzdf4.
Import Qzf0f.

Import Qzefe.
Import Qze19.
Import Qzdda Qz197 Qz8d7 Qzd13.
Import Qzddb.
Import Qzde3 Qzde4 Qzcdb.
Import Qze1a Qzddc Qzdf7 Qzcda Qzcbf Qzcca Qzde6 Qzdef.

Import Qze31 Qze32 Qze3f.
Import Qze41 Qzef6 Qzf0c Qz1283 Qz1284 Qzf01 Qz1285 Qzf1c Qz1286 Qzf18.
Import Qz8f2 Qz1287.
Import Qze1c.

Import Qz1296.
Import Qz12b4 Qz12b3 Qz12b8.
Import Qz12ba Qz12bb Qz128a.
Import Qz12bc Qz1288 Qz12be.
Import Qzeb2.
Import Qze98 Qz1710 Qz170f Qzc0c Qzd65 Qz8c5 Qz1270 Qzc08 Qzc06 Qz11ab.
Import Qz128b Qz128d Qz128c Qz1291 Qzebc.
Import Qz1299 Qz1298 Qz127c Qz12bf Qz1293 Qz1292 Qz1828 Qz1c4b Qz1c4c.
Import Qzf84.

Import Qz56 Qz42 Qz378 Qz154 Qz384 Qz629 Qz74.
Import Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330.
Import Qz631 Qz630 Qz628.
Import Qz632 Qz645 Qz646 Qz640 Qz5ad Qz158 Qz189 Qz16b.
Import Qz647 Qz649 Qz648.
Import Qz64a Qz50e.
Import Qz5af Qz5ae Qz54b.
Import Qz64b.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.
Import Qz653 Qz652.
Import Qz654 Qz659.
Import Qz65a Qz672 Qz66f.
Import Qz673 Qz153 Qz662.
Import Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz676 Qz691 Qz68f Qz683 Qz68b.
Import Qz692 Qz679 Qz5ba Qz67a Qz693.
Import Qz6a4 Qz184.
Import Qz6a5.
Import Qz6a6 Qz6a2 Qz6a3.
Import Qz6a7 Qz6a8 Qz6a9 Qz64c.
Import Qz6aa Qz677.
Import Qz8d1 Qz8d2.
Import Qz8d3 Qzfc Qz2e9 Qz88e Qz320.
Import Qz8df Qz8eb Qz6ad Qz4a6.
Import Qz8ec Qzbe7.
Import Qzcc5 Qz8bc Qz5bd Qz8db.
Import Qzcc6.
Import Qzcc7 Qz8e8 Qz8e9 Qzcc8 Qzab6.


Import Qzcc9 Qz129b.
Import Qz12ca Qz1c52 Qz1c53 Qz1c51 Qz1c4f Qz1c4d Qz185f Qz1c4e Qze99 Qz1297 Qz1295.

Import Qze1b Qzdf5 Qzcee Qzd14 Qze2c Qzd0e Qz621 Qz670.
Import Qz12ad Qze97 Qz1281 Qz1280 Qz127e Qzf19.
Import Qz1282 Qz129a Qz12af Qz12b2.
Import Qz1c54 Qz185d Qz1c55 Qzf79.
Import Qz187b.
Import Qz150 Qz708 Qz5bb Qz389.
Import Qz709 Qz4f8 Qze7 Qz64 Qz1c6.
Import Qzbfd Qzcbb Qzcbc Qzc49.
Import Qzad2.
Import Qz1e Qze3d.
Import Qze0 Qz54.
Import Qz1c57 Qz1c56 Qze3e Qz906 Qzab5 Qz1c50 Qz186f.

Import Qz2b5 Qz36d Qz1da Qz55 Qzc Qz10.
Import Qz76 Qzbce Qz12c6 Qz334 Qz12c5.
Import Qz455 Qz454 Qz5f9 Qz382.
Import Qz17a.
Import Qz2f2.
Import Qz319 Qz31a Qz31b Qz31c Qz31d.
Import Qz31e Qz2db Qz2f0 Qz2f1 Qz318.
Import Qz159 Qz601 Qz602 Qz607 Qz5be Qz606 Qz5bc.
Import Qz608 Qz44f Qz44e Qz453.
Import Qz77f Qz173 Qz3ab Qz41a Qz3ae Qz3ac.
Import Qz7c1 Qz8d4.
Import Qz8f6 Qz362 Qz170.
Import Qz3ad Qz333 Qz332 Qz8fe.
Import Qz1982 Qz189c Qz189f Qz1984.
Import Qz15b0 Qz1981 Qz1375 Qz1279 Qzf0d Qzddd.
Import Qz4f Qz2ef Qz19d2 Qz1b26.
Import Qz1011 Qz1b25.
Import Qz1b1d Qzf98 Qz1abc Qz1b1e Qze3 Qz49.

Import Qz17c Qz159b Qz159a Qz159d Qzf07 Qzf0a Qz1b9.
Import Qz1c21 Qz1c22 Qz1c1f.
Import Qz1b27 Qz1899 Qz188c Qz1b51.
Import Qz36e Qz12c7 Qzc54 Qz1c23.

Import Qzf34 Qzf36.
Import Qz11c7 Qz1ae7 Qz450 Qz23 Qz624 Qz625 Qz121d.
Import Qz1aef Qz4f5 Qz4bb Qz1c Qz1d2 Qz185 Qz1af2 Qz1af1.
Import Qz1892 Qze6a Qze68 Qz1af6.
Import Qz1af8 Qz1afb Qz1595 Qz476.
Import Qz479.
Import Qz1afc Qz1aeb.
Import Qze6e Qz4c4 Qz17b ProtectedGlobal.
Import Qz1aec Qz1aed Qz4c6 Qz491.
Import Qz8c Qzed Qz744 Qzeb Qz1b3 Qz1b0 Qz1bd Qza1.
Import Qz1af0 Qz67 Qz4b5 Qzf09 Qzec.
Import Qz40.
Import Qz6e3.
Import Qz429 Qz1aee Qz190.
Import Qz1ae6 Qzf35 Qz1b07 Qz1ae8 Qz1af7 Qz60c.
Import Qz1b08 Qz1b09 Qz1b0a Qz1b06 Qz1b03 Qz1b05 Qz1895 Qz1aff Qz1889 Qz1577 Qz1576 Qz1580 Qz1582 Qze92.
Import Qz1b11 Qz1b16 Qz1b1a Qz1b1b Qz1ac0.
Import Qz5 Qz3 Qz1 Qzb Qzf99 Qz4a Qzd4 Qzde Qz18 Qze9 Qzea Qz127b Qze6f Qz6f5 Qz3c3 Qz63 Qze93 Qz2c2 Qz4d Qz68 Qz18e Qz50 Qz8b1.
Import Qz189e Qz1893 Qz188f Qz188b Qz1881 Qz188a Qz1597 Qz2ec.
Import Qz12c1 Qz9d Qz3b9.
Import Qz1b12 Qzfc1 Qz1ada Qzfc0 Qz81 Qze1 Qz2ac Qzd7b Qz51 Qz3d2 Qzd3 Qz149.
Import Qz1b13 Qz1b14.
Import Qz1b15 Qz165e Qz14f9.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Qz1f0 Qz1f1 Qz1f7 Qz3e1 Qz14ef Qz19d6 Qz19ea Qz8a8 Qz186d Qz84c Qz208 Qz8a7 Qz85b Qz854.
Import Qz1a95 Qz19fb Qz19fe Qz1454.
Import Qz1a97.




Import Qz1ab1.

Import Qz1ab9.
Import Qz1abb Qz1abe Qzf98 Qzfa2 Qz1abd.
Import Qz1abf Qz1ac2.
Import Qz1ac3 Qz1ac7.
Import Qz1ab4 Qz1ac9.
Import Qz4f6 Qze6c Qze71 Qze73.
Import Qz17d.
Import Qz1aca Qz1acb Qz1ac1 Qz1ac0 Qz12d4 Qz12d2.
Import Qz1acc Qz1017 Qz120 Qzdb Qz1acd Qz1ad9 Qz1595 Qz47f Qz1593 Qzfc1 Qz1ada Qzf9a Qzfb0.
Import Qz1011.
Import Qz1b1c Qz1b1f Qz1ade Qz1adc.
Import Qz1abc Qz1b1d Qz1b16 Qz49 Qz1ae2.

Import Qzc01.
Import Qz165b.
Import Qz1aaf Qz1b11 Qz1b10.
Import Qz1b1e.
Import Qz1b20 Qz4f2 Qz1b21 Qz1b22 Qz1b23 Qz1b24.

Import Qz1afe Qz15af.


Import Qz1368 Qz1352 Qz1350.
Import Qz335.
Import Qz1370 Qz1363 Qz6c0 Qz1270.
Import Qzd1.
Import Qz710 Qz1371.
Import Qz1128.
Import Qz134f Qz1d0 Qz1373 Qz136e.

Import Qzdcd Qzdd3.



Import Qz1896 Qz1323 Qz1273 Qz135f.
Import Qz148.
Import Qz1279 Qz1369.

Import Qz1828.


Import Qze86 Qz10ff.
Import Qz18a1 Qz18ac Qz8b3.
Import Qz15b0.
Import Qz18ba Qz18b9.
Import Qz1866.
Import Qz1432.
Import Qz167 Qz12f.
Import Qz154 Qz156 Qz152 Qz86.
Import Qz155 Qz169 Qz16c.

Import Qz17e Qz183.
Import Qz14e.
Import Qz186.
Import Qz187 Qz188.

Import Qz500.
Import Qz501 Qz166.

Import Qz50f Qz5b1.
Import Qz153 Qz6b8 Qz6b7.
Import Qz6b9 Qz6b6 Qz569.
Import Qz1c5a Qz6ba.
Import Qz509 Qz507 Qz165 Qz50d Qz50c Qz164.
Import Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze9d Qze95.
Import Qze9e Qze9f Qz582 Qzea2.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qzead Qz527.
Import Qzeae Qzeb5 Qzea8.
Import Qzeb6.
Import Qzeb7 Qzeb8.

Import Qzee5 Qzee1 Qzee4.
Import Qzee9 Qzed4.
Import Qzcd5.
Import Qzef9.
Import Qzefd Qzefa.
Import Qz64c Qz334.
Import Qz1c21 Qz1c22.
Import Qzf2f Qzf30 Qzf32 Qz61f.
Import Qzf33 Qz157f.
Import Qz1889 Qz1893 Qz1881.
Import Qz1ab8 Qz1a9f Qz1ae7 Qz121d Qzcf2.

Import Qz1b6f Qz1af4.
Import Qz1aff Qz1895 Qz1aeb Qz1312 Qz476.
Import Qz1af8 Qz1374 Qz1af5.
Import Qz121e Qz11c7 Qz927 Qzd2a.
Import Qz1580 Qz1577 Qz157d Qze6b Qz1576 Qz165d Qze72 Qz165e.
Import Qz1660.
Import Qz1b08 Qz189c Qz1375 Qz1867 Qz1372 Qz1377.
Import Qz1784 Qz1b0b Qz17f8.
Import Qz1c5e.
Import Qz1ba8.




Import Qz89b Qzd79 Qz5f7.

Import Qz718 Qz6b1 Qz172e Qz172f Qz1730.

Import Qz1c60 Qz1980 Qz1376 Qz136c Qz1b5d Qz188e Qz136f.
Import Qz18bd Qz18a0.
Import Qz188c Qz189f Qz188a.
Import Qz1874 Qz1898 Qz1957.
Import Qz1be6 Qz1981 Qz1b67.
Import Qzcd0.
Import Qz957 Qzaff Qzb00 Qzaea.





Import Qz8dd Qz8de.

Import Qzae4 Qzae5 Qzb01 Qzae6.
Import Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f.
Import Qzc80 Qzc75 Qzc49.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45 Qzd43 Qzd41 Qzd46 Qzd57 Qzd58.
Import Qzd59 Qzcb7 Qzd5a.
Import Qzd4f.
Import Qzd6f Qzd71.
Import Qzde3 Qzde4 Qzcdb.

Import Qz1284 Qz1285.
Import Qz1286 Qz1287 Qz128a Qz1280.
Import Qz1295 Qz1297 Qz12b4 Qz12b3 Qz12b8 Qz12ba Qz12bb.
Import Qz4bf Qz4ef Qz415.
Import Qz16d Qz712 Qz1ca Qz5c.
Import Qz1cb Qz86c Qz1d1 Qz4ee Qz2c0 Qze4b.
Import Qze4c Qze4d Qzd81 Qzd80.
Import Qze4e Qze49 Qz4e7 Qze4f Qzdbb Qzdb3.
Import Qzf53 Qzf55 Qzf62.
Import Qzf61 Qzf65 Qzf66 Qzf64 Qzf63.
Import Qzf6b Qzf6d.

Import Qzf94 Qzf95.
Import Qz12d1 Qz12dd Qz12da Qz12e2 Qz12e7.


Import Qz12e9 Qz12cd.


Import Qzf74 Qz871.
Import Qzf75.


Import Qzf90.
Import Qzf92.
Import Qzf93 Qzf91.
Import Qzf96.
Import Qz12eb.
Import Qz105f Qz12fc Qz12ea.

Import Qz1c65 Qz12fd.

Import Qz187b.

Import Qzf44 Qz1c66.
Import Qz1cd5.
Import Qz1c17 Qz1cd6.
Import Qz1cd7 Qz1cda.
Import Qz1cdb Qz1cdc Qz1cd3 Qzf57.
Import Qz1cdd Qz1ce1.
Import Qz1ce4 Qz12e8 Qz1cca.
Import Qz1ce9.
Import Qz1cea Qz3be.
Import Qz1959 Qz1ceb.
Import Qz1cec Qz12d5.

Import Qz1ced.
Import Qz1cee Qz472 Qz2e5 Qz46f.
Import Qz1cf7.

Import Qz1c5c Qz1c5d Qz1c5f.

Import Qz2e1.

Import Qz1282 Qz1281.
Import Qz1c59 Qz1c4e Qz1c58.
Import Qzed Qz4b5.

Import Qz130c Qz1bf0.

Import Qz1304.
Import Qz1cf8 Qz1305 Qz1bf1 Qz1b51 Qz1c1f.
Import Qzf3b Qzf39.
Import Qz133d Qz1310 Qz130e Qz12fe Qz130f Qzf3d Qzf42.
Import Qz133e.
Import Qz1899 Qz1300.
Import Qz1c4d.
Import Qzf76.

Import Qzf77 Qzf11.
Import Qzf86 Qzf87 Qzf78.
Import Qzf88.
Import Qz1296 Qz1299.
Import Qz12bc Qz12de Qz127f Qz127e Qz129a Qz12e4.
Import Qz12e6.
Import Qz18d.
Import Qzf84 Qz12e5.
Import Qz1c23 Qz189e Qz12c1 Qz127b Qz188f Qz188b.


Import Qz14b Qze9b Qze9a.
Import Qze9c Qzebd Qzec2.
Import Qzf00.
Import Qz1c3a Qz1556 Qz1466 Qz1844.
Import Qz1551 Qz1566 Qz1560 Qz1538.
Import Qz155d Qz16ea Qz1561 Qz153f.




Import Qz717 Qz186e.
Import Qz123e.
Import Qz630.
Import Qz1c2b Qz1cfa Qz152f Qz1c2d Qz1c5b Qz1cfb Qz1197.
Import Qz31c Qz457 Qz2df.
Import Qz459.

Import Qz45b Qz32d Qz32f Qz32c Qz5d1 Qz5d4 Qz314 Qz5d3 Qz5d0.
Import Qz76 Qz75 Qz8 Qz4.
Import Qza Qz44c Qz9 Qz19a.
Import Qz458.

Import Qze37.
Import Qz478.

Import Qze38.
Import Qzf6e.
Import ReachReturning Qzf8a.


Import Qzf1e.
Import Qz206d Qz1f22 Qz1cf9.
Import Qzf89.
Import Qze67.
Import Qzf70 Qzea0 Qze68.

Import Qzd7f.
Import Qz1a8 Qze4a Qzf22 Qz702.

Import Qzf72.
Import Qz9e Qz2b4.
Import Qz2c7.
Import ReachKey Qzf97 Qzf8c Qzf8b Qzf71 Qz2c8.
Import Qz608 Qzab1 Qz31d Qz609.
Import Qz332 Qz454.
Import Qzbcc Qz19b Qz9a.
Import Qzbcd Qz622.
Import Qzbce Qzbcf Qzcfd Qz651.

Import Qzcfe.
Import Qz4c4 Qz494.
Import Qz6ff Qz190.
Import Qz700 Qz175 Qz480.
Import Qz701.
Import Qz872 Qz1cc.


Import Qz157 Qz80.
Import Qz2071 Qzf6c Qz185 Qzf73.


Import Qzeb2 Qz508.
Import Qzed3 Qzeef Qzef5.


Import Qz2073 Qz2072 Qz2070 Qz206f Qz165f Qz1bee Qzf6f.
Import Qzf46 Qzf Qzf52 Qzf28 Qze6a Qzf51.

Import Qz1a99 Qz1a9c Qz1a9d Qz1a9b Qz46d Qzf50 Qz325.

Import Qz1aa2 Qz152b.
Import Qz1aa9 Qz1aac Qz152c Qz1aad.



Import Qz207c Qz207a Qz2079 Qz2078 BBCall Qz2075 Qz2074 Qz207d Qz1a9e Qz1aba Qz1ab5 Qz1ab3 Qz1aae Qz1aa3 Qz1ab2 Qz1a9a Qz1870.


























Import Qz2cff.




Import Qz317 Qz5fa Qz3b3 Qz628.
Import Qz876 Qz877 Qz88f Qz7.
Import Qz8b9 Qz8d0 Qz4a5.
Import Qz453 Qz8d4 Qz6a6 Qz64a Qz874.
Import Qz8ec.
Import Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883.
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz4fa.
Import Qzcad Qz1c2.
Import Qzc0b.



Import Qzde1 Qzde5.


Import Qze12.




Import Qz11 Qz1d2.

Import Qz13a1 Qz13b0 Qzbfc Qz118e.
Import Qz13ac.
Import Qz16b3 Qz1993 Qz19a0.
Import Qz19a1.
Import Qz19a2.
Import Qz8b0 Qz150f.
Import Qzc0d Qz1218 Qze63.





Import Qzde7 Qzde0 Qzde8.
Import Qzdf8 Qzdfc Qz5ff Qz5c0.

Import Qze44 Qze17.






Import Qz13a9 Qzab6 Qz5bd.
Import Qze0b Qze1e Qz9a6 Qze10.

Import Qzf19 Qzf1a Qzf1c.



Import Qze30.
Import Qze22.
Import Qz1b79 Qz1b78 Qzf01 Qze24.
Import Qz1b7a Qz1b7b Qz1b7c Qz1b7d.
Import Qze52 Qze51.
Import Qze54 Qze56.
Import Qz1985.
Import Qz1196.
Import Qzdf6.


Import Qzdda Qz455 Qz319 Qzcee Qzd14 Qz8e9 Qzd13.

Import Qz5ae Qz50e Qz5b7 Qz640 Qz63e.
Import Qz16b Qz5b6 Qz54b.
Import Qz384 Qz15a.
Import Qz8d6.
Import Qz8d8.
Import Qzaa1.
Import Qzdf0.

Import Qzdf5.
Import Qze19.
Import Qze2c.

Import Qze32 Qze3f.
Import Qze40.

Import Qzdf2 Qz8d5.

Import Qze1b Qzdf7 Qze1c Qzdef.
Import Qze23 Qze25 Qze27 Qze29 Qze09.
Import Qz316 Qz6ce Qz62d Qz2e0 Qz6f8 Qz6f9 Qz631 Qz629 Qz6fd.
Import Qz6fe Qz648 Qz875.
Import Qz895 Qz898 Qz381 Qz3b1 Qz64e.
Import Qzd74 Qz8b2.
Import Qzcf0.
Import Qzdc1 Qzdc2 Qz8b4 Qz1b3.
Import Qz8e5.
Import Qzace Qz8c9.
Import Qzdc4.
Import Qzdc5 Qzc0 Qzc3.

Import Qz4d.
Import Qz906.
Import Qzb6.
Import Qzfd Qz16a.
Import Qze0a Qz18e.
Import Qz515 Qz5b2 Qz5b0.
Import Qze0c.
Import Qze1f.
Import Qze21.
Import Qzec Qzeb Qz1b0 Qz1a9 Qz1bd Qz2c Qzc.
Import Qz3bd Qz2e2.
Import Qzf2 Qz2c9.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca.
Import Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca.
Import Qz3cd.
Import Qz3d3 Qz3db.
Import Qz3e2.

Import Qz60b Qz60d Qz60a Qz469.
Import Qz49f.
Import Qz611.




Import Qz170.




Import Qzaac.

Import Qzcf8 Qzcf9.






Import Qze26.



Import Qz189.
Import Qz5be Qz7c1 Qzc54 Qz3ab.
Import Qz1857.
Import Qz19aa.
Import Qze18 Qzdfe Qzdc9 Qze06.
Import Qzf18.



Import Qz13bf Qze1a Qze1d Qze2a Qze31 Qz1283 Qze41 Qz1b81 Qze57 Qze58 Qz1986 Qze53 Qze2b Qz13c0 Qz19a7 Qz19ab Qze42 Qz1987 Qz13c1 Qze59.
Import Qz19ac.
Import Qz2d01 Qz2d00.



Import Qz1732 Qz8ad.






















Import Qz19ae Qz19a6.



Import Qz4ff.

Import Qz8cb.



Import Qzcb8.

Import Qzcca.



Import Qzddf Qz8c4 Qz8db Qz8be Qzce6 Qz679.
Import Qza9f Qzcda.
Import Qzddb Qzde6.
Import Qzde9 Qzdeb Qzdec Qzdf1.
Import Qzdfb.
Import Qze16.


Import Qzd61.




Import Qz89a.

Import Qzccc.
Import Qz19b3.

Import Qz8c7.

Import Qzcbf.
Import Qzd5c.





Import Qzce0.


Import Qzd63 Qz10e3.
Import Qz176d Qz19b7.


Import Qz6ad.

Import Qz8eb.
Import Qzcc1 Qzcc3 Qzcc2.
Import Qz8cc.

Import Qz19b6 Qz19b5.


Import Qz31f Qz326.
Import Qz327.
Import Qz329 Qz32a Qze7.
Import Qz3b5 Qze6.
Import Qz3b6.
Import Qz2db Qz2f0.
Import Qz2f1 Qz2f2.
Import Qz19ba Qz19bb Qz2cfd.

Import Qz207f Qz207e.
Import Qzdbc Qz2ea.
Import Qz19b4 Qzd75 Qzdbf.
Import Qz8ae Qz1fe3 Qzd66.
Import Qz1e08 Qz15c2 Qz1397.


Import Qz1fdb.

Import Qz1fde.
Import Qz1fe1 Qz1fe6 Qz2d04 Qz1d54 Qz1ea3 Qz18b0.
Import Qz776 Qz1fe0 Qz1fdd.
Import Qze14.
Import Qzf54 Qz1659 Qz14a.

Import Qz1fe5 Qzf45.
Import Qz2d05.


Import Qz2d07.
Import Qz2d06.
Import Qzaad Qz2ec.
Import Qz1731 Qze7c Qz4b7.
Import Qz18ae Qz18af Qz18b1 Qz18b2 Qz18b3 Qzf1b Qzaae Qzaaa Qze7b.
Import Qz47a Qz614 Qz617 Qz612 Qz50.
Import Qzd3 Qz61c.
Import Qz610 Qz61d.
Import Qz86f.

Import Qzaa6 Qz6ac Qzaa7 Qzaa9 Qz3de Qz625.
Import Qzab3.
Import Qz8b5 Qze07.
Import Qze08 Qzac9.
Import Qzd04 Qzd05 Qzd06 Qzd07 Qzcfa.
Import Qzd08 Qz6b4 Qzd0d.
Import Qz4cb.
Import Qz2bc Qz197.
Import Qze33 Qzdbe.
Import Qz301 Qz897 Qze34 Qzd0f Qze35 Qz2e9.
Import Qzddc Qz771.
Import Qze5b Qz896 Qz328.
Import Qze91 Qzd7b Qz49e Qze43.
Import Qz1597.
Import Qz171a Qz18a3 Qzd0b Qzd0a Qz60f Qz456 Qz45c.
Import Qz18ad Qz18a5 Qz1fc7 Qz1ff6 Qz18a2 Qz18a4 Qz10.

Import Qzef6 Qz1763 Qz1344 Qzf1f Qzf20 Qze93 Qz1d3 Qze6f Qz1733 Qz172d.
Import Qzf21.
Import Qz2c4 Qz2b6.
Import Qz2c5 Qz3da.
Import Qz3dc Qz1af Qz3df Qz3d1.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz4ab.
Import Qze61 Qzabb Qze60 Qze5f.
Import Qze62 Qzf67 Qzf68 Qz3dd.
Import Qz2cfe Qzf69 Qzf26 Qz133c.
Import Qz17b Qz615.



Import Qz1d2b Qz1e0b Qz618 Qzdc0 Qzaaf Qz61a Qz3e4 Qz17a Qz1dc7 Qz1e0a Qze48 Qz4e8 Qz3d2 Qz450 Qz170f Qze45 Qz15bf Qz15c3 Qz1dc0 Qz1dc2 Qz1d2a Qz1620 Qz8af Qz899 Qze11 Qzddd Qze04 Qze47 Qz36e Qze03 Qzd78 Qz321 Qz36d Qz1da Qz3b4 Qz23 Qz5d5 Qz1dc1.
Import Qz1d31 Qz1e10.
Import Qz1e09.
Import Qz1e0f Qz1e13 Qz1e14 Qz1631 Qz10d5 Qz8d7 Qz1e15 Qz8f2 Qz1d47 Qz1e16 Qze28 Qz1e17 Qz1d34 Qzd0e Qzaa2 Qz870 Qzaa4 Qzaa5.
Import Qz1e18 Qz1e20 Qz1e2b Qz1d48 Qz1e21 Qz1e23 Qz1e1e Qze39 Qzab4 Qz1e1b Qz1e1a Qz1e19 Qz1e1d Qz1e24 Qzaa3 Qz1d32.

Import Qzf31 Qz479 Qz60c.
Import Qz1c6c Qz616 Qz56 Qz150a.


Import Qz102c Qzd5e Qzd5d Qz8c5 Qz6a8 Qz6a5 Qz6aa Qzd70 Qzd64 Qz8c2.
Import Qz1157 Qz114e Qz10e1.

Import Qz143d Qz1440 Qz1435 Qz1441 Qz1039 Qz140e.
Import Qz6a1 Qz1434 Qz6a3.
Import Qz1d18 Qz1456.
Import Qz1d1a Qz48f Qz491 Qze01.
Import Qzab0.
Import Qz1d4c Qz1d19 Qz48e.
Import Qz1d4d.
Import Qz1c7 Qz4f5.
Import Qz1d51.
Import Qz1d52 Qz8b8.
Import Qz1d6e Qz1f54 Qz186f Qz19a5.

Import Qz3b7 Qz3b8.
Import Qz3b9 Qz68 Qz3ba Qz63 Qz9f Qz3bc Qz4a0 Qz2e8.
Import Qz4a1 Qz4a6 Qzdf Qz320.
Import Qzdc3 Qze78 Qzfef.
Import Qz1000 Qze7e Qz2c2.
Import Qz31e Qz8c Qze89 Qz477 Qz890.
Import Qz873 Qz1d2f Qzcde Qzcdf Qz8c3 Qz32b Qz330 Qz6fb Qzdee ProtectedGlobal Qz2b5.
Import Qz44a Qzef Qz382 Qz149 Qz1d30 Qz621 Qzdc8 Qzdc7 Qz8da Qzcc6 Qz61b Qz620 Qz42 Qz4f9 Qz51 Qz60e Qzdc6 Qz8b1.
Import Qz1003 Qz1fe4 Qz2d02 Qz1002 Qzd76 Qzd77 Qz323 Qz4a2 Qzdbd.
Import Qz1e2c.
Import Qzcf7.
Import Qz1e57 Qz1d76 Qz1d77 Qz1be0 Qz1e2d Qz171c.
Import Qz1d6f Qz1d70 Qze50.
Import Qz1715 Qz1010.
Import Qz1e30 Qz2d08 Qz1d6d Qz9d Qz1d4f Qz1d1b Qz8b7.
Import Qz2d09 Qz2d0b Qz1e2e Qz1e2f.
Import Qz1d1d Qzd5b Qz1d1c Qz473 Qze05 Qz8a9.
Import Qz55 Qz16b8 Qz123d Qz1c6 Qzfbb Qz16fc.
Import Qzef0.
Import Qz1d96.
Import Qz166a Qz156b.
Import Qz167d Qz16b6 Qz16b5 Qz1524 Qz1522 Qz1386 Qz1ba Qzd52.
Import Qzd60.
Import Qz11ab Qzf0c Qz6f5 Qzde.
Import Qzc09 Qz2ef Qz1c5 Qza1 Qz1623 Qz1643 Qz1393 Qz150 Qz676 Qz318 Qz19be Qz19c0 Qz19bf Qz19ce Qz19cc Qz44f Qz4a Qzc14 Qzd0 Qz3ac Qz333 Qz3ad Qz31b Qz5f3 Qz41a Qze0 Qz67 Qz14d3 Qzc0c Qz5bf Qz40 Qz601 Qz13a3 Qz1c Qz64 Qz6a4 Qz66f Qzf7 Qz74 Qz600 Qz173 Qz1615 Qz5bc Qz19cf Qz19d1 Qzf5 Qz14fd.
Import Qz19d2 Qz8f Qz675 Qz158 Qz1035 Qz1345.
Import Qz1e31 Qz16b9 Qz1e32 Qz1e33 Qz1321 Qzeed.
Import Qz19a9 Qzeff Qz107e.
Import Qz143e Qz143c Qzf0d Qzd65 Qz1396 Qz1433 Qzd62 Qz143f Qz118b.

Import Qz17c9 Qz16af Qz1788 Qz16ac.
Import Qz116d Qz1573 Qz15bb Qz170b Qz170c Qz1e34 Qz15bc.
Import Qz1e35 Qz1e36 Qz1e37.
Import Qz1436 Qzd5f Qz114b Qz114a Qz114d Qz111f Qz1147 Qz114f Qz1136 Qz1104 Qz1103 Qz1437 Qz17c Qze1 Qz2ac.
Import Qz1438 Qz143b.
Import Qz1439 Qz1101.
Import Qz1571.
Import Qzc08 Qze97 Qze98 Qzc06 Qz10ed Qzc07 Qz10e4 Qze99 Qz663 Qz670 Qz159 Qz81 Qzd4 Qz4f Qz184 Qze3 Qz54 Qz18 Qz1e Qz5 Qz3 Qz1 Qz378.
Import Qz1378 Qzed5 Qzefe Qz11a9 Qz1570 Qz671 Qz672 Qz5ad Qze96 Qzf79.
Import Qz1830.
Import Qz1831.

Import Qz1458 Qz145d Qz662 Qz673.
Import Qz1787 Qz1395.
Import Qz1e38 Qz1832 Qzebc Qz66e Qzeb3.
Import Qz1e39 Qz1e3a.
Import Qz1785 Qz1783 Qz118c.
Import Qz1e3b Qz1e3c Qz19a8 Qzed2.
Import Qz170e Qz1e46.
Import pan_commonProps.
Import Qz8f2 Qz1393 Qzd57 Qzd41.
Import Qzd64 Qz8b7 Qz114e Qz1157 Qz1390 Qz10e3 Qzd5a Qzd5e Qz10e0 Qz10e1 Qzcb7.
Import Qz1394.
Import Qze9a Qze9b Qze9f Qz10c2.
Import Qz114b Qzd52 Qzdcd Qz118d.
Import Qz118c.
Import Qz1396 Qz15bb.
Import Qze98.




Import Qz1395.
Import Qz17d5 Qz17d4 Qz11de Qz17b5 Qz153 Qz17a3.
Import Qz17d6 Qz16ac Qz118b Qz114d Qz116d Qzd5d Qz171c.
Import Qz6a6.


Import Qz1d77 Qz1d75 Qz1e2e Qz1d1b Qz1d76 Qz1d74 Qz1d6e Qz8d6 Qz5b2 Qz5b0 Qz16 Qz1840 Qz649 Qzcd5.
Import Qz17e4.
Import Qzed2 Qz17e2.


Import Qze96 Qzd66.
Import Qz1e31 Qz1783.

Import Qz1e3b Qz1e4c Qz1ed9 Qze11.
Import Qzef6.
Import Qz1e47.
Import Qz1ee0.
Import Qz1ee1 Qz1edf Qz1f54 Qz19a5.
Import Qz2d0a Qz2d0d Qz1ee6 Qz18b6 Qz1d8f Qz2d0b.

Import Qz2d10 Qz2d0f Qz2d0e.


Import Qzf0c Qz6f5.
Import Qz1d2b Qz1c6c Qz170e Qz16af Qz1d2a Qz140e Qz621 Qz870 Qz620 Qz1d2c Qz150a Qz123e Qz16f7 Qz107e Qz36e Qzaa4 Qzaa5.
Import Qzaa3 Qz1d2d.
Import Qz1d2e Qz1d31 Qz1d33.
Import Qz1659 Qzd62.
Import Qzdf.
Import Qze0 Qz1bdf.
Import Qz383 ProtectedGlobal Qz382 Qzfc Qz6e3 Qzd7f.
Import Qz2b5 Qz1016.
Import Qz1d34.
Import Qz710 Qz95a Qz9d Qzfd Qz40.
Import Qz103f Qz1c6.
Import Qz1040.
Import Qz1041 Qz378 Qz1044.
Import Qz1045 Qzfe9.
Import Qz10f4 Qz105e Qz62d.
Import Qz10f5 Qz50 Qz8c.
Import Qzfe7 Qz679.
Import Qz631 Qz156.
Import Qz10f7 Qz5fa.
Import Qz10f8 Qz10fc.

Import Qz10fd Qz682.
Import Qz10fe.
Import Qz1102 Qz10fb Qz10f6.
Import Qz1103 Qz1100.
Import Qz691 Qz1090 Qz1089.
Import Qz1104.
Import Qz1106 Qz111e.

Import Qz1120 Qz10cb.
Import Qz1121 Qz1110 Qz1122.
Import Qz1123 Qz1125 Qz1124 Qz112c.
Import Qz1131 Qz1134 Qz1138 Qz113f Qz1101 Qz1051.
Import Qz1140 Qz1115 Qz111a Qz10ff Qz1119.
Import Qz1144 Qz1132.
Import Qz1145 Qz1146 Qz16a.
Import Qz1149 Qz111f Qz1136 Qz1105.
Import Qz171d Qz1785 Qz170b Qz1780.
Import Qz114a Qz1e2d Qz10e4.
Import Qz1edb Qz1e48 Qz1180.
Import Qzd65 Qz6aa Qz6a8 Qzc0c Qze97 Qzd60 Qz8c5.
Import Qz1321 Qze99 Qzf0d.
Import Qz1e32 Qz15c5 Qz165b Qz1345 Qz1eda.
Import Qz8de Qz8d5 Qz66f Qz66e.
Import Qz8f3.
Import Qzbfe Qzbff Qzbfd Qz662 Qz663.
Import Qzc00.
Import Qzc02 Qzc04.
Import Qzc05 Qz693.
Import Qz16b Qz158 Qz672 Qz189 Qz184.

Import Qzc07.
Import Qzc01 Qz6a5 Qz676.

Import Qz1ede Qz1edd Qz1e2f.
Import Qz1d4b Qz1d1a Qz1d4c Qz1d4d Qz1d19 Qzab0 Qz6a4 Qz1d4e Qz1d4f Qz1d1c Qz4f5 Qz1270 Qz19cc Qz450.
Import Qz1d50 Qz1d53 Qz1d1d Qz1d52.
Import Qz1d54 Qz1d69 Qz19d2 Qzc09 Qzc08 Qz670 Qz675 Qzc06.
Import Qz1d6b Qz1d6c Qz1d6d Qz1d6f Qz1d70 Qz56 Qz616 Qz54 Qze50.
Import Qz1d71 Qzaaf Qzaa2 Qzcf7 Qz17c Qz3e4 Qz5ad Qz2c8 Qz86f.
Import Qz1d72 Qz19a9 Qzebc Qz16b8 Qzd5b.
Import Qz1d73 Qz1d90 Qz1d91 Qz1d92 Qz1d98.
Import Qz1db7 Qz1db0 Qz1db1 Qz1db3 Qz5be.
Import Qz1db5.
Import Qz8f Qz197 Qz389 Qz2ef Qz7 Qz4f9 Qz15d0.
Import Qz13ae Qz3b8 Qz1259.
Import Qz15d6 Qz15cd Qz124f Qz32b Qz31f Qz32a Qzc8d Qze6.
Import Qz125b Qz15d7 Qz124e.
Import Qz15da Qz124c.
Import Qz15dc Qz15dd Qz1017.
Import Qz15de Qz15df.
Import Qz15d8 Qz15d9.
Import Qz1db8 Qz1db9 Qz15e0 Qz125e Qz1257 Qz15db Qz624 Qz625 Qz629 Qz124d Qz419 Qze7f Qz123d Qz165e Qz491 Qz48f.
Import Qz12a6 Qz5 Qz3 Qz81 Qze1 Qz31e Qze3 Qz4f Qz17a Qz2ac Qz126e Qz1bd1 Qz622 Qz1010 Qz11f7 Qz173 Qz1bda Qz1bd7 Qz1bdb Qz159 Qz4a Qz1218 Qz1 Qzd4.
Import Qz1bcd Qz1bcc Qzfbb Qz1011 Qz393 Qz1230 Qz18 Qz11fd Qzde Qz126b Qz1203 Qz1bde Qz1bc7 Qz42 Qz51 Qz2db Qz1212 Qz101e Qz67.
Import Qz600 Qzc14 Qz333 Qz5bf Qz3ad Qz3ac Qz3ab Qz14b1 Qz318 Qz44a Qz1be0.
Import Qz44d Qz608 Qz1e Qz453 Qz44f Qz23 Qz44e Qz41a Qz3ae Qz7c1.
Import Qz60c Qz1483 Qz1715 Qz55 Qz473 Qz477 Qz1dac Qz1dad Qz1d99 Qz1d9a Qze74 Qz17b.
Import Qz1dbb Qz1dba Qz1dae Qz1daf.

Import Qz1da4 Qze7f Qz1da8 Qz1dab Qz1da7 Qz38d Qz1da0 Qz1da2 Qz1bdc Qz1bc4 Qz1bc3 Qz1bd9.
Import Qz16b8 Qzfbb Qzebc Qz8a9.
Import Qzefe Qz64c Qz16fc Qze98 Qze96.
Import Qz17cc Qzd60 Qz184 Qz1542 Qze05.
Import Qz44a Qz1483.

Import Qz1c3 Qz6ad Qz6ac Qz600.
Import Qz1db5 Qz1d4b Qz1d4c Qz1e2f Qz1e4c Qz1e4b Qz1d1d Qz1d91 Qzab0 Qz1e51 Qzdef Qzd52 Qzd54 Qz450 Qz8f2 Qzcca Qz3ad Qzdf7 Qz8b7.
Import Qz1e52.
Import Qzc84 Qz625 Qz8ec Qz8e6 Qz32b.
Import Qz1a9.
Import Qz1019 Qz14b1 Qzc14 Qz1011 Qz1010 Qz101e.
Import Qz1d6e Qz144e Qz1d8d Qz1715.
Import Qz1d8e Qz40 Qz493 Qz2d2 Qz1262.
Import Qz330 Qz1d52 Qz1d94 Qz31f Qz32a Qz18b6 Qz1d93.
Import Qz123d.
Import Qz1ee0 Qz1d95 Qz19a9 Qz17e4 Qz17e2.
Import Qze97 Qzd65 Qz8c5 Qz6a5 Qzd5e Qzd5d Qzd62.
Import Qz1ee3 Qzc85 Qz8f3 Qz8eb Qz624 Qz876 Qz1d56.
Import Qz1ee5 Qz1ee2 Qz1dac Qz1d73 Qz1956 Qz1218 Qz1eda Qzf0c Qz6f5 Qz1783.
Import Qz1d1c Qz6a4 Qzc08 Qzd5b Qzc06 Qz5ad.
Import Qzd5f.
Import Qz1ede Qze99.
Import Qzaa3 Qz19d2 Qz107e Qz19cc Qz16a Qze0.
Import Qz6e3 Qz5f3 Qz365 Qz73.
Import Qzdf.
Import Qz42 Qz1258 Qzd7f.
Import Qz1c6 Qz2ef Qzf5 Qz662.
Import Qz25b7 Qz1bdf Qz1be0.
Import Qz1e47 Qz1e3a.
Import Qz1ee1 Qz2d11.
Import Qz2d12 Qz1d74 Qz15c5.
Import Qzcfa Qz874 Qz8d6 Qzcfd Qzf7 Qz1c7 Qzbcf Qzcfc Qzd01 Qzd0e Qzcf5.
Import Qzced Qze3b Qze3a Qze39 Qze3c.
Import Qz175 Qzab5 Qz679 Qz906.
Import Qz1d34 Qz63 Qz2bc Qz4cb Qzd06 Qz491 Qz48f Qz48e Qz67 Qz18 Qz60c Qzf0d Qz1d2a Qz140e Qz670 Qz170e Qz16af Qz170b Qzc09 Qzc0c Qz4a Qz17a Qz2ac Qz23 Qzab4.
Import Qzaa2 Qz1d35 Qz4f5 Qz54 Qz1c6c Qze50 Qz1d45 Qz709 Qz16f7 Qz173.
Import Qz8d7 Qz477 Qz873 Qz1d2f.
Import Qz1d46.
Import Qz60e Qz3e2 Qz60b Qz60d Qz479 Qz473 Qz81 Qze1 Qz31e Qz17c Qz3e4 Qz378 Qz3dc Qze89.
Import Qz5 Qz1 Qz4e.
Import Qz55 Qz56 Qz3.
Import ProtectedGlobal.
Import Qz1c Qzf2 Qzde Qz4d Qz51 Qzd4.
Import Qz2d13 Qz1d47 Qz1ee4 Qz123e Qz2b5.
Import Qz319 Qz1646 Qz2db Qz3ae Qz7c1 Qz5be Qz3ac Qz3ab Qz333.
Import Qz31b Qz1e Qz609 Qz332 Qz454 Qz197 Qz2f2 Qz318 Qz150a Qz8b8 Qze3 Qz4f Qz159.
Import Qz1ee6 Qz1d8f.
Import HostMemory.
Import Qz1ae4 Qz1ae3 Qz1ae1 Qz1b4 Qz2e5 Qzf47 Qzfcc Qze89 Qz100d.
Import Qz1ae5 Qz477 Qze6f Qz1443.
Import Qz380.
Import Qz2e Qz1c Qz42 Qz50 Qz9e Qz73 Qz40 Qz64 Qz4d Qza1 Qzf0 Qz1c6.
Import Qz412 Qz2f Qz365 Qz6.
Import Qz413 Qzfd Qz170 Qz1c5.
Import Qz1bf Qz1c1 Qz1c0 Qz2b5 Qz9c Qz8c Qz51.

Import Qz417.
Import Qz418 Qz419 Qz38f Qz38c Qz38d Qz9f Qz16a.


Import Qz1ae6 Qz4bb Qz389 Qz197 Qz2ef Qz4f6 Qzfbc Qz122a Qz1011 Qz1adf.


Import Qzfbb.

Import Qz76 Qz3e9 Qz4c4.
Import Qze6b Qz12c1 Qz1b1d Qz1af7 Qz1ac0 Qz1b25 Qz189e Qz188a Qzf98 Qz127b Qz1abc Qze6a Qz1b1e Qz4b5 Qz1b16 Qz49.
Import Qzf19 Qz1288.
Import Qz127e.
Import Qz490.
Import Qz121e.

Import Qz177f Qz15bc.
Import Qz1e3c.
Import Qz1edf Qz1785.

Import Qz17ca Qz1e0d Qz1d2a Qz140e Qz170b.
Import Qz2d15 Qz2d14 Qz1e0e Qzefe Qz1e4c Qz1395 Qz1787 Qz10e1 Qz1783 Qz17e2.
Import Qz1d1d Qz1e2f Qz19d2.
Import Qzf0d.
Import Qz582 Qze96 Qze94.
Import Qzd92 Qzd8d Qzead Qze97 Qzeb3 Qzebc Qzeb2 Qze98 Qzd9b Qz866.
Import Qzeec Qze9b Qze9a Qze99.
Import Qz2d16 Qzeed Qzf0c Qz6f5 Qz1345 Qz1b0b Qz1659 Qzde.

Import Qz15c7 Qz1182 Qz117f Qz111f Qz118b Qz114e Qzde2 Qzc09 Qzc0c Qzd60 Qz6a8 Qzd5d Qz6a5 Qzd5e Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz184 Qz54.
Import Qz114b Qz114a Qz1156 Qz1136 Qz107e Qz1157 Qz1194.
Import Qz1621 Qz1620 Qz1390 Qzc06.
Import Qz15c8 Qz1148 Qz11e5 Qz115c Qz13bb Qzcde Qzaa1 Qza9f Qz13a0.
Import Qz8d5 Qz662.
Import Qz1ddf Qz1de1 Qz1de0 Qz158.
Import Qz1dee Qz1ded Qz1dec Qzd5f Qzf79 Qz10e4 Qz6a6 Qz8c5.
Import Qz675 Qz8bf Qz690.
Import Qz66e Qz671.
Import Qz8c0.

Import Qz693 Qz515 Qz676.


Import Qz8c2 Qz679.
Import Qz1e48 Qz1eda Qz1180 Qz1edc Qzed2.
Import Qz1edd Qz1edb.
Import Qz1ee5.
Import Qz1ede.
Import Qz1cfa.
Import Qz127c Qz1289.
Import Qzc01.
Import Qz1e32 Qz2d17 Qz1d04 Qz127d Qzdef.
Import Qz2d18 Qz2d19 Qz8c3.
Import Qz128a.
Import Qz624 Qz1d73 Qz1d90 Qz1d91 Qz1d92 Qz1d98.
Import Qz1e49 Qz1d45 Qz709 Qz165e Qze7f Qz319.
Import Qz1e4a.
Import Qz45a Qz9d.
Import Qzfde Qz1069 Qzfe5 ProtectedGlobal Qz5c0.
Import Qz1db6 Qz1db5 Qze05 Qz8a9 Qz8f Qz64e.
Import Qz1d9a Qz1dbb Qz1d4d Qz1d4c Qz1be0 Qz1010 Qzab0 Qz1d52.


Import Qzcf0 Qzfdc Qz41a Qz62d.
Import Qzfdd Qz1062 Qzfe6 Qz44e Qz3b3.
Import Qzc5b Qz104d Qz106c Qz106a Qz18e0.


Import Qz1ee4 Qz1d34.
Import Qzcc7 Qzcc6 Qz8be Qz8bc Qz5bd Qz8b9 Qzc74.
Import Qz8e8.
Import Qzd13 Qz1ee6 Qzcc9.
Import Qz1ee7.
Import Qz609 Qz623.
Import Qz608.
Import Qz698 Qz697 Qz414 Qz416 Qz7 Qz48e Qz48f.


Import Qzd0e Qz4a2 Qzd0f Qz621 Qz4a.
Import Qzaa9 Qz321 Qzaa2 Qzd06 Qz491.

Import Qz32b Qz32a Qz31f Qz382 Qz5f9 Qz67 Qz1 Qz876 Qz5ff.
Import Qz1d1e Qz1064 Qzd03 Qzcf1 Qz3de Qz64f Qz1060 Qz1061 Qzf7 Qzfe2.
Import Qzbce Qzfdb Qz2e9.


Import Qz1dbc.
Import Qz458 Qzd0a Qz60f Qz2df Qz36d Qz332 Qz459 Qz45c.
Import Qzd0b Qz6b4 Qzd08 Qz8af.
Import Qz1d48 Qz1d47.
Import Qz1d49 Qzab2.
Import Qzcef Qz3b1 Qz3ac Qz333.

Import Qz600 Qz5bf Qz5f7.
Import Qz616 Qz56 Qz4f5 Qz17a Qz60c Qz479 Qz55 Qz17b Qz61c.
Import Qz625 Qz626 Qz456 Qz6aa Qz329 Qzef.
Import Qz6ab.
Import Qzaab Qz870.
Import Qzd4 Qz3ad Qz6ac Qz1da Qzced Qzac9 Qz8e6 Qz6ad Qzab6 Qzaac Qzaa6 Qzaa7 Qz3b7.
Import Qz8dd Qz8d8.
Import Qze2e Qz11ce Qz11c8 Qzc0d Qz889 Qzc54 Qz31b Qz3ab Qz8ea Qz3 Qz44a Qz2ac Qz44f Qz927 Qzc3e Qze30.
Import Qzab3.
Import Qz330 Qzae5 Qze0 Qzd10 Qz318.
Import Qz17e9.
Import Qzbcc Qz8d7 Qz17c Qzbcf Qzab1 Qz450 Qz23 Qz378 Qz18 Qzab4 Qz8e9 Qz5d5 Qz1879 Qze1 Qz630 Qz31e Qz81 Qze3 Qz5 Qz159 Qz473 Qz1e Qz173 Qzcee Qzd12 Qz187a Qz4f Qzd14.
Import Qz1dbd Qz187b Qzcf5 Qzd01 Qzcfc Qz63.
Import Qz1dbe.

Import Qzde.
Import Qz2d1a Qzcfc.
Import Qz1dbf Qz1ee8.
Import Qz1e61 Qz17ca Qz178c Qz1787 Qz673 Qzd65 Qzd62 Qz8b7 Qzcf0 Qzc0c Qz6a5 Qz6aa Qz8c5 Qz4a Qz670 Qz184.
Import Qz1d32 Qz1d2f Qz649 Qz31f Qzaa7.
Import Qz1af Qz3dc Qz86d Qz16d.

Import Qz2d18 Qz1e62 Qz874 Qz873.
Import Qz1e14 Qz8d7 Qz60c Qz479 Qz4f5 Qz56 Qz54 Qz477 Qz473 Qz616 Qz18 Qz1e Qze1 Qz2ac Qzddd Qz159 Qz15bf Qzf0d Qz107e Qz1 Qz5 Qz3 Qz67 Qz1d47 Qz1d45 Qz709 Qz1d34 Qz123e Qz2b5 ProtectedGlobal Qz48f Qz150a.
Import Qz2d1c Qz2d1b.
Import Qz2d1d Qz1d35.
Import Qz1c6c.
Import Qz1e53.
Import Qze81 Qz4f Qz304 Qz8c Qz44a Qz4c Qz4d Qz2b8 Qz318 Qzbcd Qze74.
Import Qz81 Qze3 Qz31e Qze78 Qz17c Qzd4 Qz42 Qz17b Qz173 Qz2ef Qz17a.
Import Qz2d1e Qz2d1f Qz1d8f Qz1b26 Qzfbb.
Import Qz55 Qz40 Qz1c Qz2d2 Qz19d2 Qz8b8 Qz123d.
Import Classical_Prop FunctionalExtensionality PropExtensionality.

Import Qz2d20 Qz2d23 Qz48f Qz1edf Qz1d1f Qz2d1e Qz173 Qz123d.


Import Qz874 Qz873 Qz5b6 Qz5ae Qz5ad Qz54b Qz5b0 Qz189 Qz5b2 Qz5a4 Qz318 Qz8a9 Qz61c Qz1af Qz55 Qz17a Qz473.
Import Qz2d24 Qz2d18 Qzf79 Qz8d6 Qz1345 Qz2d16.
Import Qzab0 Qz14f9 Qz165e Qze0d.
Import Qz1010.
Import Qz170e Qz16af Qz170b.
Import Qz2d0b Qz1ede Qz15c5.
Import Qz1d6f Qz1d8f.
Import Qz2d0a Qz1d8e.
Import Qz32b.
Import Qz2d25 Qz1d70 Qz1d6d Qz1c6c Qz8b8.

Import Qz25b7.
Import Qz1e83 Qz499 Qz467 Qz1884 Qze50 Qz1c7.
Import Qz2c8 Qz496 Qz17b ProtectedGlobal Qz2b5 Qz8c.
Import Qz1e84 Qz679 Qzef6 Qz1285 Qzfd Qz9d Qzf4e Qz184 Qz51.
Import Qz7 Qz416 Qz414 Qz698 Qz41a Qz697 Qz418 Qz378 Qz16e6 Qzc08 Qzc06 Qze99 Qzebc Qzeed Qz6f5.
Import Qz89.
Import Qz107e.
Import Qz25b8 Qz1e8d Qz19d2.
Import Qz1e Qz3 Qz5 Qz81 Qze1 Qze3 Qz18 Qzde Qzf51 Qz1e82 Qz1e85 Qzc14 Qz64 Qz8f Qz6e3 Qz64f.
Import Qz1e86.
Import Qz1e87 Qz1e89 Qz1e8a Qzddd Qz54 Qzd4 Qz2dd Qz1 Qz2ac Qz4f Qz159 Qz4a Qz1e88.
Import Parameters.

Import Qzddb Qzddc.
Import Qz2d26 Qz1e8b.
Import Qz630.
Import Qz2d1d Qz2d1c.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qz1e5d Qz673.
Import Qz1e68 Qz64f Qz1e69 Qzd6a Qzddd.
Import Qz1e74.
Import Qz1831 Qz1844.
Import Qz1845 Qz2d14.
Import Qz10e9 Qz10e4 Qz107e Qz10e1.
Import Qz1157 Qz1181.
Import Qz177f Qz16af Qzf0d Qzd65 Qze97 Qz8b7 Qzd62 Qz1182 Qz117f Qz16ac.
Import Qze99 Qzd60 Qz1155 Qz1052 Qz15b8 Qz2ac.
Import Qz1321 Qz1395 Qz170b Qz15c5.
Import Qz170d Qz170c Qze98.
Import Qz1780 Qz1e0c Qz1787 Qzefe.
Import Qz2d16 Qz2d27 Qz1e0d Qzf79.
Import Qz2d18.
Import Qz2d17.
Import Qzd72.
Import Qz2d28 Qz2d24.
Import Qz18 Qz184 Qz158 Qz680 Qze1 Qz82 Qz3 Qz5 Qz67e Qz150 Qz1 Qzd4.
Import Qz81 Qz1e Qze3 Qz69f Qz5f3 Qz479 Qz54 Qz42 Qz8f.
Import Qzd73 Qz679 Qzf0 Qzdc9 Qze0 Qz3b8.
Import Qz677 Qzd52 Qz4a Qz51.
Import Qz49 Qzdca.
Import Qzdcb Qz40.
Import Qzbfc Qz156 Qzfd Qzdd0 Qz159 Qz86 Qz16a Qzdcc.

Import Qzdcd Qzdd1 Qzef.
Import Qzdd2 Qz890.
Import Qz1e6f Qz1659.
Import Qz1843 Qzeed Qzebc Qz11a9.
Import Qzdd3 Qz1e73.
Import Qz2d29 Qz1e6b.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f Qze79 HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qzc14 Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b.
Import Qz1e62.
Import Qz60c.
Import Qz616.
Import Qz2d1b Qz1d35 Qz1c6c Qz8b8.
Import list rich_list.
Import Qz1211 Qz1024 Qzef Qzbcd Qz623 Qz4f2.
Import Qz2d1c Qz2d1d Qz2d1b.
Import Qz2d1f.

Import Qz123d.
Import Qz1e49 Qz1d1e Qz1d45 Qz709 Qze05 Qz491 Qz165e Qz473 Qze7f Qz319 Qz3ab.
Import Qz1bd4 Qz1e5a Qz1e70 Qz61c Qz8a9.
Import Qz1e8c Qz1e85 Qz1e8d.
Import Qz31e.
Import Qz86f.
Import Qzab0 Qzaad Qzaac Qz3eb.
Import Qz1bc7 Qz122a.
Import Qz318 Qz44f Qz1e.
Import Qz44a Qz44e Qz41a Qz450 Qz0 Qz608 Qz44d.
Import Qz459 Qz5f7 Qz5d5 Qz63 Qz330 Qz3ad Qz454.
Import Qz1e8f Qz1bd2 Qz1e8e.
Import Qz1c6 Qz3 Qz1 Qz4a Qze0 Qzc20 Qz18 Qz67 Qz2ac Qz5c Qz54 Qze1 Qz81 Qz679 Qze3 Qz159 Qz173 Qz8f Qz17a Qz4f.
Import Qz5.
Import Qz12a8.
Import Qz2b5 Qz2ef Qz42.
Import Qz2501 Qzddd.
Import Qz1e71 Qz2d2b.

Import Qz2d2c Qz2d2d Qz2d2a Qz1d6f Qz2d25 Qz101e.
Import Qz2d0a Qz1d8e Qz1218.
Import Qz2d2e Qz2d2f Qz2d21 Qz2d22 Qz2d23.
Import FunctionalExtensionality PropExtensionality.
Import Qz2d21.

Import Qz1fdf Qz8aa Qz36d Qz19ae Qz1d2a.
Import Qz3de Qz2ea Qz771 Qz89b Qz8ae Qz5d5 Qz63 Qz2e0 Qz897 Qz899 Qz3b4 Qz3da Qz49e Qz2c2 Qz3b5 Qz896 Qz1da Qzef Qz3b6 Qz3dc.
Import Qzde Qz2c4.
Import Qzfe0 Qzce7.
Import Qze2e Qz927.
Import Qz1fe0 Qz8af Qzd13.
Import Qzcc4 Qzcc1 Qzcb8 Qzcaf.
Import Qzcc2 Qzcc3.
Import Qzc05 Qzccc.
Import Qzd1f.
Import Qzd50 Qzd56.
Import Qz8c.
Import Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qze7 Qz64.
Import Qz95a Qz95b Qz95e Qz40 Qz1c.
Import Qzd47 Qzaf0 Qz1c6 Qzce2 Qzc02 Qzcd7.
Import Qzd48 Qzd4b Qzd19 Qzd1e Qz8bd Qzcea Qzcd1 Qz2ac Qzd4e.
Import Qz3b7 Qz8d7 Qzbfd Qzcbc.
Import Qzaa1 Qz8dd Qzccb.
Import Qz8cc Qz895.
Import Qzccf Qzc01.
Import Qzd57 Qzd4f Qzcd0 Qzd5d Qzd5e Qzd65.
Import Qz2d30 Qz1e2f.

Import Qz1e50 Qz1d56 Qzcca Qz8e6 Qz8eb Qz31e Qz3ac Qz333 Qz1aaa Qz1aab Qz450 Qz23.
Import Qz6aa Qz8f2.
Import Qz1c3 Qz3 Qz17c Qz32a Qz6ad Qzd52 Qz876 Qz18 Qze1 Qz81 Qz88f Qz3ab Qz330 Qzd53 Qz32b Qze3 Qz5 Qz1e Qzd51 Qz6ac Qz600 Qz890 Qz173 Qz8f Qz4f.
Import Qz1e53 Qz1e6f Qz15bf Qz1e8c Qz1e70 Qzd62 Qz1e68 Qz1783 Qz1785 Qz15bc Qz1843 Qz673 Qze97 Qz378.
Import Qz1e51 Qz10d5 Qzd54 Qz1ee6.

Import Qz1fe5.
Import Qz2d06.

Import Qz2d09.
Import Qz1de1 Qzd6a Qz158 Qzd64 Qz8c5 Qz6a5 Qz6a6 Qzd60 Qz184 Qzc08 Qzc09 Qzddd Qz159 Qz4a Qz6a8 Qzd4 Qz1 Qz54.
Import Qz2d0e Qz1003 Qzdbc Qz2d02.
Import Qz2d10 Qz2d0f.
Import Qz2d31 Qz1e5d.

Import Qz2d36 Qz2d76 Qz2d3f Qz2d34 Qz2d35.
Import Qz2d77 Qz2d79 Qz2d78.
Open Scope N_scope.


(* SetDelegationSiteRd with LogArr read from the floors4 scan: no delegation residual; bb51 consumes the shared warming package. *)
Theorem set_delegation_of_rd2 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
invoke_helper_named_s6(strlit "set_delegation")start(lower+1).
Proof.
intros D start U P p s child msg bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Rp Prep Ts Act Fr K Lp Sc Recip en V E site args Here.
intros s1 body ls rt r t1 At P1 Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(AtP:reached Qz1e.entry_call start preparation p)by exact(reached_trans _ _ _ _ _ _ Rp(preparation_is_reached p)).
pose proof(path_mapped _ _ _ _ M AtP)as Mp.
pose proof(reached_trans _ _ _ _ _ _ AtP V)as Ren.
pose proof(path_mapped _ _ _ _ M Ren)as Men.
pose proof(path_mapped _ _ _ _ Men At)as Ms1.
assert(Fn:FLOOKUP guest_table(strlit "set_delegation")=Some([],(deleg_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & Args & Look & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms1)Fn Look)as Shape;subst body.
assert(Rcall:reached depth_prepare en deleg_body(set_locals ls(dec_clock s1))).
{ eapply reached_child;[exact At|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];eauto using called_run,bound_run. }
set(call:=set_locals ls(dec_clock s1))in *.
assert(Same:memory_globals call=memory_globals p)by exact(eq_trans(delegation_reached_memory en call(proj1 Men)Rcall)E).
pose proof(path_mapped _ _ _ _ Men Rcall)as Mc.
assert(DomC:memaddrs call=memaddrs p)by(rewrite(proj2 Mc),(proj2 Mp);reflexivity).
assert(BeC:be call=be p)by(rewrite(reached_be _ _ _ _(reached_trans _ _ _ _ _ _ Ren Rcall)),(reached_be _ _ _ _ AtP);reflexivity).
destruct Sc as(bs & pl & rows & n & bo & arr & tx & log & buf & ws & dir & floor & packet & stop & fence & first & owns & S & Ix & B88 & Pk & Cover & Opk & BsA & ArrF & Jp & StP & RdP & JbP).
assert(Own:owns fence(w2n first-w2n fence))by exact(Cover fence(w2n first-w2n fence)(or_intror(conj eq_refl eq_refl))).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
pose proof(registered_scan_same_data p call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns Mp(f_equal fst Same)(f_equal snd Same)DomC BeC Own(conj S Ix))as ScanC.
assert(ActC:FLOOKUP(globals call)(strlit "ev")=Some(ValWord child))by(rewrite(f_equal snd Same:globals call=globals p);exact Act).
assert(Rd:eval call authorization_msg=Some(ValWord msg)).
{ apply(frame_slot_read call child 112 msg ActC(scalar_frame_access call child 112 Mc Fr ltac:(lia)eq_refl)).
unfold gas_cell;rewrite(f_equal fst Same:memory call=memory p);exact K. }
pose proof(evaluate_clock _ _ _ _ Prep)as Tps.
assert(RecC:ordinary_recipient_cells call msg bs).
{ destruct(Recip bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)fence first owns S)as(ptr & L & Hh & A & B).
exists ptr;unfold gas_cell in *;rewrite(f_equal fst Same:memory call=memory p);auto. }
assert(Kind:exists raised ret,r=preparation_outcome raised ret).
{ destruct r as[[| | | |v|tag v|event]|];try contradiction;[exists false,v;reflexivity|cbn[finish_or_error]in Flow;subst tag;exists true,v;reflexivity]. }
destruct Kind as(raised & ret & ->).
destruct(authorization_loop_cut call t1 raised ret bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns
Mc ScanC Own Rd RecC Run)as(written & second & stop2 & head & last & te & ben & auths & count & r2 & CutBody).
pose proof CutBody as(H & Base & Order & St & New & Sg & Fg & Site & Ev & Good & Clock & End & _ & _ & _ & _ & Wh & Sh & _).
assert(Pcall:prep_links call bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child).
{ apply(prep_links_move s1 call _ _ _ _ _ _ _ _ _ _ _ _ _ Fr eq_refl eq_refl eq_refl(fun a _ _=>eq_refl)P1). }
pose proof St as(hh & aa & Hh & Alh & Limh & _).
pose proof(prep_links_written call head bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child written hh Pcall Fg H Hh Alh Limh Fr)as Phead.
assert(T1:clock s<=clock t1)by exact(reached_subrun_clock _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ V Rcall)Prep Run).
assert(Rhead:reached Qz1e.entry_call start authorizations_loop head)by exact(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Ren Rcall)Site).
destruct(authorization_catalog_at_loop_head call head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first written stop2 owns
Mc(proj1 ScanC)(proj2 ScanC)B88 H Fg(proj1 New)(proj1(proj2 New))(proj2(proj1(proj2(proj2 New)))))as(Directory & _ & Lookup & IndexCover).
pose proof(authorization_layout_initial written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns head stop2 Base
(authorization_tables_initial head written second stop2 Base Order St New)(proj1 New)Directory Lookup IndexCover)as InitialLayout.
set(watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w).
assert(Outside:forall a,watch a ->w2n a+8<=w2n written \/w2n heap_limit<=w2n a).
{ pose proof(proj1 Pcall)as(hpR & _ & _ & _ & HR & _ & _ & _ & _ & _ & MsgR & TopR & _).
assert(Ew:hpR=written)by(pose proof H as Hc;unfold heap_ptr_at in HR,Hc;rewrite HR in Hc;injection Hc as ->;reflexivity);subst hpR.
pose proof(proj1 Fr)as Lw;change(w2n heap_limit<=w2n child)in Lw;pose proof(proj1(proj2 Fr))as Up;change(w2n child+280<=2965299200)in Up.
intros a[->|[->|[->|[->| ->]]]].
1-3:right;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
all:left;rewrite frame_slot_offset by(pose proof(w2n_lt written);lia);lia. }
destruct(deleg_attempt_floors input ctxt s0 k call D(reached_trans _ _ _ _ _ _ Ren Rcall))as(st & bsF & wsF & Vst & FromSt & Room & Sp & Keys).
assert(Pre:owns(n2w 88)(w2n bs+80-88))by exact(Cover _ _(message_prefix_region bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)).
assert(BsW:w2n bs<=w2n written).
{ pose proof(proj1(proj1 ScanC))as(hw & _ & _ & _ & Hw & _ & _ & W1 & W2 & W3 & W4 & W5 & _).
pose proof(warm_heap_unique _ hw written Hw H)as Ew;subst hw;lia. }
assert(Jcall:FLOOKUP(globals call)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal snd Same:globals call=globals p);exact Jp).
assert(Scall:storage_before call tx fence).
{ apply(carried_storage_before p call tx fence StP DomC);[rewrite(f_equal snd Same:globals call=globals p);reflexivity|intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst Same))]. }
pose proof JbP as LogArr.
pose proof(proj1(proj1 ScanC))as(hc9 & os9 & fs9 & wr9 & Hc9 & Alc9 & Limc9 & BsTx9 & TxF9 & FM9 & MF9 & FH9 & Gbs9 & Gts9 & _ & _ & _ & _ & _ & Bounds9).
destruct(tail_transaction_floor input ctxt s0 k st deleg_body call bs tx D Vst FromSt Gbs9 Gts9 BsTx9)as(log0 & KL9 & LT9 & Jst9).
assert(KeepJ:forall key p0 u0,fixed_journal_global key ->reached initialized_attempt_tail st p0 u0 ->FLOOKUP(globals u0)key=FLOOKUP(globals st)key).
{ intros key0 p0 u0[Stable All]R0;exact(proj2(reached_keeps_key _ _ All _ _ _ _(path_code _ _(proj1 M)_ _ Vst)Stable R0)). }
destruct journal_globals_fixed as(JournalK & CapacityK).
pose proof(KeepJ _ _ _ JournalK FromSt)as Kc9;rewrite Jcall,Jst9 in Kc9;injection Kc9 as E09;subst log0.
assert(BsH9:w2n bs<=w2n heap_limit)by lia.
pose proof(block_key_above_record bs BsH9)as KLo.
destruct(initialized_tail_journal start st M(declaration_base _ _ _ D)Vst)as(buf09 & actual9 & stop09 & (Gj9 & _ & Cap9 & _) & _).
assert(JNames:forall hs,lreach authorizations_loop head valid_authority_body hs ->forall p0 u,reached valid_authority_body hs p0 u ->creation_journal_names u log).
{ intros hs LexH p0 u R0.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ FromSt Site)(lreach_reached _ _ _ _ LexH))R0)as Full.
unfold creation_journal_names;rewrite(KeepJ _ _ _ JournalK Full),(KeepJ _ _ _ CapacityK Full);repeat split;auto. }
pose proof(warm_heap_unique _ hc9 written Hc9 H)as Ehc9;subst hc9.
assert(OwnKb:owns(block_key_address bs)64).
{ apply Cover;unfold message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions,journal_output_regions,request_output_regions,system_key_region;left;left;right;right;right;left;left;left;split;reflexivity. }
assert(OwnLog:owns log journal_bytes).
{ apply Cover;unfold message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions,journal_output_regions,request_output_regions,system_key_region;left;left;right;right;right;left;right;split;reflexivity. }
destruct(Bounds9 _ _ OwnKb)as(_ & _ & KW).
destruct(Bounds9 _ _ OwnLog)as(_ & _ & JWl).
assert(KHi:w2n(block_key_address bs)+64<=w2n tx)by lia.
assert(KeyArr:w2n(block_key_address bs)+64<=w2n arr+128)by lia.
assert(JLo:w2n bs+80<=w2n log)by lia.
pose proof LT9 as JHi;pose proof LogArr as JArr.
assert(Lay:opened_child_layout p child).
{ destruct(preparation_returned_open start p(proj1 M)AtP)as(o0 & ls0 & rt0 & child0 & t0 & m0 & Ro & Enter0 & Run0 & Ep & _).
pose proof(evaluate_clock _ _ _ _ Prep)as Cp;change(clock s<=clock p)in Cp.
rewrite Ep in Cp;change(clock s<=clock t0)in Cp.
destruct(opened_root_layout input ctxt s0 k o0 ls0 rt0 t0 child0 lower D U P Ro Enter0 Run0 ltac:(lia))as(_ & Lay0).
pose proof Lay0 as(_ & Ev0 & _).
pose proof Act as Act0;unfold active_child in Act0;rewrite Ep in Act0;change(FLOOKUP(globals t0)(strlit "ev")=Some(ValWord child))in Act0.
rewrite Ev0 in Act0;injection Act0 as E0;subst child0;rewrite Ep;exact Lay0. }
destruct(initialized_block_nibble input ctxt s0 k st D Vst)as(bs0 & nib & Gb & Gn & RoomN).
pose proof(path_mapped _ _ _ _ M Vst)as Mst.
assert(Bs0:bs0=bsF).
{ pose proof(proj1(Keys initialized_attempt_tail st ltac:(constructor)))as Kb;rewrite Gb in Kb;injection Kb as E0;exact E0. }
subst bs0.
assert(Stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true)by(vm_compute;reflexivity).
assert(NibK:forall p0 u,reached initialized_attempt_tail st p0 u ->FLOOKUP(globals u)nibble_key=Some(ValWord nib)).
{ intros p0 u R0;rewrite(proj2(reached_keeps_key _ _(proj1 nibble_key_checked)_ _ _ _(proj1 Mst)Stable R0));exact Gn. }
assert(BsH:w2n bsF<=w2n heap_limit).
{ pose proof(proj1(Keys _ _(reached_trans _ _ _ _ _ _ FromSt Site)))as Kh.
pose proof(proj1(proj1 Sg))as(hq & os0 & fs0 & ws0 & Hq & Alq & Limq & BsTx & TxF & FM & MF & FH & Gbs & _).
rewrite Gbs in Kh;injection Kh as Eb;rewrite<-Eb;lia. }
pose proof(path_mapped _ _ _ _ M Rhead)as Mh.
set(J:=fun u:state 64 HostMemory.HostMemory=>(authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u(fun _ _=>False) /\
(registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\index_message_separation u msg) /\
authorization_tables u written second /\forall a,watch a ->memory u a=memory head a) /\
prep_links u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child /\storage_before u tx fence /\tx_rows_ready u tx).
assert(SameJ:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->J x ->J y).
{ intros x y Mx Eq Dm Bm Jx.
assert(Eo:(fun(b:word 64)(len:N)=>owns b len \/False)=owns).
{ apply functional_extensionality_dep;intro b;apply functional_extensionality_dep;intro len;apply propositional_extensionality;tauto. }
assert(Rx:runtime_tables_owning x bs tx msg fence first(fun b len=>owns b len \/(fun(_:word 64)(_:N)=>False)b len)).
{ cbv beta;rewrite Eo;exact(proj1(proj1(proj1(proj2(proj1 Jx))))). }
exact(proj1(@joint_same_data_rd _(fun _ _=>False)head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns(fun _ _=>False)
bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mx Pre ltac:(lia)Eq Dm Bm(conj Jx Rx))). }
assert(ActAll:forall q u,reached authorizations_loop head q u ->active_child u child).
{ intros q u Rq;pose proof(proj2(reached_keeps_key _ _(proj1 active_writer_table)_ call _ _(proj1 Mc)delegation_keeps_active(reached_trans _ _ _ _ _ _ Site Rq)))as G0.
unfold active_child;rewrite G0;exact ActC. }
assert(Shead:storage_before head tx fence).
{ apply(carried_storage_before call head tx fence Scall(proj1(proj2 Fg))).
- pose proof(proj1(proj1 Sg))as(hH & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & GtsH & _);rewrite GtsH,Gts9;reflexivity.
- intros cS LoS HiS;apply(proj2(proj2(proj2(proj2 Fg))));left;lia. }
assert(Rcall2:tx_rows_ready call tx)by exact(tx_rows_ready_same p call tx RdP(f_equal fst Same)(f_equal snd Same)DomC BeC).
assert(Rhead2:tx_rows_ready head tx).
{ pose proof Fg as(_ & DomH & BeH & (hp0 & top0 & Hp0 & Ht0 & Le0) & KeepH).
pose proof(warm_heap_unique _ hp0 written Hp0 H)as E0;subst hp0.
apply(tx_rows_ready_low call head tx written top0 Rcall2 H Ht0 Le0 DomH BeH ltac:(lia)).
intros a Ha;apply KeepH;left;exact Ha. }
assert(Jhead:J head).
{ exact(conj(conj InitialLayout(conj Sg(conj(authorization_tables_initial head written second stop2 Base Order St New)(fun _ _=>eq_refl))))(conj Phead(conj Shead Rhead2))). }
pose proof St as(hh0 & aa0 & Hh0 & Alh0 & Limh0 & _).
assert(SubA:forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len).
{ intros b len[A|(-> & ->)];[exact(Cover b len A)|exact Opk]. }
assert(Jlast:J last).
{ refine(run_authorization_site head last r2 J(lower+1)Mh Ev Good ltac:(lia)SameJ _ Jhead).
intros s2 o2 t2 Lex2 Run2 Flow2 Cut2 Js2.
exact(selection_site_joint_rd input ctxt s0 k head en p call child written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF wsF nib log hh0(lower+1)
D Rhead Vst(reached_trans _ _ _ _ _ _ FromSt Site)Ren E Lay(reached_trans _ _ _ _ _ _ Rcall Site)(proj1 Mc)Site U P Room RoomN Sp BsH
(fun p0 u0 R0=>conj(proj1(Keys p0 u0 R0))(conj(proj2(Keys p0 u0 R0))(NibK p0 u0 R0)))ActAll SubA Fr BsO TxO Own Pre BsA ArrF BsW ltac:(lia)
OwnKb KLo KHi KeyArr KW OwnLog JLo JHi JArr JWl JNames Wh Sh ltac:(intros Ews;rewrite Ews in Order;lia)ltac:(lia)Hh0 ltac:(lia)Outside
s2 o2 t2 Lex2 Run2 Flow2 Cut2 Js2). }
destruct Jlast as(_ & Plast & _).
exact(prep_links_move last t1 _ _ _ _ _ _ _ _ _ _ _ _ _ Fr(f_equal(@globals _ _)End)(f_equal(@memaddrs _ _)End)(f_equal(@be _ _)End)
(fun a _ _=>f_equal(fun m=>m a)(f_equal(@memory _ _)End))Plast).
Qed.
End Qz2dfe.

Module Qz2dff.
Import Qz1e5d.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e08 Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.
Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.
Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz327.
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Import Qz1dea Qz1df4 Qz1ddf Qz4f5 Qzc7c Qz1454 Qz1010 Qz121e Qz64f Qz64e Qz105f Qzef Qz1c3.
Import Qz1df5 Qz784.
Import Qz1df6 Qz1099.
Import Qz1df9 Qzfda Qz876 Qz32a Qz1197 Qz1652.
Import Qz2d7a Qz2d8e Qz2d90 Qz1de1 Qz17c Qzd54 Qz6ad Qz161d Qz1de4.
Import Qz2d91 Qz2d92.
Import Qz2d93 Qz164a Qz1626 Qz1750 Qz1638 Qzd59 Qzcb8 Qz1656.
Import Qz1e07 Qz19d2 Qz1dd6 Qz1dd7 Qz1744.
Import Qz1dfa Qz1def Qz15e6 Qz2d94.
Import Qz1e06.
Import Qz1621 Qz19d1 Qz1fe3 Qz1051 Qzd52.
Import Qz2d95 Qz1767 Qz2d96.
Import Qz2d97 Qzdbd.
Import Qz2d99 Qz1fe2 Qzf0d.
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz4a Qz184 Qz8d7 Qz378.

Import Qz2d86 Qz2316 Qz1631 Qzd2a Qz11e5 Qzcca Qz2325.
Import Qzb04.
Import Qz1e Qz81 Qz5 Qz3 Qz1 Qz18 Qz2ac Qze3 Qz450 Qz23 Qz44a Qze1 Qz5d5 Qzc14 Qz31b Qz173 Qzcc3 Qz1c2 Qzd1d Qzd1b Qz8c7 Qz1393 Qz1611 Qz1613 Qzd50 Qzd4 Qz159 Qz4f Qz8f5 Qz318.
Import Qz383 Qz54 Qz1392 Qz1614 Qz109c.
Import Qz13a3 Qz1615 Qzd68 Qzd64 Qz8b7 Qz118b Qze0 Qz175 Qzf7 Qzd7f Qz679 Qz67 Qz174 Qze7 Qz382 Qz1c6 Qz8b8 Qz5ff.
Import Parameters.
Import Qz13a2 Qz8c7 Qz173 Qz8b8 Qz64 Qz1c6.
Import Qz13a3.
Import Qz2d91 Qz1626.

Import Qz1de9 Qz2da1 Qz2da2 Qz1dec.
Import Qz2dac Qz1def Qz2d83.
Import Qz2d9b Qz2d9a.
Import Qz1e07 Qz15e4 Qz118e Qzddb Qzd64 Qz8b7 Qz118b Qz44f Qz159 Qz5fa Qz1e Qz81 Qzf7 Qz382 Qz175 Qze3 Qz63 Qz31b Qz5d5 Qz107e Qz1 Qz5 Qz3 Qz18 Qz23 Qze1 Qz2ac.
Import Qz1051 Qz1e08.
Import Qz784 Qz19d2 Qz1e06 Qz4f.
Import Qz1e5d Qz1620 Qzd66 Qzd65.
Import Qzdbd Qzd4.
Import Qz1fe2.
Import Qz1fe3 Qz19d1.
Import Qz2dad Qz2dae Qz2daf.
Import Qz2db0 Qz1345.
Import Qz1615 Qz1393 Qzd57.
Import words.
Import asm.
Import Qz3 Qz5 Qz81 Qzc70 Qz1c2 Qz10 Qzc Qz55 Qzfda Qz318 Qz2ac Qz18 Qz63 Qz5f7 Qz5d5 Qz3ad Qz1c3 Qz4a Qz876 Qz173 Qze3 Qz1e.
Import alignment.
Import Qz1770 Qzc5c Qzc56 Qz8b8 Qz71f Qzf Qz31b Qz17c.
Import Qzc57 Qzc59 Qz3b8 Qz32b Qz383.
Import Qzfc Qz32a Qz281c Qz15eb Qz15ea Qz2e9 Qz175 Qz31e.
Import Qz1626 Qz13a3 Qz8c7 Qzf7 Qze0 Qz4a6 Qz173.

Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz4d Qz63 Qz385 Qzbb5 Qz69.
Import Qz3b8 Qz4f9.
Import Qzc5c Qzc56 Qzc59 Qz1392 Qze3 Qzf Qz32b Qz8b8 Qz54 Qz31b.
Import Qz1766 Qz164a Qz1615 Qz1614.
Import Qz2db1 Qz2db2 Qz281d.
Import Qz1df9 Qz2325.
Import Qz2d8a Qz2db3 Qz2d83.
Import Qz2dd1 Qz2d7a Qz32a Qz318 Qz1197 Qz876.
Import Qz2dd3 Qz2dd4.
Import Qz2dbf.
Import Qz2de2 Qz2de4 Qz2de1 Qz2de3 Qz2dd6 Qz2323 Qze7d Qze79 Qz19d2 Qz142c.
Import Qz1620 Qz1de3 Qz1621 Qz15e6.
Import Qz10e4.
Import Qz1de5 Qz2dce Qz2dcd Qz1656 Qzd68.
Import Qz2d90 Qz1de1 Qzfda Qz17c Qzd54 Qz6ad Qzce0 Qz2dbd.

Import Qz2dcf.
Import Qz173 Qz13a3 Qz1393 Qz8c7 Qz1c6 Qz8f Qz890 Qz5d5.
Import Qz2dd0 Qz2d9b Qz2d9a.


Import Qz1e06.
Import Qz2dd5 Qz1768 Qz2dc0 Qz2dcc Qz174a Qzc57 Qz383 Qz1c2 Qz231e Qz2dd2.
Import Qz176e Qz2de7 Qz2de9 Qz2de8 Qz1652.
Import Qz1dc1 Qz1d27 Qz2dea.
Import Qz1fe3.
Import Qz2df0 Qz2df2.
Import Qz2d96 Qz1767 Qz176f Qz2df7.
Import Qz2d97.
Import Qz2df8 Qz2de6 Qz2df9 Qz2de5.
Import Qz2dfa Qz2dfb.
Open Scope N_scope.
Local Opaque guestAst guest_table.

(* guarded_invocation_site with the environment seeds discharged. *)
Theorem guarded_invocation_site_closed input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:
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
forall sc,reached Qz1e.entry_call start invoke_message sc ->lower<=clock sc ->
warmed_catalog_range start sc bo arr pl rows n bs ws bo /\
(forall log,FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log) ->w2n log+journal_bytes<=w2n arr+128) /\
(forall msg,has_word sc(strlit "m")msg ->warm_link_at sc msg 152 /\warm_link_at sc msg 160).
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Sponge BsBo Code Init Body Spans Warm.
apply(guarded_invocation_site input ctxt s0 k b first lower bs pl rows n bo arr ws D U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Init Body Warm).
intros pre mid e Rpre _ Fresh Path Time.
exact(guarded_environment_seeds input ctxt s0 k first lower bs pl rows n bo arr ws D U P Init
(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia) Gu)Spans Mf Seed Low Sponge BsBo BoArr Code pre mid e Rpre Fresh Path Time).
Qed.
End Qz2dff.
