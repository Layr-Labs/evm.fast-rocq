From Candidate Require Import ProofBatch0021 ProofBatch0074 ProofBatch0069 ProofBatch0000 ProofBatch0034 ProofBatch0038 ProofBatch0001 ProofBatch0024 ProofBatch0053 ProofBatch0014 ProofBatch0073 ProofBatch0076 ProofBatch0117 ProofBatch0075 ProofBatch0042 ProofBatch0005 ProofBatch0015 ProofBatch0043 ProofBatch0095 ProofBatch0047 ProofBatch0078 ProofBatch0046 ProofBatch0087 ProofBatch0023 ProofBatch0058 ProofBatch0055 ProofBatch0070 ProofBatch0004 ProofBatch0013 ProofBatch0054 ProofBatch0016 ProofBatch0025 ProofBatch0026 ProofBatch0067 ProofBatch0068 ProofBatch0051 ProofBatch0044 ProofBatch0009 ProofBatch0030 ProofBatch0059 ProofBatch0018 ProofBatch0066 ProofBatch0050 ProofBatch0037 ProofBatch0072 ProofBatch0060 ProofBatch0052 ProofBatch0049 ProofBatch0064 ProofBatch0022 ProofBatch0006 ProofBatch0056 ProofBatch0045 ProofBatch0091 ProofBatch0057 ProofBatch0080 ProofBatch0007 ProofBatch0003 ProofBatch0040 ProofBatch0106 ProofBatch0036 ProofBatch0063 ProofBatch0061 ProofBatch0065 ProofBatch0027 ProofBatch0077 ProofBatch0081 ProofBatch0029 ProofBatch0012 ProofBatch0089 ProofBatch0083 ProofBatch0082 ProofBatch0088 ProofBatch0084 ProofBatch0062 ProofBatch0035 ProofBatch0019 ProofBatch0011 ProofBatch0041 ProofBatch0090 ProofBatch0008 ProofBatch0033 ProofBatch0028 ProofBatch0017 ProofBatch0020 ProofBatch0010 ProofBatch0031 ProofBatch0032 ProofBatch0092 ProofBatch0071 ProofBatch0039 ProofBatch0048 ProofBatch0085 ProofBatch0079 ProofBatch0086 ProofBatch0116 ProofBatch0101 ProofBatch0103 ProofBatch0111 ProofBatch0102 ProofBatch0110 ProofBatch0093 ProofBatch0112 ProofBatch0115 ProofBatch0098 ProofBatch0094.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.Guest Require Ast GasLimit HostMemory.
From InitE.InitE Require SourceSemantics Parameters SubmissionModel NatE Challenge Observations SourceAllocation.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.list.src.list Require extra.
From Stdlib Require List Relations ZArith.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list rich_list.
From InitE.Baseline Require Submission.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.

Module Qz2d80.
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
Import Qz2be Qz17f3 Qz1564 Qzb Qz45f Qz5f6 Qz45e Qz26 Qz30c Qzd6c Qz1d1 Qz1e Qz174d Qz18a1 Qz2d14 Qz2d0d Qz1887 Qz1830 Qz18a4 Qz188a Qz1578 Qz7ca Qz1d0 Qza0 Qz2d3d Qz1e3 Qz819 Qz2226 Qz15 Qza01 Qz1e2.
Open Scope N_scope.
Import Qzf.
Local Opaque evaluate guest_table guestAst.

Theorem price_environment_gap_regions input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf c dir floor key storage (reg:word 64->N->Prop):
let small:=sender_regions(high_account_regions bs pl rows n bo arr ts log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start output_init out ->reached output_init out admission_binding p ->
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
End Qz2d80.

Module Qz2d81.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz19ba Qz2d7d Qz2d7f Qz2d80 Qz2d6e Qz19c3 Qz222b Qz19c0 Qz1864 Qz1db Qz2225 Qz1830 Qz2d5a Qz2d4a Qz2d5f Qz1887 Qz19bb Qz9ab Qz2d04 Qz1d0 Qz1dd Qz15 Qzb Qzf Qzd Qz1e33 Qz1e Qz2ef Qz1e3 Qz26 Qz45f Qz5f6 Qz1837 Qz1d1 Qz17f3 Qzff3 Qza01 Qze0e Qz819 Qz1580 Qz5f5 Qzff8 Qz2228 Qz30f Qz9b Qz1a0 Qz157b Qz1e2 Qz7ca Qz45e Qzd9f Qz208 Qz2224 Qz2d7c Qzd02 Qzd6c Qzd7f.
Import Qz30c Qz19a3 Qz222a Qz33f Qz9b0 Qz2be Qz342 Qz1890.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Example price_before_environment: first_before(binding_name "price")environment_mark(transaction_after_fresh false)=Some admission_binding.
Proof. vm_compute;reflexivity. Qed.

Import Qz2d20 Qz1839 Qza12 Qz174d Qz145a Qz1866.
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
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.
Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz33f.
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14.
Import extra.
Import Qz1895 Qz189f Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6 Qz2be.
Import Qz18a0 Qz5f6.
Import Qz18a1 Qz1485.

Import Qz2d14 Qz2d3d Qz2d5a Qz2d0d.
Import Qz2d5b Qz18b1 Qzc7.
Import Qz2d5d Qz2d5e Qz2d56 Qz221f Qz2d5c.
Import Qz2d5f Qz2d49.
Import Qz2d6c Qz2d6e Qz2d6b Qz2d6d Qz2d60 Qz2224 Qzef9 Qz958 Qz186a Qz15cb.
Import Qz1839 Qz188c Qz183a Qz1830.
Import Qz145a.
Import Qz1890 Qz2d58 Qz2d57 Qz19ba Qz1865 Qz19a3 Qzc8f.
Import Qzd14 Qz2d4a Qz2d47.
Import Qz1e33.
Import Qz2d59.
Import Qz18a4 Qzff3 Qz9b0 Qz342 Qz157f Qz1862.
Import Qz2d04 Qz2d18 Qz2d1a Qz188a Qz257 Qzd6e Qz9af Qz1837 Qz188f Qz1756.
Import Qz2d10 Qz2217 Qz1847 Qzd44 Qz1580 Qzd02 Qz2226.
Import Qzb4d.
Import Qz15 Qz1d0 Qzf Qzd Qzb Qz1e Qz2ef Qz1e3 Qz45f Qz26 Qz459 Qz1dd Qz7ca Qz953 Qz30c Qz1e2 Qzcfb Qz208 Qzd37 Qzd35 Qz9ab Qz150d Qz1752 Qz1753 Qzd6a Qz12c Qz1a0 Qz9b Qza16 Qz248.
Import Qz3ce Qza0 Qz150c Qz1754 Qz1488.
Import Qz157b Qz1755 Qzd83 Qzd7f Qzd77 Qz1564 Qz1d1 Qz250 Qz1db Qzdaa Qz822 Qzb0 Qz24f Qz1d5 Qz348 Qz2c1 Qza14 Qz7b0.
Import Parameters.
Import Qz157a Qz1564 Qzd7f Qzd77 Qz15 Qzf Qzd Qz1d0 Qz1dd Qz1e Qz2ef Qz1e3 Qza14 Qzb1 Qz1a0.

Import Qz2d1b Qz1756.
Import Qz1e2 Qz157b Qz150d Qz9ab Qz2c1 Qzc7 Qz9c9 Qz7ca.
Import Qz2d5a Qz2d25 Qz2d24 Qz1e33.
Import Qz2d5f Qz2d6f.
Import Qz2d70.
Open Scope N_scope.
Local Opaque guestAst guest_table.

(* Creation tag and count at the message without the current transaction's return. *)
Theorem guarded_creation_environment_tag_reach input ctxt s0 k first en m e lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=guarded_transaction_state first bo arr pl rows n bs ws in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
(forall init,reached Qz15.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init) ->
(forall u v r,reached Qz15.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached Qz15.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
reached Qz15.entry_call start tx_body en ->
evaluate(Qz9ab.fresh_tx_call,en)=(None,m) ->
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
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
(forall init,reached Qz15.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init) ->
(forall u v r,reached Qz15.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached Qz15.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
reached Qz15.entry_call start tx_body en ->
evaluate(Qz9ab.fresh_tx_call,en)=(None,m) ->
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
assert(Rm:reached Qz15.entry_call start(transaction_after_fresh false)m)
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
pose proof(proj1(reached_good_locals size_good guest_sizes_good Qz15.entry_call start environment_allocation e (proj1 M) eq_refl Gs Re))as Ge.
exists te;split;[exact Hp|split;[lia|]].
apply(ordinary_environment_creation_count start e a lower tx te M B U P Ge (initialized_store_locals input ctxt s0 k D) Re Way Ta Tx Hp Floor ltac:(lia) Different).
intros u array Ou H;destruct(split_caller_path _ _ _ _ _ _ _ Way (proj1 lr_checks))as(u' & First & Rest).
pose proof(caller_path_deterministic _ _ u' u _ _ First Ou)as ->.
assert(Tu:lower<=clock u)by(pose proof(path_clock_bound _ _ _ _(cut_path_reaches _ _ _ _ _ Rest));lia).
destruct(allocation_listed_rows start en e u lower tx top array M B U P Input At ltac:(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia) Named Htop Re Tx (proj1 Keys) Band Words Ou Tu H)
as(_ & _ & naddr & Naddr & Size & _);exists naddr;auto.
Qed.
End Qz2d82.

Module Qz2d83.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.

Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz33f.
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14.
Import extra.
Import Qz1895 Qz189f Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6 Qz2c1 Qz2be.
Import Qz18a0 Qz5f6 Qz1d5.
Import Qz18a1 Qz1485.
Import Qz18a4 Qzff3 Qz9b0 Qz342 Qz248 Qz157f Qz150d Qz1db.
Import Qz2d04 Qz2d18 Qz2d1a Qz188a Qz257 Qzd6e Qz9af Qz9ab Qz157b Qz1837 Qz188f Qz1755.
Import Qz2d1b Qz2d1c Qz1580 Qzd02.
Import Qz2d1d Qz1757 Qz1756 Qz348 Qz250 Qz19a8 Qz184e Qzd73 Qzcfb Qzcf0 Qz1865.
Import Qz18b2 Qz186a Qz187d Qz187e Qz1874.
Import Qz18a5 Qz189a Qz1830 Qzb4d Qz2d1e.
Import Qz18b1.
Import Qz2d5f Qz19ba Qz2d4a Qz2d56 Qz19a3 Qzc8f Qz3ce Qz208 Qz221f Qz2d5c.

Import Qz19bf Qz2d71 Qz2d73 Qz2d72 Qz1862.
Import Qz1e33 Qz18cf Qz2d74.
Import Qz2005.
Import Qz2d7a Qz2d7c.
Import Qz2d20 Qz1866 Qz19c0 Qz2d81.
Import Qz2d21.
Definition ordinary_environment_at_message {F}(start site:state 64 F)bo arr pl rows n bs c:=
warmed_catalog_range start site bo arr pl rows n bs c(block_key_address bs) /\beneficiary_position site bs bo.
End Qz2d83.

Module Qz2d84.
Import Qz18c4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e3a Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.
Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz33f.
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14.
Import extra.
Import Qz1895 Qz189f Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6 Qz2be.
Import Qz18a0 Qz5f6.
Import Qz18a1 Qz1485.
Import Qz18a4 Qzff3 Qz9b0 Qz342 Qz157f Qz1862.
Import Qz2d04 Qz2d18 Qz2d1a Qz188a Qz257 Qzd6e Qz9af Qz1837 Qz188f.
Import Qz2d1b Qz2d1c.
Import Qz2d1d Qz1757 Qz1756 Qz19a8 Qz184e Qzd73 Qzcf0 Qz1865.
Import Qz18b2 Qz186a Qz187d Qz187e Qz1874.
Import Qz18a5 Qz189a Qz1830 Qz2d1e.
Import Qz18b1.
Import Qz183a Qz1869 Qz2005 Qz13fa Qzd6c.
Import Qz2d1f Qz1866 Qz2d20.
Import Qz2d21 Qzdde.
Import Qz2d23 Qz2004 Qzf20.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qz96 Qz1bd Qz9cc Qz3c6.

Import Qz2d10 Qz2217 Qz1847 Qzd44 Qz1580 Qzd02 Qz2226.
Import Qzb4d.
Import Qz15 Qz1d0 Qzf Qzd Qzb Qz1e Qz2ef Qz1e3 Qz45f Qz26 Qz459 Qz1dd Qz7ca Qz953 Qz30c Qz1e2 Qzcfb Qz208 Qzd37 Qzd35 Qz9ab Qz150d Qz1752 Qz1753 Qzd6a Qz12c Qz1a0 Qz9b Qza16 Qz248.
Import Qz3ce Qza0 Qz150c Qz1754 Qz1488.
Import Qz157b Qz1755 Qzd83 Qzd7f Qzd77 Qz1564 Qz1d1 Qz250 Qz1db Qzdaa Qz822 Qzb0 Qz24f Qz1d5 Qz348 Qz2c1 Qza14 Qz7b0.
Import Parameters.
Import Qz157a Qz9ab Qz1e2 Qza14 Qzb1 Qz2c1.
Import Qz157b.
Import Qz2d1b Qz1756.

Import Qz1894 Qz2d2b Qz2d2c Qz1897.
Import Qz2d36 Qz189a Qz2d0d.
Import Qz2d25 Qz2d24.
Import Qz18b2 Qz182e Qz1567 Qzdfc Qzd7f Qzd77 Qz1564 Qz45e Qz1a0 Qz7ce Qz15 Qz1d0 Qz1db Qz348 Qz250 Qz1e3 Qzaf Qz30c Qz7ca Qz13fc Qzb Qzf Qzd Qz1e Qz26 Qz1dd Qz2ef.
Import Qz13fa Qz1e3a.
Import Qz5f6 Qz186a Qz18b1 Qz9b.
Import Qz18c4 Qz1839 Qzd8c Qzd80.
Import Qzdde Qz12c.
Import Qz2004.
Import Qz2005 Qz1869.
Import Qz2d37 Qz2d38 Qz2d39.
Import Qz2d3a Qz1ae9.
Import Qz1755 Qz150d Qzd71.
Import words.
Import asm.
Import Qzd Qzf Qz1d0 Qzca8 Qz208 Qzeb Qz6f Qza1 Qzff3 Qz248 Qz2ef Qz1e Qzaf Qz7cd Qz7ca Qz5d5 Qz2be Qz96 Qz9b0 Qz1e2 Qz1e3 Qz15.
Import alignment.
Import Qz19c1 Qzc94 Qzc8e Qza14 Qz6c5 Qz70 Qz30c Qz257.
Import Qzc8f Qzc91 Qz351 Qz34e Qz3ce.
Import Qz24e Qz342 Qz2790 Qz1833 Qz1832 Qz2e3 Qz250 Qz30f.
Import Qz1756 Qz157b Qz9ab Qz1db Qz1d1 Qz4b6 Qz1e2.

Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Import Qz208 Qz3ce Qz351 Qz509.
Import Qzc8f Qzc94 Qzc8e Qzc91 Qz150c Qz1e3 Qz70 Qz34e Qza14 Qza0 Qz30c.
Import Qz7ca Qz1812 Qz1865 Qz1757 Qz1755 Qz1866 Qz1754 Qz150d.
Import Qz2d3b Qz2d3c Qz2791 Qz19ba Qz2d25.
Open Scope N_scope.

(* Shared producer at an arbitrary reached invoke_message site: the warming catalog (protected=bo), the journal bound
   and the warm links, all for the guard's (bo,arr). *)
Theorem guarded_invocation_site input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=transaction_request_invariant bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory) in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start beacon_call_site b ->lower<=clock b ->has_word b(strlit "pl")pl ->
mapped first ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->receipt_catalog_seed start first bs pl rows n bo arr ->
encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr ->
(forall init,reached Qz15.entry_call start(Seq tx_loop tx_loop_tail)init ->guarded_transaction_state first bo arr pl rows n bs ws init) ->
(forall u v rv,reached Qz15.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guarded_transaction_state first bo arr pl rows n bs ws u ->guarded_transaction_state first bo arr pl rows n bs ws v) ->
(forall pre mid e a mv,reached Qz15.entry_call start tx_body pre ->inv pre ->evaluate(Qz9ab.fresh_tx_call,pre)=(None,mid) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->lower<=clock e ->
caller_path mark_msg msg_node a environment_allocation e ->caller_path mark_msg msg_node a(transaction_after_fresh false)mid ->
lower<=clock a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->warming_anchor_inputs a /\environment_recipient_seed e) ->
(forall pre mid e,reached Qz15.entry_call start tx_body pre ->inv pre ->evaluate(Qz9ab.fresh_tx_call,pre)=(None,mid) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->lower<=clock e ->
environment_protects_interval e bs pl rows n bo arr bo /\environment_recipient_seed e /\environment_input_recipient e bs /\creation_count_source e lower) ->
forall sc,reached Qz15.entry_call start invoke_message sc ->lower<=clock sc ->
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
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.
Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz33f.
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14.
Import extra.
Import Qz1895 Qz189f Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6 Qz2be.
Import Qz18a0 Qz5f6.
Import Qz18a1 Qz1485.

Import Qz2d14 Qz2d3d Qz2d5a Qz2d0d.
Import Qz2d5b Qz18b1 Qzc7.
Import Qz2d5d Qz2d5e Qz2d56 Qz221f Qz2d5c.
Import Qz2d5f Qz2d49.
Import Qz2d6c Qz2d6e Qz2d6b Qz2d6d Qz2d60 Qz2224 Qzef9 Qz958 Qz186a Qz15cb.
Import Qz1839 Qz188c Qz183a Qz1830.
Import Qz145a.
Import Qz1890 Qz2d58 Qz2d57 Qz19ba Qz1865 Qz19a3 Qzc8f.
Import Qzd14 Qz2d4a Qz2d47.
Import Qz1e33.
Import Qz2d59.
Import Qz18a4 Qzff3 Qz9b0 Qz342 Qz157f Qz1862.
Import Qz2d04 Qz2d18 Qz2d1a Qz188a Qz257 Qzd6e Qz9af Qz1837 Qz188f Qz1756.
Import Qz2d10 Qz2217 Qz1847 Qzd44 Qz1580 Qzd02 Qz2226.
Import Qzb4d.
Import Qz15 Qz1d0 Qzf Qzd Qzb Qz1e Qz2ef Qz1e3 Qz45f Qz26 Qz459 Qz1dd Qz7ca Qz953 Qz30c Qz1e2 Qzcfb Qz208 Qzd37 Qzd35 Qz9ab Qz150d Qz1752 Qz1753 Qzd6a Qz12c Qz1a0 Qz9b Qza16 Qz248.
Import Qz3ce Qza0 Qz150c Qz1754 Qz1488.
Import Qz157b Qz1755 Qzd83 Qzd7f Qzd77 Qz1564 Qz1d1 Qz250 Qz1db Qzdaa Qz822 Qzb0 Qz24f Qz1d5 Qz348 Qz2c1 Qza14 Qz7b0.
Import Parameters.
Import Qz157a Qz1564 Qzd7f Qzd77 Qz15 Qzf Qzd Qz1d0 Qz1dd Qz1e Qz2ef Qz1e3 Qza14 Qzb1 Qz1a0.


Import Qz1e2 Qz157b Qz150d Qz9ab Qz2c1 Qzc7 Qz9c9 Qz7ca.
Import Qz2d5a Qz2d25 Qz2d24.


Import Qz2d1b Qz2d1c Qz1580 Qzd02.
Import Qz2d1d Qz1757 Qz1756 Qz348 Qz250 Qz19a8 Qz184e Qzd73 Qzcfb Qzcf0 Qz1865.
Import Qz18b2 Qz186a Qz187d Qz187e Qz1874.
Import Qz18a5 Qz189a Qz1830 Qzb4d Qz2d1e.
Import Qz18b1.
Import Qz2d5f Qz19ba Qz2d4a Qz2d56 Qz19a3 Qzc8f Qz3ce Qz208 Qz221f Qz2d5c.
Import Qz19bf Qz2d71 Qz2d73 Qz2d72 Qz1862.
Import Qz1e33 Qz18cf Qz2d74.
Import Qz2005.
Import Qz2d7a Qz2d7c.
Import Qz2d20 Qz1866 Qz19c0 Qz2d81.
Import Qz2d21.
Import Qz2d82 Qz2d70 Qz2d83 Qz2d6f.
Open Scope N_scope.
Local Opaque guestAst guest_table.

(* The environment seeds at every environment allocation of a guarded transaction, without its return. *)
Theorem guarded_environment_seeds input ctxt s0 k(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=guarded_transaction_state first bo arr pl rows n bs ws in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
(forall init,reached Qz15.entry_call start(Seq tx_loop tx_loop_tail)init ->guard init) ->
(forall u v r,reached Qz15.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached Qz15.entry_call start tx_iteration iter ->iteration_input_bounded iter /\iteration_descriptor_ceiling iter) ->
mapped first ->encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(block_key_address bs)+64<=w2n arr+128 ->
forall en m e,reached Qz15.entry_call start tx_body en ->
evaluate(Qz9ab.fresh_tx_call,en)=(None,m) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->lower<=clock e ->
environment_receipt_gap e bs pl rows n bo arr /\environment_recipient_seed e /\environment_input_recipient e bs /\creation_count_source e lower.
Proof.
intros D start guard U P Init Body Spans Mf Output Low Sponge Bo Arr Code en m e At Fresh Path Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
assert(Input:forall iter,lower<=clock iter ->reached Qz15.entry_call start tx_iteration iter ->iteration_input_bounded iter)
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
End Qz2d85.

Module Qz2d86.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15ac Qz150d Qzd71 Qzd5b Qz15 Qzcf9 Qzcf0 Qz1db Qzcfb Qz112f Qz9d1 Qz9d3 Qzd1a Qzd02 Qzd04 Qz9af Qz257 Qz1e Qz26 Qz1dd Qz1d0 Qzf Qzd Qz2ef Qza0 Qz1e3 Qzb Qz45f Qz7ca Qz45e Qza01 Qzd6c Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz114a Qz131b Qz1301 Qzebb.
Theorem timed_beacon_witness_catalog input ctxt s0 k b sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start beacon_call_site b ->reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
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
End Qz2d86.

Module Qz2d87.
Import Qza0.
Import Qz24e.
Import Qz1d1.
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
Import Qz50f Qz19bd Qz2227 Qz188d Qz50a Qz257 Qzc94 Qz10f8 Qz208 Qz351 Qz15 Qz1e Qzf Qzd Qz1d0 Qz30c Qz7ca Qz2ef Qzff3 Qz1e3 Qza1 Qz1db.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzcf9 Qzcfb Qzcfa Qz188e Qz1dd Qza2.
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
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->reached Qz15.entry_call start (Seq tx_loop tx_loop_tail)initial ->
lower<=clock initial ->off+8<=88 ->
exists b bret h hret,reached Qz15.entry_call start first_system_site b /\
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
End Qz2d87.

Module Qz2d88.
Import Qz12c.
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
Import Qzede Qz95c Qz2df Qz377 Qz45f Qz33e Qz2c4 Qz207 Qz206.
Import Qz13d3 Qz111c Qz70 Qzf58 Qz6de.
Import Qz13e8 Qz1230 Qz197c Qz1b33 Qz122f Qzf0e Qz7cd Qzaf Qz13c8 Qz869 Qz13d6 Qz5dd Qz3bb Qz340 Qzef0 Qz36b Qzec0 Qz34e Qz9d.
Import Qz1b34 Qz6f Qzeb Qzda1 Qzee5 Qz378 Qza1 Qzda3 Qzc7 Qz4af.
Import Qz786 Qz785 Qz487 Qz505 Qza2 Qz30c Qz489 Qz1930.
Import Qz1f77.
Import Qzb.
Import Qz1c64 Qz2d4 Qzf02 Qz9c Qz96 Qz483 Qz2d0 Qzd9f Qz1029 Qz95b Qz1e3 Qz97d Qz955 Qz18e.
Import Qz1c65 Qz1b97 Qz16d1 Qz78f Qz257 Qz37d Qz255 Qz125c.
Import Qz1b3b Qz341 Qz1e2 Qz1c63 Qz1ee3.
Import Qz362.
Import Qzf68.
Import Qz12c Qzd Qz2e6 Qz136 Qzc4 Qz1ba0 Qz7ca Qz375 Qz1c62 Qz1ee8 Qz1dd Qz1d0 Qza0 Qz312 Qz37b Qzf Qz15 Qz13c7 Qz95e Qz787 Qz1ee9.
Import Qz1eea Qz1b40 Qz1b3f Qz782 Qz791 Qz3ba Qz4f8 Qz13c3 Qz13c4 Qz876 Qz1b41 Qze6e Qz79a Qz1e Qz26 Qz2ef Qz30f Qz13cc.
Import Qzda0 Qzee1 Qz1cb9.
Import Qz1b4a Qz788.
Import Base.
Import SourceSemantics.
Import Qz1ac0 Qzd Qz1ed1 Qzb Qz45e Qz26 Qz1ed4 Qz1ed6 Qz1eda Qzd6c Qz1e Qz95b Qze13 Qz959 Qz2ef Qz7ca Qz95a Qz1191 Qz1dd Qz30f Qz1d0 Qz489 Qz1e3 Qzf Qz1197 Qz15 Qza01 Qz84f Qz1e2 Qz1ede.
Import Qz1abb Qz1ee2 Qz12c Qz136 Qz36b Qzd9f Qz375 Qz1ee3 Qz1b4a Qz202 Qz12dc Qz788 Qz1ee4 Qz9cc Qza1.
Import Parameters.
Import extra.
Import Qz12ca Qz118d Qze0d.
Import Qz1ee8 Qz1b41 Qz13cc.
Import Qz1ca6 Qz1eeb Qz861 Qz860 Qz85f Qz12dc Qz255 Qz85c Qz85b Qz85e Qz85a Qzb4 Qz45f.

Import Qz1eec.
Import Qz2008 Qz95e Qz95d.
Import Qz95a Qz1c61 Qz1b4d Qz1b49 Qz16db Qz2e6 Qz787 Qz16ca Qz959 Qzfe8 Qz957 Qz248 Qz13c7 Qz1b4c Qz7ca Qz87a Qz312 Qz37b Qz788 Qz782.
Import Qza0 Qz95b.
Import Qz13c3 Qz1029.
Import Qz1b83 Qz1c63 Qz1c5e Qz786 Qz13c4 Qz96 Qz1b4a Qzd9f Qz1e.
Import Qz1b3b Qz362 Qz2d0 Qz953 Qz9c Qza14 Qz6f.
Import Qz785 Qz489 Qza1 Qz375 Qz4bc Qz15 Qz1d0 Qz1dd Qzf Qzd Qz30f Qz1e3 Qz483 Qz487 Qz78f Qz1b97 Qz1ba0 Qz136 Qz257 Qz37d.
Import Qzc4 Qzee1 Qz12c Qz1cb8.
Import Qz200a Qz2011.
Import Qz16d1.
Import list.
Import Qz1b85 Qz78f Qz13ba Qz13c0 Qz16c5 Qz1b86 Qz1b87 Qz1b88 Qz1b89 Qz1b8b Qz1b90 Qz1b96 Qz16db Qz16ca Qz16af Qz1257 Qz125c Qzfe8 SiteEm.
Import Qz1b97 Qz200a Qz200b Qz200c Qz200d Qz200e Qz200f.
Import Qz1ba0.
Import Qz1c62 Qz1c64 Qz2012 Qz2010 Qz1b4a Qz1eec Qz13c7 Qz13c4.
Import Qz1b34.
Import Qz37c Qz1b83 Qz11ad Qzede Qz11bf.

Import Qz9f5 Qz9f6 Qz312 Qz9e8 Qz964 Qz2c1 Qzc7.

Import Qz482 Qz47f Qz8a Qzf16.
Import Qzf4d Qzf4f Qzf33 Qzf38 Qzf4b Qzf54 Qzf40 Qzd81.
Import Qzf57.
Import Qz11c0 Qz11be Qzef1.
Import Qz11c1 Qz11c3.
Import Qz11c5.
Import Qz11c6.

Import Qz1b3d Qz95b Qz111c.
Import Qz1c81 Qz1c82.
Import Qz1c85.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qzd9f Qzda2 Qz2c4 Qz206 Qz1d0 Qza0.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Import Qzf0d.
Import Qzf1a Qzf15.
Import Qzf1d Qzf56 Qzf55.
Import Qz122e Qz9c Qz362 Qz37d Qzda1 Qzf0e Qz965 Qz4f8 Qz36b.
Import Qz122f Qz13d9 Qz274 Qz203 Qzb4.
Import Qz13da Qz13dc Qz13d3.
Import Qz13e2 Qz13e1 Qz13e3 Qz13e0 Qz352 Qz13b8 Qzee5 Qz2e6 Qz13e4 Qz13e6.
Import Qz13e7 Qz13e8 Qz13eb Qz13d6 Qzf58 Qz15 Qz1dd Qz45f Qz70 Qz26 Qz2df Qzaf.
Import Qz13ff Qz1400.
Import Qz981 Qz983 Qz1b7e Qz476 Qz6de Qz207 Qz782 Qz1b7f Qz13cc Qz1239 Qz7cd Qz36a Qz275 Qz6f7 Qz6e7 Qz6df Qz777 Qz774 Qz369 Qz202 Qz35c Qz2dc Qz87e Qz87a Qz6e8.
Import Qz1c74 Qz357 Qz4c6 Qz1b7d Qz363.
Import Qz1c75 Qz1c76 Qz1c01 Qz377 Qz1c77 Qz1c79 Qz1c7a Qz1bf8 Qz1c7b Qz1c7e.
Import Qz1c72 Qz1bf2 Qz1414 Qz1418.
Import Qz1c80 Qz1c0f Qzfc5.
Import Qzf59 Qz30c.
Import Qz1fe8 Qz1923 Qz2013 Qz1ff0 Qz1c84.
Import Qz191c.
Import Qz2014.
Import Qz2015 Qz1ffb Qz1ffc Qz1f62 Qz2016.
Import Qz1b41 Qz7ca Qz1b3c Qz1c83 Qz1c73.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qz1fe7 Qz1fe0 Qz13d4 Qz13d3 Qz87a Qz111c Qz777 Qz1eec Qz1ee8 Qz1eeb Qz1ff1 Qz1ff2 Qz782 Qz1ff3 Qz783 Qz13e8 Qz1b7f Qz1fef Qz139 Qz11c Qz11d Qz0 Qz1308 Qz130b Qz12f2 Qzcf0 Qz87e.
Import Qz2017.
Import Qz2008 Qz2018 Qz2007.

Import Qz1ca6 Qz9f5 Qz1b40 Qz1b3d Qz861 Qz12dc Qz1b41 Qz15 Qz1e Qzd Qzf Qz1d0 Qz96 Qz45f Qz26 Qzb Qz12c Qz1e3 Qza0 Qz375 Qz791 Qz79a Qz85a Qz85e Qz85d Qz85c Qz858 Qz1ca5 Qz1ca1 Qz7a3 Qz79c Qz7a2 Qz30f Qz7a4 Qz789 Qz1b3c Qz1c84 Qz13cc Qz1c85 Qz7ca Qz3ba Qz255 Qz1dd Qz85b Qz85f Qz860 Qz257 Qz37d Qz1c83 Qz1c73.
Import Qzd9f Qza1 Qz1fe9 Qz1923 Qz1925 Qzc4 Qz206 Qz203 Qz275 Qz200 Qz274 Qz1418 Qz13e7 Qz13e3 Qz2c4 Qz6f Qzeb Qz136 Qz2e6 Qzaf Qzfa.
Import Qz1feb Qz1fea Qz1f62.

Import Relations.
Import Qzfce Qz1c1a Qzf58 Qz1fea Qz7ca Qz87a Qz30c Qz13d6 Qzf59 Qz207 Qz206 Qzb Qzd9f Qz96 Qz769 Qz2dc Qz275 Qz352 Qz1e3 Qz2ef Qz1ff0 Qz12c Qz70 Qz2df Qz377 Qz1feb Qz368 Qz2e5 Qz2c4.
Import Qz2015.
Import Qz1b7d Qz1b7e Qz782 Qz111c Qz13d4 Qz980 Qz981 Qz36a.
Import panSem.
Import Qz760 Qz769 Qz981 Qz980 Qz13b8 Qzaf Qz869 Qz788 Qzef0 Qz122f Qz136 Qz96 Qz12c Qz352 Qz9c Qza0.
Import Qz13e4 Qzf0e.
Import lemmas.
Import Qzd Qzf Qzb Qz14 Qz20 Qz1e Qz7b Qz7c Qz22 Qz11 Qz13 Qze Qz1f.
Import asm.
Import Qzee Qz77 Qz25 Qz71 Qz73 Qz8d Qz84 Qzed.
Import Qz122 Qzf6 Qz127 Qz117 Qz116 Qz6f Qzeb Qzfc.
Import Qz99 Qzb0 Qza8 Qzc4 Qz9c.
Import Qz9d Qzb4.
Import Qz129.
Import Qz12a.

Import Qz12b.
Import Qz12c Qz96 Qz9a Qzaf Qzd7 Qz135 Qz8e Qzbf.
Import alignment.


Import Qz18f Qz37d.
Import Qz472 Qz477 Qz313 Qz255 Qz1de.
Import Qz33d.

Import Qz497 Qz121d Qzef0 Qz120c Qz11e9 Qzd9f Qze74.
Import Qz121e Qz1219 Qzf0d Qz1218 Qz121f Qzf4f Qz47c Qz2dc Qz206 Qz274.
Import Qz2d9 Qz47d Qzeeb Qz171 Qze14 Qzeec Qz487 Qz8a Qz197 Qz120e Qz488.
Import Qz1207.
Import Qz973 Qz4a2 Qz4a4 Qz49c Qz1221 Qz314.
Import Qz4a6 Qz256 Qz2d7 Qz1222.
Import Qz1ae2 Qz122c Qz1ade Qz1adf Qz1227 Qz1223 Qz1ae1 Qz1ae0 Qz1720 Qz499 Qz49e.
Import Qz11ad Qz1ae4.
Import Qz1ae7 Qz1aeb Qz1aec Qzee9 Qz171d.

Import Qz49a.
Import Qz11be Qz7ca.
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qza8 Qz278.
Import Qz982 Qz27b Qz2e3 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0 Qz4f8.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qzdff Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza12 Qza0c Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz279 Qz1d1 Qz24e Qzf7a.
Import Qzf80 Qz2da Qzf81 Qzf83 Qz30f Qz489.
Import Qzf85 Qzf9d.
Import Qzf9e Qzfa9.
Import Qzfac Qzfaa.
Import Qzfae.

Import Qzfb4.
Import Qz1b7e Qzfc5.
Import Qz1f71 Qz1c84 Qzf58.
Import Qz1418.
Import Qz1b7f Qz1b7d Qz13e2.
Import finite_map alist.
Import Qzf Qzd Qz1d0 Qz1dd Qzb.
Import Qz305.
Import Qz8e.
Import Qz306.
Import Qz314 Qz1ee.
Import Qz315 Qz309.
Import Qz316 Qz15.
Import Qz336 Qz337 Qz338.
Import Qz339 Qz30f Qz313.
Import Qz33b Qz1d6 Qz82 Qz8a Qz12c.
Import Qz128 Qz136 Qz37e Qz1e2.
Import Qz37f Qz2d4 Qza1 Qz377.
Import Qz1e Qz380 Qz471 Qz2d0.
Import Qz33d.
Import Qz18f Qz18e Qz256 Qz255 Qz1de.
Import Qz473 Qz475.
Import Qz476 Qz478 Qz477 Qz472.
Import Qz33e Qz459 Qz1e3 Qz207 Qz206 Qz37a.
Import Qz479 Qz2ef.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qz0 Qz15 Qzaf Qz233 Qz246 Qz268 Qz26c Qz26a.
Import Qz26e Qz26d Qz208 Qz26f Qz270 Qz262 Qz264.
Import Qz271 Qz272 Qz299 Qz29a.
Import Qz29b Qz2a0.
Import Qz2b4 Qz2b3 Qz2b5 Qz2b0 Qz2ab.
Import Qz2b6 Qz2b7.
Import Qz2ad Qz2ac Qz144 Qz29d Qz1e2.
Import Qz116 Qz2c5 Qz1fc Qz285 Qz298.
Import Qz207 Qz206 Qz2d3 Qz2d6 Qz12c Qzfc Qz70 Qzbf.
Import Qz2db.
Import Qz2dc Qz352.
Import Qz2e4 Qz35b Qz368 Qz364.
Import Qz36a Qz119 Qz145 Qz18d Qz104.
Import Qz781 Qz479 Qz379.
Import Qz782 Qz13e7.
Import Qz1c83.
Import Qz1f72.
Import Qz30f Qz1dd Qz30a Qz468 Qz466 Qz871 Qz795 Qz3ba Qz259 ProtectedGlobal Qz30d Qz788 Qz46c Qz46f Qz37c Qz248.
Import Qz256 Qz1e3 Qz30c Qz872 Qz463 Qz469 Qz957 Qzefd.
Import Qz9b Qzb0 Qzf Qzb.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Import Qz343 Qzc7 Qz250.
Import Qz128 Qz137 Qz3de.
Import alist.
Import panProps.
Import Qz3ab Qz3b2 Qzb2 Qzc.
Import Qz3df.
Import Qz3e0 Qz3e1.
Import Qzf2 Qz76 Qz3d6 Qz32d.

Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Import Qz3ec Qz3ed.
Import Qz3ee.
Import Qz3ef Qz3f0 Qz3aa.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz45d Qz45c Qz45a.
Import Qz307 Qz308.

Import Qz336 Qz317 Qz313 Qz25e.
Import Qz46b Qz46f Qz464.
Import Qz207.
Import Qz7cc Qz7aa.
Import Qz773 Qz747 Qz470.



Import Qz129 Qz13a Qza8 Qz1d9.
Import Qz1da Qz162.
Import MessageFields Qz9a.
Import Qz25b Qz1c6.
Import Qz25c.


Import Qz25f.


Import Qz10f9.
Import Qz1149.
Import Qz10fa.
Import Qz3ba.
Import Qz1159 Qz33f.
Import Qzd4 Qz8a Qz9c Qz9d.
Import Qz1e5 Qz1e9 Qz1fe Qz1e7.
Import Qz1ae Qz1c4 Qzec.
Import Qzfc3 Qz1237.
Import Qz201.
Import Qz202.
Import Qz203 Qz205.
Import Qz479.



Import Qz1f72 Qz2019 Qz47f.
Import Qz11c1.
Import Qz1b7f Qz1bf1.
Import Qz1c70 Qz1c04 Qz1bfd Qz1c00 Qz1c02.
Import Qz1c17 Qz1c0f Qzfc5.
Import Qz1c1d.
Import Qz1c1a Qzfc2.
Import Qz1401 Qz140f Qz4a1 Qz49e Qz1416.
Import Qz201a Qz1bf2 Qz1c72 Qz1c84 Qz1c83.

Import Qz201b Qz482 Qz1c01.
Import Qz1910 Qz1911.
Import Qz1412 Qz1914.
Import Qzef1 Qz1410 Qz1915 Qz1918 Qz1919.

Import Qz1928 Qz1ba7 Qz17aa.
Import Qz1c05 Qz1ba8 Qz1b30 Qz13e7 Qz1b20 Qz1b1f Qz13b8 Qz1b27 Qz13eb Qz13e3 Qz1b21.
Import Qzf15.
Import Qzf17 Qz504 Qz500 Qz6f3 Qz502 Qzf18 Qz506.
Import Qz6eb Qz6ec Qz6f5.
Import Qzf1b Qzf1c.
Import Qz1c06 Qzf1d Qzf40 Qz1418.
Import Qz1c82 Qz1c73 Qz7cd Qz13d6.
Import Qz201d Qz201e Qz1414.
Import BBJump Qz2020 Qz1417.
Import BBSwap Qz2022.
Import Qz2023 Qz2024 Qz1fea Qz1925.
Import Qz2025 Qz2026.
Import Qz2027 BBPc.
Import Qz2028 Qz2029 Qz1bd9.
Import Qz202a Qz202b Qz202c Qz202d Qz1cb1 Qz1429 Qz1c85 Qz1c22 Qz1c2b.
Import BBCopy Qz2084.
Import Qz12f2 Qz7f8 Qz13c1.

Import Qze15 Qz17cf Qz785.
Import Qz1974.
Import Qz174a Qz17ce Qz17d1 Qz17d2 Qz1936 Qz13fd Qz281.
Import Qz1973 Qz1983 Qz1982 Qz1793 Qz191 Qzd93 Qzdd1 Qz1976 Qz1984 Qz1985.
Import Qz1c41 Qz125c.
Import Qz1c44 Qz1c42 Qz1c43 Qz16f3.



Import Qz47e Qz47d Qzf54 Qzf4f Qz47c Qz280 Qz22 Qz474 Qz47b Qz2de Qzf55.
Import Qz178c Qzf56.
Import Qz311 Qz33d Qz480 Qz143.
Import Qz18bb Qz18c0 Qzf20.
Import Qz1980 Qz203b Qz1972 Qz12dc Qz1929 Qz1971 Qz196f Qz196e Qz197c.
Import Qz197b Qz1b51 Qz2045 Qz2046 Qz1977 Qz1720 Qz95a.
Import Qz1b52 Qz1b56.
Import Qz1975 Qz13e2 Qz17d0 Qz1248.
Import Qz16c9 Qz13e1.

Import Qz2048 Qz1ebb Qz2047 Qz1970 Qz337 Qz1c45.


Import Qz1eb9 Qz1ebc Qz1c9c Qz1c9b Qz18f Qz477 Qz49c Qz4a4 Qz2d7 Qz4a2 Qz1223 Qz12a Qzf0e Qz314 Qz2c0 Qz11ad.
Import Qz101 Qza2 Qzed.
Import Qz1eba Qz2038 Qz1c6b.
Import Qz1257 Qz165e Qz5d7 Qz463 Qz248 Qz633 Qzc8c Qz432 Qz168e Qz348 Qz255.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136.
Import Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0 Qze04 Qzd80.
Import Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz1a0 Qz9b Qz1e3 Qze74 Qzee7 Qz2e8 Qz2d0.
Import Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0 Qz4c7.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0 Qzef2 Qz505 Qzf0a Qzf09 PlacedSites.
Import Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4 Qz190 Qz36b Qzfec RunInvCont Qzfe3.
Import Qz959 Qzfe5 SiteEm Qzfd7 Qzfd6 Qzfbb Qzfc1 Qzfaa Qzfc9.
Import Qzfd5 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469 Qz468 Qz46c Qzefe Qz957 Qzfef.
Import Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz956 CoreSites3.
Import Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzaf Qzb0 Qz2e9 Qz1028 Qz953 Qz509 Qz1029.
Import Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0 Qz102a Qz1032 Qz1033 Qz1034.
Import Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99 Qz2c1 Qz1038 Qz8ee Qz1252.
Import Qz1253 Qz1254 Qz1255 Qz1256 Qz1053 Qz7b0 Qz14c9 Qz5d4 Qz5d5 Qz306 Qz15 Qz5d6.
Import Qz30a Qz5d8 Qz168a Qz1684 Qz1685 Qz1688 Qze8a Qz350 Qz1022 Qz168b Qz852.
Import Qz98a Qz862 Qz987 Qz988 Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qzff4.
Import Qzd23 Qzff6 Qzff7 Qz98c Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz45e.
Import Qz342 Qz26 Qz30c Qz310 Qz9af Qz993 Qz459 Qz46a Qz858 Qz377 Qz428 Qz7f3.
Import Qz7f2 Qz7b2 Qz7a8 Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd28 Qz7b4.
Import Qzff9 Qz7ca Qz5d1 Qz795 Qz7d9 Qz7ce Qz9c8 Qz7d0 Qz339 Qz7ad.
Import Qz7d1 Qz7f7 Qz3d4 Qz34e Qz341 Qzd81 Qz7d6 Qz969 Qz850 Qz7ae Qz7d2 Qz7f0.
Import Qz1009 Qz1008 Qz100a Qz1de Qzc7 Qz5cb Qz647 Qzd25 Qzaff Qzff5.
Import Qz1007 Qzffa Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz1d7 Qz98 Qz8e Qz18e Qz3eb.
Import Qz1d8 Qz2d4 Qz4f8 Qz789 Qz2e6 Qz37d Qz954 Qz9c5 Qzef5 Qz955 Qzefb.
Import Qzefc Qz869 Qz466 Qz259 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d.
Import Qz327 Qzfb9 Qzfe9 Qz100b Qz1011 Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qz1018 Qzddd.
Import Qz769 Qz1019 Qz101a Qz101b Qz4b2 Qz101c Qz1020 Qz45f Qz4b6.
Import Qz4b5 Qz168c Qz168d Qz101d Qz101f Qzd9b Qz4b1 Qz101e Qz1689 Qz1687 Qz9ab.
Import Qzcef Qzd78 Qzd7f Qzd79 Qzd77 Qza01 Qz1518 Qz822 Qzc41 Qz157f Qza14 Qza27.
Import Qz157e Qz1150 Qz9cc Qz1537 Qz1509 Qz14eb Qzd02 Qz9b0 Qz84f Qzd04 Qz1493 Qzd6b.
Import Qz157d Qz156d Qzafe Qz1487 Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qz1532.
Import Qz1508 Qzdf8 Qz9a8 Qzdfa Qzd0f Qz1485 Qz155a Qze78 Qzd7b Qz819 Qzd97 Qz89e.
Import Qz84d Qz848 Qzc45 Qzebc Qzf46 Qz1576 Qza12 Qz1bd Qz80b Qz15b1 Qza2a Qzb48.
Import Qzb49 Qzb33 Qz1d1 Qz7b1 Qz9b1 Qz50f Qz9c9 Qz9d4 Qz9dd Qz351 Qz1db Qz462.
Import Qz9e1 Qz847 Qz849 Qz9ca Qz9d8 Qz81f Qz9d9 Qz9fb Qz9fa Qza02 Qz9f9.
Import Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4 Qza16 Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4.
Import Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf.
Import Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5.
Import Qz208 Qzce8 Qzce7 Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f.
Import Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qzc44 Qzd73 Qzd74 Qzd69.
Import Qzd6c Qzc42 Qzd75 Qz5bd Qza0c Qz80c Qza11 Qzd7a Qzd8a Qz84b Qzdfb Qz465.
Import Qz309 Qz1ee Qzd22 Qzd2e Qzd2d Qzdfc Qzeba Qz8a6 Qzebb Qzb1 Qz15b2 Qz1580.
Import Qz15b3 Qze76.
Import Qz169f.
Import words alignment.
Import Qz100d Qz1692 Qz1695 Qz1694 Qz16a0 Qz16a1.
Import Qz16a2 Qz1696 Qz1258 Qz16a4 Qz16a7 Qz16a5 Qz16a8.
Import Qzcac Qz16ab Qz1697 Qz1698 Qz1699 Qz169a.
Import Qzf02 Qz1690 Qz168f Qz1691 Qz4ae Qz169b Qzc1 Qzed Qzecf Qz7cd Qz1693.
Import Qz381 Qzff Qz9a Qz382 Qz383 Qz8a Qz100 Qz159 Qzf2 Qz384 Qz385.
Import Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6 Qz343 Qz250 Qz137.
Import Qz3de Qz3ab Qz3b2 Qz9d Qzb2 Qzc Qz3df Qz9c Qz3e0 Qz3e1.
Import Qz22 Qz76 Qz2c0 Qz3e3 Qz3d6 Qz32d Qz112 Qz3e4 Qzf0 Qz3e5 Qz3e7.
Import Qz3e6 Qz3e8 Qz3e9 Qz3ea Qz3ec Qz3ed Qz3ee Qz3ef Qz3f0 Qz3aa Qz3f1 Qz3f4.
Import Qzcb Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f Qz45d Qz45c Qz45a Qz307 Qz308 Qz336 Qz317 Qz313.
Import Qz25e Qz46b Qz46f Qz464 Qz207 Qz7cc Qz7aa Qz773 Qz747 Qz470.
Import Qzf06 Qz491 Qz37f Qz100c Qze07 Qz100f Qz1010 Qz169c Qz169d Qz9e8 Qz1021 Qz169e.
Import Qz476 Qz312 Qz33e Qz33f Qz340 Qz2e4 Qz1d5 Qz34d Qz34f Qz352 Qz353.
Import Qzd7 Qz355 Qz4b0 Qz2e2 Qz1d9 Qzc0 Qz3c4 Qz3d0 Qz3cf Qz4b7 Qz4b8 Qz9cf.
Import Qz9d3 Qz9d5 Qz9d1 Qz9cb Qz9d6 Qz5e2 Qz305 Qz7f8 Qz311 Qzd9c Qzde4.
Import Qz16ac Qz16b2.
Import Qz16a6 Qzb45 Qzb42 Qz16a9 Qz16aa Qz16af Qz16b1 Qz16b0 Qze Qz16ae Qz1259.
Import Qz7a6 Qz20e Qz12 Qz3d7 Qz429.
Import Qz16b4 Qz16b3.
Import Parameters SourceSemantics.
Import option.
Import Qz13bb Qz125a Qz125b Qz125c Qzcc9 Qzcc7 Qz2ed Qzcca Qzcc5 Qzcc6 Qz1e0 Qz1df.
Import Qz209 Qz3da Qz90 Qz8f Qzcc2 Qza2 Qz17 Qzcc8 Qza Qz77 Qzfb Qzf7.
Import Qz2ee Qz4c4 Qzcc3 Qzcc4 Qz78 Qz79.
Import Qz130d Qza35 Qza36 Qz9e1 Qz7a5 Qz1259 Qz9af Qz7a6 Qz16b3 Qz16b5.
Import Qz8a5 Qz19b Qz7d8 Qz7da Qz7db Qz7ee Qz7ef Qz7e9 Qz5be Qz19f.
Import Qz1c0 Qz1b6 Qz7f1 Qz51e Qz5da Qz5bf Qz55b Qz7f4 Qz7f5 Qz5c9 Qz7f6 Qz525.
Import Qz5c7 Qz7fc Qz7fb Qz7fd Qz802 Qz803 Qz81b Qz818 Qz81c.
Import Qz19a Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz81e Qz83a Qz838 Qz82c Qz834 Qz83b Qz5ca Qz823 Qz83c Qz820 Qz846.
Import Qz845 Qz84a Qz84c Qz9de Qz9df Qz9e0 Qz9c7 Qz9e2 Qza34.
Import Qz16b6 Qz16b8 Qzcbd.
Import Qzcbc Qzcff Qzcfe Qz16b7.
Import Qz16c3 Qz16c2.
Import Qz16c1 Qz30b Qz30d Qz30e Qz95 Qz16bf LinRel Qz16be Qz16b9 Qz16ba Qz16bb LinDom.
Import Qz3b1 Qz123 Qz16c0.
Import Qz16c4 Qz16c8 Qz16db Qz16da Qz16af.
Import ZArith.
Import Qz1264 Qz13ba Qz16c5 Qz16c6 Qz16c7 Qz16cc Qz16cb Qz16d0 Qz16d2 Qz1265 Qz16ca Qz16ce.
Import Qz95a Qz502 Qz7a0 Qz98b Qz16d6 Qz16d5 RmdEffect ShaEffect.
Import Qz16dc.
Import Qz16f0 Qzce0 Qz16b3 Qz16b6 Qz16b8 Qzcbd Qz1697.
Import Qz427 Qz16dd Qz16e0 Qzbfc Qzcba Qz16e2 Qz5ef Qz16e4 Qz102e Qz16e5 Qzff8.
Import Qz10d5 Qz16e6 Qz16e7 Qz16ea Qzccc Qzce1 Qz16eb Qz16ec Qzcdf Qz16ed Qz16ee.
Import Qz16ef Qzccb Qz13c1 Qz13be Qz13bf Qz13c0 Qz13bd Qzcd3 Qz16f1.
Import Qz16f2 Qz16f3 Qz16f4 Qz16f5 Qz16f6 Qz16f7 Qz16f8 Qz16fa Qz16fb Qz16fc.
Import Qz125a Qz1257 Qz1255 Qz1034 Qz953 Qz1029 Qz1038 Qz1011.
Import Qz1c0 Qz1be Qza0d Qz19c Qz1bb Qz1b6 Qz1a0 Qz1bd Qz1b9 Qz1ae Qz195 Qz19a Qz12c.
Import Qz7b2 Qz7a8 Qz258 Qz248 Qz256 Qz957.
Import Classical.

Import Qzdeb Qz169d.

Import Qz428 Qz429.
Import Qz170b.
Import Qz1706 Qz1705 Qz84d.
Import Qz171b Qz1716 Qz170c Qzf1f Qz348 Qz1709 Qze13 Qz84f Qzd6c.
Import Qz171c Qz1724 Qzf32 Qz1725 Qz1726 Qz170a Qzf95 Qzf26 Qz1701 Qzf2b.
Import Qz1727 Qz170f Qz170e Qz170d Qz16fb Qzd77 Qze02.
Import Qz1728 Qz160a Qz1609 Qz163d Qz5cd Qz1633 Qz1631 Qz1638 Qz1607 Qz1636 Qz162b.
Import Qz1707.
Import Qzd80 Qzd7d Qzd79 Qzd78 Qzdff.
Import Qzf20 Qzf0f.
Import Qz172b.
Import Qz15ea Qz822 Qz846 Qzd81.
Import Qzdf4 Qz1612 Qz1613 Qz161c Qzd6e Qz9af Qz15cf Qz161b Qz15da Qz15f2.
Import Qz172e.
Import Qzf8d Qzf8f Qz123c Qzf8b.
Import Qz1730 Qz162f.
Import Qz1732.
Import Qzc45 Qze6a Qze6d.
Import Qz1734.
Import Qz172f Qz1615 Qz162e Qze35.


Import Qz1738 Qz1736 Qzd7b.
Import Qz1739.
Import Qz173a Qz1733 Qz1634.
Import Qz162c Qz1629 Qz163a.
Import Qz173e Qz173f.
Import Qz1731 Qz1735 Qz817.
Import Qz1741 Qzdee Qz1666.
Import Qz1742 Qz1744 Qz142d Qzdec.
Import Qz1737 Qze03 Qze2a.
Import Qz1745 Qz1740 Qz173c Qz173b Qz15fd.
Import Qz849 Qz848 Qz81f Qz89e Qz84a.
Import Qz1747 Qz172c Qz172d Qz172a Qz1210.
Import Qz1746 Qz1657 Qz1639 Qz1650 Qz1748 Qz169b Qz1729 Qz281.
Import Qz174a Qz17ce Qz17cd Qz174c Qz17d1.
Import Qze14 Qze15.
Import Qzdfe.
Import Qzee9 Qz4d0.
Import Qz1025.
Import Qzee8 Qz17d2.



Import Qz1c6.
Import Qzec Qz1205 Qz972 Qzf9.
Import Qz1208 Qz1e7 Qz1225 Qz1c4.
Import Qz71e.

Import Qz1c98.
Import Qz1226 Qz1c9d Qz204b Qz192f.
Import SiteEm Qzfed Qzfea Qz469 Qzfef PlacedSites Qzf0a HandlerFam3 Qzf09 Qzff0 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz509 Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz956 Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz1037 Qzfd8 Qz1031 Qz1e4 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz2c1 Qz1026 Qz8ee Qz1252 Qz1253 Qz1254 Qz953 Qz958 Qz1255 Qz1257 Qz1264 Qz1258 Qz1259 Qz13ba.
Import Qz16c5 Qz16c6 Qz125a Qz16b9 Qz16ba Qz16bb LinDom LinRel Qz16be Qz3d4 Qzcc5 Qz16c7.
Import Qz204a Qz16c8.
Import Qz1973 Qz2034.


Import Qz204e Qz204f Qz2050 Qz2051.
Import Qz2039 Qz2052 Qz2053 Qz1c45.
Import Qz2054 Qz2055 Qz49b.
Import Qz2e9 Qz2056 Qz2058 Qz1afd.
Import Qz2059 Qz2049.
Import Qz310 Qz342.
Import Qzf59.
Import Qzf5a.
Import Qzf5d Qze73.

Import Qz7f8 Qz7f7 Qz7b2.

Import Qz46a.



Import Qz205a Qz13db Qze0d Qz1a84.
Import Qz1ea1 Qz1ea2 Qz1ea4 Qz1ee6 Qz1e56 Qz205b.
Import Qz205e.
Import Qz205f Qz2061 Qz2038.
Import Qz13b6 Qzf5b Qz13b7.
Import Qz364 Qz775.


Import Qzf4e.
Import Qzb1 Qz47f Qz274 Qz482 Qz499.

Import Qz481 Qz280 Qz47e.
Import Qz49d Qz95.
Import Qz49e.
Import Qz49f Qz4a1 Qz4a9.
Import Qz975.
Import Qz2062 Qz1a86 Qz976 Qz20.
Import Qz125c Qz1708 Qz2063 Qz960 Qz16f2 Qz11.
Import Qz2065.
Import Qza14.

Import Qz468 Qz46c Qzefe Qz957 Qz45e Qz6de.
Import Qz785 Qz10b3 Qz487 Qz12dc.
Import Qz13b4 Qz955 Qz47c.
Import Qz13b9 Qzf5f Qzf5e Qz13c1.
Import Qz47b Qz47a.
Import Qzf63.


Import Qz4fb Qz4f9 Qz4c7.
Import Qz4d4 Qz4ce Qz4c9 Qzeee Qzeef Qz4cf Qz4cd Qz4cc.
Import Qz78 Qz79.

Import Qz1eb9 Qz1c6b Qz1eba Qz1ebb Qz1029 Qz1c9c Qz102a Qz1c9b Qz1038 Qz18f Qz477 Qz2d9 Qz49c Qz4a4 Qz2d7 Qz4a2 Qz1223 Qz12a Qzeec Qz314 Qz2c0 Qz11ad.
Import Qzf11 Qz1720 Qz197a Qzf60 Qz1ae1 Qz496 Qze32 Qza12 Qze00.
Import Qz143a Qzf46.
Import Qz122d Qzfc5.
Import Qz1192 Qz309 Qz463 Qz248 Qz45c Qz464 Qz462 Qz459.
Import Qz1ebd Qz1ebc Qz2035 Qz2085.
Import Qz2069 Qz2086.
Import Qz87e.
Import Qz7ca Qz95f Qz777 Qz111c Qz87a Qz1e3 Qzf58 Qzf5c Qzf61 Qz47d Qzf62 Qzf54 Qzf4f Qz350 Qz50f Qz7ad Qz339 Qz351 Qz30c Qz473 Qzd9f Qz380.
Import Qz878 Qz25e Qz13c2 Qz13d2 Qz7d9 Qz13c8 Qzede Qz95c Qz33b Qz950 Qz13c7 Qzda1.
Import Qz1c6d Qz1b7f.
Import Qzef0.
Import Qz2d1 Qz2ce Qz2bb Qz25c.
Import Qz2d2.

Import Qz97c Qz869.

Import Qz1b08.
Import Qz2cb Qz978 Qz979.
Import Qz2cc Qz1b09 Qzda5 Qzed Qz97b Qz977.


Import Qz2dd Qz2da Qz2d6.
Import Qz165 Qz164 Qz203 Qzfa.
Import Qz356 Qz2e5 Qz206 Qz275 Qz2e4.
Import Qz2d3 Qz190.
Import Qz358.
Import Qz359.
Import Qz2e7 Qz35a Qz35b Qz2db Qz2dc.
Import Qz258 ProtectedGlobal Qz202 Qz35d Qz360 Qz35c.
Import Qz361 Qz362.
Import Qz36a Qz366.
Import Qz36c Qz376 Qz374 Qz375 Qz2e8 Qz200 Qza1.
Import Qz378 Qz37a.
Import Qz2c4 Qz312 Qz33e Qz209 Qz1dd Qz15.
Import Qz26.
Import Qz257 Qz37d Qz256 Qz255 Qz489 Qz30f Qz483.
Import Qz782 Qz786 Qz37b Qz33f Qz781 Qz479.
Import Qz787 Qz951 Qz78a.
Import Qz12b Qz4f8 Qz2d0 Qz377 Qz967.
Import Qz1ad4 Qz2cd Qz2c6.
Import Qz1b0b Qzaf.
Import Qz1b0a Qz1b0c Qz1b0d Qz1add Qz1b01 Qz769.
Import Qz1b0e Qz1b16 Qz1af5 Qz97d Qz97a Qz1b14 Qz1af3 Qz1af1 Qz3c6 Qz10c4.
Import Qz1b17 Qz1b19 Qz1b1a.

Import Qzf33 Qzf34 Qzf37.
Import Qzf76 Qzf38.
Import Qz122e Qz13d7 Qz13d8.
Import Qz13de Qz13df Qz13dd Qz13d4 Qz13dc.
Import Qz13e0 Qz363 Qz357 Qz4c6 Qz2e6.
Import Qz965 Qz207.
Import Qz1b1f Qz13e7 Qz13e1.
Import Qz204c Qz788 Qz981 Qz980.
Import Qz33c Qz1d6 Qz1e2.
Import Qz33d.
Import Qz474.
Import Qz2068 Qz204d Qz2064 Qz475 Qz13d6 Qz2df Qzda6.
Import Qz13d3 Qz36b.
Import Qz1f71 Qz1b80 Qz1c6e Qz1b7e Qz13e2 Qz352 Qz476 Qz13b8 Qz122f Qzf0e Qz13e3.
Import Qz2087 Qz2028 Qz45f Qz2047.
Import Qz2088.
Import Qz128 Qzd9 Qzb0 Qz25 Qz191 Qz8e.
Import Qz1f Qz171.
Import Qz193 Qz13a Qz129.
Import Qz194 Qz8b.


Import Qz1a7.
Import Qz196 Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.

Import Qz18e.
Import Qz572 Qz571 Qz52e.
Import Qz1a0 Qz5c8 Qz9b Qz1ae Qz1b9 Qz19d Qzd5 Qz9c Qz9d Qzc4 Qzb Qzc7 Qz136 Qz1b8 Qzfe Qz1bd Qz819 Qz12c Qzb4 Qz96 Qz199 Qz99 Qz8a Qzf Qzd Qz318 Qz1700 Qz1ad8 Qz198 Qz195.
Import Qz1b5 Qz19c Qz7e2 Qz1bb Qz22 Qz99e.
Import Qz7e3 Qz512 Qz5a4 Qz514 Qz16fe Qz16fd Qz1ac9 Qz16ff Qz1b7 Qz1bc Qz1ad0 Qz515 Qz197 Qz564 Qz1b6 Qz1e Qz19a Qz59c Qz594 Qz1c3 Qz1b0 Qz1b3 Qz54d Qza0 Qz1ad9 Qz534 Qz192 Qz1ad Qz1ad7.
Import Qz1adc Qz1adb Qz5ca Qz432 Qz1aca Qz19f Qz1acd Qz1ada Qz53d Qz7fc Qz7fe Qz2ef Qz1ad3 Qz1acb Qz1ad2.
Import SourceAllocation.
Import Qz1b02.
Import Qz1b06.
Import Qz1b07 Qz1adc Qz1b25.
Import Qz7f5.



Import Qz4cd.
Import Qz13fd Qzeed.

Import Qzf76.
Import Qzfcb Qz13dd Qz13d4.
Import Qz13de Qzee8 Qzeef Qzf35 Qzeee Qz4d4 Qz4d0 Qzf36.
Import Qz1e8 Qz4d6.


Import Qz19ce.
Import Qz1210.
Import Qz1ba8.

Import Qz1c30.
Import Qzc1.
Import Qz1c3c Qz1c33 Qz13fe Qz2e9 Qz186a Qz1c3b Qz1c32 Qz1b42 Qzfc9 Qz1265 Qz1c1d Qz95.
Import Qz4c5 Qz1c24.
Import Qz1c40 Qz17aa.
Import Qz1c4b Qz1c50.

Import Qze14 Qz1c4f Qz277 Qz1ba9.


Import Qz1c2f Qzfe5 Qz1ff Qz157f Qz1bd3 Qzeeb Qz1e4 Qz192f Qzfaa.
Import Qz1c53.
Import Qz1c56.


Import Qz1c57 Qze8f Qz1c58.

Import Qz1bff.
Import Qz1d7f.
Import Qz1bf0 Qz1414 Qzf45.

Import Qzf39.
Import Qz11bf Qzef1.
Import Qz11c0.
Import Qz480 Qz9f4.
Import Qz2089.
Import Qz208a Qz208b Qz202a Qz2088.
Import Qz1bd7.
Import Qz959.
Import Qz102a Qz8e0 Qz1cbf Qz3bd.

Import Qz4cc Qz129 Qz135 Qz4c9 Qz9d.
Import Qzf33 Qzf19.
Import Qz120e Qz120c.
Import Qz1c4c Qz49b Qz35f Qz4f8 Qz876.
Import Qz1c5c Qz1156.
Import Qzf73 Qzf38.
Import Qz11e9 Qz191f Qze74.
Import Qz1c47 Qz1c5f Qzddd.
Import Qzf6b.
Import Qzf69 Qzf6e.
Import Qzf6f.
Import Qz1b14 Qz1b0d Qz196e.

Import Qz1b33 Qz1b80 Qz473.

Import Qz1b34 Qz1b3c Qz788 Qzefe Qz468 Qz46c Qz1192 Qz312.
Import Qz1b82.
Import Qz1b81 Qz471 Qz2d4.

Import Qz1b3b.
Import Qzf0c Qz4ae Qz2d2 Qzecf Qz4c6 Qz3c6 Qzb4 Qz2d0 Qz965 Qzef3 Qzda6.

Import Qzda3 Qzf70 Qzef5 Qzd9 Qz1d8 Qz99.

Import Qzf68.
Import Qz9c5.

Import Qz27b Qz27c Qz37f Qz380 Qz37e MessageFields.


Import Qz1c60 Qz1c65 Qz13c4 Qzf02 Qz1b17 Qz1ba5 Qz13c3.
Import Qz1c66 Qz1b4a Qz375 Qz1ba6 Qz143a.
Import Qzf7d Qz982 Qz2ce.
Import Qzd9f.

Import Qz1acd Qz1b03 Qz1acb Qz1add Qz1adb Qz16fe.
Import Qz1b2b Qz1b2d Qz1401 Qz13ff Qz1b2a Qz1b1d Qzef0 Qz4c7.
Import Qz1b2e Qz1b2f Qz1403 Qz1417 Qz2e8 Qz361 Qzee5 Qz362.
Import Qz13e9 Qz13d9 Qz122e Qz122f.
Import Qz13e0 Qz13d3 Qz769.

Import Qz1b26.
Import Qz1b31 Qz13eb.
Import Qz1c59 Qz1b20 Qz1b27 Qz1b1a Qz1b21 Qz1b29.
Import Qz13b8.
Import Qz1c67 Qz1cb7.
Import Qz1cb9 Qz16d1 Qzee1 Qz197c.




Import Qz1c54 Qz4a1 Qz49e Qz49f Qz4a0 Qz27a Qz1252 Qzdaa.
Import Qz1c52 Qz1f40 Qz1c51 Qz972 Qz22.
Import Qz13e1 Qzf58.
Import Qz1ba7 Qz1c4a.
Import Qz1cb6 Qz1cb4 Qz95b Qz1c5b.

Import Qz1cbc Qz1cbb Qz1930.
Import Qz986 Qz489 Qz980.
Import Qz2df.
Import Qz1c6c Qz18e Qz274 Qz1ae7 Qzf1f Qz122d Qz1b0f.
Import Qz1b7f Qz1c6e Qz121e Qz13e3 Qz1b1f.
Import Qz1c06 Qz13e2 Qz1b7d Qz1b30 Qz1418.
Import Qz1c07 Qz1bf2 Qz1bf1.
Import Qz1b7e Qz1c5a Qz13e7 Qz1c68.
Import Qz1c10 Qz1c04 Qz1c02 Qz207.
Import Qz1c6f Qz1bb9 Qz1c00 Qzf20 Qz1a68 Qz1bfd.
Import Qz1c18 Qz1bc8.
Import Qz1c71 Qz1c70.
Import Qz1c19 Qz1c17 Qz1c73 Qz7cd.
Import Qz1c23 Qz1c22 Qz1c85.
Import Qz1c25 Qz1bd9.
Import Qz1c2c.
Import Qz1c2b.
Import Qz1c8c.
Import Qz1cb3 Qz1cb2 Qz1cb1.
Import Qz1c3e Qz1c3d Qz1c31 Qz1c2e Qz1029.
Import Qz1cbe.

Import Qz47d.
Import Qz203 Qz481 Qz482 Qz47f Qz47c Qz8a.

Import Qz483.
Import Qz256 Qz1de Qz255 Qz476.
Import Qz484 Qz479 Qz206 Qzfa Qz200.
Import Qz485 Qz486.

Import Qz487.
Import Qz488.
Import Qz48c.
Import Qz48d.
Import Qz48e Qz48f.
Import Qz490 Qz492.
Import Qz352 Qz2dc.
Import Qz35c Qz2da Qz12a Qz190 Qz357 Qz2e6 Qz36b Qz136.
Import Qz496 Qz12b.
Import Qz498 Qz499 Qz2d9 Qz2d7 Qz472.
Import Qz49a.
Import Qz49c.
Import Qz4a5 Qz37d Qz378.
Import Qz258 Qz4a6 Qz4a7 Qz359 Qz35e Qz1d2 Qz358 Qz36a Qz2dd.


Import Qz1cba Qz1cb5 Qz1c55 Qz171 Qz377 Qze0d.
Import Qz4a8.
Import Qz11ad Qzf0e.
Import Qz278 Qz253 Qz24b Qz252 Qz251 Qz6f Qzeb Qzec Qz116 Qzfc Qz127 Qz144.
Import Qz279 Qz209.

Import Qz1cc0 Qz1c2d.
Import Qz826.

Import Qz1f42 Qz1f41 Qz11be Qz1f43 Qz1cc1.
Import Qz1cc3 Qz1cc2 Qz1cc4.
Import Qz1cc5 Qz1cc8 Qz1cc9 Qz1cc7 Qz1cc6.
Import Qz1cca.
Import Qz1f44 Qz1ccb.
Import Qz9a8 Qz525.
Import Qz5be Qz51e Qz5c7 Qz7e9 Qz7e7.
Import Qz1b6 Qz987 Qz9c Qz5c2 Qz5c6 Qz1c0 Qz55b.
Import Qz822 Qz3cf Qz1a1 Qz5c0.
Import Qz9a9 Qz81b Qz80b Qz989.
Import Qz353 Qz9cb Qz9cd Qz350.
Import Qz818.
Import Qz197 Qzd12 Qzafd Qz505 Qz1b8 Qzafb Qz34d Qz1d6 Qza27.
Import Qzd13 Qza07 Qzd5.
Import Qzd1f Qzd19.
Import Qze82 Qzb1b.
Import Qze83.
Import Qzdfc Qze0e Qze84.
Import Qze85.
Import Qzfc5 Qz37c Qz5eb.
Import Qzf2c Qzf88 Qze02 Qz19f.
Import Qze66.

Import Qzf95 Qze32.
Import Qz1169 Qz116a.
Import Qz116b.
Import Qze6d Qzf0f Qzf12 Qzf8b Qzf96 Qzf8d Qze6a.
Import Qz116e.
Import Qz116f.
Import Qz119a.
Import Qzd77.
Import Qzd80 Qzdff.
Import Qz309 Qz1ee Qz1198 Qz465 Qz1187 Qz1197 Qzd8a Qzdfb Qzd22 Qzd2e.

Import Qzd01 Qz9cc Qzd2d Qz9f8 Qz957 Qz8a5 Qzcac Qzaff.
Import Qz1885.
Import Qz84b.
Import Qzd78.
Import Qza2a.
Import Qz7ca Qzb48 Qzb49 Qzb33.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Import Qz9af Qz9b1 Qz7ad Qz9c8 Qz11 Qz1e.
Import Qz1e3 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Import Qz9d9.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd Qza0c.
Import Qzd76 Qzd79 Qzd7b.
Import Qzd7c Qzd7d Qzc45 Qzd7f.
Import Qzd8c.
Import Qz819 Qzd81 Qza0f Qzd8d.
Import Qzdfe.
Import Ast HostMemory.
Import Qz1876 Qz118c Qzc41 Qz1197.
Import Qzf80 Qz2da Qzf81 Qzf83.
Import Qze33 Qze5d Qzf88 Qze6a Qzd7d Qz4f8.
Import Qzf8c Qzf0f Qze5e Qza0f.
Import Qze35 Qzf8e.
Import Qze6d Qzf8f Qzf8d Qzf27 Qzf26 Qzf28.
Import Qzf95.




Import Qz1abb.
Import Qz9a9.
Import Qz80c Qza11.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7f Qzd8a.
Import Qzd97.
Import Qze02 Qzd7b.

Import Qze10.
Import Qzf22.

Import Qzf12.
Import Qzea5.
Import Qzdfb Qz1ee Qz9cc Qzd2d.
Import Qzdfc.
Import Qze79 Qze0f Qzd0f.
Import Qzea6 Qzdfd Qze13 Qzd0e Qzcf7 Qzd02 Qze7b Qze0e.

Import Qzebd Qzebe Qzecb.
Import Qzecd Qzf11 Qzf1f Qz1172 Qz1173 Qzf14 Qz1163 Qzf2e Qz1174 Qzf2b.
Import Qza01 Qz1171.
Import Qzea8.

Import Qz1183.
Import Qz11a0 Qz119f Qz11a4.
Import Qz11a6 Qz11a7 Qz1177.
Import Qz11a8 Qz1175 Qz11aa.
Import Qze29.
Import Qzd8d Qz196f Qz196e Qzc45 Qzd80 Qz89e Qz1700 Qza12 Qza0c Qz1607.
Import Qz1178 Qz117a Qz1179 Qz117e Qze32.
Import Qz1186 Qz1185 Qz1169 Qz11ab Qz1180 Qz117f Qz1a68 Qz1abc Qz1abd.
Import Qzf96.

Import Qza2 Qz8e Qz3c6 Qz19b Qz3cf Qz7b2 Qzc0.
Import Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad.
Import Qz7da Qz7d9 Qz7b1.
Import Qz7db Qz7ee Qz7ef Qz7e9 Qz5bd Qz19f Qz1c0 Qz1b6.
Import Qz7f0 Qz7f2 Qz7f1.
Import Qz7f3 Qz51e.
Import Qz5bf Qz5be Qz55b.
Import Qz7f4.
Import Qz5c9.
Import Qz7f6 Qz525 Qz5c7.
Import Qz7fc Qz7fb.
Import Qz7fd Qz802.
Import Qz803 Qz81b Qz818.
Import Qz81c Qz19a Qz80b.
Import Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz81e Qz81f Qz83a Qz838 Qz82c Qz834.
Import Qz83b Qz822 Qz5ca Qz823 Qz83c.
Import Qz847 Qz1bd.
Import Qz848.
Import Qz849 Qz845 Qz846.
Import Qz84a Qz84b Qz84c Qz7f5.
Import Qz84d Qz820.
Import Qz9de Qz9df.
Import Qz9e0 Qz24e Qz2e3 Qz9c7 Qz311.
Import Qz9e2 Qz9fa Qz9af Qz4b6.
Import Qz9fb Qzc2c.
Import Qzcfd Qz9d1 Qz5d1 Qz9d5.
Import Qzcfe.
Import Qzcff Qz8a5 Qz9f8 Qzd00 Qzaff.


Import Qzd01 Qz1187.
Import Qz11b6 Qz1ac3 Qz1ac4 Qz1ac2 Qz1ac1 Qz1abe Qz1abf Qz1ac0 Qzdff Qz1184 Qz1182.

Import Qzea7 Qze11 Qzd22 Qzd2e Qzeb8 Qz876 Qz79a Qz819.
Import Qz1199 Qzd81 Qz116e Qz116d Qz116b Qzf2c.
Import Qz116f Qz1170 Qz119b Qz119e.
Import Qz1ac5 Qz1aba Qz1ac6 Qzf8b.
Import Qz13d0.
Import Qz197 Qz640 Qz5cb Qz3d4.
Import Qz969 Qz508 Qz1d5 Qzb1 Qz2c1.
Import Qza03 Qzcf3 Qzcf4 Qzc81.
Import Qzb1b.
Import Qz15 Qzec9.
Import Qz1d1 Qza0.
Import Qz1ac8 Qz1ac7 Qzeca Qza27 Qzafe Qz1886 Qz95b.

Import Qz258 Qz3ba Qz2c4 Qza1 Qz6f Qzeb.
Import Qzed Qz98c Qz11b2 Qz382 Qz11b1.
Import Qz465 Qz464 Qz5ec Qz348.
Import Qz255.
Import Qz309.
Import Qz30a Qz30b Qz30c Qz30d Qz30e.
Import Qz30f Qz306 Qz307 Qz308 Qz248.
Import Qz1a0 Qz5ce Qz5ed Qz5da Qz5d8 Qz5cf Qz5cc.
Import Qz5ef Qz45e Qz45d Qz462.
Import Qz5f0 Qz1e2 Qz432 Qz428 Qz5d7 Qz5d6.
Import Qz633 Qz9e1.
Import Qza17 Qz3b0 Qz1df.
Import Qz5d5 Qz5d4 Qz463 Qza1f.
Import Qz1ba8 Qz1b2e Qz1b30 Qz1ba9.
Import Qz17aa Qz1ba7 Qz1b1f Qz1b0d Qzf20 Qzdfe.
Import Qz9b Qz2e9 Qz186a Qz1c2d.
Import Qz102a Qz1c2c.
Import Qz1c24 Qzfaa Qz1bd3 Qz1c25 Qz1e3 Qz95.

Import Qz257 Qz13e9 Qz13d9 Qz13ea Qzf1a Qzf1d Qz274.
Import Qz1cca Qz1ccb Qz1cc8.
Import Qz1c2f Qz13eb Qz1b27 Qz1cb5.
Import Qz3bb Qz11b3 Qzc8c Qz1ccc.

Import Qzf46 Qzf48.
Import Qz130d Qz1bef Qz45f Qz26 Qz7a5 Qz7a6 Qz16b6.
Import Qz1bf7 Qz505 Qz4cb Qz22 Qz27c Qz1e5 Qz1bfa Qz1bf9.
Import Qz13e6 Qzeeb Qze14 Qz1bfe.
Import Qz1c00 Qz1c03 Qz1915 Qz486.
Import Qz489.
Import Qz1c04 Qz1bf3.
Import Qzeef Qz4d4 Qz256 ProtectedGlobal.
Import Qz1bf4 Qz1bf5 Qz4d6 Qz4a1.
Import Qzc4 Qz166 Qz6e2 Qz164 Qz206 Qz203 Qz275 Qzd9.
Import Qz1bf8 Qzb0 Qz4c5 Qzf1c Qz165.
Import Qz8a.
Import Qz754.
Import Qz438 Qz1bf6 Qz1e8.
Import Qz1bee Qzf47 Qz1c0f Qz1bf0 Qz1bff Qz785.
Import Qz1c10 Qz1c11 Qz1c12 Qz1c0e Qz1c0b Qz1c0d Qz1b2b Qz1c07 Qz13e0 Qz13fe Qz13fd Qz1412 Qz1414 Qzf0d.
Import Qz1c19 Qz1c1d Qz1c21 Qz1c22 Qz1bd7.
Import Qzf Qzd Qzb Qz16 Qzfab Qz96 Qz12c Qz136 Qz1e Qz15d Qz15e Qzfc5 Qzef0 Qz769 Qz35c Qzaf Qzf0e Qz2d0 Qz99 Qzb4 Qz1e6 Qz9c Qzd9f.
Import Qz1418 Qz13e7 Qz13e2 Qz13e1 Qz13d3 Qz13e3 Qz122f Qz2e6.
Import Qz11ad Qzd5 Qz352.
Import Qz1419 Qzfda Qz1427 Qzfd9 Qz1d0 Qz1dd Qz2ef Qzda6 Qz9d Qz36b Qz12b Qz190.
Import Qz1c1a Qz1c1b.
Import Qz1c1c Qz192f Qz12ca.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Qz11c Qz11d Qz139 Qz37a Qz8e2 Qz10f1 Qz1057 Qz77f Qz94f Qz71c Qz0 Qz751 Qz746 Qz73f.
Import Qz13b3 Qz1308 Qz130b Qz12f2.
Import Qz1bae.




Import Qz1bc8.

Import Qz1bd0.
Import Qz1bd2 Qz1bd5 Qzfaa Qzfb4 Qz1bd4.
Import Qz1bd6 Qz1bd9.
Import Qz1bda Qz1bdb.
Import Qz1bcb Qz1bdc.
Import Qz506 Qzeed Qzef2 Qzef4.
Import Qz1e4.
Import Qz1bdd Qz1bde Qz1bd8 Qz1bd7 Qz11c0 Qz11be.
Import Qz1bdf Qz1031 Qz160 Qz133 Qz1be0 Qz1be3 Qz1915 Qz48f Qz1416 Qzfda Qz1427 Qzfac Qzfc2.
Import Qz102a.
Import Qz1c23 Qz1c26 Qz1be7 Qz1be5.
Import Qz1bd3 Qz1c24 Qz1c1d Qz95 Qz1bea.

Import Qza07.
Import Qz192c.
Import Qz1bc6 Qz1c19 Qz1c18.
Import Qz1c25.
Import Qz1c27 Qz502 Qz1c28 Qz1c29 Qz1c2a Qz1c2b.

Import Qz1c06 Qz1928.


Import Qz1b13 Qz1af5 Qz1af3.
Import Qz383.
Import Qz1b1b Qz1b07 Qz1acd Qz1700.
Import Qz129.
Import Qz970 Qz1b1c.
Import Qz14dd.
Import Qz1af2 Qz1c6 Qz1b1e Qz1b19.

Import Qzdee Qzdf4.



Import Qz1b2c Qz1212 Qz1add Qz1b03.
Import Qz18f.
Import Qz1b0d Qz1b14.

Import Qz1a68.


Import Qzf02 Qz143a.
Import Qz1b32 Qz1b3b Qzda0.
Import Qz17aa.
Import Qz1b47 Qz1b46.
Import Qz1b25.
Import Qz15d0.
Import Qz1ae Qz175.
Import Qz19b Qz19d Qz199 Qzfe.
Import Qz19c Qz1b5 Qz1b9.

Import Qz1bb Qz1b7.
Import Qz195.
Import Qz1bc.
Import Qz1be Qz1bf.

Import Qz510.
Import Qz511 Qz1ad.

Import Qz51f Qz5c1.
Import Qz19a Qz1ac9 Qz16fe.
Import Qz1aca Qz16fd Qz579.
Import Qz1ccf Qz1acb.
Import Qz519 Qz517 Qz1ac Qz51d Qz51c Qz1ab.
Import Qz524 Qz1aa.
Import Qz198 Qz52c Qz515.
Import Qza10 Qza0e.
Import Qza13 Qze03 Qz592 Qze19.
Import Qzd90 Qz53c Qz55d Qz531 Qze1a Qze1b Qze1c Qza0d Qze1e Qz53d Qz318 Qze24 Qz537.
Import Qze25 Qze2c Qze1f.
Import Qze2d.
Import Qze2e Qze2f.

Import Qze52 Qze4e Qze51.
Import Qze59 Qze34.
Import Qz9a2.
Import Qze61.
Import Qze65 Qze62.
Import Qz7f5 Qz382.
Import Qz1cca Qz1ccb.
Import Qzf41 Qzf42 Qzf44 Qz798.
Import Qzf45 Qz1411.
Import Qz13e0 Qz13e7 Qz13d3.
Import Qz1bcf Qz1bb6 Qz1bef Qz16b6 Qz98d.

Import Qz1c6f Qz1bfc.
Import Qz1c07 Qz1b2b Qz1bf3 Qz121f Qz486.
Import Qz1c00 Qz13b8 Qz1bfd.
Import Qz16b7 Qz130d Qz8a6 Qzd44.
Import Qz1412 Qz13fe Qz1410 Qzeec Qz13fd Qz192e Qzef3 Qz192f.
Import Qz1931.
Import Qz1c10 Qz1b2e Qz1b1f Qz1b26 Qz1b1d Qz1b21.
Import Qz19ce Qz1c13 Qz1a35.
Import Qz1cef.
Import Qz1c78.




Import Qz9ea Qzda4 Qz7cd.

Import Qz97d Qz97a Qz13c3 Qz13c4 Qz13c5.

Import Qz1cf1 Qz1ba6 Qz1b20 Qz1b17 Qz1c60 Qz1b29 Qz1b1a.
Import Qz1b4a Qz1b31.
Import Qz1b27 Qz1b30 Qz13e3.
Import Qz111c Qz13e8 Qz1b7d.
Import Qz1cb4 Qz1ba7 Qz1c5b.
Import Qzd08.
Import Qza2a Qzb48 Qzb49 Qzb33.





Import Qz9d8 Qz9d9.

Import Qzb2d Qzb2e Qzb4a Qzb2f.
Import Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7.
Import Qzcb8 Qzcad Qzc81.
Import Qzce8 Qzce7 Qz2be Qzceb.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f Qzd5d Qzd5b Qzd60 Qzd71 Qzd72.
Import Qzd73 Qzcef Qzd74.
Import Qzd69.
Import Qzd8a Qzd97.
Import Qze79 Qze0f Qzd0f.

Import Qz1173 Qz1163.
Import Qz1174 Qz1171 Qz1177 Qz116d.
Import Qz1182 Qz1184 Qz11a0 Qz119f Qz11a4 Qz11a6 Qz11a7.
Import Qz4cf Qz4ff Qz423.
Import Qz1ba Qz972 Qz277 Qza8.
Import Qz278 Qz982 Qz27b Qz4fe Qz2ce Qze07.
Import Qze08 Qze09 Qzdac Qzdab.
Import Qze0a Qze05 Qz4f7 Qze0c Qzddc Qzdd4.
Import Qzf65 Qzf67 Qzf74.
Import Qzf73 Qzf77 Qzf78 Qzf76 Qzf75.
Import Qzf7d Qzf7f.

Import Qzfa6 Qzfa7.
Import Qz11bd Qz11c9 Qz11c6 Qz11ce Qz11d3.


Import Qz11d5 Qz11b9.


Import Qzf86 Qz985.
Import Qzf87.


Import Qzfa2.
Import Qzfa4.
Import Qzfa5 Qzfa3.
Import Qzfa8.
Import Qz11d7.
Import Qz10bb Qz11e7 Qz11d6.

Import Qz1cf6 Qz11e8.

Import Qz13d0.

Import Qzf56 Qz1cf7.
Import Qz1d5f.
Import Qz1cbb Qz1d60.
Import Qz1d61 Qz1d64.
Import Qz1d65 Qz1d66 Qz1d5d Qzf69.
Import Qz1d67 Qz1d6b.
Import Qz1d6e Qz11d4 Qz1d54.
Import Qz1d73.
Import Qz1d74 Qz357.
Import Qz1b7f Qz1d75.
Import Qz1d76 Qz11c1.

Import Qz1d77.
Import Qz1d78 Qz482 Qz2df Qz47f.
Import Qz1d84.

Import Qz1ced Qz1cee Qz1cf0.

Import Qz25f.

Import Qz116f Qz116e.
Import Qz1cce Qz1ac0 Qz1ccd.
Import Qz166 Qz4c5.

Import Qz1219 Qz1cea.

Import Qz120d.
Import Qz1cec Qz120e Qz1ceb Qz1cb5 Qz1cc8.
Import Qzf4d Qzf4b.
Import Qz1ae6 Qz121d Qz121b Qz11e9 Qz121c Qzf4f Qzf54.
Import Qz1ae7.
Import Qz13eb Qz11f0.
Import Qz1abe.
Import Qzf88.

Import Qzf89 Qzf24.
Import Qzf98 Qzf99 Qzf8a.
Import Qzf9a.
Import Qz1183 Qz1186.
Import Qz11a8 Qz11ca Qz116c Qz116b Qz1170 Qz11d0.
Import Qz11d2.
Import Qz1c4.
Import Qzf96 Qz11d1.
Import Qz1ccc Qz1418 Qz11ad Qzfc5 Qz13e2 Qz13e1.


Import Qz192 Qze01 Qze00.
Import Qze5e Qze33 Qze5d.
Import Qzf13.
Import Qz165a Qz1650 Qz15fd Qz1659.
Import Qz1639 Qz1657 Qz163d Qz160b.
Import Qz163a Qz17c6 Qz1651 Qz1635.




Import Qz951 Qz952.
Import Qz95a.
Import Qz7d9.
Import Qz1f44 Qz1d86 Qz1725 Qz1f45 Qz1cd0 Qz1a87 Qz157f.
Import Qz30d Qz467 Qz259.
Import Qz469.

Import Qz46b Qz7aa Qz7ac Qz7a9 Qz7c6 Qz7c9 Qz337 Qz7c8 Qz7c5.
Import Qzed Qzc1 Qz12 Qze.
Import Qz14 Qz45b Qz13 Qz1f1.
Import Qz468.

Import Qzec3.
Import Qz488.

Import Qzec4.
Import Qzf80.
Import ReachReturning Qzf9c.


Import Qzf30.
Import Qz208d Qz1f46 Qz1d85.
Import Qzf9b.
Import Qzee9.
Import Qzf82 Qze15 Qze14.

Import Qzdaa.
Import Qz1ff Qze06 Qzf34 Qz963.

Import Qzf84.
Import Qzd6 Qz2d9.
Import Qz2d6.
Import ReachKey Qzfa9 Qzf9e Qzf9d Qzf83 Qz2da.
Import Qz5ef Qz85d Qz30e Qz79e Qz381.
Import Qz463 Qz464.
Import Qz98a Qz1f2 Qzd2.
Import Qz98b Qz79f.
Import Qz98c Qz990 Qz994 Qz7fa.

Import Qz995.
Import Qz4d4 Qz4a4.
Import Qz960 Qz1e8.
Import Qz961 Qz250 Qz490.
Import Qz962.
Import Qz986 Qz279.


Import Qz19e Qzfc.
Import Qz2091 Qzf7e Qz1e5 Qzf85.


Import Qze29 Qz518.
Import Qzf10 Qze6c Qze73.


Import Qz2093 Qz2092 Qz2090 Qz208f Qz1930 Qz1f40 Qzf81.
Import Qzf58 Qz70 Qzf64 Qzf3a Qzeeb Qzf63.

Import Qz1bb0 Qz1bb3 Qz1bb4 Qz1bb2 Qz47d Qzf62 Qz33d.

Import Qz1bb9 Qz1719.
Import Qz1bc0 Qz1bc3 Qz171a Qz1bc4.



Import Qz209c Qz209a Qz2099 Qz2098 BBCall Qz2095 Qz2094 Qz209d Qz1bb5 Qz1bd1 Qz1bcc Qz1bca Qz1bc5 Qz1bba Qz1bc9 Qz1bb1 Qz95c.


























Import Qz2c88.




Import Qz7b3 Qz7ce Qz34b Qz7b1.
Import Qz9b0 Qz9b1 Qz9c8 Qz11.
Import Qz9d4 Qz9dd Qz4b5.
Import Qz462 Qz9e1 Qz849 Qz7f3 Qz988.
Import Qz9fb.
Import Qza02 Qz9f9 Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd.
Import Qza16 Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz50a.
Import Qzce5 Qz208.
Import Qzc44.



Import Qze77 Qze7a.


Import Qze9f.




Import Qzec Qz27c.

Import Qz1579 Qz1585 Qzc41 Qz1567.
Import Qz1583.
Import Qz1777 Qz1779 Qz1789.
Import Qz178a.
Import Qz178b.
Import Qzd9e Qz12e4.
Import Qzc46 Qz125c Qzee5.





Import Qze7c Qze76 Qze7d.
Import Qze86 Qze8a Qz7b0 Qz7b5.

Import Qzed0 Qzea3.






Import Qz112f Qzaff Qz5d1.
Import Qze98 Qzeaa Qz918 Qze9d.

Import Qzf2c Qzf2d Qzf2e.



Import Qzebc.
Import Qzeae.
Import Qz1164 Qz1162 Qzf14 Qzeb0.
Import Qz1165 Qz1166 Qz1167 Qz1168.
Import Qzed4 Qzed3.
Import Qzed6 Qzed8.
Import Qz115a.
Import Qz1150.
Import Qze12.


Import Qzdfb Qz465 Qz30a Qzd22 Qzd2e Qz9f8 Qzd2d.

Import Qz5be Qz51e Qz5c7 Qz7e9 Qz7e7.
Import Qz1b6 Qz5c6 Qz55b.
Import Qz3cf Qz1a1.
Import Qz989.
Import Qz9cd.
Import Qzafd.
Import Qze84.

Import Qze11.
Import Qzea5.
Import Qzeb8.

Import Qzebe Qzecb.
Import Qzecc.

Import Qze02 Qz9a9.

Import Qzea7 Qze13 Qzea8 Qze0e.
Import Qzeaf Qzeb1 Qzeb3 Qzeb5 Qze96.
Import Qz339 Qz9ec Qz7d6 Qz25e Qz87a Qz950 Qz7da Qz7b2 Qz9f0.
Import Qz9f1 Qz7f1 Qz9f2.
Import Qz9e8 Qz9f3 Qz345 Qz349 Qz7f7.
Import Qzd9a Qz9f6.
Import Qzd24.
Import Qzde2 Qzde3 Qzda1 Qz206.
Import Qz9e7.
Import Qzb17 Qz9ad.
Import Qzde5.
Import Qzde6 Qz10f Qz112.

Import Qz99.
Import Qza27.
Import Qz105.
Import Qz13b Qz1b8.
Import Qze97 Qz1e6.
Import Qz525 Qz5c2 Qz5c0.
Import Qze99.
Import Qzeab.
Import Qzead.
Import Qz165 Qz164 Qz203 Qz200 Qz275 Qzfa Qz6f.
Import Qz356 Qz2dc.
Import Qz18e Qz2d3.
Import Qz207 Qz2e7 Qz35a Qz35b Qz2db.
Import Qz35d Qz360 Qz35c.
Import Qz361 Qz362 Qz363.
Import Qz366.
Import Qz36c Qz374.
Import Qz37b.

Import Qz782 Qz786 Qz781 Qz479.
Import Qz4af.
Import Qz78a.




Import Qz1df.




Import Qz858.

Import Qz85f Qz860.






Import Qzeb2.



Import Qz1c0.
Import Qz5d8 Qz633 Qzc8c Qz432.
Import Qz17db.
Import Qz17df.
Import Qzea4 Qze8c Qzdea Qze94.
Import Qzf2b.



Import Qz114f Qzea6 Qzea9 Qzeb6 Qzebd Qz1172 Qzecd Qz11ee Qzed9 Qzeda Qz115b Qzed5 Qzeb7 Qz115e Qz17dc Qz17e0 Qzece Qz115c Qz115f Qzedb.
Import Qz17e1.
Import Qz2c8a Qz2c89.



Import Qz13c7 Qz87e.






















Import Qz17e3 Qz17da.



Import Qz50f.

Import Qz9ca.



Import Qzcf0.

Import Qzd02.



Import Qze75 Qz9aa Qz9d5 Qz9d3 Qzd1a Qz822.
Import Qzafb Qzd0e.
Import Qzdfc Qze7b.
Import Qze7e Qze80 Qze81 Qze85.
Import Qze89.
Import Qzea2.


Import Qzd7c.




Import Qz9e9.

Import Qzd04.
Import Qz17e8.

Import Qz9ab.

Import Qzcf7.
Import Qzd76.





Import Qzd14.


Import Qzd7e Qz1459.
Import Qz17ec Qz17ed.


Import Qz9af.

Import Qz9fa.
Import Qzcf9 Qzcfb Qzcfa.
Import Qz9cb.

Import Qz17eb Qz17ea.


Import Qz310 Qz33e.
Import Qz33f.
Import Qz341 Qz342 Qz1d5.
Import Qz34d Qz1d4.
Import Qz34f.
Import Qz306 Qz307.
Import Qz308 Qz309.
Import Qz17f0 Qz17f1 Qz2c86.

Import Qz209f Qz209e.
Import Qzddd Qz2e4.
Import Qz17e9 Qzd9b Qzde0.
Import Qz9d6 Qz2005 Qzd8c.
Import Qz1e3a Qz18bf Qz156e.


Import Qz1ffd.

Import Qz2000.
Import Qz2003 Qz2008 Qz2c8d Qz1dc9 Qz1ebe Qz1b3f.
Import Qz5e2 Qz2002 Qz1fff.
Import Qzea0.
Import Qzf66 Qz18d2 Qz191.

Import Qz2007 Qzf57.
Import Qz2c8e.


Import Qz2c90.
Import Qz2c8f.
Import Qz859 Qz2e6.
Import Qz13c6 Qzef8 Qz4c7.
Import Qz1b3d Qz1b3e Qz1b40 Qz11fa Qz1b41 Qze6e Qz85a Qz853 Qzef7.
Import Qz48a Qz78d Qz790 Qz78b Qz9c.
Import Qz12b Qz795.
Import Qz789 Qz796.
Import Qz79b.

Import Qz7a4 Qz84f Qz850 Qz852 Qz377 Qz7a6.
Import Qz863.
Import Qzda2 Qz999.
Import Qze95 Qzb12.
Import Qz861 Qz866 Qz867 Qz868 Qz865.
Import Qz870 Qz869 Qz875.
Import Qz4db.
Import Qz2ca Qz1ee.
Import Qzebf Qzddf.
Import Qz324 Qz9eb Qzec0 Qzd29 Qzec1 Qz2e3.
Import Qzdfd Qz5dd.
Import Qzedd Qz86f Qz340.
Import Qzf0c Qzda6 Qz4ae Qzecf.
Import Qz122f.
Import Qz197c Qz115d Qz873 Qz872 Qz788 Qz466 Qz46c.
Import Qz1b3c Qz1b34 Qz1feb Qz2018 Qz1230 Qz1b33 Qzeb.

Import Qzf11 Qz19b8 Qz1ae8 Qzf31 Qzf32 Qzf0e Qz27d Qzef0 Qz17e2 Qz1762.
Import Qzf33.
Import Qz2d2 Qz2c6.
Import Qz2d4 Qz373.
Import Qz375 Qz202 Qz378 Qz36a.
Import Qz4b9 Qz4bc Qz285 Qz2e8.
Import Qz4bb.
Import Qzee3 Qzb04 Qzee2 Qzee1.
Import Qzee4 Qzf79 Qzf7a Qz376.
Import Qz2c87 Qzf7b Qzf38 Qz1ae5.
Import Qz256 Qz78e.



Import Qz18d6 Qz1e3d Qz791 Qzde1 Qz85b Qz793 Qz37d Qz255 Qz1e39 Qz1e3c Qzed2 Qz4f8 Qz36b Qz45f Qz196e Qze16 Qz18bb Qz18c0 Qz1e32 Qz1e34 Qz18d5 Qz1839 Qz9f5 Qz9f4 Qze9e Qzdfe Qze92 Qzed1 Qz3bb Qze91 Qzda3 Qz312 Qz3ba Qz2c4 Qz34c Qz26 Qz7ca Qz1e33.
Import Qz18de Qz1e42.
Import Qz1e3b.
Import Qz1e41 Qz1e44 Qz18ea Qz1847 Qz1518 Qz9cc Qz1e45 Qza01 Qz18fd Qz1e46 Qzeb4 Qz1e47 Qz18e1 Qz876 Qz79d Qz79c Qz7a2 Qz7a3.
Import Qz1e48 Qz1e50 Qz1e5b Qz1dbd Qz1e51 Qz1e53 Qz1e4e Qzec5 Qz864 Qz1e4b Qz1e4a Qz1e49 Qz1e4d Qz1e54 Qz7a1 Qz18df.

Import Qzf43 Qz489 Qz785.
Import Qz18d7 Qz78f Qza2 Qz12dc.


Import Qz144a Qzd79 Qzd78 Qz89e Qz84b Qz848 Qz84d Qzd8b Qzd7f Qz9a7.
Import Qz1532 Qz1508 Qz1457.

Import Qz15db Qz15de Qz15d3 Qz15df Qz1454 Qz15af.
Import Qz844 Qz15d2 Qz846.
Import Qz1da7 Qz15e2.
Import Qz1da9 Qz49f Qz4a1 Qze8f.
Import Qz85c.
Import Qz1dc1 Qz1da8 Qz49e.
Import Qz1dc2.
Import Qz209 Qz505.
Import Qz1dc6.
Import Qz1dc7 Qza14.
Import Qz1de3 Qz1f78 Qz95b Qz1790.

Import Qz350 Qz351.
Import Qz352 Qzb4 Qz353 Qzaf Qzd7 Qz355 Qz4b0 Qz2e2.
Import Qz4b1 Qz4b6 Qz137 Qz311.
Import Qzde4 Qz957 Qz1008.
Import Qz1019 Qzefa Qz2d0.
Import Qz30f Qzc4 Qz959 Qz487 Qz9c9.
Import Qz987 Qz18dc Qzd12 Qzd13 Qz9a8 Qz34e Qz7ad Qz9ee Qze83 ProtectedGlobal Qz258.
Import Qz459 Qz1d6 Qz348 Qz190 Qz18dd Qz79a Qzde9 Qzde8 Qz9cf Qzcfe Qz794 Qz799 Qz8e Qz509 Qz9d Qz787 Qzde7 Qzd9f.
Import Qz101c Qz2006 Qz2c8b Qz101b Qzd9c Qzd9d Qz33b Qz4b2 Qzdde.
Import Qz1e5c.
Import Qz85e.
Import Qz1e87 Qz1deb Qz1dec Qz1cae Qz1e5d Qz197e.
Import Qz1de4 Qz1de5 Qze0d.
Import Qz1974 Qz1029.
Import Qz1e60 Qz2c91 Qz1de2 Qzd5 Qz1dc4 Qz1daa Qzd77.
Import Qz2c92 Qz2c94 Qz1e5e Qz1e5f.
Import Qz1dac Qzd75 Qz1dab Qz483 Qze93 Qz87b.
Import Qza1 Qz1791 Qz1265 Qz2c1 Qzfc9 Qz17d9.
Import Qze6d.
Import Qz1e08.
Import Qz1739 Qz172c.
Import Qz174a Qz1794 Qz1793 Qz162b Qz1629 Qz170b Qz281 Qzd6c.
Import Qzd7b.
Import Qz1607 Qzf1f Qz769 Qz136.
Import Qzc42 Qz2e9 Qz2c0 Qzd9 Qz17f3 Qz17fe Qz150d Qz197 Qz81f Qz248 Qz17f5 Qz1800 Qz17ff Qz1810 Qz180c Qz45e Qz96 Qz953 Qz128 Qz5d6 Qz5d4 Qz5d5 Qz30c Qz5cd Qz428 Qz1d1 Qzb0 Qz12a5 Qzc45 Qz7b4 Qz8a Qz5ce Qz157b Qz22 Qzb1 Qz847 Qz818 Qz1db Qzc0 Qz7d2 Qz1e2 Qz1755 Qz5cc Qz1867 Qz1869 Qz1d9 Qz12ce.
Import Qz186a Qzc7 Qz81e Qz19f Qz1450 Qz1ae9.
Import Qz1e61 Qz1795 Qz1e62 Qz1e63 Qz1210 Qze6a.
Import Qz17de Qze66 Qz13fc.
Import Qz15dc Qz15da Qzf20 Qzd80 Qz156a Qz15d1 Qzd7d Qz15dd Qz1564.

Import Qz18c5 Qz1773 Qz1900 Qz1770.
Import Qz1509 Qz18ff Qz176d Qz18cb Qz18cc Qz1e64 Qz176e.
Import Qz1e65 Qz1e66 Qz1e67.
Import Qz15d4 Qzd7a Qz14fe Qz14fd Qz1507 Qz14d4 Qz1505 Qz152a Qz14eb Qz1445 Qz143e Qz15d5 Qz257 Qz1dd Qz2ef.
Import Qz15d6 Qz15d9.
Import Qz15d7 Qz143c.
Import Qz1938.
Import Qza12 Qzd81 Qzd8d Qza0c Qz1502 Qza11 Qz145a Qzdff Qz80c Qz819 Qz1a0 Qz1d0 Qz12c Qz9b Qz1bd Qz1e3 Qza0 Qz1e Qz15 Qzf Qzd Qzb Qz3c6.
Import Qz1615 Qze35 Qzf12 Qz1605 Qz1731 Qz81a Qz81b Qz5bd Qza0f Qzf8b.
Import Qz18b4.
Import Qz1939.

Import Qz15e4 Qz15e9 Qz80b Qz81c.
Import Qz18c3 Qz1569.
Import Qz1e68 Qz193a Qze32 Qz817 Qze2a.
Import Qz1e69 Qz1e6a.
Import Qz19cf Qz19cd Qz1565.
Import Qz1e6b Qz1e6c Qz17dd Qzf0f.
Import Qz18ce Qz1e76.
Import pan_commonProps.
Import Qza01 Qz150d Qzd71 Qzd5b.
Import Qzd7f Qzd77 Qz1508 Qz1532 Qz150a Qz1459 Qzd74 Qzd79 Qz1448 Qz1457 Qzcef.
Import Qz1568.
Import Qze00 Qze01 Qze03 Qz14aa.
Import Qz14fe Qzd6c Qzdee Qz1566.
Import Qz1565.
Import Qz156a Qz176d.
Import Qzd8d.




Import Qz1569.
Import Qz1a17 Qz1a16 Qz1683 Qz19f9 Qz19a Qz19e7.
Import Qz1a18 Qz1770 Qz1564 Qz1507 Qz1509 Qzd78 Qz197e.
Import Qz849.


Import Qz1dec Qz1dea Qz1e5e Qz1daa Qz1deb Qz1de9 Qz1de3 Qz989 Qz5c2 Qz5c0 Qz1c Qz1a79 Qz7f2 Qz9a2.
Import Qz1a25.
Import Qzf0f Qz1a23.


Import Qza0f Qzd8c.
Import Qz1e61 Qz19cd.

Import Qz1e6b Qz1e7c Qz1ef5 Qze9e.
Import Qzf11.
Import Qz1e77.
Import Qz1efc.
Import Qz1efd Qz1efb Qz1f78 Qz1790.
Import Qz2c93 Qz2c96 Qz1f02 Qz174f Qz1e01 Qz2c94.

Import Qz2c99 Qz2c98 Qz2c97.


Import Qzf1f Qz769.
Import Qz18d6 Qz18d7 Qz18ce Qz1773 Qz18d5 Qz15af Qz79a Qz79c Qz799 Qz18d9 Qz12dc Qz95a Qz17d4 Qz13fc Qz3bb Qz7a2 Qz7a3.
Import Qz7a1 Qz18da.
Import Qz18db Qz18de Qz18e0.
Import Qz18d2 Qzd7d.
Import Qz137.
Import Qz1d1 Qz1cad.
Import Qz3ce ProtectedGlobal Qz348 Qz24e Qz754 Qzdaa.
Import Qz258 Qz1030.
Import Qz18e1.
Import Qz970 Qza2d Qzd5 Qz13b Qz8a.
Import Qz10c1 Qz2c1.
Import Qz13f1.
Import Qz13f2 Qz3c6 Qz10c4.
Import Qz13f3 Qz1002.
Import Qz142f Qz10c5 Qz7d6.
Import Qz1430 Qz9c Qzc4.
Import Qz1000 Qz822.
Import Qz7da Qz19d.
Import Qz1432 Qz7ce.
Import Qz1433 Qz1437.

Import Qz1438 Qz82b.
Import Qz1439.
Import Qz143d Qz1436 Qz1431.
Import Qz143e Qz143b.
Import Qz83a Qz143f Qz1444.
Import Qz1445.
Import Qz1447 Qz14d3.

Import Qz14d5 Qz14b3.
Import Qz14d6 Qz14c5 Qz14d7.
Import Qz14d8 Qz14da Qz14d9 Qz14e1.
Import Qz14e6 Qz14e9 Qz14ed Qz14f4 Qz143c Qz13fa.
Import Qz14f5 Qz14ca Qz14cf Qz143a Qz14ce.
Import Qz14f9 Qz14e7.
Import Qz14fa Qz14fb Qz1b8.
Import Qz14fc Qz14d4 Qz14eb Qz1446.
Import Qz197f Qz19cf Qz18cb Qz18e3.
Import Qz14fd Qz1e5d Qz145a.
Import Qz1ef7 Qz1e78 Qz14ff.
Import Qzd80 Qz84d Qz84b Qzc45 Qzd81 Qzd7b Qz89e.
Import Qz1210 Qzdff Qzf20.
Import Qz1e62 Qz176f Qz192c Qz1ae9 Qz1ef6.
Import Qz9d9 Qz9a9 Qz818 Qz817.
Import Qza02.
Import Qza04 Qza05 Qza03 Qz80b Qz80c.
Import Qza06.
Import Qza08 Qza0a.
Import Qza0b Qz83c.
Import Qz1b6 Qz19f Qz81b Qz1c0 Qz1bd.

Import Qza11.
Import Qza07 Qz848 Qz81f.

Import Qz1efa Qz1ef9 Qz1e5f.
Import Qz1dc0 Qz1da9 Qz1dc1 Qz1dc2 Qz1da8 Qz85c Qz847 Qz1dc3 Qz1dc4 Qz1dab Qz505 Qz1700 Qz180c Qz45f.
Import Qz1dc5 Qz1dc8 Qz1dac Qz1dc7.
Import Qz1dc9 Qz1dde Qz186a Qzc42 Qza12 Qz819 Qz81e Qza0c.
Import Qz1de0 Qz1de1 Qz1de2 Qz1de4 Qz1de5 Qza2 Qz78f Qza0 Qze0d.
Import Qz1de6 Qz85b Qz79d Qz85e Qz257 Qz37d Qz5bd Qz2da Qz79b.
Import Qz1de7 Qz17de Qze32 Qz1791 Qzd75.
Import Qz1de8 Qz1e02 Qz1e03 Qz1e04 Qz1e0a.
Import Qz1e29 Qz1e22 Qz1e23 Qz1e25 Qz5d8.
Import Qz1e27.
Import Qzc7 Qz1ee Qz3d4 Qz2e9 Qz11 Qz509 Qz181b.
Import Qz110d Qz351 Qz16e9.
Import Qz1821 Qz1818 Qz16e0 Qz34e Qz310 Qz342 Qzcc5 Qz1d4.
Import Qz16eb Qz8d0 Qz16df.
Import Qz1824 Qz16dd.
Import Qz1826 Qz1827 Qz1031.
Import Qz1828 Qz1829.
Import Qz1822 Qz1823.
Import Qz1e2a Qz1e2b Qz182a Qz16ee Qz16e7 Qz1825 Qz7a5 Qz7a6 Qz7b2 Qz16de Qz427 Qzefb Qz1265 Qz192f Qz4a1 Qz49f.
Import Qz1192 Qzf Qzd Qz1d0 Qz1dd Qz30f Qz1e3 Qz9b Qz255 Qz2ef Qz16fb Qz1c9f Qz79f Qz1029 Qz1697 Qz1e2 Qz1ca8 Qz1ca5 Qz1ca9 Qz1a0 Qz96 Qz125c Qzb Qz12c.
Import Qz1c9c Qz1c9b Qzfc9 Qz102a Qz3de Qz16c8 Qz1e Qz169d Qz136 Qz16f8 Qz16a3 Qz1cac Qz1c95 Qz8e Qz9d Qz306 Qz13ba Qz1038 Qzb0.
Import Qz7d2 Qz953 Qz5d4 Qz7b4 Qz5d5 Qz5d6 Qz432 Qz1283 Qz248 Qz459 Qz1cae.
Import Qz45c Qz5ef Qz15 Qz462 Qz45e Qz26 Qz45d Qz428 Qz5d7 Qz633.
Import Qz785 Qz1248 Qz1974 Qza1 Qz483 Qz487 Qz1e1e Qz1e1f Qz1e0b Qz1e0c Qz954 Qz256.
Import Qz1e2d Qz1e2c Qz1e20 Qz1e21.

Import Qz1e16 Qzefb Qz1e1a Qz1e1d Qz1e19 Qz3d8 Qz1e12 Qz1e14 Qz1caa Qz1c92 Qz1c91 Qz1ca7.
Import Qz1791 Qzfc9 Qze32 Qz87b.
Import Qzf12 Qz7f5 Qz17d9 Qzd8d Qza0f.
Import Qz1a0e Qzd7b Qz1bd Qz163e Qze93.
Import Qz459 Qz1248.

Import Qz2be Qz9af Qz84f Qz7d2.
Import Qz1e27 Qz1dc0 Qz1dc1 Qz1e5f Qz1e7c Qz1e7b Qz1dac Qz1e03 Qz85c Qz1e81 Qze0e Qzd6c Qzd6e Qz45f Qza01 Qzd02 Qz5d5 Qze13 Qzd77.
Import Qz1e82.
Import Qzcbc Qz7a6 Qz9fb Qz9f7 Qz34e.
Import Qz200.
Import Qz1033 Qz1283 Qz953 Qz102a Qz1029 Qz1038.
Import Qz1de3 Qz10e2 Qz1dff Qz1974.
Import Qz1e00 Qz8a Qz4a3 Qz2fc Qz16f2.
Import Qz7ad Qz1dc7 Qz1e06 Qz310 Qz342 Qz174f Qz1e05.
Import Qz1265.
Import Qz1efc Qz1e07 Qz17de Qz1a25 Qz1a23.
Import Qzd81 Qzd80 Qz89e Qz848 Qzd79 Qzd78 Qzd7d.
Import Qz1eff Qzcbd Qza02 Qz9fa Qz7a5 Qz9b0 Qz1dcb.
Import Qz1f01 Qz1efe Qz1e1e Qz1de8 Qz1b7c Qz125c Qz1ef6 Qzf1f Qz769 Qz19cd.
Import Qz1dab Qz847 Qza12 Qzd75 Qza0c Qz5bd.
Import Qzd7a.
Import Qz1efa Qzdff.
Import Qz7a1 Qz186a Qz13fc Qz180c Qz1b8 Qz1d1.
Import Qz754 Qz5cd Qz343 Qzbf.
Import Qz137.
Import Qz8e Qz16e8 Qzdaa.
Import Qz2c1 Qz2e9 Qz1d9 Qz80b.
Import Qz251b Qz1cad Qz1cae.
Import Qz1e77 Qz1e6a.
Import Qz1efd Qz2c9a.
Import Qz2c9b Qz1de9 Qz176f.
Import Qz865 Qz988 Qz989 Qz994 Qz1db Qz209 Qz990 Qz993 Qz998 Qz876 Qz991.
Import Qzd21 Qzec7 Qzec6 Qzec5 Qzec8.
Import Qz250 Qzafe Qz822 Qza27.
Import Qz18e1 Qzaf Qz2ca Qz4db Qz867 Qz4a1 Qz49f Qz49e Qzb0 Qz1e Qz785 Qzf20 Qz18d5 Qz15af Qz819 Qz18ce Qz1773 Qz18cb Qzc42 Qzc45 Qz96 Qz255 Qz2ef Qz26 Qz864.
Import Qz79d Qz18eb Qz505 Qza0 Qz18d7 Qze0d Qz18fb Qz969 Qz17d4 Qz1e2.
Import Qz9cc Qz487 Qz987 Qz18dc.
Import Qz18fc.
Import Qz787 Qz37b Qz782 Qz786 Qz489 Qz483 Qz1d0 Qz1dd Qz30f Qz257 Qz37d Qz3c6 Qz375 Qz959.
Import Qzf Qzb Qz9a.
Import Qza1 Qza2 Qzd.
Import ProtectedGlobal.
Import Qz22 Qz18e Qz136 Qz99 Qz9d Qz12c.
Import Qz2c9c Qz18fd Qz1f00 Qz95a Qz258.
Import Qz30a Qz1857 Qz306 Qz5d7 Qz633 Qz5d8 Qz5d6 Qz432 Qz5d4.
Import Qz30c Qz15 Qz79e Qz463 Qz464 Qz1ee Qz309 Qz248 Qz12dc Qza14 Qz1e3 Qz9b Qz1a0.
Import Qz1f02 Qz1e01.
Import HostMemory.
Import Qz1bec Qz1beb Qz1be9 Qz207 Qz2df Qzf59 Qzfe5 Qz959 Qz1026.
Import Qz1bed Qz487 Qzef0 Qz10e5.
Import Qz344.
Import Qz7b Qz22 Qz8e Qz9c Qzd6 Qzbf Qz8a Qzb1 Qz99 Qzd9 Qz171 Qz2c1.
Import Qz420 Qz7c Qz343 Qz10.
Import Qz421 Qz13b Qz1df Qz2c0.
Import Qz2bb Qz2bd Qz2bc Qz258 Qzd4 Qzc4 Qz9d.

Import Qz425.
Import Qz426 Qz427 Qz3da Qz3d7 Qz3d8 Qzd7 Qz1b8.


Import Qz1bee Qz4cb Qz3d4 Qz1ee Qz2e9 Qz506 Qzfd5 Qz16c3 Qz102a Qz1be8.


Import Qzfc9.

Import Qzed Qz3f6 Qz4d4.
Import Qzeec Qz11ad Qz1c24 Qz1bff Qz1bd7 Qz1c2c Qz1418 Qz13e3 Qzfaa Qzfc5 Qz1bd3 Qzeeb Qz1c25 Qz4c5 Qz1c1d Qz95.
Import Qzf2c Qz1175.
Import Qz116b.
Import Qz4a0.
Import Qz16b7.

Import Qz18e2 Qz176e.
Import Qz1e6c.
Import Qz1efb Qz19cf.

Import Qz1901 Qz1e3f Qz18d5 Qz15af Qz18cb.
Import Qz2c9e Qz2c9d Qz1e40 Qzf12 Qz1e7c Qz1569 Qz18c3 Qz1457 Qz19cd Qz1a23.
Import Qz1dac Qz1e5f Qz186a.
Import Qzf20.
Import Qz592 Qza0f Qza0d.
Import Qzdb5 Qzdb0 Qze24 Qzd81 Qze2a Qze32 Qze29 Qzd8d Qzdbe Qz76f.
Import Qze69 Qze01 Qze00 Qzdff.
Import Qz2c9f Qze6a Qzf1f Qz769 Qz1ae9 Qz1c13 Qz18d2 Qz136.

Import Qz174d Qz155b Qz1559 Qz14d4 Qz1564 Qz1508 Qze78 Qzc42 Qzc45 Qzd7b Qz84b Qzd78 Qz848 Qzd79 Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz1bd Qza0.
Import Qz14fe Qz14fd Qz1531 Qz14eb Qz13fc Qz1532 Qz156d.
Import Qz183a Qz1839 Qz150a Qza0c.
Import Qz1813 Qz1529 Qz1580 Qz1537 Qz1591 Qzd12 Qzafd Qzafb Qz1578.
Import Qz9a9 Qz80b.
Import Qz1888 Qz188a Qz1889 Qz19f.
Import Qz1899 Qz1898 Qz1897 Qzd7a Qzf8b Qz145a Qz849 Qz89e.
Import Qz81e Qz9a4 Qz839.
Import Qz817 Qz81a.
Import Qz9a5.

Import Qz83c Qz525 Qz81f.


Import Qz9a7 Qz822.
Import Qz1e78 Qz1ef6 Qz14ff Qz1ef8 Qzf0f.
Import Qz1ef9 Qz1ef7.
Import Qz1f01.
Import Qz1efa.
Import Qz1d86.
Import Qz1169 Qz1176.
Import Qza07.
Import Qz1e62 Qz2ca0 Qz1d8e Qz116a Qze0e.
Import Qz2ca1 Qz2ca2 Qz9a8.
Import Qz1177.
Import Qz7a5 Qz1de8 Qz1e02 Qz1e03 Qz1e04 Qz1e0a.
Import Qz1e79 Qz18fb Qz969 Qz192f Qzefb Qz30a.
Import Qz1e7a.
Import Qz46a Qzd5.
Import Qzff7 Qz10ba Qzffe ProtectedGlobal Qz7b5.
Import Qz1e28 Qz1e27 Qze93 Qz87b Qzc7 Qz7f7.
Import Qz1e0c Qz1e2d Qz1dc2 Qz1dc1 Qz1cae Qz1029 Qz85c Qz1dc7.


Import Qzd24 Qzff5 Qz428 Qz7d6.
Import Qzff6 Qz10bd Qzfff Qz45d Qz34b.
Import Qzc93 Qz10dc Qz10be Qz10bf Qz1107.


Import Qz1f00 Qz18e1.
Import Qzcff Qzcfe Qz9d3 Qz9d1 Qz5d1 Qz9d4 Qzcac.
Import Qz8a5.
Import Qzd2d Qz1f02 Qzd01.
Import Qz1f03.
Import Qz79e Qz7a0.
Import Qz5ef.
Import Qz648 Qz647 Qz422 Qz424 Qz11 Qz49e Qz49f.


Import Qz876 Qz4b2 Qzd29 Qz79a Qz96.
Import Qz852 Qz312 Qz79d Qz867 Qz4a1.

Import Qz34e Qz342 Qz310 Qz348 Qz5ec Qzb0 Qzb Qz9b0 Qz7b0.
Import Qz1dad Qz10d1 Qzd28 Qzd25 Qz377 Qz7f8 Qz10d0 Qz10c0 Qz1db Qzffb.
Import Qz98c Qzff4 Qz2e3.


Import Qz1e2e.
Import Qz468 Qz872 Qz788 Qz259 Qz3ba Qz463 Qz469 Qz46c.
Import Qz873 Qz869 Qz870 Qz9f5.
Import Qz1dbd Qz18fd.
Import Qz1dbe Qz862.
Import Qzd23 Qz349 Qz5d6 Qz5d4.

Import Qz7d2 Qz7b4 Qz7cd.
Import Qz78f Qza2 Qz505 Qz255 Qz785 Qz489 Qza1 Qz256 Qz795.
Import Qz7a6 Qz7a7 Qz466 Qz84d Qz341 Qz1d6.
Import Qz84e.
Import Qz857 Qz79c.
Import Qz12c Qz5d5 Qz84f Qz2c4 Qzd21 Qzb12 Qz9f7 Qz9af Qzaff Qz858 Qz7a4 Qz850 Qz350.
Import Qz9d8 Qz9cd.
Import Qzeba Qz1314 Qz130e Qzc46 Qz9c3 Qzc8c Qz30c Qz432 Qz9f9 Qzd Qz459 Qz2ef Qz45e Qz8a6 Qzc76 Qzebc.
Import Qz863.
Import Qz7ad Qzb2e Qz1d1 Qzd2a Qz248.
Import Qz18e7.
Import Qz98a Qz9cc Qz257 Qz990 Qz85d Qz45f Qz26 Qz3c6 Qz1e Qz864 Qz9f8 Qz7ca Qz13ce Qz1dd Qz7d9 Qz30f Qz1d0 Qz1e3 Qzf Qz1a0 Qz483 Qz15 Qz1e2 Qzd22 Qzd2c Qz13cf Qz9b Qzd2e.
Import Qz1e2f Qz13d0 Qz991 Qz998 Qz993 Qzaf.
Import Qz1e30.

Import Qz136.
Import Qz2ca3 Qz993.
Import Qz1e31 Qz1f04.
Import Qz18fe Qz1901 Qz1903 Qz18c3 Qz81c Qzd80 Qzd7d Qzd77 Qzd24 Qzc45 Qz848 Qz84d Qz89e Qz96 Qz819 Qz1bd.
Import Qz18df Qz18dc Qz7f2 Qz310 Qz850.
Import Qz202 Qz375 Qz983 Qz1ba.

Import Qz2ca1 Qz1904 Qz988 Qz987.
Import Qz18ea Qz9cc Qz785 Qz489 Qz505 Qza2 Qza0 Qz487 Qz483 Qz78f Qz1e Qz15 Qz1dd Qz2ef Qzdfe Qz1a0 Qz18bb Qzf20 Qz13fc Qzb Qzf Qzd Qzb0 Qz18fd Qz18fb Qz969 Qz18e1 Qz95a Qz258 ProtectedGlobal Qz49f Qz12dc.
Import Qz2ca5 Qz2ca4.
Import Qz2ca6 Qz18eb.
Import Qz18d7.
Import Qz1e83.
Import Qzefd Qz9b Qz327 Qzc4 Qz459 Qz98 Qz99 Qz25d Qz248 Qz98b Qz954.
Import Qz1d0 Qz1e3 Qz30f Qz957 Qz257 Qz12c Qz8e Qz256 Qz1e2 Qz2e9 Qz255.
Import Qz2ca7 Qz2ca8 Qz1e01 Qz1c2d Qzfc9.
Import Qza1 Qz8a Qz22 Qz2fc Qz186a Qza14 Qz1265.
Import Classical_Prop FunctionalExtensionality PropExtensionality.

Import Qz2ca9 Qz2cac Qz49f Qz1efb Qz1db5 Qz2ca7 Qz1e2 Qz1265.


Import Qz988 Qz987 Qz5c6 Qz5be Qz5bd Qz55b Qz5c0 Qz1c0 Qz5c2 Qz5b4 Qz248 Qz87b Qz795 Qz202 Qza1 Qz255 Qz483.
Import Qz2cad Qz2ca1 Qzf8b Qz989 Qz1ae9 Qz2c9f.
Import Qz85c Qz12ca Qz192f Qze9a.
Import Qz1029.
Import Qz18ce Qz1773 Qz18cb.
Import Qz2c94 Qz1efa Qz176f.
Import Qz1de4 Qz1e01.
Import Qz2c93 Qz1e00.
Import Qz34e.
Import Qz2cae Qz1de5 Qz1de2 Qz18d7 Qza14.

Import Qz251b.
Import Qz1a86 Qz4a9 Qz477 Qz13db Qze0d Qz209.
Import Qz2da Qz4a6 Qz256 ProtectedGlobal Qz258 Qzc4.
Import Qz1a84 Qz822 Qzf11 Qz1163 Qz13b Qzd5 Qzf60 Qz1bd Qz9d.
Import Qz11 Qz424 Qz422 Qz648 Qz428 Qz647 Qz426 Qz3c6 Qz17c2 Qza12 Qza0c Qzdff Qze32 Qze6a Qz769.
Import Qz101.
Import Qz13fc.
Import Qz251c Qz1ea8 Qz186a.
Import Qz15 Qzd Qzf Qz1d0 Qz1dd Qz1e3 Qz1e Qz136 Qzf63 Qz1ea0 Qz1ea1 Qz953 Qzb1 Qzc7 Qz754 Qz7f8.
Import Qz1a88.
Import Qz1ea2 Qz1ea4 Qz1ea5 Qzdfe Qza0 Qz12c Qz314 Qzb Qz2ef Qz9b Qz1a0 Qz96 Qz1ea3.
Import Parameters.

Import Qzdfc Qzdfd.
Import Qz2caf Qz1ea6.
Import Qz7d9.
Import Qz2ca6 Qz2ca5.
Import Qz176e Qz18b8 Qz18bb Qz18bc.
Import Qz18c8 Qz18c6 Qz18c5 Qz1906 Qz1901 Qz18c0 Qz1907 Qz1908 Qz1909 Qz18c4 Qz81c.
Import Qz190a Qz7f8 Qz190b Qzd85 Qzdfe.
Import Qz1e92.
Import Qz1939 Qz1659.
Import Qz1a7c Qz2c9d.
Import Qz14bb Qz145a Qz13fc Qz1457.
Import Qz1532 Qz155a.
Import Qz18e2 Qz1773 Qzf20 Qzd80 Qzd81 Qzd77 Qzd7d Qz155b Qz1559 Qz1770.
Import Qzdff Qzd7b Qz1530 Qz13fb Qz176a Qz2ef.
Import Qz1210 Qz1569 Qz18cb Qz176f.
Import Qz18cd Qz18cc Qzd8d.
Import Qz18e3 Qz1e3e Qz18c3 Qzf12.
Import Qz2c9f Qz2cb0 Qz1e3f Qzf8b.
Import Qz2ca1.
Import Qz2ca0.
Import Qzd98.
Import Qz2cb1 Qz2cad.
Import Qz1e Qz1bd Qz19f Qz829 Qz1dd Qz163 Qzd Qzf Qz827 Qz197 Qzb Qz12c.
Import Qz1d0 Qz15 Qz1e3 Qz5f2 Qz5cd Qz489 Qza0 Qz8e Qzc7.
Import Qzd99 Qz822 Qz171 Qzdea Qz1d1 Qz351.
Import Qz820 Qzd6c Qz96 Qz9d.
Import Qz95 Qzdeb.
Import Qzdec Qz8a.
Import Qzc41 Qz19d Qz13b Qzdf1 Qz1a0 Qzfe Qz1b8 Qzded.

Import Qzdee Qzdf2 Qz1d6.
Import Qzdf3 Qz9c9.
Import Qz190f Qz18d2.
Import Qz1a7b Qze6a Qze32 Qz1605.
Import Qzdf4 Qz1e91.
Import Qz2cb2 Qz1e8d.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a Qz958 HandlerFam3 Qzf09 Qzff0 Qz257 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz953 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qz3c6 Qz1037 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz99 Qz2c1 Qz1026 Qz256.
Import Qz1904.
Import Qz785.
Import Qz78f.
Import Qz2ca4 Qz18eb Qz18d7 Qza14.
Import list rich_list.
Import Qz1264 Qz1257 Qz1d6 Qz98b Qz7a0 Qz502.
Import Qz2ca5 Qz2ca6 Qz2ca4.
Import Qz2ca8.

Import Qz1265.
Import Qz1e79 Qz1dad Qz18fb Qz969 Qze93 Qz4a1 Qz192f Qz483 Qzefb Qz30a Qz432.
Import Qz1ca2 Qz1e8a Qz1e8e Qz795 Qz87b.
Import Qz1ea7 Qz1ea1 Qz1ea8.
Import Qz30f.
Import Qz79b.
Import Qz85c Qz859 Qz858 Qz3f8.
Import Qz1c95 Qz16c3.
Import Qz248 Qz45e Qz15.
Import Qz459 Qz45d Qz428 Qz45f Qza Qz5ef Qz45c.
Import Qz469 Qz7cd Qz7ca Qzaf Qz7ad Qz5d5 Qz464.
Import Qz1eaa Qz1ca0 Qz1ea9.
Import Qz2c1 Qzd Qzb Qz96 Qz1d1 Qzc58 Qz1e Qzb0 Qz2ef Qza8 Qza0 Qz1dd Qz1d0 Qz822 Qz1e3 Qz1a0 Qz1e2 Qzc7 Qz255 Qz9b.
Import Qzf.
Import Qz1194.
Import Qz258 Qz2e9 Qz8e.
Import Qz2cb5 Qzdfe.
Import Qz1e8f Qz2cb4.

Import Qz2cb6 Qz2cb7 Qz2cb3 Qz1de4 Qz2cae Qz1038.
Import Qz2c93 Qz1e00 Qz125c.
Import Qz2cb8 Qz2cb9 Qz2caa Qz2cab Qz2cac.
Import FunctionalExtensionality PropExtensionality.
Import Qz2caa.

Import Qz2001 Qz86a Qz3ba Qz17e3 Qz18d5.
Import Qz377 Qz2e4 Qz5dd Qz9ea Qz9d6 Qz7ca Qzaf Qz25e Qz9eb Qz9f4 Qz34c Qz373 Qz4ae Qz2d0 Qz34d Qz86f Qz2c4 Qz1d6 Qz34f Qz375.
Import Qz136 Qz2d2.
Import Qzff9 Qzd1b.
Import Qzeba Qz8a6.
Import Qz2002 Qz9f5 Qzd2d.
Import Qzcfc Qzcf9 Qzcf0 Qzce7.
Import Qzcfa Qzcfb.
Import Qza0b Qzd04.
Import Qzd39.
Import Qzd6a Qzd70.
Import Qzc4.
Import Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz1d5 Qzb1.
Import Qza2d Qza2e Qza31 Qz8a Qz22.
Import Qzd61 Qzb39 Qz2c1 Qzd16 Qza08 Qzd0b.
Import Qzd62 Qzd65 Qzd33 Qzd38 Qz9d2 Qzd1e Qzd09 Qz2ef Qzd68.
Import Qz350 Qz9cc Qza03 Qzcf4.
Import Qzafd Qz9d8 Qzd03.
Import Qz9cb Qz9e8.
Import Qzd07 Qza07.
Import Qzd71 Qzd69 Qzd08 Qzd78 Qzd79 Qzd80.
Import Qz2cba Qz1e5f.

Import Qz1e80 Qz1dcb Qzd02 Qz9f7 Qz9fa Qz30f Qz5d6 Qz5d4 Qz1bc1 Qz1bc2 Qz45f Qz26.
Import Qz84d Qza01.
Import Qz2be Qzd Qz257 Qz342 Qz9af Qzd6c Qz9b0 Qz1e Qz1dd Qz1d0 Qz9c8 Qz432 Qz7ad Qzd6d Qz34e Qz1e3 Qzf Qz15 Qzd6b Qz84f Qz7d2 Qz9c9 Qz1e2 Qzc7 Qz9b.
Import Qz1e83 Qz190f Qz18bb Qz1ea7 Qz1e8e Qzd7d Qz190a Qz19cd Qz19cf Qz176e Qz1a7b Qz81c Qzd81 Qz3c6.
Import Qz1e81 Qz1518 Qzd6e Qz1f02.

Import Qz2007.
Import Qz2c8f.

Import Qz2c92.
Import Qz188a Qzd85 Qz19f Qzd7f Qz89e Qz848 Qz849 Qzd7b Qz1bd Qza12 Qzc42 Qzdfe Qz1a0 Qz96 Qz84b Qz12c Qzb Qza0.
Import Qz2c97 Qz101c Qzddd Qz2c8b.
Import Qz2c99 Qz2c98.
Import Qz2cbb Qz18c4.

Import Qz2cc0 Qz2d00 Qz2cc9 Qz2cbe Qz2cbf.
Import Qz2d01 Qz2d03 Qz2d02.
Open Scope N_scope.


(* SetDelegationSiteRd with LogArr read from the floors4 scan: no delegation residual; bb51 consumes the shared warming package. *)
Theorem set_delegation_of_rd2 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
invoke_helper_named_s6(strlit "set_delegation")start(lower+1).
Proof.
intros D start U P p s child msg bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Rp Prep Ts Act Fr K Lp Sc Recip en V E site args Here.
intros s1 body ls rt r t1 At P1 Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(AtP:reached Qz15.entry_call start preparation p)by exact(reached_trans _ _ _ _ _ _ Rp(preparation_is_reached p)).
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
assert(Rhead:reached Qz15.entry_call start authorizations_loop head)by exact(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Ren Rcall)Site).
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
End Qz2d88.

Module Qz2d89.
Import Qz18c4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e3a Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.
Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz33f.
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14.
Import extra.
Import Qz1895 Qz189f Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6 Qz2be.
Import Qz18a0 Qz5f6.
Import Qz18a1 Qz1485.
Import Qz18a4 Qzff3 Qz9b0 Qz342 Qz157f Qz1862.
Import Qz2d04 Qz2d18 Qz2d1a Qz188a Qz257 Qzd6e Qz9af Qz1837 Qz188f.
Import Qz2d1b Qz2d1c.
Import Qz2d1d Qz1757 Qz1756 Qz19a8 Qz184e Qzd73 Qzcf0 Qz1865.
Import Qz18b2 Qz186a Qz187d Qz187e Qz1874.
Import Qz18a5 Qz189a Qz1830 Qz2d1e.
Import Qz18b1.
Import Qz183a Qz1869 Qz2005 Qz13fa Qzd6c.
Import Qz2d1f Qz1866 Qz2d20.
Import Qz2d21 Qzdde.
Import Qz2d23 Qz2004 Qzf20.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qz96 Qz1bd Qz9cc Qz3c6.

Import Qz2d10 Qz2217 Qz1847 Qzd44 Qz1580 Qzd02 Qz2226.
Import Qzb4d.
Import Qz15 Qz1d0 Qzf Qzd Qzb Qz1e Qz2ef Qz1e3 Qz45f Qz26 Qz459 Qz1dd Qz7ca Qz953 Qz30c Qz1e2 Qzcfb Qz208 Qzd37 Qzd35 Qz9ab Qz150d Qz1752 Qz1753 Qzd6a Qz12c Qz1a0 Qz9b Qza16 Qz248.
Import Qz3ce Qza0 Qz150c Qz1754 Qz1488.
Import Qz157b Qz1755 Qzd83 Qzd7f Qzd77 Qz1564 Qz1d1 Qz250 Qz1db Qzdaa Qz822 Qzb0 Qz24f Qz1d5 Qz348 Qz2c1 Qza14 Qz7b0.
Import Parameters.
Import Qz157a Qz9ab Qz1e2 Qza14 Qzb1 Qz2c1.
Import Qz157b.
Import Qz2d1b Qz1756.

Import Qz1894 Qz2d2b Qz2d2c Qz1897.
Import Qz2d36 Qz189a Qz2d0d.
Import Qz2d25 Qz2d24.
Import Qz18b2 Qz182e Qz1567 Qzdfc Qzd7f Qzd77 Qz1564 Qz45e Qz1a0 Qz7ce Qz15 Qz1d0 Qz1db Qz348 Qz250 Qz1e3 Qzaf Qz30c Qz7ca Qz13fc Qzb Qzf Qzd Qz1e Qz26 Qz1dd Qz2ef.
Import Qz13fa Qz1e3a.
Import Qz5f6 Qz186a Qz18b1 Qz9b.
Import Qz18c4 Qz1839 Qzd8c Qzd80.
Import Qzdde Qz12c.
Import Qz2004.
Import Qz2005 Qz1869.
Import Qz2d37 Qz2d38 Qz2d39.
Import Qz2d3a Qz1ae9.
Import Qz1755 Qz150d Qzd71.
Import words.
Import asm.
Import Qzd Qzf Qz1d0 Qzca8 Qz208 Qzeb Qz6f Qza1 Qzff3 Qz248 Qz2ef Qz1e Qzaf Qz7cd Qz7ca Qz5d5 Qz2be Qz96 Qz9b0 Qz1e2 Qz1e3 Qz15.
Import alignment.
Import Qz19c1 Qzc94 Qzc8e Qza14 Qz6c5 Qz70 Qz30c Qz257.
Import Qzc8f Qzc91 Qz351 Qz34e Qz3ce.
Import Qz24e Qz342 Qz2790 Qz1833 Qz1832 Qz2e3 Qz250 Qz30f.
Import Qz1756 Qz157b Qz9ab Qz1db Qz1d1 Qz4b6 Qz1e2.

Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Import Qz351 Qz509.
Import Qzc94 Qzc8e Qzc91 Qz150c Qz1e3 Qz70 Qz34e Qza14 Qza0 Qz30c.
Import Qz1812 Qz1757 Qz1755 Qz1754.
Import Qz2d3b Qz2d3c Qz2791.
Import Qz18a4 Qz2226.
Import Qz2d14 Qz2d3d Qz2d0d.
Import Qz2d5b Qz2d04 Qz342 Qz248 Qz157f Qz9b0.
Import Qz2d5d Qz2d5e.
Import Qz2d49.
Import Qz2d6c Qz2d6e Qz2d6b Qz2d6d Qz2d60 Qz2224 Qzef9 Qz958 Qz186a Qz15cb.
Import Qz1839 Qz188c Qz183a Qz1830.
Import Qz145a.
Import Qz1890 Qz2d58 Qz2d57 Qz1865 Qzd83.
Import Qz2d1a Qz188a Qzff3 Qz257 Qzd6e Qz9af Qzd14 Qz2d47.

Import Qz2d59.
Import Qz1e2 Qz157b Qz150d Qz9ab Qz2c1 Qzc7 Qz9c9 Qz7ca.
Import Qz2d5a Qz2d25 Qz2d24.


Import Qz18b1.
Import Qz2d5f Qz19ba Qz2d4a Qz2d56 Qz19a3 Qzc8f Qz3ce Qz208 Qz221f Qz2d5c.
Import Qz19bf Qz2d71 Qz2d73 Qz2d72 Qz1862.
Import Qz1e33 Qz18cf Qz2d74.
Import Qz2005.
Import Qz2d7a Qz2d7c.
Import Qz2d20 Qz1866 Qz19c0 Qz2d81.
Import Qz2d21.
Import Qz2d82 Qz2d70 Qz2d83 Qz2d6f.
Import Qz2d84 Qz2d85.
Open Scope N_scope.
Local Opaque guestAst guest_table.

(* guarded_invocation_site with the environment seeds discharged. *)
Theorem guarded_invocation_site_closed input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=transaction_request_invariant bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory) in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start beacon_call_site b ->lower<=clock b ->has_word b(strlit "pl")pl ->
mapped first ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->receipt_catalog_seed start first bs pl rows n bo arr ->
encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->w2n(block_key_address bs)+64<=w2n arr+128 ->
(forall init,reached Qz15.entry_call start(Seq tx_loop tx_loop_tail)init ->guarded_transaction_state first bo arr pl rows n bs ws init) ->
(forall u v rv,reached Qz15.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guarded_transaction_state first bo arr pl rows n bs ws u ->guarded_transaction_state first bo arr pl rows n bs ws v) ->
(forall iter,lower<=clock iter ->reached Qz15.entry_call start tx_iteration iter ->iteration_input_bounded iter /\iteration_descriptor_ceiling iter) ->
(forall pre mid e a mv,reached Qz15.entry_call start tx_body pre ->inv pre ->evaluate(Qz9ab.fresh_tx_call,pre)=(None,mid) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->lower<=clock e ->
caller_path mark_msg msg_node a environment_allocation e ->caller_path mark_msg msg_node a(transaction_after_fresh false)mid ->
lower<=clock a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->warming_anchor_inputs a /\environment_recipient_seed e) ->
forall sc,reached Qz15.entry_call start invoke_message sc ->lower<=clock sc ->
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
End Qz2d89.

Module Qz2d8a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15ac Qz150d Qzd71 Qzd5b Qz15 Qzcf9 Qzcf0 Qz1db Qzcfb Qz112f Qz9d1 Qz9d3 Qzd1a Qzd02 Qzd04 Qz9af Qz257 Qz1e Qz26 Qz1dd Qz1d0 Qzf Qzd Qz2ef Qza0 Qz1e3 Qzb Qz45f Qz7ca Qz45e Qza01 Qzd6c Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz114a Qz131b Qz183e Qz184e Qz30c Qz96 Qz17fa Qz1847.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz1838 Qz1852 Qz180e Qz10dc Qzc93 Qzd39 Qzc44 Qzd73.
Import Qz1854 Qz1861 Qz1860 Qz10c4 Qzd60 Qz150d Qz1862.
Definition receipt_vector_seed {F}(first:state 64 F)bs pl rows n bo arr ws:=
exists rcs count logs logdata stable data,
output_fields first bo(w2n data+128)[(80,count);(72,stable);(56,arr);(40,logs);(32,rcs);(64,n2w 0)] /\
installed_builder_regions first(w2n data+128) /\w2n bo+88<=w2n rcs /\
w2n rcs+w2n count*16+16<=w2n logs /\w2n logs+24<=w2n logdata /\w2n logdata+128<=w2n arr /\
w2n arr+128<=w2n stable /\w2n stable+24<=w2n data /\
vector_words first logs logdata 0 16 /\vector_words first stable data 0 16 /\
vector_catalog_geometry first logs bs pl rows n bo arr (fun c=>c=ws).
Theorem first_receipt_vector_geometry input ctxt s0 k sys lower b first bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start body sys ->lower<=clock sys ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->reached Qz15.entry_call start beacon_call_site b ->
state_frame first=state_frame b ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->
receipt_vector_seed first bs pl rows n bo arr ws.
Proof.
intros D start Sys Cut U P At Frame C.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(initialized_beacon_receipt_vectors input ctxt s0 k sys lower D Sys Cut U P)
as(b' & out & rcs & req & count & logs & logdata & stable & data & At' & _ & Space & Size &
Head & End & Stable & Data & Fields & Installed & Lw & Sw).
assert(b'=b)by(exact(unique_beacon_call_state start b' b (proj1 M) At' At));subst b'.
assert(F:output_fields first out(w2n data+128)[(80,count);(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)]).
{ change(output_fields(state_frame first) out(w2n data+128)[(80,count);(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)]);rewrite Frame;exact Fields. }
assert(I:installed_builder_regions first(w2n data+128)).
{ change(installed_builder_regions(state_frame first)(w2n data+128));rewrite Frame;exact Installed. }
assert(L:vector_words first logs logdata 0 16).
{ change(vector_words(state_frame first) logs logdata 0 16);rewrite Frame;exact Lw. }
assert(S:vector_words first stable data 0 16).
{ change(vector_words(state_frame first) stable data 0 16);rewrite Frame;exact Sw. }
pose proof C as(_ & (idx & h & key & log & hdr & tab & _ & _ & _ & _ & _ & _ & _ & _ & (Bo & _ & _ & F0) & _) & _).
rewrite(proj1 F)in Bo;injection Bo as <-.
destruct(F0 56 arr(or_introl eq_refl))as(_ & _ & Arr).
destruct(proj2(proj2(proj2 F)) 56 req ltac:(cbn;tauto))as(_ & _ & Req).
rewrite Req in Arr;injection Arr as <-.
destruct(initialized_receipt_catalog_seed input ctxt s0 k sys lower b first bs pl rows n out req ws D Sys Cut U P At Frame C)
as(pub & rr & cnt & _ & _ & _ & Bs & _ & _ & Miss).
destruct(proj1(proj2(proj2 F)))as(hp & H & Fit & Hi).
exists rcs,count,logs,logdata,stable,data.
refine(conj F(conj I(conj Space(conj Size(conj Head(conj End(conj Stable(conj Data(conj L(conj S _)))))))))).
apply(raw_receipt_vector_geometry first hp bs pl rows n out req (fun c=>c=ws) logs logdata 0 16 H Hi ltac:(vm_compute;reflexivity) ltac:(lia) L);
try lia;try exact L.
- intros c ->;exact C.
- intros dst Lo _;apply Miss;lia.
Qed.
End Qz2d8a.

Module Qz2d8b.
Import Base.
Import panSem.
Import Qz12c Qz2004 Qza0 Qz17b6.
Lemma message_sender_same_frame {F}(s t:state 64 F)bs tx msg fence first:
state_frame t=state_frame s ->message_sender_region s bs tx msg fence first ->message_sender_region t bs tx msg fence first.
Proof.
intros Frame (sender & regions & Cell & Query & Tables);exists sender,regions;split.
- exact(eq_trans(f_equal(fun z=>gas_cell z msg 16)Frame)Cell).
- exact(conj Query(runtime_tables_frame s t bs tx msg fence first regions Frame Tables)).
Qed.
End Qz2d8b.

Module Qz2d8c.
Import Base Classical.
Import words.
Import panSem.
Import Qzdfe Qzdde Qz12c Qz96.
Open Scope N_scope.
Definition environment_word (msg te a:word 64):=
a=(msg+n2w 8)%w \/a=(te+n2w 152)%w \/a=(msg+n2w 104)%w.

Lemma empty_environment_frame {F}(s t:state 64 F)msg te:
empty_message s msg te ->
(forall a,environment_word msg te a ->memory t a=memory s a) ->
empty_message t msg te.
Proof.
intros(Cap & Gap & Link & Zero) Keep;split;[exact Cap|split;[exact Gap|split]];
unfold gas_cell in *;rewrite Keep;auto;unfold environment_word;auto.
Qed.

Lemma creation_packet_environment {F}(site route:state 64 F)ls msg te packet stop:
(gas_cell site msg 24=Word(n2w 0) ->empty_message site msg te) ->
table_heap_frame (set_locals ls(dec_clock site))route packet stop ->w2n msg+176<=w2n packet ->
gas_cell route msg 24=Word(n2w 0) ->empty_message route msg te.
Proof.
intros Source Frame Room Zero.
assert(Older:forall a,w2n a+8<=w2n packet ->memory route a=memory site a)
by(exact(table_older_words _ _ _ _ Frame)).
assert(Bound:w2n msg+176<dimword 64)by(pose proof(w2n_lt packet);lia).
unfold gas_cell in Zero;rewrite Older in Zero by(rewrite frame_slot_offset by lia;lia).
pose proof(Source Zero)as E;pose proof E as(_ & Gap & _).
apply(empty_environment_frame site route msg te E);intros a [->|[->| ->]];apply Older;rewrite frame_slot_offset by lia;lia.
Qed.

Lemma environment_word_bounds {F}(s:state 64 F)msg te a:
empty_message s msg te ->environment_word msg te a ->
w2n te<=w2n a /\w2n a+8<=w2n msg+176.
Proof.
intros(Cap & Gap & _) [->|[->| ->]];change(w2n msg+176<=2952790016)in Cap;
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Definition empty_creation {F}(s:state 64 F)msg te:=
empty_message s msg te /\gas_cell s msg 104=Word(n2w 0).

Lemma empty_creation_frame {F}(s t:state 64 F)msg te:
empty_creation s msg te ->
(forall a,environment_word msg te a ->memory t a=memory s a) ->empty_creation t msg te.
Proof.
intros(E & Code) Keep;split;[exact(empty_environment_frame s t msg te E Keep)|].
unfold gas_cell;rewrite(Keep _ (or_intror(or_intror eq_refl)));exact Code.
Qed.
End Qz2d8c.

Module Qz2d8d.
Import Base Classical.
Import words alignment.
Import panSem.
Import Qz186a Qz1869 Qzd8c Qz145a Qza12 Qzc42 Qz1a0 Qz12c Qz96 Qz81c Qz819 Qzdfe Qzf20 Qz18d2 Qzd7d Qzb Qz9b.
Open Scope N_scope.

Definition creation_key_at_route {F}(s:state 64 F)bs tx msg fence first owns :=
exists key (extra:word 64->N->Prop),gas_cell s msg 32=Word key /\
runtime_tables_owning s bs tx msg fence first (fun b len=>owns b len \/extra b len) /\
owned_query 20 (fun b len=>owns b len \/extra b len) key.

Theorem reserve_creation_key {F}(s t:state 64 F)bs tx msg fence first packet stop owns:
88<=w2n msg ->cold_message_rows s bs tx fence ->created_warm_key_range s msg msg ->
message_tables_owning s bs tx msg fence first owns ->table_heap_frame s t packet stop ->
w2n packet+24<=w2n stop ->creation_key_at_route t bs tx msg fence first(add_interval owns packet stop).
Proof.
intros Low (cold & added & Cb & Ct & Cready) (_ & key & lo & hi & hp & warm & Cell & H & _ & _ & Lo & Size & End & Query & Cw & Separated)
Tables Frame Growth.
destruct Tables as(h & os & fs & ws & P & Al & Max & Bl & Tx & Fence & After & Bound & Bs & Ts & B & T & W & Group & ND & Bounds).
pose proof(eq_trans(eq_sym H)P)as E;injection E as <-.
assert(Cold:os=cold).
{ apply(bound_instance_list_unique s hp fence bs _ _ _ B Cb).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- intros r I;exact(Cready r(in_or_app _ _ _(or_introl I))). }
assert(Added:fs=added).
{ apply(bound_instance_list_unique s hp fence tx _ _ _ T Ct).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- intros r I;exact(Cready r(in_or_app _ _ _(or_intror I))). }
assert(Warm:ws=warm).
{ apply(bound_instance_list_unique s hp hp msg _ _ _ W Cw).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I)))).
- intros r I;exact(proj1(Separated r I)). }
subst cold added warm.
set(extra:=fun (b:word 64)(len:N)=>b=lo /\len=w2n hi-w2n lo).
set(wide:=fun b len=>owns b len \/extra b len).
assert(Full:message_tables_owning s bs tx msg fence first wide).
{ exists hp,os,fs,ws;do 13(split;[assumption|]);split;[|split;[exact ND|]].
- split;[|exact(proj2 Group)];intros r I;destruct(proj1 Group r I)as(R & A);split;[exact R|].
intros b len d size [O|(-> & ->)] Seg;[exact(A b len d size O Seg)|].
apply in_app_or in I as[C|G];[pose proof(instance_span s fence r d size (Cready r C) Seg);unfold segment_apart;lia|exact(proj2(Separated r G)d size Seg)].
- intros b len [O|(-> & ->)];[exact(Bounds b len O)|];lia. }
destruct Frame as[H0 H1 Al1 Span BG TG Dom Byte Keep].
pose proof(eq_trans(eq_sym P)H0)as E;injection E as <-.
pose proof(reserve_message_buffer s t bs tx msg fence first hp stop wide Full H0 H1 Al1 ltac:(lia) BG TG Dom Byte Keep)as G.
set(final:=fun b len=>add_interval owns hp stop b len \/extra b len).
exists key,extra;split.
- unfold gas_cell in *;rewrite Keep;[exact Cell|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- split.
+ apply(runtime_table_restriction t bs tx msg fence first (add_interval wide hp stop) final);[unfold final,add_interval,wide;tauto|now apply seed_owned_runtime_tables].
+ destruct Query as(Fit & Words);split;[exact Fit|intros a Q;destruct(Words a Q)as(b & len & R & C);exists b,len;exact(conj(or_intror R)C)].
Qed.


Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import Qz50d Qz1904 Qz33b Qz1d0 Qz1dd Qzd Qzf Qz2e9 Qz17aa Qz2ef.
Definition creation_deploy_operand {F}(s:state 64 F)bs tx msg fence first owns :=
deployable_key_region s bs tx msg fence first owns /\
forall key,has_word s(strlit "addr")key ->gas_cell s msg 32=Word key.

Lemma deployable_key_at_entry {F}(s:state 64 F)bs tx msg fence first owns ls rt:
code s=guest_table ->has_word s(strlit "msg")msg ->creation_key_at_route s bs tx msg fence first owns ->
Qz1d0.entry_call s(strlit "account_deployable")deploy_arguments (function_body guestFn_account_deployable)ls rt ->
creation_deploy_operand (set_locals ls(dec_clock s)) bs tx msg fence first owns.
Proof.
intros C Msg (key & extra & Cell & Rows & Query)(vs & Args & Look & Tick).
assert(Fn:FLOOKUP guest_table(strlit "account_deployable")=Some([(strlit "addr",One)],(function_body guestFn_account_deployable,One)))by(vm_compute;reflexivity).
rewrite C in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(w & -> & Local & _).
change(extra.OPT_MMAP(eval s)[panLang.Load One(increment(strlit "msg")(n2w 32))]=Some[ValWord w])in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(increment(strlit "msg")(n2w 32))))as[v|]eqn:Read;
[injection Args as ->|discriminate Args].
destruct(frame_operand_cell s (strlit "msg")32 w Read)as(ptr & Named & Value).
unfold has_word in Msg,Named;rewrite Msg in Named;injection Named as <-;rewrite Cell in Value;injection Value as <-.
split.
2:{ intros actual K;change(FLOOKUP ls(strlit "addr")=Some(ValWord actual))in K;rewrite Local in K;injection K as <-;exact Cell. }
exists key,extra;split;[exact Local|split;[|exact Query]].
pose proof Rows as(h & os & fs & ws & Hp & Al & Max & _).
exact(reserved_tables_across_older_frame s (set_locals ls(dec_clock s)) bs tx msg fence first h h _
Rows Hp Hp Al (conj(N.le_refl _)Max) eq_refl eq_refl eq_refl eq_refl (fun a _=>eq_refl)).
Qed.


Theorem creation_key_from_wrapper {F}(site route:state 64 F) ls ptr bs tx msg fence first packet stop owns:
code route=guest_table ->owns bs 80 ->cold_message_rows site bs tx fence ->
message_tables_owning site bs tx msg fence first owns ->
gas_cell site msg 24=Word ptr ->(ptr=n2w 0 ->created_warm_key_range site msg msg) ->
table_heap_frame (set_locals ls(dec_clock site)) route packet stop ->w2n msg+176<=w2n packet ->
w2n packet+24<=w2n stop ->has_word route(strlit "msg")msg ->gas_cell route msg 24=Word(n2w 0) ->
forall loc rt,Qz1d0.entry_call route(strlit "account_deployable")deploy_arguments (function_body guestFn_account_deployable)loc rt ->
creation_deploy_operand (set_locals loc(dec_clock route)) bs tx msg fence first(add_interval owns packet stop).
Proof.
intros C Bs Cold Tables Target Key Frame Room Span Named Zero loc rt Enter.
assert(SiteFrame:table_heap_frame site route packet stop)by(destruct Frame;constructor;assumption).
unfold gas_cell in Zero;rewrite(table_older_words _ _ _ _ SiteFrame)in Zero by(rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia).
unfold gas_cell in Target;rewrite Target in Zero;injection Zero as Eq.
pose proof Tables as(h & os & fs & ws & _ & _ & _ & Bl & Tx & Mt & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(Fits bs 80 Bs).
exact(deployable_key_at_entry route bs tx msg fence first _ loc rt C Named
(reserve_creation_key site route bs tx msg fence first packet stop owns ltac:(lia) Cold (Key Eq) Tables SiteFrame Span) Enter).
Qed.

Import Qz18c4 Qz18c8.



Import Qza0 Qza1.
Lemma creation_key_data {F}(s t:state 64 F)bs tx msg fence first owns:
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
creation_key_at_route s bs tx msg fence first owns ->creation_key_at_route t bs tx msg fence first owns.
Proof.
intros Data Dom Byte(key & extra & Field & Gr & Query).
pose proof(f_equal fst Data:memory t=memory s)as Mem;pose proof(f_equal snd Data:globals t=globals s)as Gl.
pose proof Gr as(h & os & fs & ws & H & A & Max & _).
exists key,extra;split;[unfold gas_cell;rewrite Mem;exact Field|split;[|exact Query]].
refine(reserved_tables_across_older_frame s t bs tx msg fence first h h _ Gr H _ A (conj(N.le_refl _)Max) _ _ Dom Byte _).
- unfold heap_ptr_at;now rewrite Gl.
- now rewrite Gl.
- now rewrite Gl.
- intros;now rewrite Mem.
Qed.
Definition creation_process_seed {F}(s:state 64 F)bs tx msg fence first owns:=
creation_cold_rows s tx fence /\creation_key_at_route s bs tx msg fence first owns.
Lemma creation_process_seed_frame {F}(s t:state 64 F)bs tx msg fence first owns:
state_frame t=state_frame s ->creation_process_seed s bs tx msg fence first owns ->creation_process_seed t bs tx msg fence first owns.
Proof.
intros E (S & K);split;[change(creation_cold_rows (state_frame t)tx fence);now rewrite E|].
exact(creation_key_data s t bs tx msg fence first owns (f_equal (@memory_globals F)E)
(f_equal (@memaddrs 64 F)E)(f_equal (@be 64 F)E) K).
Qed.

Import Qz2d8c Qzdde.
Lemma creation_packet_seed {F}(site route:state 64 F)ls ptr msg te packet stop:
gas_cell site msg 24=Word ptr ->(ptr=n2w 0 ->created_warm_key_range site msg msg) ->
(gas_cell site msg 24=Word(n2w 0) ->empty_message site msg te) ->
table_heap_frame (set_locals ls(dec_clock site))route packet stop ->w2n msg+176<=w2n packet ->
gas_cell route msg 24=Word(n2w 0) ->empty_creation route msg te.
Proof.
intros Target Range Empty Frame Room Zero;split;[exact(creation_packet_environment site route ls msg te packet stop Empty Frame Room Zero)|].
assert(Older:forall i,i<=168 ->gas_cell route msg i=gas_cell site msg i).
{ intros i Bound;unfold gas_cell;apply(table_older_words _ _ _ _ Frame);rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia. }
rewrite Older in Zero by lia;rewrite Target in Zero;injection Zero as E.
rewrite Older by lia;exact(proj1(Range E)).
Qed.
End Qz2d8d.

Module Qz2d8e.
Import Base Classical.
Import words alignment.
Import panSem.
Import Qz186a Qz12c Qz96 Qzdfe.
Open Scope N_scope.

Definition creation_placement {F}(s:state 64 F)msg :=
forall key,gas_cell s msg 32=Word key ->aligned 3 key=true /\w2n msg+176<=w2n key.

Lemma creation_placement_keep {F}(s t:state 64 F)msg:
gas_cell t msg 32=gas_cell s msg 32 ->
creation_placement s msg ->creation_placement t msg.
Proof. intros Eq Before key At;apply Before;now rewrite <-Eq. Qed.

Lemma creation_placement_at_route {F}(site route:state 64 F)ls ptr msg packet stop:
gas_cell site msg 24=Word ptr ->(ptr=n2w 0 ->created_warm_key_range site msg msg) ->
table_heap_frame (set_locals ls(dec_clock site))route packet stop ->w2n msg+176<=w2n packet ->
gas_cell route msg 24=Word(n2w 0) ->creation_placement route msg.
Proof.
intros Target Range Frame Room Zero.
assert(Older:forall i,i<=168 ->gas_cell route msg i=gas_cell site msg i).
{ intros i Bound;unfold gas_cell;apply(table_older_words _ _ _ _ Frame);rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia. }
rewrite Older in Zero by lia;rewrite Target in Zero;injection Zero as E.
destruct(Range E)as(_ & k & lo & hi & hp & warm & Cell & H & Al & Floor & _).
apply(creation_placement_keep site route msg (Older 32 ltac:(lia))).
intros key At;rewrite Cell in At;injection At as <-;auto.
Qed.
End Qz2d8e.

Module Qz2d8f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz2041 Qz34d Qz1d0 Qz489 Qza0 Qz487 Qz483 Qz1dd Qzd9f Qz1e Qz15 Qz1e3 Qzd Qzf Qzb Qz2ef.
Open Scope N_scope.
Definition child_value:exp 64:=Var Local(strlit "child").
Definition deposit_test:=match creation_child_tail with Seq(If g _ _) _=>g|_=>Const(n2w 0)end.
Definition set_ev(e:exp 64):=Assign Global(strlit "ev")e.
Definition restore_snapshot:=discard_call(strlit "state_restore")[Var Local(strlit "snapshot")].
Example deposit_tail_shape:creation_child_tail=
Seq(If deposit_test
(Dec(strlit "parent")One(Var Global(strlit "ev"))
(Seq(set_ev child_value)
(Dec(strlit "err")One(Const(n2w 0))
(Seq deposit_catch_call(Seq(set_ev(Var Local(strlit "parent")))(panLang.Return child_value))))))panLang.Skip)
(Seq restore_snapshot(panLang.Return child_value)).
Proof. reflexivity. Qed.

Local Opaque evaluate creation_child_tail deposit_catch_call.
Section Scope.
Context {F:Type}(root:prog 64)(start:state 64 F).
Definition scoped_phrase (before after:state 64 F->Prop)(p:prog 64):=forall s r t,
reached root start p s ->before s ->evaluate(p,s)=(r,t) ->launch_flow r ->after t.
Lemma scoped_seq A B C p q:scoped_phrase A B p ->(forall s,B s ->C s) ->scoped_phrase B C q ->scoped_phrase A C(Seq p q).
Proof.
intros Left Done Right s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(L:reached root start p s)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(evaluate(p,s))as[[out|]u]eqn:P in E.
- injection E as <- <-;apply Done;exact(Left s _ u L Live P Flow).
- exact(Right u r t(reached_child _ _ _ _ _ _ At(seq_right_run p q s u P))(Left s _ u L Live P I)E Flow).
Qed.
Lemma scoped_decl (A B C:state 64 F->Prop)k sh e q:
(forall s v,A s ->eval s e=Some v ->B(set_var k v s)) ->
(forall s t,state_frame t=state_frame s ->C s ->C t) ->
scoped_phrase B C q ->scoped_phrase A C(Dec k sh e q).
Proof.
intros Push Pop Run s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection E as <- <-;contradiction].
destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|injection E as <- <-;contradiction].
lazymatch type of E with context[evaluate(q,?st)]=>set(en:=st)in E end.
destruct(evaluate(q,en))as[o u]eqn:Q in E;injection E as <- <-.
eapply(Pop u);[reflexivity|];exact(Run _ _ u(reached_child _ _ _ _ _ _ At(dec_run k sh e q s v V Sh))(Push s v Live V)Q Flow).
Qed.
Lemma scoped_if A B g p q:scoped_phrase A B p ->scoped_phrase A B q ->scoped_phrase A B(If g p q).
Proof.
intros L R s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|]eqn:G;try solve[injection E as <- <-;contradiction].
pose proof(branch_run g p q s w G)as Path;destruct(negb _)in Path,E;
[exact(L s r t(reached_child _ _ _ _ _ _ At Path)Live E Flow)|exact(R s r t(reached_child _ _ _ _ _ _ At Path)Live E Flow)].
Qed.
Lemma scoped_set_ev (A B:state 64 F->Prop)e:
(forall s v,reached root start(set_ev e)s ->A s ->eval s e=Some v ->B(set_global(strlit "ev")v s)) ->
scoped_phrase A B(set_ev e).
Proof.
intros Apply s r t At Live E Flow;unfold set_ev in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection E as <- <-;contradiction].
destruct(is_valid_value _ _ _ _);injection E as <- <-;[exact(Apply s v At Live V)|contradiction].
Qed.

Context (P:state 64 F->Prop)(frame message:word 64).
Let named(s:state 64 F):=P s /\has_word s(strlit "child")frame /\has_word s(strlit "msg")message.
Let active(s:state 64 F):=P s /\active_child s frame.
Hypothesis M:mapped start.
Hypothesis same:forall s t,state_frame t=state_frame s ->P s ->P t.
Hypothesis ev_write:forall s v,mapped s ->P s ->P(set_global(strlit "ev")v s).
Let before_finish(s:state 64 F):=active s /\has_word s(strlit "msg")message.
Hypothesis catch:forall s r t,reached root start deposit_catch_call s ->active s ->has_word s(strlit "msg")message ->
evaluate(deposit_catch_call,s)=(r,t) ->launch_flow r ->active t.
Hypothesis restore:preserves_phrase root start P restore_snapshot.

Lemma return_child_keeps_P:preserves_phrase root start P(panLang.Return child_value).
Proof.
intros s r t At Ps E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;injection E as _ <-;
match goal with |-P ?st=>exact(same s st eq_refl Ps)end.
Qed.
Theorem placed_creation_tail:scoped_phrase named P creation_child_tail.
Proof.
rewrite deposit_tail_shape;apply(scoped_seq named P P);[|auto|apply(scoped_seq P P P);[exact restore|auto|exact return_child_keeps_P]].
apply scoped_if.
- apply(scoped_decl named named P);[|exact same|].
+ intros s v (Ps & Name & Msg) _;split;[exact(same s (set_var(strlit "parent")v s)eq_refl Ps)|].
split;unfold has_word in *;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;assumption.
+ apply(scoped_seq named before_finish P);[|intros s A;exact(proj1(proj1 A))|].
* apply scoped_set_ev;intros s v At (Ps & Name & Msg) E;change(FLOOKUP(locals s)(strlit "child")=Some v)in E.
unfold has_word in Name;rewrite Name in E;injection E as <-.
split;[|exact Msg];split;[apply ev_write;[exact(path_mapped _ _ _ _ M At)|exact Ps]|].
unfold active_child;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;reflexivity.
* apply(scoped_decl before_finish before_finish P);[|exact same|].
{ intros s v ((Ps & Ev) & Msg) _;split;[exact(conj(same s (set_var(strlit "err")v s)eq_refl Ps)Ev)|].
unfold has_word;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;exact Msg. }
apply(scoped_seq before_finish active P);[intros s r t At (A & Msg) E Flow;exact(catch s r t At A Msg E Flow)|intros s A;exact(proj1 A)|].
apply(scoped_seq active P P);[|auto|exact return_child_keeps_P].
apply scoped_set_ev;intros s v At (Ps & _) _;exact(ev_write s v(path_mapped _ _ _ _ M At)Ps).
- intros s r t At (Ps & _) E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as _ <-;exact Ps.
Qed.
End Scope.
End Qz2d8f.

Module Qz2d90.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2041 Qz2d8f Qz1758 Qz1d1 Qzdaa Qz34d Qz350 Qz86f Qz34c Qzc58 Qz7ce Qz18d7 Qz785 Qz489 Qza1 Qza0 Qz505 Qz1e Qz15 Qz2ef Qz1e3 Qz1d0 Qz1dd Qz30f Qz487 Qz488 Qz483 Qz136 Qz377 Qz1a0 Qz9b Qzdfe Qzf Qzd Qzb Qz1e2 Qza14 Qz1d6 Qzd2 Qz344 Qz348 Qzb0 Qz2c4.
Import Qzd85 Qz18c4 Qz169d Qz33b Qz186a Qz18d8 Qz2e9 Qz96 Qz12c.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition after_creation_clear:=Seq(discard_call(strlit "mark_account_created")[Var Local(strlit "target")])
(Seq(discard_call(strlit "increment_nonce")[Var Local(strlit "target")])create_route).
Local Abbreviation clear:= (discard_call(strlit "destroy_storage")[Var Local(strlit "target")]).
Local Abbreviation target_exp:=(panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 32)])).
Local Abbreviation target_decl:=(Dec(strlit "target")One target_exp(Seq clear after_creation_clear)).
Lemma bind_prefix_step {F} mark target (u s:state 64 F) key sh f args b:
mark(DecCall key sh f args b)=false ->caller_path mark target u (DecCall key sh f args b)s ->
exists pc ls rt v mid,Qz1d0.entry_call s f args pc ls rt /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\
child_run (DecCall key sh f args b)s b(set_var key v(set_locals(locals s)mid)) /\
caller_path mark target u b(set_var key v(set_locals(locals s)mid)).
Proof. intros Off Path;inversion Path;subst;try congruence;eauto 10 using continuation_run. Qed.

Lemma dec_prefix_value {F} mark target (u s:state 64 F) key sh e b:
mark(Dec key sh e b)=false ->caller_path mark target u (Dec key sh e b)s ->
exists v,eval s e=Some v /\sh=shape_of v /\caller_path mark target u b(set_var key v s).
Proof. intros Off Path;inversion Path;subst;try congruence;eauto 6. Qed.

Theorem cleared_creation_prefix {F}(en site:state 64 F)msg tx fence:
mapped en ->has_word en(strlit "msg")msg ->storage_before en tx fence ->
caller_path (child_binding(strlit "process_message"))create_route site creation_body en ->
exists z,reached creation_body en after_creation_clear z /\
caller_path (child_binding(strlit "process_message"))create_route site after_creation_clear z /\
memory_globals z=memory_globals en /\memaddrs z=memaddrs en /\be z=be en /\
forall key,gas_cell en msg 32=Word key ->has_word z(strlit "target")key.
Proof.
intros M Msg Storage Path;set(mk:=child_binding(strlit "process_message"))in *.
destruct(bind_prefix_step mk create_route site en (strlit "snapshot") One (strlit "state_snapshot") [] target_decl eq_refl Path)
as(p & ls & rt & value & mid & (vs & Args & Look & Tick) & Snap & Step & DecPath).
set(d:=set_var(strlit "snapshot")value(set_locals(locals en)mid))in *.
assert(Rd:reached creation_body en target_decl d)by(exact(reached_child _ _ _ _ _ _ (reached_root _ _) Step)).
rewrite(proj1 M)in Look.
pose proof(arithmetic_reader_sound 10(strlit "state_snapshot")eq_refl vs p ls rt Look (set_locals ls(dec_clock en))mid _ (proj1 M)Snap)as Data.
destruct(evaluate_invariants _ _ _ _ Snap)as(D & _ & B & _).
assert(Md:mapped d)by(exact(path_mapped _ _ _ _ M Rd)).
assert(DecStep:exists v,eval d target_exp=Some v /\One=shape_of v /\caller_path mk create_route site (Seq clear after_creation_clear)(set_var(strlit "target")v d)).
{ exact(dec_prefix_value _ _ _ _ _ _ _ _ eq_refl DecPath). }
destruct DecStep as(v & Read & Sh & SeqPath).
assert(Word:exists w,v=ValWord w).
{ exact(shaped_one v(eq_sym Sh)). }
destruct Word as(w & ->);set(caller:=set_var(strlit "target")(ValWord w)d)in *.
assert(Rc:reached creation_body en (Seq clear after_creation_clear)caller)
by(eapply reached_child;[exact Rd|eapply dec_run;[exact Read|reflexivity]]).
destruct(Qz186a.path_seq_r _ _ mk create_route site _ _ caller Rc SeqPath eq_refl)as(z & Clear & Rest & Rz).
destruct(plain_call_none caller z _ _ Clear)as(pc & env & sh & v & fin & (argv & Actual & Lookup & Ck) & Execute & Shape & ->).
assert(Fn:FLOOKUP guest_table(strlit "destroy_storage")=Some([(strlit "addr",One)],(function_body guestFn_destroy_storage,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Md) Fn Lookup)as ->.
assert(Empty:storage_before (set_locals env(dec_clock caller))tx fence).
{ refine(carried_storage_before en _ tx fence Storage D _ _).
- rewrite(f_equal snd Data:globals mid=globals en);reflexivity.
- intros a _ _;exact(f_equal(fun x=>fst x a)Data). }
pose proof(destroy_storage_empty_frame (set_locals env(dec_clock caller)) fin v Md (storage_before_empty _ tx fence Empty) Execute)as Clean.
destruct(evaluate_invariants _ _ _ _ Execute)as(D1 & _ & B1 & _).
exists(set_locals(locals caller)fin);split;[exact Rz|split;[exact Rest|split;[exact(eq_trans Clean Data)|split;[exact(eq_trans D1 D)|split;[exact(eq_trans B1 B)|]]]]].
intros key Cell;assert(Nd:has_word d(strlit "msg")msg)by(unfold d,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg).
destruct(frame_operand_cell d (strlit "msg")32 w Read)as(ptr & Named & ReadCell).
unfold has_word in Nd,Named;rewrite Nd in Named;injection Named as <-.
change(gas_cell mid msg 32=Word w)in ReadCell;unfold gas_cell in ReadCell;rewrite(f_equal fst Data:memory mid=memory en)in ReadCell;change(gas_cell en msg 32=Word w)in ReadCell;rewrite Cell in ReadCell;injection ReadCell as <-.
unfold caller,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz2d90.

Module Qz2d91.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz18c8 Qz1906 Qz18c7 Qz18c6 Qz1901 Qz18bb Qzf20 Qz18d2 Qz18c0 Qzd80 Qz819 Qz89e Qz848 Qza12 Qz84b Qzd7b Qzc7 Qz9a8 Qz2c1 Qz1bd Qzb0 Qz1904 Qzd Qzf Qz15 Qz1e Qz2ef Qza0 Qz1dd Qzb Qzd77 Qzd7d Qz12c Qz96 Qz1a0.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_mark_account_created).
Local Abbreviation spec:=(Build_record_table 56 20 24 8).
Theorem created_mark_registered {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:
let regular:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
(forall b len,regular b len ->owns b len) ->mapped s ->reg s ->
deployable_key_region s bs tx msg fence first owns ->evaluate(body,s)=(Some(panSem.Return ret),t) ->
(creation_cold_rows s tx fence ->creation_cold_rows t tx fence) /\reg t /\forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros regular reg Base M (Tables & Cat)(key & extra & Local & Group & Query)Run.
set(wide:=fun b len=>owns b len \/extra b len).
pose proof Group as(h & old & fresh & warm & Hp & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _).
assert(Member:List.In spec tx_rows)by(cbn[tx_rows List.In];tauto).
destruct(row_binding_member s tx _ fresh spec Tx Member)as(pre & stored & post & Rows & (Slot & _)).
change(evaluate(Seq(mark_read_call 56 "addr")(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(returning_sequence (mark_read_call 56 "addr")(panLang.Return(Const(n2w 0)))s t ret eq_refl Run)as(mid & Mark & Tail);apply return_zero_state in Tail;subst t.
destruct(returning_mark_read s mid 56 "addr" tx (table_address stored)key(proj1 M)Ts Slot Local Mark)
as(en & fin & value & Dst & K & V & Entry & E & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Cell:gas_cell en tx 56=Word(table_address stored)).
{ change(gas_cell(state_frame en)tx 56=Word(table_address stored));rewrite Entry;exact(proj2 Slot). }
destruct(registered_transaction_owned_set_mode false en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop
spec (table_address stored) key (n2w 1)value wide (fun b len R=>or_introl(Base b len R)) Me
(registered_message_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry(conj Group Cat))
Member ltac:(cbn;tauto)Cell(proj1 Query)(proj2 Query)Dst K V E)as((Gr & Catalog) & Words).
split.
{ intro Old.
assert(Seed:creation_cold_rows en tx fence).
{ change(creation_cold_rows(state_frame en)tx fence);now rewrite Entry. }
assert(G:runtime_tables_owning en bs tx msg fence first wide).
{ exact(proj1(registered_message_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry(conj Group Cat))). }
assert(Preserve:forall off,off<=64 ->gas_cell fin tx off=gas_cell en tx off).
{ intros off Hi;unfold gas_cell;apply(Words tx 72);[left;apply Base;left;left;right;auto|].
pose proof G as(h0 & os & fs & ws0 & _ & _ & _ & _ & Fit & _).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia. }
change(creation_cold_rows(state_frame mid)tx fence);rewrite Exit;split.
- exact(creation_set_keeps_storage en fin bs tx msg fence first wide false spec (table_address stored)
key (n2w 1)value G Member ltac:(discriminate) Cell Me Dst K V E (proj1 Seed) (Preserve 32 ltac:(lia))).
-
exact(creation_set_keeps_account en fin bs tx msg fence first wide false spec (table_address stored)
key (n2w 1)value G Member ltac:(discriminate) Cell Me Dst K V E (proj2 Seed) (Preserve 16 ltac:(lia))). }
split.
- apply(registered_message_frame fin (empty_locals mid) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit).
exact(conj(runtime_table_restriction fin bs tx msg fence first wide owns(fun b len R=>or_introl R)Gr)Catalog).
- intros b len a R W.
exact(eq_trans(f_equal(fun z=>memory z a)Exit)(eq_trans(Words b len a(or_introl R)W)(f_equal(fun z=>memory z a)Entry))).
Qed.
End Qz2d91.

Module Qz2d92.
Import Qz12c Qz186a.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2d90 Qz18c4 Qz2041 Qz2d8f Qz1758 Qz1d1 Qzdaa Qz34d Qz350 Qz86f Qz34c Qzc58 Qz7ce Qz18d7 Qz785 Qz489 Qza1 Qza0 Qz505 Qz1e Qz15 Qz2ef Qz1e3 Qz1d0 Qz1dd Qz30f Qz487 Qz488 Qz483 Qz136 Qz377 Qz1a0 Qz9b Qzdfe Qzf Qzd Qzb Qz1e2 Qza14 Qz1d6 Qzd2 Qz344 Qz348 Qzb0 Qz2c4.
Open Scope N_scope.
Local Example creation_message_site:prefix_target(child_binding(strlit "process_message"))[strlit "msg"]creation_body=
Some(DecCall(strlit "child")One(strlit "process_message")[Var Local(strlit "msg")]creation_child_tail).
Proof. reflexivity. Qed.
Lemma finish_message_entry {F}(s:state 64 F) p ls rt msg:
code s=guest_table ->has_word s(strlit "msg")msg ->
Qz1d0.entry_call s(strlit "create_finish")[Var Local(strlit "msg");Var Local(strlit "child")]p ls rt ->
has_word(set_locals ls(dec_clock s))(strlit "msg")msg.
Proof.
intros C Msg (vs & V & L & _).
cbn[extra.OPT_MMAP eval]in V;rewrite Msg in V;destruct(FLOOKUP(locals s)(strlit "child"))as[kid|]in V;[injection V as <-|discriminate V].
assert(Fn:FLOOKUP guest_table(strlit "create_finish")=Some([(strlit "msg",One);(strlit "child",One)],(function_body guestFn_create_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as <- <- <-;reflexivity|discriminate L].
Qed.
Section Return.
Context {F:Type}(entry last:state 64 F)(v:panSem.v 64)(P:state 64 F->Prop).
Local Abbreviation root:=creation_body.
Hypotheses (M:mapped entry)(Run:evaluate(root,entry)=(Some(panSem.Return v),last)).
Hypothesis same:forall s t,state_frame t=state_frame s ->P s ->P t.
Hypothesis move:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Hypothesis ev_write:forall s val,mapped s ->P s ->P(set_global(strlit "ev")val s).
Hypothesis empty:global_word entry(strlit "evm_empty").
Hypothesis heap:forall s,P s ->exists h,heap_ptr_at s h /\alignment.aligned 3 h /\w2n h<=w2n heap_limit.
Hypothesis transfer:forall s t h,mapped s ->table_heap_frame s t h h ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->P s ->P t.
Hypothesis restore:forall q args,calls_here q(strlit "state_restore")args ->preserves_invocation root entry P q(strlit "state_restore")args.
Hypothesis finish:forall q args s p ls rt r z child msg,has_word entry(strlit "msg")msg ->has_word(set_locals ls(dec_clock s))(strlit "msg")msg ->calls_here q(strlit "create_finish")args ->
reached root entry q s ->P s ->Qzd9f.active_child s child ->frame_record child ->
Qz1d0.entry_call s(strlit "create_finish")args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,z) ->finish_or_error r ->P z.
Hypothesis placed:forall s t fr,reached root entry process_body s ->evaluate(process_body,s)=(Some(panSem.Return(ValWord fr)),t) ->frame_record fr.
Local Opaque evaluate guest_table creation_child_tail deposit_catch_call.

Lemma create_restore_discard args:preserves_phrase root entry P(discard_call(strlit "state_restore")args).
Proof.
refine(mapped_invariant_check root entry P(fun _=>false)(fun g=>bool_decide(g=strlit "state_restore")) _ M move _ _ _).
- intros q Bad;discriminate Bad.
- intros q g es H Here;apply bool_decide_spec in H;subst g;exact(restore q es Here).
- cbn[discard_call invariant_check local_destination];apply bool_decide_spec;reflexivity.
Qed.
Local Abbreviation after_mark:=(Seq(discard_call(strlit "increment_nonce")[Var Local(strlit "target")])create_route).
Theorem placed_creation_return msg tx fence (Q:state 64 F->Prop):has_word entry(strlit "msg")msg ->
storage_before entry tx fence ->
(forall s t,mapped s ->memory_globals s=memory_globals entry ->memaddrs s=memaddrs entry ->
be s=be entry ->(forall key,gas_cell entry msg 32=Word key ->has_word s(strlit "target")key) ->
evaluate(discard_call(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->P s ->P t /\Q t) ->
(forall s t,reached root entry (discard_call(strlit "increment_nonce")[Var Local(strlit "target")])s ->Q s ->P s ->
evaluate(discard_call(strlit "increment_nonce")[Var Local(strlit "target")],s)=(None,t) ->P t) ->
(forall s ls rt fr mid,caller_path(child_binding(strlit "process_message"))create_route s root entry ->
reached root entry create_route s ->Qz1d0.entry_call s(strlit "process_message")[Var Local(strlit "msg")]process_body ls rt ->
has_word(set_locals ls(dec_clock s))(strlit "msg")msg ->P s ->
evaluate(process_body,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord fr)),mid) ->P mid) ->
P entry ->P last.
Proof.
intros Msg Storage Mark Nonce Process Initial.
destruct(checked_prefix_path _ _ _ _ creation_message_site root entry entry last v(reached_root _ _)Run)as(s & end_ & Path & At & Slots & Eval).
destruct(cleared_creation_prefix entry s msg tx fence M Msg Storage Path)as(z & AtZ & Rest & Data & Dom & Byte & Named).
destruct(Qz186a.path_seq_r root entry _ create_route s _ after_mark z AtZ Rest eq_refl)as(marked & Execute & After & AtMark).
destruct(Mark z marked (path_mapped _ _ _ _ M AtZ)Data Dom Byte Named Execute (move entry z M Data Dom Byte Initial))as(Pm & Key).
destruct(Qz186a.path_seq_r root entry _ create_route s _ create_route marked AtMark After eq_refl)as(charged & Inc & EndPath & _).
pose proof(Qz18d8.path_at _ _ _ _ EndPath eq_refl)as SameSite;subst charged.
pose proof(Nonce marked s (reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))Key Pm Inc)as Ps.
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Eval)as(u & U & Close);rewrite Run in U;injection U as <-.
destruct(returning_binding_state _ _ _ _ _ root entry s end_ v At Eval)as(vs & p & ls & rt & val & mid & last_ & Args & Look & Inside & Child & InTail & Tail & End).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Ms)process_decl Look)as ->.
destruct(shaped_one val (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Eval Args Look Child))as(fr & ->).
pose proof(returning_binding_consumes_clock _ _ _ _ _ _ _ _ Eval)as Tick.
assert(Enter:Qz1d0.entry_call s(strlit "process_message")[Var Local(strlit "msg")]process_body ls rt)by(exists vs;repeat split;try assumption;lia).
assert(MsgCall:has_word(set_locals ls(dec_clock s))(strlit "msg")msg).
{ assert(Smsg:has_word s(strlit "msg")msg)by(unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact Msg).
cbn[extra.OPT_MMAP eval]in Args;rewrite Smsg in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),process_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look];reflexivity. }
pose proof(Process s ls rt fr mid Path At Enter MsgCall Ps Child)as B.
set(en:=set_var(strlit "child")(ValWord fr)(set_locals(locals s)mid))in *.
assert(Name:has_word en(strlit "child")fr)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Message:has_word en(strlit "msg")msg).
{ unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(Slots (strlit "msg") (or_introl eq_refl));exact Msg. }
assert(Catch:forall x r out,reached root entry deposit_catch_call x ->
P x /\Qzd9f.active_child x fr ->has_word x(strlit "msg")msg ->
evaluate(deposit_catch_call,x)=(r,out) ->launch_flow r ->P out /\Qzd9f.active_child out fr).
{ apply placed_deposit_catch;[exact M|exact(placed _ _ _ Inside Child)|exact empty|exact same|exact move|exact heap|exact transfer|].
intros q f es [->| ->] Here u p ls0 rt0 r outstate Visit Previous Active Origin Enter0 Exec Flow.
- destruct(Origin eq_refl)as(-> & Bound).
exact(finish q _ u p ls0 rt0 r outstate fr msg Msg (finish_message_entry u p ls0 rt0 msg (path_code _ _ (proj1 M)_ _ Visit) Bound Enter0) Here Visit Previous Active (placed _ _ _ Inside Child) Enter0 Exec Flow).
- exact(restore q es Here u p ls0 rt0 r outstate Visit Previous Enter0 Exec Flow). }
pose proof(placed_creation_tail root entry P fr msg M same ev_write Catch (create_restore_discard [Var Local(strlit "snapshot")])
en _ last_ InTail (conj(same mid en eq_refl B)(conj Name Message))Tail I)as L.
apply(same last_ last);[rewrite Close,End;reflexivity|exact L].
Qed.
End Return.
End Qz2d92.

Module Qz2d93.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz18bb Qzf20 Qzdfe Qz1a0 Qz13fc Qz2ef Qz1e Qz15.
Open Scope N_scope.

(* process_create_message installs the child in ev and restores the parent after
   create_finish. The registered packet only depends on the named heap roots. *)
Theorem registered_ev_update {F}(s:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes v:
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
registered_heap (set_global(strlit "ev")v s) bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes.
Proof.
intros M Owned Room Reg.
pose proof(proj1 Reg)as(h & old & fresh & warm & Ptr & Al & Max & _).
assert(Names:forall k,k<>strlit "ev" ->
FLOOKUP(globals(set_global(strlit "ev")v s))k=FLOOKUP(globals s)k).
{ intros k K;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "ev"=k));congruence. }
apply(registered_table_heap_frame s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M Reg Owned Room).
- constructor;[exact Ptr|unfold heap_ptr_at;rewrite Names by discriminate;exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Names;discriminate|apply Names;discriminate|reflexivity|reflexivity|reflexivity].
- apply Names;discriminate.
- apply Names;discriminate.
Qed.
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
Import SourceSemantics Parameters.
Import Qz2041 Qzb Qz18c4 Qz2d92 Qz18bb Qz18c0 Qzf20 Qz377 Qz45f Qz7ca Qz9eb Qz1e Qz15 Qz34d Qz1a0 Qz1d0 Qz489 Qza1 Qza0 Qz2ef Qz1e3 Qza14 Qz1dd Qz30f Qz12dc Qz2d93 Qzdfe Qz483 Qzd Qzf Qz136 Qz9b.
Import Qz18c8 Qz1ca2 Qz819 Qz12c.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_increment_nonce).
Section Nonce.
Context {F:Type}(entry last:state 64 F)(ret:panSem.v 64)
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition nonce_site_effect f:=forall en z v,reached body entry f en ->
(forall key,has_word entry(strlit "addr")key ->has_word en(strlit "addr")key) ->reg en ->creation_cold_rows en tx fence ->
evaluate(f,en)=(Some(panSem.Return v),z) ->reg z /\forall a,watch a ->memory z a=memory en a.
Definition nonce_getter_effect:=forall en z v,reached body entry (function_body guestFn_get_account) en ->
(forall key,has_word entry(strlit "addr")key ->has_word en(strlit "addr")key) ->reg en ->creation_cold_rows en tx fence ->
evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return v),z) ->creation_cold_rows z tx fence /\ reg z /\forall a,watch a ->memory z a=memory en a.
Definition nonce_commit_post (Q:state 64 F->Prop):=let f:=function_body guestFn_modify_state_commit in forall en z v,reached body entry f en ->
(forall key,has_word entry(strlit "addr")key ->has_word en(strlit "addr")key) ->reg en ->creation_cold_rows en tx fence ->
evaluate(f,en)=(Some(panSem.Return v),z) ->Q z /\reg z /\forall a,watch a ->memory z a=memory en a.
Theorem registered_nonce_return_post (Q:state 64 F->Prop):
(forall s t,state_frame t=state_frame s -> Q s -> Q t) ->
mapped entry ->evaluate(body,entry)=(Some(panSem.Return ret),last) ->reg entry ->creation_cold_rows entry tx fence ->
owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
nonce_getter_effect ->nonce_commit_post Q ->
Q last /\reg last /\forall a,watch a ->memory last a=memory entry a.
Proof.
intros FrameQ M Run Init Cold Owned Room Before Read Commit.
set(P:=fun s:state 64 F=>reg s /\forall a,watch a ->memory s a=memory entry a).
assert(SameP:forall s t,state_frame t=state_frame s ->P s ->P t).
{ intros s t E (R & W);split;[exact(registered_message_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)). }
refine(returning_increment_nonce_to entry last ret (fun s=>creation_cold_rows s tx fence /\P s) (fun s=>Q s /\P s) M
(conj Cold(conj Init(fun _ _=>eq_refl))) _ _ _ _ _ _ Run).
- intros s t E (C & R);split;[change(creation_cold_rows(state_frame t)tx fence);now rewrite E|exact(SameP s t E R)].
- intros s t E (Q0 & Ps);exact(conj(FrameQ s t E Q0)(SameP s t E Ps)).
- intros en z v At Arg (C & R & W) Ev;destruct(Read en z v At Arg R C Ev)as(C0 & Final & Keep).
exact(conj C0(conj Final(fun a K=>eq_trans(Keep a K)(W a K)))).
- intros pre _ (_ & (Gr & _) & _);destruct Gr as(h & os & fs & ws0 & Ptr & A & Max & _);exists h;auto.
- intros pre updated h top At (C & R & W) Frame Names.
split;[exact(creation_cold_heap pre updated bs tx msg fence first owns h top (proj1 R) C Frame)|].
split;[refine(registered_table_heap_frame pre updated _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top
(path_mapped _ _ _ _ M At) R Owned Room Frame _ _);apply Names;cbn;tauto|].
pose proof(proj1 R)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as <-.
intros a K;rewrite(table_older_words _ _ _ _ Frame);[exact(W a K)|pose proof(Before a K);pose proof(Fits packet bytes Owned);lia].
- intros en z v At Arg (C & R & W) Ev;destruct(Commit en z v At Arg R C Ev)as(Qend & Final & Keep).
exact(conj Qend(conj Final(fun a K=>eq_trans(Keep a K)(W a K)))).
Qed.



End Nonce.
End Qz2d94.

Module Qz2d95.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1901 Qz18bb Qzf20 Qz18d2 Qz18c0 Qzd80 Qz819 Qz89e Qz848 Qza12 Qz84b Qzd7b Qzc7 Qz9a8 Qz2c1 Qz1bd Qzb0 Qz1904 Qzd Qzf Qz15 Qz1e Qz2ef Qza0 Qz1dd Qzb Qzd77 Qzd7d Qz12c Qz96 Qz1a0.
Import Qz18c8 Qz2d90 Qz2d8d Qz169d Qz2041 Qz2d91 Qz2e9 Qz17aa Qz1d0 Qza1.
Import extra.
Import Qz2d94 Qz1ca2 Qz1e3 Qz1d0 Qz81c.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_increment_nonce).
Definition marked_creation_target {F}(s:state 64 F)bs tx msg fence first owns:=
(exists key,has_word s(strlit "target")key /\gas_cell s msg 32=Word key) /\
creation_key_at_route s bs tx msg fence first owns /\creation_cold_rows s tx fence.
Section Nonce.
Context {F:Type}(entry:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s o:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first o packet bytes).
Definition creation_nonce_children:=forall en fin v key (extra:word 64->N->Prop),
let wide:=fun b len=>owns b len \/extra b len in
reached Qz34d.creation_body entry body en ->evaluate(body,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->
has_word en(strlit "addr")key ->owned_query 20 wide key ->reg en wide ->creation_cold_rows en tx fence ->
nonce_getter_effect en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide watch /\
nonce_site_effect en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide watch(function_body guestFn_modify_state_commit).


Definition creation_nonce_children_post (Q:state 64 F->Prop):=forall en fin v key (extra:word 64->N->Prop),
let wide:=fun b len=>owns b len \/extra b len in
reached Qz34d.creation_body entry body en ->evaluate(body,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->
has_word en(strlit "addr")key ->owned_query 20 wide key ->reg en wide ->creation_cold_rows en tx fence ->
nonce_getter_effect en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide watch /\
nonce_commit_post en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide watch Q.
Theorem marked_nonce_call_post (s t:state 64 F)(Q:state 64 F->Prop):
(forall u v,state_frame v=state_frame u ->Q u ->Q v) ->
let call:=discard_call(strlit "increment_nonce")[Var Local(strlit "target")] in
mapped s ->reached Qz34d.creation_body entry call s ->lower<=clock t ->
marked_creation_target s bs tx msg fence first owns ->reg s owns ->
owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
creation_nonce_children_post Q ->evaluate(call,s)=(None,t) ->
Q t /\reg t owns /\forall a,watch a ->memory t a=memory s a.
Proof.
intros FrameQ call M At Time ((arg & LocalKey & Cell) & (key & extra & Target & Gr & Operand) & Cold) R Owned Room Before Children Ev.
rewrite Target in Cell;injection Cell as <-.
destruct(plain_call_none s t _ _ Ev)as(pc & ls & sh & v & fin & Enter & Execute & Shape & ->).
pose proof Enter as(args & Actual & Lookup & Tick).
assert(Fn:FLOOKUP guest_table(strlit "increment_nonce")=Some([(strlit "addr",One)],(body,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Lookup;destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(w & -> & Addr & ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold has_word in LocalKey;rewrite LocalKey in Actual;injection Actual as <-.
set(en:=set_locals ls(dec_clock s))in *;set(wide:=fun b len=>owns b len \/extra b len).
assert(Ren:reg en wide)by(exact(registered_message_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl (conj Gr (proj2 R)))).
assert(Visit:reached Qz34d.creation_body entry body en)by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
destruct(Children en fin v key extra Visit Execute Time Addr Operand Ren Cold)as(Read & Commit).
destruct(registered_nonce_return_post en fin v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide watch Q FrameQ
M Execute Ren Cold (or_introl Owned) Room Before Read Commit)as(Qend & Final & Keep).
pose proof(registered_message_frame fin (set_locals(locals s)fin) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Final)as(G & C).
split;[exact(FrameQ fin (set_locals(locals s)fin) eq_refl Qend)|split];[exact(conj(runtime_table_restriction _ bs tx msg fence first wide owns(fun b len R=>or_introl R)G)C)|exact Keep].
Qed.

Theorem marked_nonce_call (s t:state 64 F):
let call:=discard_call(strlit "increment_nonce")[Var Local(strlit "target")] in
mapped s ->reached Qz34d.creation_body entry call s ->lower<=clock t ->
marked_creation_target s bs tx msg fence first owns ->reg s owns ->
owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
creation_nonce_children ->evaluate(call,s)=(None,t) ->
reg t owns /\forall a,watch a ->memory t a=memory s a.
Proof.
intros call M At Time Mark R Own Room Before Children Run.
refine(proj2(marked_nonce_call_post s t (fun _=>True) (fun _ _ _ _=>Logic.I) M At Time Mark R Own Room Before _ Run)).
intros en fin v key extra wide NAt Ev Cut Addr Query R0 Cold.
destruct(Children en fin v key extra NAt Ev Cut Addr Query R0 Cold)as(Read & Commit).
split;[exact Read|intros u z rv Reach Arg Reg Rows Ret;exact(conj Logic.I(Commit u z rv Reach Arg Reg Rows Ret))].
Qed.
End Nonce.
End Qz2d95.

Module Qz2d96.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd9f Qz487 Qz1a84 Qz203c Qz2043 Qz2044 Qz2d95 Qz2041 Qz12c Qzb Qz18c4 Qz2d92 Qz18bb Qz18c0 Qzf20 Qz377 Qz45f Qz7ca Qz9eb Qz1e Qz15 Qz34d Qz1a0 Qz1d0 Qz489 Qza1 Qza0 Qz2ef Qz1e3 Qza14 Qz1dd Qz30f Qz12dc Qz2d93 Qzdfe Qz483 Qzd Qzf Qz136 Qz9b.
Open Scope N_scope.

Import Qz1a89.
Local Example finish_body:ep_bodyof(strlit "create_finish")=function_body guestFn_create_finish.
Proof. vm_compute;reflexivity. Qed.
Import Qz1d1 Qz350 Qz2c4.
Section Registration.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition creation_process_site:=forall s ls rt child z,
caller_path(child_binding(strlit "process_message"))create_route s creation_body entry ->
reached creation_body entry create_route s ->
Qz1d0.entry_call s(strlit "process_message")[Var Local(strlit "msg")]process_body ls rt ->
let call:=set_locals ls(dec_clock s)in has_word call(strlit "msg")msg ->
evaluate(process_body,call)=(Some(panSem.Return(ValWord child)),z) ->lower<=clock z ->
reg call ->(forall a,watch a ->memory call a=memory entry a) ->reg z /\forall a,watch a ->memory z a=memory call a.
Definition creation_restore_sites:=forall q args s child ls rt r z,
reached creation_body entry q s ->calls_here q(strlit "state_restore")args ->
Qz1d0.entry_call s(strlit "state_restore")args child ls rt ->
let call:=set_locals ls(dec_clock s)in evaluate(child,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
reg call ->reg z /\forall a,watch a ->memory z a=memory call a.
Definition creation_plain_sites:=creation_process_site /\creation_restore_sites.
Definition creation_deposit_origin (call:state 64 F) ptr:=
exists finish install last val,
reached creation_body entry(function_body guestFn_create_finish)finish /\
reached(function_body guestFn_create_finish)finish creation_install_tail install /\
evaluate(creation_install_tail,install)=(Some(panSem.Return val),last) /\
reached creation_install_tail install(function_body guestFn_set_code)call /\
heap_ptr_at install ptr /\deposit_address install call ptr /\has_word install(strlit "msg")msg /\
w2n msg+176<=w2n ptr /\forall a,watch a ->memory install a=memory entry a.
Definition creation_call_sites:=creation_plain_sites /\
(forall site fin hp len value,reached creation_body entry (function_body guestFn_set_code)site ->
creation_deposit_origin site hp ->has_word site(strlit "code")hp ->has_word site(strlit "code_len")len ->
w2n len<=65536 ->w2n hp+w2n len<=w2n heap_limit ->
evaluate(function_body guestFn_set_code,site)=(Some(panSem.Return value),fin) ->
lower<=clock fin ->reg site ->reg fin /\forall a,watch a ->memory fin a=memory site a).

Theorem placed_registered_return last val:mapped entry ->evaluate(creation_body,entry)=(Some(panSem.Return val),last) ->
lower<=clock last ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
global_word entry(strlit "evm_empty") ->
(forall s t fr,reached creation_body entry Qz2c4.process_body s ->
evaluate(Qz2c4.process_body,s)=(Some(panSem.Return(ValWord fr)),t) ->frame_record fr) ->
has_word entry(strlit "msg")msg ->storage_before entry tx fence ->
(forall (s t:state 64 F),mapped s ->memory_globals s=memory_globals entry ->memaddrs s=memaddrs entry ->be s=be entry ->
(forall key,gas_cell entry msg 32=Word key ->has_word s(strlit "target")key) ->
evaluate(discard_call(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->reg s ->
marked_creation_target t bs tx msg fence first owns /\reg t /\forall a,watch a ->memory t a=memory s a) ->
creation_nonce_children entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch ->creation_call_sites ->reg entry ->reg last /\forall a,watch a ->memory last a=memory entry a.
Proof.
intros M Run Time Owned Room Before Empty Place Msg Storage Mark Nonce ((Process & Restore) & Install) Init.
set(P:=fun s:state 64 F=>reg s /\forall a,watch a ->memory s a=memory entry a).
assert(Same:forall s t,state_frame t=state_frame s ->P s ->P t).
{ intros s t E (R & W);split;[exact(registered_message_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)). }
assert(Heap:forall s,P s ->exists h,heap_ptr_at s h /\alignment.aligned 3 h /\w2n h<=w2n heap_limit).
{ intros s ((G & _) & _);destruct G as(h & old & fresh & warm & Ptr & Al & Max & _);exists h;auto. }
assert(Transfer:forall s t h,mapped s ->table_heap_frame s t h h ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->P s ->P t).
{ intros s t h Ms Fr A I (R & W);split;[exact(registered_table_heap_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr A I)|].
pose proof(proj1 R)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(table_heap_before _ _ _ _ Fr)as Eq;pose proof(eq_trans(eq_sym Ptr)Eq)as Ident;injection Ident as <-.
intros a K;rewrite(table_older_words _ _ _ _ Fr);[exact(W a K)|pose proof(Before a K);pose proof(Fits packet bytes Owned);lia]. }
assert(Move:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E D B Ps;destruct(Heap _ Ps)as(h & Ptr & Al & Max).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
apply(Transfer s t h Ms);[constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|
now rewrite Gl|now rewrite Gl|exact D|exact B|intros a _;now rewrite Mem]|now rewrite Gl|now rewrite Gl|exact Ps]. }
refine(placed_creation_return entry last val P M Run Same Move _ Empty Heap Transfer _ _ Place msg tx fence (fun s=>marked_creation_target s bs tx msg fence first owns) Msg Storage _ _ _ (conj Init(fun _ _=>eq_refl))).
- intros s v Ms (R & W);split;[exact(registered_ev_update s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ v Ms Owned Room R)|exact W].
- intros q args Here s child ls rt r z At (R & W) Enter E Flow.
pose proof(entry_reached creation_body entry q s (strlit "state_restore") args child ls rt At Here Enter)as Visit.
pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Run,E in T;cbn[snd]in T.
destruct(Restore q args s child ls rt r z At Here Enter E Flow ltac:(lia)
(registered_message_frame s (set_locals ls(dec_clock s)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R))as(Rt & Keep).
exact(conj Rt(fun a K=>eq_trans(Keep a K)(W a K))).
- intros q args s body ls rt r z child message Original BoundMsg Here At Ps Active Fr Enter E Flow.
unfold has_word in Original,Msg;rewrite Msg in Original;injection Original as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Fn:body=function_body guestFn_create_finish).
{ rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Ms) Enter).
exact finish_body. }
subst body;set(call:=set_locals ls(dec_clock s))in *.
pose proof(entry_reached creation_body entry q s _ args _ ls rt At Here Enter)as Visit.
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
+ destruct(returning_deposit_prefix P child Fr Move Heap Transfer call z ret Ms Active (Same s call eq_refl Ps) E)
as(len & site & done_ & Path & Narg & Small & MsgSlot & Act & ExecInit & Exec & Close).
apply Close;pose proof(reached_trans _ _ _ _ _ _ Visit Path)as To.
assert(R:reg done_ /\forall a,watch a ->memory done_ a=memory site a).
{ refine(registered_code_install site done_ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch len _ (path_mapped _ _ _ _ M To)
Owned Room Before Narg Small _ Exec I (proj1 ExecInit)).
intros x fin hp v Step Code Len Range Ptr Addr Rx Ex.
pose proof(reached_trans _ _ _ _ _ _ To Step)as AtSet.
pose proof(reached_return_time _ _ _ _ AtSet)as T;rewrite Run,Ex in T;cbn[snd]in T.
refine(Install x fin hp len v AtSet _ Code Len Small Range Ex ltac:(lia) Rx).
exists call,site,done_,ret;refine(conj Visit(conj Path(conj Exec(conj Step(conj Ptr(conj Addr(conj _ (conj _ (proj2 ExecInit))))))))).
- unfold has_word;rewrite MsgSlot;exact BoundMsg.
- pose proof(proj1(proj1 ExecInit))as(h & os & fs & ws0 & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(eq_trans(eq_sym H)Ptr)as Equal;injection Equal as <-;pose proof(Bounds packet bytes Owned);lia. }
exact(conj(proj1 R)(fun a K=>eq_trans(proj2 R a K)(proj2 ExecInit a K))).
+ change(tag=strlit "EvmErr")in Flow;subst tag.
exact(caught_deposit_prefix P child Fr Move Heap Transfer call z err Ms (conj(Same s call eq_refl Ps)Active) E).
- intros s t Ms Data Dom Byte Named Eval (Rs & Old);destruct(Mark s t Ms Data Dom Byte Named Eval Rs)as(Key & Rt & Keep).
exact(conj(conj Rt(fun a W=>eq_trans(Keep a W)(Old a W)))Key).
- intros s t At Key (Rs & Old) Eval;pose proof(reached_return_time _ _ _ _ At)as T;rewrite Run,Eval in T;cbn[snd]in T.
destruct(marked_nonce_call entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch s t
(path_mapped _ _ _ _ M At) At ltac:(lia) Key Rs Owned Room Before Nonce Eval)as(Rt & Keep).
exact(conj Rt(fun a W=>eq_trans(Keep a W)(Old a W))).
- intros s ls rt fr z Path At Enter Name (R & W) Ev.
pose proof(entry_reached creation_body entry create_route s (strlit "process_message") [Var Local(strlit "msg")] process_body ls rt At ltac:(split;reflexivity) Enter)as Inside.
pose proof(reached_return_time _ _ _ _ Inside)as Cut;rewrite Run,Ev in Cut;cbn[snd]in Cut.
destruct(Process s ls rt fr z Path At Enter Name Ev ltac:(lia)
(registered_message_frame s (set_locals ls(dec_clock s)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R) W)as(Rt & Cells).
exact(conj Rt(fun a Wa=>eq_trans(Cells a Wa)(W a Wa))).
Qed.
End Registration.
End Qz2d96.

Module Qz2d97.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz2d96 Qza14 Qz9eb Qz377 Qz45f Qz1904 Qz18fe Qz190e Qz18d5 Qz18bb Qzd Qz15 Qz1e Qz1d0 Qz1dd Qz2ef Qz1a0 Qz1839 Qz819 Qzd77 Qzd80 Qzd7d.
Open Scope N_scope.

Import SourceSemantics.
Import Qz18ea Qz18e8 Qz9cc Qz7ca Qz1847 Qz45e Qzf20 Qza2a Qz9f8 Qzd22 Qzd2e Qz1e3 Qz30f Qz487 Qzb Qz9b Qzd7f.
Import panProps.

Import Qz18e7 Qz26 Qz18d2.
Import finite_map.
Import string.
Import mlstring.
Import Qzd78 Qz18c8 Qz1906 Qz81c Qz18c4 Qz34d Qzdfe.
Import panLang.
Import Qz78f Qz18fd Qz18eb Qz18d7 Qz785 Qz489.
Theorem creation_read_cold_return (body:prog 64) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val:
creation_read_root body ->invariant_check pure_statement(phrase_tree_check account_witness_site deployable_leaf 7)body=true ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let registered:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
wrapper_packet_origin start lower body en msg packet ->reached Qz15.entry_call start body en ->
evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(exists key,has_word en(strlit "addr")key /\owned_query 20 owns key) ->
read_updates_at en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet) owns watch body ->
registered en ->creation_cold_rows en tx fence ->
creation_cold_rows mid tx fence /\registered mid /\forall a,watch a ->memory mid a=memory en a.
Proof.
intros Source Checked D start registered U P Nib Sponge Pl Root At Run Cut Room Before Sub Key Updates Init Storage.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Protect:owns(n2w 88)(w2n bs+80-88)).
{ apply Sub;left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
refine(read_observed en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns watch Room (Sub _ _ (or_intror(conj eq_refl eq_refl))) Before
body Checked (fun s=>creation_cold_rows s tx fence) mid val _ _ _ Me Run Cut Updates Init Storage).
- intros s z h top Reg Frame Q.
pose proof(proj1 Reg)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & Fm & Ff & Fh & _).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as <-.
refine(creation_cold_older s z bs tx msg fence first owns (proj1 Reg) Protect Q (table_memory_domain _ _ _ _ Frame)(table_byte_order _ _ _ _ Frame)(table_transaction_pointer _ _ _ _ Frame) _).
intros a L H;apply(table_older_words _ _ _ _ Frame);lia.
- intros site f args x child ls rt r z ->;exact(creation_cold_setter body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Source Me Sub Key site args x child ls rt r z).
- intros child x z v Kind To Ev End Reg Q.
destruct(proj2 Updates child x z v Kind To Ev End Reg)as(Rz & _).
pose proof(proj1 Reg)as(h & os & fs & ws0 & Ptr & _ & Max & TxLo & _ & Fm & Ff & Fh & _ & Ts & _).
pose proof(proj1 Rz)as(h0 & os0 & fs0 & ws1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & TsZ & _).
pose proof(reached_trans _ _ _ _ _ _ At To)as Visit.
destruct(wrapper_path_nibble input ctxt s0 k lower body en msg packet child x pl D Root To Nib)as(nib & Bound & Gap).
pose proof(path_code _ _ (proj1 M) _ _ Visit)as Code.
refine(creation_cold_older x z bs tx msg fence first owns (proj1 Reg) Protect Q (proj1(evaluate_invariants _ _ _ _ Ev))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Ev))))(eq_trans TsZ(eq_sym Ts)) _).
intros a L H;destruct Kind as[->| ->].
+ apply(witness_word_kept x z a v Code);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia) Bound);try assumption;lia.
+ apply(witness_word_kept_sr x z a v Code);[|exact Ev].
apply(initialized_witness_word_sr input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia) Bound);try assumption;lia.
Qed.

Theorem deployable_storage_return input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let body:=function_body guestFn_account_deployable in
let registered:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
wrapper_packet_origin start lower body en msg packet ->reached Qz15.entry_call start body en ->
evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(exists key,has_word en(strlit "addr")key /\owned_query 20 owns key) ->
deployable_updates en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet) owns watch ->
registered en ->creation_cold_rows en tx fence ->
creation_cold_rows mid tx fence /\registered mid /\forall a,watch a ->memory mid a=memory en a.
Proof.
apply(creation_read_cold_return (function_body guestFn_account_deployable) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val (or_introl eq_refl) deployable_body_checked).
Qed.
End Qz2d97.

Module Qz2d98.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qza14 Qz9eb Qz377 Qz45f Qz1904 Qz18fe Qz18d5 Qz18bb Qzd Qz15 Qz1e Qz1d0 Qz1dd Qz2ef Qz1a0 Qz1839 Qz819 Qzd77 Qzd80 Qzd7d.
Open Scope N_scope.

Import SourceSemantics.
Import Qz18ea Qz18e8 Qz9cc Qz7ca Qz1847 Qz45e Qzf20 Qza2a Qz9f8 Qzd22 Qzd2e Qz1e3 Qz30f Qz487 Qzb Qz9b Qzd7f.
Import panProps.

Import Qz18e7 Qz26 Qz18d2.
Import finite_map.
Import string.
Import mlstring.
Import Qz18c8 Qz2d97 Qz81c Qz18c4 Qz34d Qzdfe.
Import panLang.
Import Qz78f Qz18fd Qz785 Qz18eb Qz18d7 Qza1 Qz1bd Qz489.
Local Abbreviation getter:=(function_body guestFn_get_account).
Example nonce_getter_checked:invariant_check pure_statement(phrase_tree_check account_witness_site deployable_leaf 7)getter=true.
Proof. vm_compute;reflexivity. Qed.
Theorem nonce_getter_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word 64->Prop) en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let reg:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower getter en msg packet ->reached Qz15.entry_call start getter en ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a /\w2n a+8<=w2n packet) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->reg en ->creation_cold_rows en tx fence ->
creation_cold_rows mid tx fence /\reg mid /\forall a,watch a ->memory mid a=memory en a.
Proof.
intros D start reg U P Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Addr Operand Init Cold.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
refine(creation_read_cold_return getter input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val
(or_intror(or_introl eq_refl)) nonce_getter_checked D U P Nib Sponge Bl Origin Root Run Time Room
(fun a W=>proj2(Range a W)) Sub (ex_intro _ key(conj Addr Operand)) _ Init Cold).
split;[exact(creation_read_setters getter en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch
(or_intror(or_introl eq_refl)) Me Sub Covered (ex_intro _ key(conj Addr Operand)))|].
intros body x z v Kind At Ev Cut R.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet body x pl D Origin At Nib)as(nib & Bound & Gap).
pose proof(path_code _ _ (proj1 M) _ _ To)as C.
split.
- exact(account_witness_mode false body input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind ltac:(apply Sub;left;left;left;right;right;right;right;right;auto) D To Bound ltac:(lia) ltac:(lia) ltac:(lia) U P R Ev Cut).
- destruct(proj1 R)as(h & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
intros a W;destruct(Range a W);pose proof(Fits packet (w2n stop-w2n packet)(Sub _ _ (or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
+ apply(witness_word_kept x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
+ apply(witness_word_kept_sr x z a v C);[|exact Ev].
apply(initialized_witness_word_sr input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
Qed.
End Qz2d98.

Module Qz2d99.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qza14 Qz9eb Qz377 Qz45f Qz1904 Qz18fe Qz18d5 Qz18bb Qzd Qz15 Qz1e Qz1d0 Qz1dd Qz2ef Qz1a0 Qz1839 Qz819 Qzd77 Qzd80 Qzd7d.
Open Scope N_scope.

Import SourceSemantics.
Import Qz18ea Qz18e8 Qz9cc Qz7ca Qz1847 Qz45e Qzf20 Qza2a Qz9f8 Qzd22 Qzd2e Qz1e3 Qz30f Qz487 Qzb Qz9b Qzd7f.
Import panProps.

Import Qz18e7 Qz26 Qz18d2.
Import finite_map.
Import string.
Import mlstring.
Import Qz18c8 Qz2d97 Qz81c Qz18c4 Qz34d Qzdfe.
Import panLang.
Import Qz78f Qz18fd Qz785 Qz18eb Qz18d7 Qza1 Qz1bd Qz489.
Local Abbreviation getter:=(function_body guestFn_get_account).
Import Qz2d98 Qz18fe.
Local Abbreviation pre_getter:=(function_body guestFn_get_pre_state_account).
Import Qz785 Qz18d7 Qz18fe.
Local Example pre_getter_checked:invariant_check pure_statement(phrase_tree_check account_witness_site deployable_leaf 7)pre_getter=true.
Proof. vm_compute;reflexivity. Qed.
Theorem registered_account_read_updates body (reader:body=getter \/body=pre_getter) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word 64->Prop) en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower body en msg packet ->reached Qz15.entry_call start body en ->
evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a /\w2n a+8<=w2n packet) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->
read_updates_at en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns watch body.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Addr Operand.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
split;[exact(creation_read_setters body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch
(or_intror reader) Me Sub Covered (ex_intro _ key(conj Addr Operand)))|].
intros sub x z v Kind At Ev Cut R.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower body en msg packet sub x pl D Origin At Nib)as(nib & Bound & Gap).
pose proof(path_code _ _ (proj1 M) _ _ To)as C.
split.
- exact(account_witness_mode false sub input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind ltac:(apply Sub;left;left;left;right;right;right;right;right;auto) D To Bound ltac:(lia) ltac:(lia) ltac:(lia) U P R Ev Cut).
- destruct(proj1 R)as(h & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
intros a W;destruct(Range a W);pose proof(Fits packet (w2n stop-w2n packet)(Sub _ _ (or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
+ apply(witness_word_kept x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
+ apply(witness_word_kept_sr x z a v C);[|exact Ev].
apply(initialized_witness_word_sr input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
Qed.

Theorem returning_registered_account_read body (reader:body=getter \/body=pre_getter) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word 64->Prop) en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let reg:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower body en msg packet ->reached Qz15.entry_call start body en ->
evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a /\w2n a+8<=w2n packet) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->reg en ->
reg mid /\forall a,watch a ->memory mid a=memory en a.
Proof.
intros D start reg U P Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Addr Operand Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
refine(proj2(read_observed en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns watch Room (Sub _ _ (or_intror(conj eq_refl eq_refl)))
(fun a W=>proj2(Range a W)) body ltac:(destruct reader as[->| ->];[exact nonce_getter_checked|exact pre_getter_checked]) (fun _=>True) mid val
ltac:(intros;exact I) ltac:(intros;exact I) ltac:(intros;exact I) Me Run Time _ Init I)).
exact(registered_account_read_updates body reader input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val key D U P Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Addr Operand).
Qed.

Theorem returning_code_account_read input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word 64->Prop) en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let reg:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower getter en msg packet ->reached Qz15.entry_call start getter en ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a /\w2n a+8<=w2n packet) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->reg en ->
reg mid /\forall a,watch a ->memory mid a=memory en a.
Proof. apply(returning_registered_account_read getter (or_introl eq_refl)). Qed.
End Qz2d99.

Module Qz2d9a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1a84 Qz18bb Qz18c0 Qzf20 Qz1e Qz15 Qz1a0 Qz1d0 Qza0 Qzb Qzdfe Qz483 Qzd Qzf Qz9b.
Open Scope N_scope.


Import Qz1b23 Qz18e2 Qzd7d Qz13fc.
Import alignment.
Theorem reserve_hashed_buffer {F}(s t:state 64 F)bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns hp top lo:
let reg:=fun st extra=>registered_heap st bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes in
mapped s ->reg s owns ->owns(n2w 88)(w2n bs+80-88) ->heap_ptr_at s hp ->heap_ptr_at t top ->
aligned 3 top ->88<=w2n hp ->w2n hp+32<=w2n top<=w2n heap_limit ->
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
reg t (add_interval owns hp top).
Proof.
intros reg M Init Prefix H T Al Base Span L F0 Ix Names Dom Byte Mem.
pose proof(proj1 Init)as(mark & old & fresh & warm & Ptr & A & Max & _).
unfold heap_ptr_at in Ptr;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp))in H;rewrite H in Ptr;injection Ptr as <-.
(* The interval frame protects table reads above lo. Give the fresh-region
    frame an intermediate memory which already includes the scratch writes. *)
set(u:=set_memory(fun a=>if w2n a <? lo then memory t a else memory s a)s).
assert(Iu:reg u owns).
{ refine(registered_interval_by_mode false s u bs pl rows count bo arr tx log buf ws dir floor packet bytes msg fence first hp hp lo owns Prefix M Init H H A
(conj(N.le_refl _)Max) L F0 Ix (fun _ _=>eq_refl) eq_refl eq_refl _).
intros a Above End;change((if w2n a <? lo then memory t a else memory s a)=memory s a).
destruct(N.ltb_spec(w2n a)lo);[lia|reflexivity]. }
split.
- refine(reserved_tables_across_fresh_region u t bs tx msg fence first hp top owns _ _ (proj1 Iu) H T Al ltac:(lia)
(Names _ (or_introl eq_refl)) (Names _ (or_intror(or_introl eq_refl))) Dom Byte _).
+ intros b len [B|[-> ->]];[now left|right;lia].
+ intros a End;change(memory t a=(if w2n a <? lo then memory t a else memory s a)).
destruct(N.ltb_spec(w2n a)lo);[reflexivity|now apply Mem].
- exact(proj2(registered_interval_by_mode false s t bs pl rows count bo arr tx log buf ws dir floor packet bytes msg fence first hp top lo owns Prefix M Init H T Al
ltac:(lia) L F0 Ix Names Dom Byte Mem)).
Qed.
End Qz2d9a.

Module Qz2d9b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd9f Qz487 Qz1a84 Qz203c Qz2043 Qz2044 Qz2d95 Qz2041 Qz12c Qzb Qz18c4 Qz2d92 Qz18bb Qz18c0 Qzf20 Qz377 Qz45f Qz7ca Qz9eb Qz1e Qz15 Qz34d Qz1a0 Qz1d0 Qz489 Qza1 Qza0 Qz2ef Qz1e3 Qza14 Qz1dd Qz30f Qz12dc Qz2d93 Qzdfe Qz483 Qzd Qzf Qz136 Qz9b.
Open Scope N_scope.

Import Qz186a Qz2d96 Qz2d9a Qz1ea8 Qz1ea1 Qz1ea9 Qz45e Qz18d2 Qzd7d.
Import alignment.
Section Hash.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s extra:=(registered_heap s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).
Definition creation_hashed_sites:=creation_plain_sites entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch /\
forall call site fin hp ptr len value,
reached creation_body entry (function_body guestFn_set_code)call ->
creation_deposit_origin entry msg watch call ptr ->reached (function_body guestFn_set_code)call set_code_updates site ->
heap_ptr_at call hp ->has_word site(strlit "h")hp ->aligned 3 hp ->
has_word site(strlit "code")ptr ->has_word site(strlit "code_len")len ->
FLOOKUP(locals site)(strlit "addr")=FLOOKUP(locals call)(strlit "addr") ->
w2n len<=65536 ->w2n ptr+w2n len<=w2n heap_limit ->
let top:=heap_next hp(n2w 32)in
w2n hp+32<=w2n top ->heap_ptr_at site top ->
evaluate(set_code_updates,site)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
reg site(add_interval owns hp top) ->reg fin(add_interval owns hp top) /\forall a,watch a ->memory fin a=memory site a.

Theorem registered_hash_publication start:mapped start ->base_addr start=n2w sourceBase ->
reached Qz15.entry_call start creation_body entry ->owns(n2w 88)(w2n bs+80-88) ->owns packet bytes ->
w2n sponge_frontier<=w2n bs ->w2n sponge_frontier<=floor ->w2n sponge_frontier<=w2n arr+128 ->
(forall a,watch a ->w2n sponge_frontier<=w2n a /\w2n a+8<=w2n packet) ->
creation_hashed_sites ->creation_call_sites entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch.
Proof.
intros M Base Root Prefix Owned Bfloor Floor Ifloor Watches (Other & Updates);split;[exact Other|].
intros call fin ptr len value Path Origin Code Len Small Range Run Cut Init.
pose proof(reached_trans _ _ _ _ _ _ Root Path)as To.
pose proof(path_mapped _ _ _ _ M To)as Mc.
pose proof(proj1 Init)as(hp & os & fs & ws0 & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(Fits packet bytes Owned)as Fit.
destruct(placed_code_hash call fin hp len _ _ _ value Mc Ptr Max Len (reached_set_code_workspace start call M Base To)Run)
as(site & last & Visit & Hash & Size & Names & H & Room & Keys & Dom & Byte & Mem & Exec & Last).
set(top:=heap_next hp(n2w 32))in *.
assert(Group:reg site(add_interval owns hp top)).
{ refine(reserve_hashed_buffer call site bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns hp top
(w2n sponge_frontier) Mc Init Prefix Ptr H (aligned_heap_next _ _) ltac:(lia) Room Bfloor Floor Ifloor Keys Dom Byte Mem). }
assert(Cut':lower<=clock last)by(pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Run,Exec in T;cbn[snd]in T;lia).
destruct(Updates call site last hp ptr len value Path Origin Visit Ptr Hash Al
ltac:(unfold has_word;rewrite Names by discriminate;exact Code) Size (Names (strlit "addr") ltac:(discriminate) ltac:(discriminate))
Small Range (proj1 Room) H Exec Cut' Group)as((Gr & Cat) & Keep).
split.
- refine(registered_message_frame last fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Last (conj _ Cat)).
exact(runtime_table_restriction last bs tx msg fence first _ owns (fun b n R=>or_introl R) Gr).
- intros a W;rewrite(f_equal(fun x=>memory x a)Last:memory fin a=memory last a),(Keep a W);apply Mem;pose proof(Watches a W);lia.
Qed.
End Hash.
End Qz2d9b.

Module Qz2d9c.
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
Import Qza01 Qz150d Qzd71 Qzd5b Qz12c Qz45e.
Open Scope N_scope.

Import alignment.
Import Qz1564 Qzd7f Qzd77 Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qzc45 Qz150a Qz1459 Qzd78 Qz89e Qz1509 Qz14f9 Qzd74 Qzd79 Qz1448 Qz1457 Qz819 Qzcef Qz1a0.
Import Qzd81 Qz1568 Qzd80.
Import Qz848 Qze00 Qze01 Qze03 Qz14aa Qza0c Qzb Qz1e3 Qz1e Qzf Qzd Qz1dd Qz1d0 Qz1bd Qz12c Qz3c6 Qz847.
Import Qz13fc Qz14fe Qz14fd Qzdff Qzf20 Qzd6c Qzdee Qz14d4 Qz84d Qzd7b Qz84b Qzd75 Qz1566 Qz14ff.
Import Qz176e Qz18b8 Qz18bb Qz18bc.
Import Qz18c8 Qz18c6 Qz2ef Qza0 Qz18c5 Qz1906 Qz1901 Qz18c0 Qz1907 Qz1908 Qz1909 Qzdf4 Qz18c4 Qz81c Qzd7d Qz96 Qz9b.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation jset:=(function_body guestFn_jset).
Definition commit_rows {F}(s:state 64 F)tx fence:=
storage_before s tx fence /\exists hp,heap_ptr_at s hp /\creation_account_row s tx hp.

Import Qz1e90 Qz190f.
End Qz2d9c.

Module Qz2d9d.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz17c5 Qz7f8 Qz505 Qza1 Qz1bd Qz1e3 Qzd Qz1dd Qz2ef Qz1e Qzf Qz1d0 Qza0.
Local Abbreviation destroy := (function_body guestFn_destroy_storage).
Local Abbreviation mark := (function_body guestFn_htab_set).
Local Abbreviation make_key := (function_body guestFn_sk_make).
Local Abbreviation del := (function_body guestFn_jdel).

Local Opaque evaluate guest_table guestAst arithmetic_reader function_body.
Theorem observed_destroy_return {F}(en t:state 64 F)(P:state 64 F->Prop) ret:
mapped en ->evaluate(destroy,en)=(Some(panSem.Return ret),t) ->
(forall s z,state_frame z=state_frame s ->P s ->P z) ->
(forall s z,mapped s ->memory_globals z=memory_globals s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z) ->
(forall b u v value,(b=mark \/ b=make_key \/ b=del) ->reached destroy en b u ->
evaluate(b,u)=(Some(panSem.Return value),v) ->P u ->P v) ->
P en ->P t.
Proof.
intros M Run Lift Same Step Start.
destruct destroy_directory_checks as(Control & Mark & Make & Delete).
assert(Calls:returning_frame_calls destroy en P destroy_callee).
{ intros f vs body ls sh Allowed Lookup u v value Visit Eval Inv.
apply(Lift v (state_frame v)eq_refl).
pose proof(Lift (state_frame u)u eq_refl Inv)as Iu.
unfold destroy_callee in Allowed;repeat rewrite orb_true_iff in Allowed.
destruct Allowed as[[[Pure|W]|W]|W].
- destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _).
exact(Same u v (path_mapped _ _ _ _ M Visit)
(@arithmetic_reader_sound F 10 f Pure vs body ls sh Lookup u v _ (path_code _ _ (proj1 M)_ _ Visit) Eval) D B Iu).
- apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup;rewrite Mark in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(Step mark u v value (or_introl eq_refl) Visit Eval Iu).
- apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup;rewrite Make in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(Step make_key u v value (or_intror(or_introl eq_refl)) Visit Eval Iu).
- apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup;rewrite Delete in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(Step del u v value (or_intror(or_intror eq_refl)) Visit Eval Iu). }
apply(Lift (state_frame t)t eq_refl).
exact(checked_normal_frame_control destroy en P (proj1 M)(fun _=>false)destroy_callee Calls
ltac:(intros p No;discriminate No) destroy Control en t _ (reached_root _ _)Run Logic.I (Lift en (state_frame en)eq_refl Start)).
Qed.
End Qz2d9d.

Module Qz2d9e.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Open Scope N_scope.

Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Local Opaque guestAst guest_table.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qzc45 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd.
Import Qza0c Qz80c Qza11 Qz80b Qz819.
Import alignment.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd8b.
Import Qzd80 Qzd7d.
Import Qzd8c.
Import Qz192 Qzd8d Qzd81 Qzdff Qza0f Qz2da Qze02 Qz5cc ProtectedGlobal Qz257.
Import Qzd77 Qz15d0 Qz1568 Qzf20 Qz1a63 Qz1a64 Qz1a65 Qze01 Qze00 Qze03 Qze2a Qz1507 Qz1564 Qz1567 Qz1457 Qz13fc.
Local Opaque guest_table evaluate.
Import Qz176e Qz1566.
Theorem registered_mutable_delete {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns spec tab ret:
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
runtime_tables_owning s bs tx msg fence first owns ->runtime_registered_packet s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->gas_cell s tx(record_offset spec)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
(ret=ValWord(n2w 1) ->forall hp r,heap_ptr_at s hp ->represents_block_row s tx spec r ->reusable_instance_ready s hp r ->linked_or_empty s r) ->
runtime_tables_owning t bs tx msg fence first owns /\runtime_registered_packet t bs pl rows n bo arr tx log buf cell dir floor packet bytes /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros reg Cover Tables Cat Spec Mut Slot M Arg Run Links.
destruct(reserved_linked_delete s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first transaction_fields spec tab ret owns Cover Tables Spec Slot M Arg Run Links)as(After & Words & _).
split;[exact After|split;[|exact Words]].
destruct Tables as(hp & os & fs & ws & Hp & Align & Lim & BsEnd & TxEnd & Fence & Msg & Top & Bs & Ts & Bl & Tr & Warm & Gr & Unique & Bounds).
destruct Cat as(h & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Packet & Gap).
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
destruct(deleted_member_keeps_directory s t hp dir parts records zones r index bs tx(old++fresh)(w2n hp) ret M Dir (catalog_reads_before_frontier _ _ _ _ _ _ _ Dir (N.le_refl _)) (Sep r I) I Name Ready Apart Live ArgR Run)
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
exists hp,parts,records,zones,old,fresh,index.
split;[exact(proj1 DirT)|split;[exact DirT|split]].
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply(Words bs 80 a);[apply Cover;left;left;left;auto|exact C]]|exact B].
intros row Irow;apply in_app_or in Irow as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 Fit);[|split;[exact Dom|intros a C;apply(Words tx 72 a);[apply Cover;left;right;auto|exact C]]|exact T].
intros row Irow;unfold tx_rows in Irow;cbn[List.In]in Irow;repeat destruct Irow as[<-|Irow];try contradiction;reflexivity || (vm_compute;discriminate).
+ split;[exact GroupT|split].
* exact(mutable_delete_keeps_fresh s t hp tx old fresh reg r spec ret Group Unique T R Spec Bind Mut Strong (or_intror(conj eq_refl eq_refl)) Fit (proj1 M)ArgR Run).
* exact(conj Sep(conj NameT(conj Width(conj Start(conj IxT(conj Apart(conj Scratch(conj Safe(conj Floor(conj Bound(conj Regions(conj Packet Gap)))))))))))).
Qed.
End Qz2d9e.

Module Qz2d9f.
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
Import Qza01 Qz150d Qzd71 Qzd5b Qz12c Qz45e.
Open Scope N_scope.

Import alignment.
Import Qz1564 Qzd7f Qzd77 Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qzc45 Qz150a Qz1459 Qzd78 Qz89e Qz1509 Qz14f9 Qzd74 Qzd79 Qz1448 Qz1457 Qz819 Qzcef Qz1a0.
Import Qzd81 Qz1568 Qzd80.
Import Qz848 Qze00 Qze01 Qze03 Qz14aa Qza0c Qzb Qz1e3 Qz1e Qzf Qzd Qz1dd Qz1d0 Qz1bd Qz12c Qz3c6 Qz847.
Import Qz13fc Qz14fe Qz14fd Qzf20 Qzd6c Qzdee Qz14d4 Qz84d Qzd7b Qz84b Qzd75 Qz1566 Qz14ff.
Import Qz176e Qz18b8 Qz18bc.
Import Qz18c8 Qz18c6 Qz2ef Qza0 Qz18c5 Qz1906 Qz1901 Qz18c0 Qz1907 Qz1908 Qz1909 Qzdf4 Qz18c4 Qz81c Qzd7d Qz96 Qz9b.

Import Qz1e90 Qz190f.
Import Qz1e91 Qz1a7b Qz1a7c.
Import Qz2d9e Qze2a Qz17ba Qz1569 Qzdff Qz18bb Qzdfe Qz18d2.
Local Abbreviation del:=(function_body guestFn_jdel).
Theorem registered_mutable_jdel {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec dst key rv:
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
mapped s ->(forall b len,base b len ->owns b len) ->creation_journal_names s log ->creation_journal_bounds bs tx log bo arr floor ->
w2n msg+176<=w2n packet ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->
gas_cell s tx(record_offset spec)=Word dst ->linked_transaction_target s dst ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->reg s ->
evaluate(del,s)=(Some(panSem.Return rv),t) ->
reg t /\forall b len a,owns b len ->contained_word b len a ->
~(w2n log<=w2n a<w2n log+journal_bytes) ->memory t a=memory s a.
Proof.
intros base reg M Base (J & Cap) (Before & Bo & Arr & Tx & Floor) Room Spec Mut Slot Linked Tab Key R Run.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Ali & Max & BL & TL & MF & Ff & Fh & _ & Ts & _ & _ & _ & _ & _ & Bounds).
assert(Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len B;apply Base;now left).
assert(Tables:runtime_message_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)
by(exact(runtime_table_restriction s bs tx msg fence first owns _ Cover (proj1 R))).
destruct(runtime_jdel_prepares_table_delete_frame_named del s s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first dst key rv M Tables Before ltac:(lia) J Cap Tab Key(reached_root _ _)Run)
as[Early|(en & last & v & At & Del & Frame & _ & Arg & _ & Fields & _ & hp & top & H & Next & Al & Span & Bs & Txs & Acc & Ix & Dom & Byte & Journal)].
- pose proof(f_equal fst Early:memory t=memory s)as Mem;pose proof(f_equal snd Early:globals t=globals s)as Gl.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Fr:table_heap_frame s t h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Ali|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact D|exact B|intros;now rewrite Mem]. }
split;[refine(registered_table_heap_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M R (Base _ _ (or_intror(conj eq_refl eq_refl))) Room Fr _ _);now rewrite Gl|intros;now rewrite Mem].
- pose proof(eq_trans(eq_sym Ptr)H)as Equal;injection Equal as <-.
assert(Older:journal_older_frame s en h log)by(intros a Fit Out;exact(Journal a(or_introl Fit)Out)).
assert(Own:owns log journal_bytes)by(apply Cover;left;left;unfold withdrawal_block_regions;right;right;right;left;right;auto).
assert(Names:forall nm,List.In nm [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)nm=FLOOKUP(globals s)nm)by(intros nm [<-|[<-|[<-|[<-|[]]]]];assumption).
pose proof(journal_keeps_registered_heap s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top M R H Next Al Span Before ltac:(lia) ltac:(lia) ltac:(lia) Own Names Dom Byte Older)as Ren.
assert(Fit:record_offset spec+8<=72)by(unfold tx_rows in Spec;cbn[List.In]in Spec;repeat destruct Spec as[<-|Spec];try contradiction;vm_compute;discriminate).
pose proof(eq_trans(Fields _ Fit)Slot)as Field.
pose proof(linked_journal_target s en bs tx msg fence first owns h top spec dst log (proj1 R) H Next (proj1 Span) Own Spec Slot Linked Dom Byte Older)as Link.
destruct(registered_mutable_delete en last bs pl rows n bo arr tx log buf ws dir floor packet (w2n stop-w2n packet) msg fence first owns spec dst v Cover (proj1 Ren)(proj2 Ren)
Spec Mut Field (path_mapped _ _ _ _ M At) Arg Del)as(G & C & Words).
+ intros _ h0 row H0 ((_ & Sel) & _) Ready;exact(Link _ row H0 ltac:(congruence) Ready).
+ split;[exact(registered_message_frame last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(conj G C))|].
intros b len a O Cell Away;rewrite(f_equal(fun z=>memory z a)Frame:memory t a=memory last a),(Words b len a O Cell).
apply Older;[destruct(Bounds b len O)as(_ & _ & Hi);destruct Cell;lia|exact Away].
Qed.
End Qz2d9f.

Module Qz2da0.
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
Import Qza01 Qz150d Qzd71 Qzd5b Qz12c Qz45e.
Open Scope N_scope.

Import alignment.
Import Qz1564 Qzd7f Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qzc45 Qz150a Qz1459 Qzd78 Qz89e Qz1509 Qz14f9 Qzd74 Qzd79 Qz1448 Qz1457 Qz819 Qzcef Qz1a0.
Import Qzd81 Qz1568 Qzd80.
Import Qz848 Qze00 Qze01 Qze03 Qz14aa Qza0c Qzb Qz1e3 Qz1e Qzf Qzd Qz1dd Qz1d0 Qz1bd Qz12c Qz3c6 Qz847.
Import Qz13fc Qz14fe Qz14fd Qzdff Qzf20 Qzd6c Qzdee Qz14d4 Qz84d Qzd7b Qz84b Qzd75 Qz1566 Qz14ff.
Import Qzd77.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd80 Qz12c Qzd Qzb Qzd71 Qz96 Qzd6c Qzdee Qz1210 Qz1e Qz2ef Qzd78 Qzf2c Qza0 Qz1d0 Qzdf4 Qzd81 Qzf Qz819 Qz1a0 Qz9b.

Open Scope N_scope.

Import Qzdff Qzc45 Qz84d Qzd7b Qz84b Qzd75 Qz89e Qza0c Qzf20.
Import Qz1569 Qz1507 Qz1565.
Import Qz156a Qz176d Qz14eb Qz1446.
Import Qz1773 Qz1770 Qz176f Qz1210 Qzd8d.
Import Qz18bb.
Theorem registered_key_scratch_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns p len:
mapped s ->registered_heap s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes ->
(p=buf /\len=64 \/p=block_key_address bs /\len=52 /\w2n p+52<=w2n arr+128) ->
w2n bs+80<=w2n p ->w2n p+len<=w2n tx ->owns p 64 ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n p \/w2n p+len<=w2n a ->memory t a=memory s a) ->
registered_heap t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes.
Proof.
intros M (Tables & hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Packet & IX) Choice Before After Own G Dom Byte Write.
pose proof Tables as(h & os & fs & ws & Ptr & Al & Max & Bl & Tr & Fence & Msg & Top & _).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite G;exact H).
assert(Size:len<=64)by(destruct Choice as[[_ ->]|[_ [-> _]]];lia).
assert(WordFrame:forall b n a,segment_apart b n p len ->contained_word b n a ->memory t a=memory s a).
{ intros b k a Far [L U];apply Write;destruct Far;[left|right];lia. }
destruct(runtime_group_snapshot s bs tx msg fence first hp owns Tables H)as(os0 & fs0 & ws0 & Block & Tx & Warm & Gr & Recover).
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,instance_segments r b n ->contained_word b n a ->memory t a=memory s a).
{ intros r I b k a Seg C;apply(WordFrame b k a);[|exact C].
destruct(proj2(proj1 Gr r I)p 64 b k Own Seg);unfold segment_apart;[right|left];lia. }
assert(BoEq:old=os0).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs /\n=80 \/ b=tx /\n=72 \/ b=msg /\ n=176) ->contained_word b n a ->memory t a=memory s a).
{ intros b k a [[-> ->]|[[-> ->]|[-> ->]]] [L U];apply Write;[left|right|right];lia. }
assert(Full:runtime_tables_owning t bs tx msg fence first owns).
{ apply(Recover t hp Stop Al (conj(N.le_refl _)Max) ltac:(now rewrite G) ltac:(now rewrite G) Dom Byte).
intros a [C|[C|[C|(r & base & k & I & S & C)]]];[apply(FKeep _ _ _ (or_introl(conj eq_refl eq_refl)) C)|apply(FKeep _ _ _ (or_intror(or_introl(conj eq_refl eq_refl))) C)|apply(FKeep _ _ _ (or_intror(or_intror(conj eq_refl eq_refl))) C)|exact(RowWords r I base k a S C)]. }
pose proof Regions as(Bs & TxR & Pivot & Buf & Key).
assert(Protected:catalog_protected_region parts records zones p len)by(destruct Choice as[(-> & ->)|(-> & -> & _)];assumption).
assert(Dt:catalog_directory t hp dir parts records zones).
{ destruct Protected as(Cover & Rows & Zones);pose proof Dir as(_ & _ & _ & _ & _ & C).
eapply(catalog_directory_piece_frame s t hp hp dir parts parts records zones Dir M Dom Byte Stop (N.le_refl _) (or_introl eq_refl) ltac:(now rewrite G)).
intros b k Piece a W;exact(WordFrame b k a(catalog_pieces_apart s hp dir parts records zones p len C Cover Rows Zones b k Piece) W). }
assert(Move:forall r,instance_ready s hp r ->(forall b k a,instance_segments r b k ->contained_word b k a ->memory t a=memory s a) ->instance_ready t hp r).
{ intros r (Base & W & Wide & Live) Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(table_contents_frame s t hp hp _ _ _ (table_lanes r)_ Live(N.le_refl _) W eq_refl Dom Byte Kept). }
assert(Ix:instance_ready t hp index).
{ apply(Move index Ready);intros b k a S W;apply(WordFrame b k a);[|exact W].
destruct Choice as[(-> & ->)|(-> & -> & E)].
- destruct(Scratch buf 64 b k (conj eq_refl eq_refl) S);[right|left];lia.
- right;pose proof(instance_span s hp index b k Ready S);lia. }
split;[exact Full|exists hp,parts,records,zones,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
- eapply runtime_group_data_frame;[exact Group|reflexivity|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _ (or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _ (or_introl I)))].
destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold gas_cell in *;rewrite <-Slot;symmetry;apply(FKeep tx 72 _ (or_intror(or_introl(conj eq_refl eq_refl)))).
unfold contained_word;assert(i+8<=72)by(cbn in Off;lia);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- now rewrite G.
Qed.
End Qz2da0.

Module Qz2da1.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz17c4 Qz1ec6 Qz310 Qzd Qzb Qz1e Qzf Qz1d0 Qz1e3 Qz1dd Qzd7d Qz819 Qz2ef Qz1901 Qze0e Qza01 Qzd80 Qzf20 Qz18bb Qz176e Qzd77 Qz848 Qz89e Qz12c Qz1bd Qz96 Qz80b Qza0c Qz3c6 Qz1518 Qz9b.
Open Scope N_scope.
Local Abbreviation destroy := (function_body guestFn_destroy_storage).
Local Abbreviation mark := (function_body guestFn_htab_set).

Lemma reached_mark_key {F}(en s:state 64 F) key:
code en=guest_table ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->
w2n key+52<=dimword 64 ->reached destroy en mark s ->has_word s(strlit "key")key.
Proof.
intros M Buf Fit At.
destruct ProofBatch0074.Qz17c4.storage_clear_set_checked as(Decl & Parents & Root & Off & Mark & _).
destruct(reached_incoming ProofBatch0074.Qz17c4.set_entry (fun _=>false) ProofBatch0074.Qz17c4.is_set
Decl Parents destroy en s mark M Root Off At Mark)
as(p & u & Path & _ & [No|(f & args & ls & rt & Tag & Called & Entry & ->)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f.
exact(clear_storage_mark_entry_key en u p args key ls rt M Buf Fit Path Called Entry).
Qed.

Theorem registered_storage_mark {F}(en s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:
let key:=block_key_address bs in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
mapped en ->(forall b len,base b len ->owns b len) ->
FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->
reached destroy en mark s ->reg s ->evaluate(mark,s)=(Some(panSem.Return ret),t) ->
reg t /\forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros key base reg M Cover Name At Init Run.
assert(Own:owns key 64)by(apply Cover;left;left;apply Qze0e.active_key_region).
pose proof(proj1 Init)as(h & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds key 64 Own)as(_ & _ & Hi).
assert(Fit:w2n key+52<=dimword 64)by(pose proof(w2n_lt h);lia).
destruct(clear_storage_set_operands en s tx (proj1 M) At Ts)as(dst & k & _ & Cell & T & K & V).
pose proof(reached_mark_key en s key (proj1 M) Name Fit At)as Key.
set(spec:=Build_record_table 24 52 56 32).
apply(registered_transaction_owned_set_mode false s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop spec dst key (n2w 1) ret owns Cover (path_mapped _ _ _ _ M At) Init).
- unfold tx_rows;cbn[List.In];tauto.
- change(List.In 24 [8;24;40;56]);cbn;auto.
- exact Cell.
- exact Fit.
- assert(Al:aligned 3 key)by(apply aligned_align).
apply aligned_iff in Al;change(w2n key mod 8=0)in Al.
intros a(j & J & ->);change(j<52)in J;exists key,64;split;[exact Own|].
unfold contained_word;rewrite(query_cell_address key 52 j Fit J).
pose proof(N.div_mod (w2n key)8 ltac:(discriminate)).
pose proof(N.div_mod (w2n key+j)8 ltac:(discriminate)).
pose proof(N.mod_lt (w2n key+j)8 ltac:(discriminate));lia.
- exact T.
- exact Key.
- exact V.
- exact Run.
Qed.
End Qz2da1.

Module Qz2da2.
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
Import Qza01 Qz150d Qzd71 Qzd5b Qz12c Qz45e.
Open Scope N_scope.

Import alignment.
Import Qz1564 Qzd7f Qzd77 Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qzc45 Qz150a Qz1459 Qzd78 Qz89e Qz1509 Qz14f9 Qzd74 Qzd79 Qz1448 Qz1457 Qz819 Qzcef Qz1a0.
Import Qzd81 Qz1568 Qzd80.
Import Qz848 Qze00 Qze01 Qze03 Qz14aa Qza0c Qzb Qz1e3 Qz1e Qzf Qzd Qz1dd Qz1d0 Qz1bd Qz12c Qz3c6 Qz847.
Import Qz13fc Qz14fe Qz14fd Qzdff Qzf20 Qzd6c Qzdee Qz14d4 Qz84d Qzd7b Qz84b Qzd75 Qz1566 Qz14ff.
Import Qz176e Qz18b8 Qz18bb Qz18bc.
Import Qz18c8 Qz18c6 Qz2ef Qza0 Qz18c5 Qz1906 Qz1901 Qz18c0 Qz1907 Qz1908 Qz1909 Qzdf4 Qz18c4 Qz81c Qzd7d Qz96 Qz9b.
Import panLang.
Import Qz190a Qz505 Qz7f8 Qz190b Qzd85 Qza1 Qzdfe Qz96.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation jset:=(function_body guestFn_jset).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Import Qz1e92 Qz1a7b Qz1e8d Qz190f Qza14.
Open Scope N_scope.

Import Qz2d9d Qz2d9f Qz2da0 Qz2da1 Qze0e Qz1518 Qz17be Qz1b8 Qzd5.
Local Abbreviation mark:=(function_body guestFn_htab_set).
Local Abbreviation make_key:=(function_body guestFn_sk_make).
Local Abbreviation del:=(function_body guestFn_jdel).
Theorem registered_destroy_storage {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word64->Prop) ret:
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
let key:=block_key_address bs in
mapped en ->(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
(forall a,watch a ->~(w2n log<=w2n a<w2n log+journal_bytes)) ->
(forall a,watch a ->w2n a+8<=w2n key \/w2n key+52<=w2n a) ->
creation_journal_names en log ->creation_journal_bounds bs tx log bo arr floor ->
FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->w2n key+52<=w2n arr+128 ->
(forall u v value tab,reached clear_storage en del u ->gas_cell u tx 32=Word tab ->
reg u ->evaluate(del,u)=(Some(panSem.Return value),v) ->lower<=clock v ->linked_transaction_target u tab) ->
reg en ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
reg t /\forall a,watch a ->memory t a=memory en a.
Proof.
intros base reg key Map Base Room Cover Away Scratch (J & Cap) Geo Buf End Links Init Run Cut.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(OwnTx:owns tx 72)by(apply Base;left;left;right;auto).
assert(OwnKey:owns key 64)by(apply Base;left;left;apply Qze0e.active_key_region).
pose proof Geo as(Lo & Hi & Arr & Tx & Floor).
pose proof(proj1 Init)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & _ & Ts & _).
assert(Fit:w2n(tx+n2w 32)%w=w2n tx+32)by(rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);reflexivity).
assert(Low:w2n bs+80<=w2n key)by(apply block_key_above_record;lia).
set(seen:=fun a=>watch a \/a=(tx+n2w 32)%w).
assert(Saved:forall a,seen a ->exists b len,owns b len /\contained_word b len a).
{ intros a [W| ->];[exact(Cover a W)|exists tx,72;split;[exact OwnTx|unfold contained_word;lia]]. }
assert(Outside:forall a,seen a ->~(w2n log<=w2n a<w2n log+journal_bytes))by(intros a [W| ->];[exact(Away a W)|lia]).
set(P:=fun s:state 64 F=>reg s /\forall a,seen a ->memory s a=memory en a).
enough(Result:P t)by(exact(conj(proj1 Result)(fun a W=>proj2 Result a(or_introl W)))).
refine(observed_destroy_return en t P ret Map Run _ _ _ (conj Init(fun _ _=>eq_refl))).
- intros s z E (R & W);split;[exact(registered_message_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun st=>memory st a)E)(W a A)).
- intros s z Ms Data Dom Byte (R & W).
clear h os fs ws0 Ptr Max BL TL MF Ff Fh.
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Al & Max & _).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(registered_table_heap_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
intros a Wa;rewrite Mem;exact(W a Wa).
- intros b u v value Kind At Eval (R & W).
pose proof(path_mapped _ _ _ _ Map At)as Mu.
pose proof(transfer_table_bindings_at_reached en u clear_storage b (or_intror(or_introl eq_refl)) Code At)as Bind.
destruct Kind as[->|[->| ->]].
+ destruct(registered_storage_mark en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value Map Base Buf At R Eval)as(Rt & Cells).
split;[exact Rt|intros a Wa;destruct(Saved a Wa)as(bb & len & O & C);exact(eq_trans(Cells bb len a O C)(W a Wa))].
+ assert(KeyName:FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord key))by(rewrite Bind;[exact Buf|cbn[transfer_table_bindings List.map List.In];tauto]).
destruct(storage_key_range u v key value (proj1 Mu) KeyName ltac:(pose proof(w2n_lt tx);lia) Eval)as(G & Cells).
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _);split.
* exact(registered_key_scratch_frame u v bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns key 52 Mu R
(or_intror(conj eq_refl(conj eq_refl End))) Low ltac:(lia) OwnKey G D B Cells).
* intros a Wa;rewrite(Cells a);[exact(W a Wa)|destruct Wa as[Wa| ->];[exact(Scratch a Wa)|right;lia]].
+ destruct(clear_storage_delete_operands en u tx Code At Ts)as(tab & arg & _ & Slot & Tab & Arg).
assert(Field:gas_cell u tx 32=Word tab)by(unfold gas_cell;rewrite(W _ (or_intror eq_refl));exact Slot).
assert(Names:creation_journal_names u log)by(split;rewrite Bind;first [exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
pose proof(reached_return_time _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
set(spec:=Build_record_table 32 20 24 8).
destruct(registered_mutable_jdel u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec tab arg value Mu Base Names Geo Room
ltac:(unfold tx_rows,spec;cbn[List.In];tauto) ltac:(vm_compute;intuition discriminate) Field
(Links u v value tab At Field R Eval ltac:(lia)) Tab Arg R Eval)as(Rt & Cells).
split;[exact Rt|intros a Wa;destruct(Saved a Wa)as(bb & len & O & C);exact(eq_trans(Cells bb len a O C (Outside a Wa))(W a Wa))].
Qed.
End Qz2da2.

Module Qz2da3.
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
Import Qza01 Qz150d Qzd71 Qzd5b Qz12c Qz45e.
Open Scope N_scope.

Import alignment.
Import Qz1564 Qzd7f Qzd77 Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qzc45 Qz150a Qz1459 Qzd78 Qz89e Qz1509 Qz14f9 Qzd74 Qzd79 Qz1448 Qz1457 Qz819 Qzcef Qz1a0.
Import Qzd81 Qz1568 Qzd80.
Import Qz848 Qze00 Qze01 Qze03 Qz14aa Qza0c Qzb Qz1e3 Qz1e Qzf Qzd Qz1dd Qz1d0 Qz1bd Qz12c Qz3c6 Qz847.
Import Qz13fc Qz14fe Qz14fd Qzdff Qzf20 Qzd6c Qzdee Qz14d4 Qz84d Qzd7b Qz84b Qzd75 Qz1566 Qz14ff.
Import Qz176e Qz18b8 Qz18bb Qz18bc.
Import Qz18c8 Qz18c6 Qz2ef Qza0 Qz18c5 Qz1906 Qz1901 Qz18c0 Qz1907 Qz1908 Qz1909 Qzdf4 Qz18c4 Qz81c Qzd7d Qz96 Qz9b.
Import panLang.
Import Qz190a Qz505 Qz7f8 Qz190b Qzd85 Qza1 Qzdfe Qz96.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation jset:=(function_body guestFn_jset).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Import Qz1e92 Qz1a7b Qz1e8d Qz190f Qza14.
Open Scope N_scope.

Import Qz2d9e Qz1a7c Qz18d2 Qz165c Qze18 Qz7b2 Qz7f7 Qz186a.
Local Abbreviation undo:=(function_body guestFn_state_restore).
Local Abbreviation insert:=(function_body guestFn_htab_set).
Local Abbreviation del:=(function_body guestFn_htab_del).
Local Example undo_control:checked_frame_control journal_leaf restore_table_writer undo=true.
Proof. reflexivity. Qed.
Local Opaque evaluate guest_table guestAst function_body.
Section Replay.
Context {F:Type}(en:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf ws dir:word64)(floor:N)(msg fence first packet stop:word64)
(owns:word64->N->Prop)(watch:word64->Prop).
Let bytes:=w2n stop-w2n packet.
Let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition restore_transaction_operand (body:prog 64)(u:state 64 F):=
exists spec tab,List.In spec tx_rows /\~List.In(record_offset spec)[8;24;40;56] /\
gas_cell u tx(record_offset spec)=Word tab /\has_word u(strlit "t")tab /\linked_transaction_target u tab /\
(body=insert ->exists key value (wide:word64->N->Prop),has_word u(strlit "key")key /\has_word u(strlit "value")value /\
(forall b len,owns b len ->wide b len) /\runtime_tables_owning u bs tx msg fence first wide /\owned_query(record_key_size spec)wide key).
Definition restore_writer_sites:=forall body u v val,(body=insert \/body=del) ->reached undo en body u ->
reg u ->evaluate(body,u)=(Some(panSem.Return val),v) ->lower<=clock v ->
restore_transaction_operand body u \/ (reg v /\forall a,watch a ->memory v a=memory u a).
Theorem registered_state_restore t ret:
mapped en ->(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
restore_writer_sites ->reg en ->evaluate(undo,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
reg t /\forall a,watch a ->memory t a=memory en a.
Proof.
intros M Base Room Cover Sites Init Run Cut.
set(P:=fun u:state 64 F=>reg u /\forall a,watch a ->memory u a=memory en a).
assert(Lift:forall s z,state_frame z=state_frame s ->P s ->P z).
{ intros s z E (R & W);split;[exact(registered_message_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun st=>memory st a)E)(W a A)). }
assert(Calls:returning_frame_calls undo en P restore_table_writer).
{ intros f vs body ls rt Name L u v val At Ev Iu.
assert(Which:body=insert \/body=del).
{ unfold restore_table_writer in Name;apply Bool.orb_true_iff in Name as[N|N];apply bool_decide_spec in N;subst f.
- lookup_merge_table_body L (function_body guestFn_htab_set);auto.
- lookup_merge_table_body L (function_body guestFn_htab_del);auto. }
destruct(Lift (state_frame u)u eq_refl Iu)as(R & W).
apply(Lift v (state_frame v)eq_refl).
pose proof(reached_return_time _ _ _ _ At)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
destruct(Sites body u v val Which At R Ev ltac:(lia))as[Operand|(Rv & Cells)].
2:{ exact(conj Rv(fun a A=>eq_trans(Cells a A)(W a A))). }
destruct Operand as(spec & tab & S & Mut & Slot & Tab & Links & Values).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct Which as[->| ->].
- destruct(Values eq_refl)as(key & value & wide & K & V & Inc & Group & Fit & Words).
destruct(registered_transaction_linked_set false u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop spec tab key value val wide
(fun b len B=>Inc _ _ (Base _ _ B)) Mu (conj Group(proj2 R)) S Mut Links Slot Fit Words Tab K V Ev)
as(_ & (Gw & C) & Cells).
split;[exact(conj(runtime_table_restriction v bs tx msg fence first wide owns Inc Gw)C)|].
intros a A;destruct(Cover a A)as(b & len & O & FitW);exact(eq_trans(Cells b len a(Inc _ _ O)FitW)(W a A)).
- destruct(registered_mutable_delete u v bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns spec tab val
(fun b len B=>Base _ _ (or_introl B)) (proj1 R)(proj2 R) S Mut Slot Mu Tab Ev)as(G & C & Cells).
+ intros _ h row H ((_ & Field) & _) Ready;exact(Links _ row H ltac:(congruence) Ready).
+ split;[exact(conj G C)|]. intros a A;destruct(Cover a A)as(b & len & O & FitW);exact(eq_trans(Cells b len a O FitW)(W a A)). }
assert(Assign:forall p,journal_leaf p=true ->normal_frame undo en P p).
{ intros p Is;destruct p;try discriminate Is;destruct v;try discriminate Is;apply bool_decide_spec in Is;subst.
intros u v r At Ev Good Iu;destruct(Lift (state_frame u)u eq_refl Iu)as(R & W).
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Al & Max & _).
rewrite evaluate_eqn in Ev;cbn[evaluate_body]in Ev.
destruct(eval u e);try destruct(is_valid_value _ _ _ _);injection Ev as <- <-;try exact Iu.
apply(Lift _ (state_frame _)eq_refl);split;[|exact W].
eapply registered_table_heap_frame with(hp:=h)(top:=h);[exact Mu|exact R|apply Base;right;auto|exact Room| | |].
- constructor;try reflexivity;[exact Ptr|exact Ptr|exact Al|exact(conj(N.le_refl _)Max)].
- reflexivity.
- reflexivity. }
apply(Lift (state_frame t)t eq_refl).
exact(checked_normal_frame_control undo en P (proj1 M)journal_leaf restore_table_writer Calls Assign undo undo_control en t _ (reached_root _ _)Run Logic.I (Lift en (state_frame en)eq_refl(conj Init(fun _ _=>eq_refl)))).
Qed.
End Replay.
End Qz2da3.

Module Qz2da4.
Import Qz96.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd9f Qz487 Qz1a84 Qz203c Qz2043 Qz2044 Qz2d95 Qz2041 Qz12c Qzb Qz18c4 Qz2d92 Qz18bb Qz18c0 Qzf20 Qz377 Qz45f Qz7ca Qz9eb Qz1e Qz15 Qz34d Qz1a0 Qz1d0 Qz489 Qza1 Qza0 Qz2ef Qz1e3 Qza14 Qz1dd Qz30f Qz12dc Qz2d93 Qzdfe Qz483 Qzd Qzf Qz136 Qz9b.
Open Scope N_scope.

Import Qz186a Qz2d96 Qz2d9a Qz1ea8 Qz1ea1 Qz1ea9 Qz45e Qz18d2 Qzd7d.
Import alignment.
Import Qz2cb2 Qz848 Qz2d9b Qz2d9c Qz1ea6 Qz89e Qz1a7b Qz1e92 Qz1901 Qzd77 Qz190f Qzd6c Qz81c Qz80b Qzd80 Qz819 Qz2ef.
Import Qz2da2 Qza01 Qzd02 Qz2da3 Qzf53 Qz95a Qz17d2 Qz1e2.
Section Writers.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop)(watch:word 64->Prop).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation reg s extra:=(registered_heap s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).
Definition code_row_spec:=Build_record_table 48 32 32 8.
Local Abbreviation undo:=(function_body guestFn_state_restore).
Definition creation_replay_sites:=forall q args s ls rt rv z,
reached creation_body entry q s ->calls_here q(strlit "state_restore")args ->
Qz1d0.entry_call s(strlit "state_restore")args undo ls rt ->
let call:=set_locals ls(dec_clock s)in evaluate(undo,call)=(Some(panSem.Return rv),z) ->lower<=clock z ->
reg call owns ->FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") ->
restore_writer_sites call lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch.
Theorem creation_restore_step:mapped entry ->
(forall b n,add_interval(message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->
w2n msg+176<=w2n packet ->(forall a,watch a ->exists b n,owns b n /\contained_word b n a) ->
creation_replay_sites ->
forall q args s body ls rt r z,reached creation_body entry q s ->calls_here q(strlit "state_restore")args ->
Qz1d0.entry_call s(strlit "state_restore")args body ls rt ->
let call:=set_locals ls(dec_clock s)in evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
reg call owns ->reg z owns /\forall a,watch a ->memory z a=memory call a.
Proof.
intros M Base Room Covered Replay.
intros q args s body ls rt r z At Here Enter call Ev Flow Time R.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Fn:FLOOKUP guest_table(strlit "state_restore")=Some([(strlit "snap",One)],(undo,One)))by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return s z _ _ _ _ _ _ (proj1 Ms) restore_quiet Enter Ev Flow)as(rv & ->).
pose proof Enter as(vs & Args & Lookup & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn Lookup)as ->.
destruct(classical_dec(FLOOKUP(locals call)(strlit "snap")=FLOOKUP(globals call)(strlit "journal_n")))as[Eq|Ne].
- pose proof(unchanged_restore call z rv Eq Ev)as ->.
exact(conj(registered_message_frame call (empty_locals call) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R)(fun _ _=>eq_refl)).
- exact(registered_state_restore call lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch z rv
Ms Base Room Covered (Replay q args s ls rt rv z At Here Enter Ev Time R Ne) R Ev Time).
Qed.

Definition creation_publication_with (process:Prop):=
(process /\creation_replay_sites) /\
forall call site hash ptr len,
reached creation_body entry (function_body guestFn_set_code)call ->
creation_deposit_origin entry msg watch call ptr ->reached (function_body guestFn_set_code)call set_code_updates site ->
heap_ptr_at call hash ->has_word site(strlit "h")hash ->aligned 3 hash ->
has_word site(strlit "code")ptr ->has_word site(strlit "code_len")len ->
FLOOKUP(locals site)(strlit "addr")=FLOOKUP(locals call)(strlit "addr") ->
w2n len<=65536 ->w2n ptr+w2n len<=w2n heap_limit ->
let top:=heap_next hash(n2w 32)in let wide:=add_interval owns hash top in
w2n hash+32<=w2n top ->heap_ptr_at site top ->
(forall x fin v tab desc,reached set_code_updates site(function_body guestFn_jset)x ->
has_word x(strlit "t")tab ->has_word x(strlit "key")hash ->has_word x(strlit "value")desc ->
gas_cell x tx 48=Word tab ->reg x wide ->evaluate(function_body guestFn_jset,x)=(Some(panSem.Return v),fin) ->
lower<=clock fin ->linked_transaction_target x tab) /\
(forall x fin v key,reached set_code_updates site(function_body guestFn_modify_state_commit)x ->
has_word x(strlit "addr")key ->owned_query 20 wide key ->
reg x wide ->evaluate(function_body guestFn_modify_state_commit,x)=(Some(panSem.Return v),fin) ->lower<=clock fin ->
(forall u z value tab,reached(function_body guestFn_modify_state_commit)x(function_body guestFn_jset)u ->
gas_cell u tx 16=Word tab ->reg u wide ->evaluate(function_body guestFn_jset,u)=(Some(panSem.Return value),z) ->
lower<=clock z ->linked_transaction_target u tab) /\
(forall u z value,reached(function_body guestFn_modify_state_commit)x(function_body guestFn_destroy_storage)u ->
reg u wide ->evaluate(function_body guestFn_destroy_storage,u)=(Some(panSem.Return value),z) ->
lower<=clock z ->
forall d last rv tab,reached(function_body guestFn_destroy_storage)u(function_body guestFn_jdel)d ->
gas_cell d tx 32=Word tab ->reg d wide ->evaluate(function_body guestFn_jdel,d)=(Some(panSem.Return rv),last) ->
lower<=clock last ->linked_transaction_target d tab)).

Definition creation_publication_sites:=creation_publication_with
(creation_process_site entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).

Theorem registered_code_writers:mapped entry ->
(forall b n,add_interval(message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->
creation_journal_names entry log ->creation_journal_bounds bs tx log bo arr floor ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall a,watch a ->exists b n,owns b n /\contained_word b n a) ->
(forall a,watch a ->~(w2n log<=w2n a<w2n log+journal_bytes)) ->
(forall (extra:word 64->N->Prop) x fin key v,(forall b n,owns b n ->extra b n) ->
reached creation_body entry(function_body guestFn_get_account)x ->has_word x(strlit "addr")key ->
owned_query 20 extra key ->reg x extra ->evaluate(function_body guestFn_get_account,x)=(Some(panSem.Return v),fin) ->
lower<=clock fin ->reg fin extra /\forall a,watch a ->memory fin a=memory x a) ->
(forall u,reached creation_body entry(function_body guestFn_destroy_storage)u ->installed_key_address u) ->
w2n(block_key_address bs)+52<=w2n arr+128 ->
(forall a,watch a ->w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n a) ->
watch(msg+n2w 32)%w ->(exists key,gas_cell entry msg 32=Word key /\owned_query 20 owns key) ->
creation_publication_sites ->creation_hashed_sites entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch.
Proof.
intros M Base J Geo Room Before Covered Away Getter KeyAt KeyEnd Scratch WatchMsg (key & AtEntry & OwnedKey) ((Process & Replay) & Writers);split.
{ split;[exact Process|].
exact(creation_restore_step M Base Room Covered Replay). }
intros call site fin hash ptr len value At Origin Path H Hash Al Code Len Addr Small Bound top Fit Hp Exec End Init.
set(wide:=add_interval owns hash top).
set(P:=fun x:state 64 F=>reg x wide /\forall a,watch a ->memory x a=memory site a).
assert(Ms:mapped site)by exact(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ At Path)).
assert(Owned:wide packet bytes)by(left;apply Base;right;auto).
destruct(Writers call site hash ptr len At Origin Path H Hash Al Code Len Addr Small Bound Fit Hp)as(Strong & Account).
assert(Address:has_word call(strlit "addr")key).
{ destruct Origin as(finish & install & last & rv & _ & _ & _ & _ & _ & (m & k & AtInstall & Address & Field) & Message & FloorMsg & Keep).
unfold has_word in AtInstall,Message;rewrite Message in AtInstall;injection AtInstall as <-.
specialize(Field ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt ptr);lia);lia)).
unfold gas_cell in AtEntry,Field;rewrite(Keep _ WatchMsg),AtEntry in Field;injection Field as <-;exact Address. }
assert(Query:owned_query 20 wide key).
{ destruct OwnedKey as(BoundKey & Words);split;[exact BoundKey|].
intros a Read;destruct(Words a Read)as(b & n & O & FitW);exists b,n;exact(conj(or_introl O)FitW). }
refine(placed_code_updates site P tx ptr len hash Ms _ _ _ _ _ fin value _ Hash Code Len Exec (conj Init(fun _ _=>eq_refl))).
- intros x y E (R & W);split;[exact(registered_message_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)).
- intros x (((hp & os & fs & ws0 & Ptr & Ali & Max & _) & _) & _);exists hp;auto.
- intros x y hp next Mx Frame Keys (R & W);split.
+ refine(registered_table_heap_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp next Mx R Owned Room Frame _ _);apply Keys;cbn;tauto.
+ pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as Same;injection Same as <-.
intros a K;rewrite(table_older_words _ _ _ _ Frame);[exact(W a K)|pose proof(Fits packet bytes Owned);pose proof(Before a K);lia].
- intros x out v tab desc Visit Tab Key Val Slot (R & Prev) Run.
pose proof(reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Path Visit))as To.
pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Exec,Run in T;cbn[snd]in T.
assert(S:linked_transaction_target x tab)by exact(Strong x out v tab desc Visit Tab Key Val Slot R Run ltac:(lia)).
assert(Q:owned_query 32 wide hash).
{ split;[pose proof(w2n_lt top);lia|intros a W;exists hash,(w2n top-w2n hash);split;[right;auto|]].
apply(query_in_segment hash top hash 32 Al (aligned_heap_next _ _) (N.le_refl _) Fit a W). }
pose proof(creation_journal_reached creation_body entry _ x log (proj1 M) ltac:(split;reflexivity) To J)as Names.
destruct(registered_mutable_jset x out bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide code_row_spec tab hash desc v
(path_mapped _ _ _ _ M To) (fun b n B=>or_introl(Base b n B)) Names Geo ltac:(unfold tx_rows,code_row_spec;cbn[List.In];tauto)
ltac:(unfold code_row_spec;cbn;lia) Slot ltac:(vm_compute;intuition discriminate) S Q Tab Key Val R Run)as(Rt & Cells).
split;[exact Rt|intros a K;destruct(Covered a K)as(b & n & O & Cell);exact(eq_trans(Cells b n a(or_introl O)Cell(Away a K))(Prev a K))].
- intros b x out v Kind Visit K (R & Prev) Run;pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Exec,Run in T;cbn[snd]in T.
assert(Name:has_word x(strlit "addr")key)by(apply K;unfold has_word;rewrite Addr;exact Address).
assert(Keep:reg out wide /\forall a,watch a ->memory out a=memory x a).
{ destruct Kind as[->| ->].
- exact(Getter wide x out key v (fun b n O=>or_introl O)
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Visit)) Name Query R Run ltac:(lia)).
- destruct(Account x out v key Visit Name Query R Run ltac:(lia))as(Ln & Clear).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Visit))as To.
pose proof(creation_journal_reached creation_body entry _ x log (proj1 M) ltac:(split;reflexivity) To J)as Names.
refine(registered_mutable_commit x out lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide watch key v
(path_mapped _ _ _ _ M To) Name Query (fun b n B=>or_introl(Base b n B)) Room _ Away Names Geo Ln _ R Run ltac:(lia)).
+ intros a W;destruct(Covered a W)as(b & n & O & FitW);exists b,n;exact(conj(or_introl O)FitW).
+ intros u z rv ClearAt Ru ClearRun ClearTime.
pose proof(reached_trans _ _ _ _ _ _ To ClearAt)as AtU.
destruct(KeyAt u AtU)as(bs0 & Bs0 & Buf0).
pose proof(proj1 Ru)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & Bs & _).
rewrite Bs in Bs0;injection Bs0 as <-.
pose proof(creation_journal_reached creation_body entry _ u log (proj1 M) ltac:(split;reflexivity) AtU J)as Ju.
refine(registered_destroy_storage u z lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide watch rv
(path_mapped _ _ _ _ M AtU) (fun b n B=>or_introl(Base b n B)) Room _ Away Scratch Ju Geo Buf0 KeyEnd
(Clear u z rv ClearAt Ru ClearRun ClearTime) Ru ClearRun ClearTime).
intros a W;destruct(Covered a W)as(b & n & O & FitW);exists b,n;exact(conj(or_introl O)FitW). }
exact(conj(proj1 Keep)(fun a W=>eq_trans(proj2 Keep a W)(Prev a W))).
- destruct(proj1 Init)as(h & os & fs & ws0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _);exact Ts.
Qed.
End Writers.
End Qz2da4.

Module Qz2da5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2d95 Qz18bb Qzf20 Qz12c Qz18c4 Qz1e Qz15 Qz34d Qz350 Qz1d1 Qz1d0 Qza1 Qza0 Qz2ef Qz1e3 Qz1dd Qzdfe Qzb Qz1a0 Qz2041 Qzf Qzd Qz9b Qz2d90 Qz186a Qz18d8.
Open Scope N_scope.
Section Prefix.
Context {F:Type}(entry:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Theorem creation_route_nonce_post (s:state 64 F)(Q:state 64 F->Prop):
mapped entry ->has_word entry(strlit "msg")msg ->storage_before entry tx fence ->
caller_path(child_binding(strlit "process_message"))create_route s creation_body entry ->
lower<=clock s ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall x y,state_frame y=state_frame x ->Q x ->Q y) ->
(forall (u z:state 64 F),mapped u ->memory_globals u=memory_globals entry ->memaddrs u=memaddrs entry ->be u=be entry ->
(forall key,gas_cell entry msg 32=Word key ->has_word u(strlit "target")key) ->
evaluate(discard_call(strlit "mark_account_created")[Var Local(strlit "target")],u)=(None,z) ->
reg u ->marked_creation_target z bs tx msg fence first owns /\reg z) ->
creation_nonce_children_post entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch Q ->
reg entry ->Q s.
Proof.
intros M Msg Storage Path Time Owned Room Before Frame Mark Nonce Init.
destruct(cleared_creation_prefix entry s msg tx fence M Msg Storage Path)as(z & AtZ & Rest & Data & Dom & Byte & Named).
destruct(Qz186a.path_seq_r creation_body entry _ create_route s _ _ z AtZ Rest eq_refl)as(marked & Execute & After & AtMark).
pose proof(proj1 Init)as(h & os & fs & ws0 & Ptr & Al & Max & _).
pose proof(f_equal fst Data:memory z=memory entry)as Mem.
pose proof(f_equal snd Data:globals z=globals entry)as Gl.
assert(Fr:table_heap_frame entry z h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|
now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a _;now rewrite Mem]. }
pose proof(registered_table_heap_frame entry z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M Init Owned Room Fr
ltac:(now rewrite Gl) ltac:(now rewrite Gl))as Rz.
destruct(Mark z marked (path_mapped _ _ _ _ M AtZ) Data Dom Byte Named Execute Rz)as(Key & Reg).
destruct(Qz186a.path_seq_r creation_body entry _ create_route s _ create_route marked AtMark After eq_refl)as(charged & Inc & EndPath & _).
pose proof(Qz18d8.path_at _ _ _ _ EndPath eq_refl)as Same;subst charged.
pose proof(reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))as AtNonce.
exact(proj1(marked_nonce_call_post entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
marked s Q Frame (path_mapped _ _ _ _ M AtMark) AtNonce Time Key Reg Owned Room Before Nonce Inc)).
Qed.
Lemma forget_nonce_post (Q:state 64 F->Prop):
creation_nonce_children_post entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch Q ->
creation_nonce_children entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch.
Proof.
intros Calls en fin v key extra wide NAt Ev Cut Addr Query R Cold.
destruct(Calls en fin v key extra NAt Ev Cut Addr Query R Cold)as(Read & Commit).
split;[exact Read|intros u z rv Reach Arg Reg Rows Ret;exact(proj2(Commit u z rv Reach Arg Reg Rows Ret))].
Qed.
End Prefix.
End Qz2da5.

Module Qz2da6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz18c4 Qz18c8 Qz18c7 Qz18c6 Qz1901 Qz18bb Qzf20 Qz18d2 Qz18c0 Qzd80 Qz819 Qz89e Qz848 Qza12 Qz84b Qzd7b Qzc7 Qz9a8 Qz2c1 Qz1bd Qzb0 Qz1904 Qzd Qzf Qz15 Qz1e Qz2ef Qza0 Qz1dd Qzb Qzd77 Qzd7d Qz12c Qz96 Qz1a0.
Import Qz2d90 Qz2d8d Qz169d Qz2041 Qz2d91 Qz2e9 Qz17aa Qz1d0 Qza1.
Import extra.
Open Scope N_scope.
Theorem mark_creation_target_keeps_query {F}(en s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns:
let regular:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun u=>registered_heap u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
(forall b len,regular b len ->owns b len) ->mapped s ->reg s ->
creation_key_at_route en bs tx msg fence first owns ->memory_globals s=memory_globals en ->memaddrs s=memaddrs en ->be s=be en ->
(forall key,gas_cell en msg 32=Word key ->has_word s(strlit "target")key) ->
evaluate(discard_call(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->
(creation_cold_rows en tx fence ->creation_cold_rows t tx fence) /\
(exists key,has_word t(strlit "target")key /\gas_cell t msg 32=Word key) /\creation_key_at_route t bs tx msg fence first owns /\reg t /\forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros regular reg Base M R Key Data Dom Byte Named Ev.
pose proof(creation_key_data en s bs tx msg fence first owns Data Dom Byte Key)as K.
destruct K as(key & extra & Field & Gr & Operand).
assert(LocalKey:has_word s(strlit "target")key).
{ apply Named;unfold gas_cell in *;now rewrite(f_equal fst Data:memory s=memory en)in Field. }
destruct(plain_call_none s t _ _ Ev)as(pc & ls & sh & v & fin & (args & Actual & Lookup & Tick) & Execute & Shape & ->).
assert(Fn:FLOOKUP guest_table(strlit "mark_account_created")=Some([(strlit "addr",One)],(function_body guestFn_mark_account_created,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Lookup;destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(w & -> & Addr & ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold has_word in LocalKey;rewrite LocalKey in Actual;injection Actual as <-.
set(call:=set_locals ls(dec_clock s))in *.
assert(Reg:reg call)by(exact(registered_message_frame s call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R)).
set(wide:=fun b len=>owns b len \/extra b len).
assert(Group:runtime_tables_owning call bs tx msg fence first wide).
{ pose proof Gr as(h & os & fs & ws0 & Ptr & A & Max & _).
exact(reserved_tables_across_older_frame s call bs tx msg fence first h h _ Gr Ptr Ptr A
(conj(N.le_refl _)Max) eq_refl eq_refl eq_refl eq_refl(fun a _=>eq_refl)). }
assert(KR:deployable_key_region call bs tx msg fence first wide).
{ exists key,(fun _ _=>False);split;[exact Addr|split].
- exact(runtime_table_restriction call bs tx msg fence first wide (fun b len=>wide b len \/False) ltac:(intros b len [B|[]];exact B) Group).
- destruct Operand as(Fit & Words);split;[exact Fit|intros a W;destruct(Words a W)as(b & len & O & C);exists b,len;exact(conj(or_introl O)C)]. }
destruct(created_mark_registered call fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide v
(fun b len O=>or_introl(Base b len O)) M (conj Group(proj2 Reg)) KR Execute)as(Account & Final & Keep).
set(out:=set_locals(locals s)fin).
pose proof(registered_message_frame fin out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Final)as(G & C).
pose proof Group as(h & os & fs & ws0 & Ptr & _ & _ & _ & _ & Fm & Mf & _).
assert(FinalCell:gas_cell out msg 32=Word key).
{ unfold gas_cell;change(memory fin (msg+n2w 32)%w=Word key);rewrite(Keep fence(w2n first-w2n fence));[exact Field|left;apply Base;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia. }
split.
{ intro Old;change(creation_cold_rows fin tx fence);apply Account.
pose proof(f_equal fst Data:memory s=memory en)as Mem.
pose proof(f_equal snd Data:globals s=globals en)as Globals.
change(creation_cold_rows s tx fence);destruct Old as(Storage & Row);split.
- apply(carried_storage_before en s tx fence Storage Dom);[now rewrite Globals|intros;now rewrite Mem].
- apply(creation_account_row_frame en s tx fence Row Dom Byte);[unfold gas_cell;now rewrite Mem|intros;now rewrite Mem]. }
split;[exists key;exact(conj LocalKey FinalCell)|split;[exists key,extra;exact(conj FinalCell(conj G Operand))|]].
split;[exact(conj(runtime_table_restriction out bs tx msg fence first wide owns(fun b len R=>or_introl R)G)C)|].
intros b len a O H;exact(Keep b len a(or_introl O)H).
Qed.
End Qz2da6.

Module Qz2da7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz15 Qzd Qzf Qz1e Qz136 Qz96 Qz2d0 Qz12c Qz9f5 Qz9f4 Qz9f6 Qzd9f Qz312 Qz2c4 Qz1d0 Qz1dd Qz1e3 Qz9e8 Qz207 Qz206 Qz2df Qz6f Qzeb Qz70 Qz4f8 Qz36b Qzda1 Qz964 Qza0 Qz2c1 Qzc7 Qz1e2 Qzb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd80.
Import Qzf15 Qz200 Qzef2 Qzeeb Qz136 Qz96 Qz2ef Qz482 Qz203 Qz206 Qz47f Qz8a Qzf16 Qza1 Qzfa Qzeec.
Import Parameters.
Import Qz47e Qz47d Qzf54 Qzf4f Qz1e3 Qz47c Qz280 Qz22 Qz474 Qz275 Qz47b Qz2de Qzf55 Qzc4.
Import Qz178c Qzf56 Qz257.
Import Qz311 Qz99 Qz33d Qz483 Qz480 Qz143.
Import Qz18bb Qz18c0 Qzf20 Qzdfe Qz1a0 Qz9b Qza14.
Import Qz1929 Qz1994 Qz19af Qz2db Qz19ae Qz274 Qz202 Qz8a Qz19b0.
Import Qz19b5 Qz19b2 Qz1932 Qz13fd Qz361.
Theorem registered_empty_root {F}(s t:state 64 F)rv k
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes
(owns:word 64->N->Prop)(watch:word 64->Prop):
mapped s ->matched_empty_root s ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->
source_work statement_steps driver s=Some k ->
registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
k<=99+empty_byte_max /\registered_heap t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\forall a,watch a ->memory t a=memory s a.
Proof.
intros M Ready Owned Room Before Run Work R.
set(P:=fun x:state 64 F=>registered_heap x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\forall a,watch a ->memory x a=memory s a).
change(k<=99+empty_byte_max /\P t).
apply(matched_empty_root_driver s t rv k P M Ready Run Work).
- intros x y E (Rx & W);split;[exact(registered_message_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Rx)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)).
- intros x y Mx Root (Rx & W).
destruct(root_finish_registered bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch x y Mx Owned Room Root Rx)as(Ry & Words).
exact(conj Ry(fun a A=>eq_trans(Words a A)(W a A))).
- intros en last err v Eq Arg Body (Re & W).
destruct Ready as(ev & rec & w & Ev & Fr & Low & Emp & Cur & Gap & Rest).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Eq;exact M).
assert(A:active_child en ev)by(change(active_child(state_frame en)ev);rewrite Eq;exact Ev).
assert(Em:empty_word en)by(change(empty_word(state_frame en));rewrite Eq;exact Emp).
assert(Cr:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal (@globals _ _) Eq:globals en=globals s);exact Cur).
destruct(exception_catalog_footprint en last ev rec err v Me Em A Fr Cr Low Gap Arg Body)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
pose proof(proj1 Re)as(hp & os & fs & warm & Ptr & Al & Max & _);change(w2n hp<=scratchStart)in Max.
destruct(registered_catalog_data_words en last hp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
Me Ptr Owned Room Before Dom Byte Keys (fun p B=>Words p ltac:(lia)) Re)as(Rz & Keep).
exact(conj Rz(fun a A0=>eq_trans(Keep a A0)(W a A0))).
- exact(conj R(fun _ _=>eq_refl)).
Qed.
End Qz2da7.

Module Qz2da8.
Import Qzf Qz1e2 Qz96 Qz12c.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qza14 Qz9eb Qz377 Qz45f Qz1904 Qz18fe Qz18d5 Qz18bb Qzd Qz15 Qz1e Qz1d0 Qz1dd Qz2ef Qz1a0 Qz1839 Qz819 Qzd77 Qzd80 Qzd7d.
Open Scope N_scope.

Import SourceSemantics.
Import Qz18ea Qz18e8 Qz9cc Qz7ca Qz1847 Qz45e Qzf20 Qza2a Qz9f8 Qzd22 Qzd2e Qz1e3 Qz30f Qz487 Qzb Qz9b Qzd7f.
Import panProps.

Import Qz18e7 Qz26 Qz18d2.
Import finite_map.
Import string.
Import mlstring.
Import Qz18c8 Qz2d97 Qz81c Qz18c4 Qz34d Qzdfe.
Import panLang.
Import Qz78f Qz18fd Qz785 Qz18eb Qz18d7 Qza1 Qz1bd Qz489.
Local Abbreviation getter:=(function_body guestFn_get_account).
Import Qz2d98 Qz18fe.
Local Abbreviation pre_getter:=(function_body guestFn_get_pre_state_account).
Import Qz785 Qz18d7.
Import Qz3ba Qz2d99 Qz1904 Qz18fe Qz248 Qz795 Qz483 Qz819 Qz1bd Qze6e Qze66 Qz848 Qza12 Qzd7b Qzc45 Qzd81 Qz89e Qz84d Qzd78 Qz987 Qz988 Qz49f Qz12dc Qz13d0 Qz1dbd Qz870 Qz788 Qz1e56 Qz869 Qz2d0.
Import Parameters.
Local Definition pre_read_family:=Eval vm_compute in grow_preparation 16 [strlit "get_pre_state_account"].
Local Definition pre_member f:=existsb(fun k=>bool_decide(f=k))pre_read_family.
Local Definition root_read_marker (p:prog 64):=match p with
|DecCall _ _ f _ (Seq (If _ (panLang.Return (Var Global k)) _) _)=>bool_decide(f=strlit "ws_get_account_optional") &&bool_decide(k=strlit "empty_trie_root")
|_=>false end.
Local Example pre_read_excludes_storage:forallb(excluded_entry root_read_marker pre_member)(functions guestAst)=true /\
excludes_site root_read_marker pre_member pre_getter=true /\root_read_marker(function_body guestFn_ws_storage_root_of)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma account_read_setter_high {F}(en x z:state 64 F)root site args body ls rt r bs tx msg fence first owns a:
creation_read_root root ->mapped en ->reached root en site x ->calls_here site(strlit "htab_set")args ->
Qz1d0.entry_call x(strlit "htab_set")args body ls rt ->let call:=set_locals ls(dec_clock x)in
runtime_tables_owning call bs tx msg fence first owns ->scratchStart<=w2n a ->
evaluate(body,call)=(r,z) ->finish_or_error r ->memory z a=memory x a.
Proof.
intros Source M At Here Enter call (hp & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & Bs & Ts & Bl & Tx & W & Group & _) High Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(entry_reached root en site x _ args body ls rt At Here Enter)as Inside.
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Look)as ->.
destruct(read_set_destination root en call Source (proj1 M) Inside)as(field & holder & dst & key & Choice & Fields).
refine(reusable_field_setter_high call z field holder dst key a r Mx Fields _ High Run Flow).
destruct Choice as[->| ->];cbn[field_table_entry table_source]in Fields;destruct Fields as(G & _ & Slot & _).
- rewrite Ts in G;injection G as <-.
destruct(row_binding_member call tx tx_rows fresh (Build_record_table 8 20 24 32) Tx (or_introl eq_refl))as(pre & it & post & Eq & (_ & Field) & _).
change(gas_cell call tx 8=Word(table_address it))in Field;rewrite Slot in Field;injection Field as EqDst.
exists hp,it;split;[exact Ptr|split;[exact Max|split;[exact(eq_sym EqDst)|]]].
enough(I:List.In it((old++fresh)++warm))by(exact(proj1(proj1 Group it I)));apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt.
- rewrite Bs in G;injection G as <-.
destruct(row_binding_member call bs _ old account_index_table Bl ltac:(apply in_or_app;right;left;reflexivity))as(pre & it & post & Eq & (_ & Field) & _).
change(gas_cell call bs 72=Word(table_address it))in Field;rewrite Slot in Field;injection Field as EqDst.
exists hp,it;split;[exact Ptr|split;[exact Max|split;[exact(eq_sym EqDst)|]]].
enough(I:List.In it((old++fresh)++warm))by(exact(proj1(proj1 Group it I)));apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt.
Qed.

Local Example pre_read_plan:invariant_check pure_statement(phrase_tree_check account_witness_site deployable_leaf 7)pre_getter=true.
Proof. vm_compute;reflexivity. Qed.

Theorem creation_pre_read_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns depth en mid val key a cap:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower pre_getter en msg packet ->reached Qz15.entry_call start depth_prepare depth ->
reached depth_prepare depth pre_getter en ->scratch_order cap(globals depth) ->cap<=w2n a ->scratchStart<=w2n a ->
evaluate(pre_getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
memory mid a=memory en a.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Depth Read Order Cap High Run Time Room Sub Addr Operand Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Depth Read)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me.
set(watch:=fun _:word 64=>False).
pose proof(registered_account_read_updates pre_getter (or_intror eq_refl) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val key D U P Nib Sponge Bl Arr Floor Origin Root Run Time Room ltac:(intros x []) Sub ltac:(intros x []) Addr Operand)as Updates.
set(Q:=fun x:state 64 HostMemory.HostMemory=>memory x a=memory en a).
refine(proj1(read_observed_at_allocations en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns watch Room (Sub _ _ (or_intror(conj eq_refl eq_refl))) (fun x (bad:watch x)=>False_rect _ bad)
pre_getter pre_read_plan Q mid val _ _ _ Me Run Time Updates Init eq_refl)).
- intros x z h top Reg Heap [Mem|(Site & v & Empty)] Prior;unfold Q in *;[now rewrite Mem|].
rewrite(initialized_empty_account_keeps_high input ctxt s0 k x z v a D (reached_trans _ _ _ _ _ _ Root Site) High Empty);exact Prior.
- intros site f args x body ls rt r z -> Visit Here Enter call Ev Flow Cut Reg Prior;unfold Q in *.
rewrite(account_read_setter_high en x z pre_getter site args body ls rt r bs tx msg fence first owns a (or_intror(or_intror eq_refl)) Me Visit Here Enter (proj1 Reg) High Ev Flow);exact Prior.
- intros body x z v [->| ->] Site Ev Cut Reg Prior;unfold Q in *.
+ pose proof(reached_trans _ _ _ _ _ _ Read Site)as Rw;destruct(depth_witness_order depth x cap (path_code _ _ (proj1 M) _ _ Depth) Order Rw)as(fp & sp & Fp & Sp & Lim).
destruct(proj1 Reg)as(h & os & fs & warm & Ptr & _ & Max & _).
destruct(wrapper_path_nibble input ctxt s0 k lower pre_getter en msg packet after_block_read x pl D Origin Site Nib)as(nib & Bound & Gap).
enough(Above:w2n nib+64<=w2n a)by(rewrite(reached_witness_high_cell input ctxt s0 k x z v nib a h sp lower D (reached_trans _ _ _ _ _ _ Root Site) High Ptr Max Sp ltac:(lia) U P Cut Bound Above Ev);exact Prior).
change(w2n heap_limit<=w2n a)in High;pose proof(proj1 Init)as(top & _ & _ & _ & _ & _ & HMax & Bst & Txf & Fenc & Msf & E & _);lia.
+ destruct pre_read_excludes_storage as(Closed & Base & Mark);pose proof(excluded_reach _ _ Closed _ _ _ _ (proj1 Me) Base Site)as Off;congruence.
Qed.
End Qz2da8.

Module Qz2da9.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1dbd Qzefe Qz469 Qz788 Qz468 Qz463 Qz46c Qz18fd Qz1d0 Qzf Qzd Qz248 Qz9cc Qz957 Qz30a Qz257 Qz795.
Open Scope N_scope.
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Example getter_scratch_checker:excludes_site sp_unsafe neutral getter=true /\check_live false getter=true /\directly_safe getter.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem getter_witness_order {F}(en st:state 64 F) cap:
code en=guest_table ->scratch_order cap(globals en) ->reached getter en after_block_read st ->scratch_order cap(globals st).
Proof.
intros C Order At;destruct getter_scratch_checker as(Stable & Live & Safe).
exact(cap_reached_observer_order getter en st cap after_block_read account_witness_site witness_outside_arena_writers
C Stable Live Safe Order At eq_refl).
Qed.

Theorem getter_returns_order {F}(en st:state 64 F) cap rv:
code en=guest_table ->scratch_order cap(globals en) ->evaluate(getter,en)=(Some(panSem.Return rv),st) ->scratch_order cap(globals st).
Proof.
intros C Order Run;destruct getter_scratch_checker as(Stable & Live & Safe).
exact(cap_run getter en st cap _ C Stable Live Safe Order Run Logic.I).
Qed.
Local Definition getter_names:=Eval vm_compute in grow_preparation 16 [strlit "get_account"].
Local Definition getter_member name:=existsb(fun k=>bool_decide(k=name))getter_names.
Definition getter_frame_keys:=map strlit ["ev";"cur_cont";"evm_empty";"frame_mem_ptr"].
Local Example getter_keys_checked:forallb(fun key=>forallb(entry_ok key getter_member)(functions guestAst) &&
keeps_key key getter_member getter)getter_frame_keys=true.
Proof. vm_compute;reflexivity. Qed.
Theorem getter_keeps_frame_key {F}(en st:state 64 F)r key:
code en=guest_table ->List.In key getter_frame_keys ->evaluate(getter,en)=(r,st) ->
FLOOKUP(globals st)key=FLOOKUP(globals en)key.
Proof.
intros C I Run;pose proof(proj1(forallb_forall _ _) getter_keys_checked key I)as Check.
apply andb_true_iff in Check as(Closed & Base).
exact(run_keeps_key key getter_member Closed (getter,en) C Base _ _ Run).
Qed.
End Qz2da9.

Module Qz2daa.
Import Qzf Qz1e2 Qz96 Qz12c.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qza14 Qz9eb Qz377 Qz45f Qz1904 Qz18fe Qz18d5 Qz18bb Qzd Qz15 Qz1e Qz1d0 Qz1dd Qz2ef Qz1a0 Qz1839 Qz819 Qzd77 Qzd80 Qzd7d.
Open Scope N_scope.

Import SourceSemantics.
Import Qz18ea Qz18e8 Qz9cc Qz7ca Qz1847 Qz45e Qzf20 Qza2a Qz9f8 Qzd22 Qzd2e Qz1e3 Qz30f Qz487 Qzb Qz9b Qzd7f.
Import panProps.

Import Qz18e7 Qz26 Qz18d2.
Import finite_map.
Import string.
Import mlstring.
Import Qz18c8 Qz2d97 Qz81c Qz18c4 Qz34d Qzdfe.
Import panLang.
Import Qz78f Qz18fd Qz785 Qz18eb Qz18d7 Qza1 Qz1bd Qz489.
Local Abbreviation getter:=(function_body guestFn_get_account).
Import Qz2d98 Qz18fe.
Local Abbreviation pre_getter:=(function_body guestFn_get_pre_state_account).
Import Qz785 Qz18d7.
Import Qz3ba Qz2d99 Qz1904 Qz18fe Qz248 Qz795 Qz483 Qz819 Qz1bd Qze6e Qze66 Qz848 Qza12 Qzd7b Qzc45 Qzd81 Qz89e Qz84d Qzd78 Qz987 Qz988 Qz49f Qz12dc Qz13d0 Qz1dbd Qz870 Qz788 Qz1e56 Qz869 Qz2d0.
Import Parameters.
Import Qz2da8 Qz1ee4 Qz375.
Local Definition pre_read_family:=Eval vm_compute in grow_preparation 16 [strlit "get_account"].
Local Definition pre_member f:=existsb(fun k=>bool_decide(f=k))pre_read_family.
Local Definition root_read_marker (p:prog 64):=match p with
|DecCall _ _ f _ (Seq (If _ (panLang.Return (Var Global k)) _) _)=>bool_decide(f=strlit "ws_get_account_optional") &&bool_decide(k=strlit "empty_trie_root")
|_=>false end.
Local Example pre_read_excludes_storage:forallb(excluded_entry root_read_marker pre_member)(functions guestAst)=true /\
excludes_site root_read_marker pre_member getter=true /\root_read_marker(function_body guestFn_ws_storage_root_of)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qz13d1.
Theorem returning_getter_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower getter en msg packet ->reached Qz15.entry_call start getter en ->
(forall x,reached getter en after_block_read x ->scratch_order(w2n a)(globals x)) ->scratchStart<=w2n a ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
memory mid a=memory en a.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Order High Run Time Room Sub Addr Operand Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
set(watch:=fun _:word 64=>False).
pose proof(registered_account_read_updates getter (or_introl eq_refl) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val key D U P Nib Sponge Bl Arr Floor Origin Root Run Time Room ltac:(intros x []) Sub ltac:(intros x []) Addr Operand)as Updates.
set(Q:=fun x:state 64 HostMemory.HostMemory=>memory x a=memory en a).
refine(proj1(read_observed_at_allocations en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns watch Room (Sub _ _ (or_intror(conj eq_refl eq_refl))) (fun x (bad:watch x)=>False_rect _ bad)
getter nonce_getter_checked Q mid val _ _ _ Me Run Time Updates Init eq_refl)).
- intros x z h top Reg Heap [Mem|(Site & v & Empty)] Prior;unfold Q in *;[now rewrite Mem|].
rewrite(initialized_empty_account_keeps_high input ctxt s0 k x z v a D (reached_trans _ _ _ _ _ _ Root Site) High Empty);exact Prior.
- intros site f args x body ls rt r z -> Visit Here Enter call Ev Flow Cut Reg Prior;unfold Q in *.
rewrite(account_read_setter_high en x z getter site args body ls rt r bs tx msg fence first owns a (or_intror(or_introl eq_refl)) Me Visit Here Enter (proj1 Reg) High Ev Flow);exact Prior.
- intros body x z v [->| ->] Site Ev Cut Reg Prior;unfold Q in *.
+ destruct(Order x Site)as(fp & sp & Fp & Sp & Range).
destruct(proj1 Reg)as(h & os & fs & warm & Ptr & _ & Max & BL & TL & MF & Fst & Limit & _).
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet after_block_read x pl D Origin Site Nib)as(nib & Bound & Gap).
enough(Above:w2n nib+64<=w2n a)by(rewrite(reached_witness_high_cell input ctxt s0 k x z v nib a h sp lower D (reached_trans _ _ _ _ _ _ Root Site)
High Ptr Max Sp (proj2 Range) U P Cut Bound Above Ev);exact Prior).
change(w2n heap_limit<=w2n a)in High;lia.
+ destruct pre_read_excludes_storage as(Closed & Base & Mark);pose proof(excluded_reach _ _ Closed _ _ _ _ (proj1 Me) Base Site)as Off;congruence.
Qed.

Theorem creation_transfer_read_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns parent en mid val key a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower getter en msg packet ->reached Qz15.entry_call start prologue parent ->
reached prologue parent getter en ->scratch_order(w2n a)(globals parent) ->scratchStart<=w2n a ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
memory mid a=memory en a.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Depth Read Order High Run Time Room Sub Addr Operand Init.
exact(returning_getter_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key a
D U P Nib Sponge Bl Arr Floor Origin (reached_trans _ _ _ _ _ _ Depth Read)
(fun x At=>prologue_witness_scratch_cap parent x (w2n a)(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ Depth)
Order (reached_trans _ _ _ _ _ _ Read At)) High Run Time Room Sub Addr Operand Init).
Qed.
End Qz2daa.

Module Qz2dab.
Import Qzf Qz1e2 Qz96 Qz12c.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qza14 Qz9eb Qz377 Qz45f Qz1904 Qz18fe Qz18d5 Qz18bb Qzd Qz15 Qz1e Qz1d0 Qz1dd Qz2ef Qz1a0 Qz1839 Qz819 Qzd77 Qzd80 Qzd7d.
Open Scope N_scope.

Import SourceSemantics.
Import Qz18ea Qz18e8 Qz9cc Qz7ca Qz1847 Qz45e Qzf20 Qza2a Qz9f8 Qzd22 Qzd2e Qz1e3 Qz30f Qz487 Qzb Qz9b Qzd7f.
Import panProps.

Import Qz18e7 Qz26 Qz18d2.
Import finite_map.
Import string.
Import mlstring.
Import Qz18c8 Qz2d97 Qz81c Qz18c4 Qz34d Qzdfe.
Import panLang.
Import Qz78f Qz18fd Qz785 Qz18eb Qz18d7 Qza1 Qz1bd Qz489.
Local Abbreviation getter:=(function_body guestFn_get_account).
Import Qz2d98 Qz18fe.
Local Abbreviation pre_getter:=(function_body guestFn_get_pre_state_account).
Import Qz785 Qz18d7.
Import Qz3ba Qz2d99 Qz1904 Qz18fe Qz248 Qz795 Qz483 Qz819 Qz1bd Qze6e Qze66 Qz848 Qza12 Qzd7b Qzc45 Qzd81 Qz89e Qz84d Qzd78 Qz987 Qz988 Qz49f Qz12dc Qz13d0 Qz1dbd Qz870 Qz788 Qz1e56 Qz869 Qz2d0.
Import Parameters.
Import Qz2da8 Qz1ee4 Qz375.
Import Qz2da9 Qz2daa Qz1b33 Qz197c Qzf0e Qzef0 Qzd9f Qza0 Qz136.
Theorem registered_getter_stack input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower getter en msg packet ->reached Qz15.entry_call start getter en ->
frame_record ev ->w2n rec+104<=w2n ev ->startup_stack en ev rec ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
startup_stack mid ev rec.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Fr Gap St Run Time Room Sub Addr Operand Init.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ C _ _ Root)as Ce.
pose proof St as(Ev & Cur & Empty & Stack).
pose proof Stack as(b & h & c & fp & top & _ & _ & _ & _ & _ & _ & _ & Top & Fp & Lo & Ord & Hi).
assert(Ord0:scratch_order(w2n ev)(globals en))by(exists fp,top;auto).
assert(Keys:=fun key I=>getter_keeps_frame_key en mid _ key Ce I Run).
split;[unfold active_child in *;rewrite Keys by(now left);exact Ev|split;[rewrite Keys by(right;now left);exact Cur|split]].
- destruct Empty as(w & E);exists w;rewrite Keys by(right;right;now left);exact E.
- apply(placed_stack_from_fields en mid ev Stack).
+ intros a Field;pose proof(proj2(operand_stack_field_offset ev rec a Fr Gap Field))as Above.
assert(Order:scratch_order(w2n a)(globals en))by(exists fp,top;split;[exact Fp|split;[exact Top|lia]]).
refine(returning_getter_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key a
D U P Nib Sponge Bl Arr Floor Origin Root (fun x At=>getter_witness_order en x _ Ce Order At) _ Run Time Room Sub Addr Operand Init).
exact(N.le_trans _ _ _ (proj1 Fr) Above).
+ destruct(getter_returns_order en mid _ val Ce Ord0 Run)as(fp1 & sp1 & Fp1 & Sp1 & Range).
rewrite Keys in Fp1 by(right;right;right;now left);rewrite Fp in Fp1;injection Fp1 as <-.
exists fp,sp1;split;[rewrite Keys by(right;right;right;now left);exact Fp|auto].
Qed.
End Qz2dab.

Module Qz2dac.
Import Qzf Qz1e2 Qz96 Qz12c.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qza14 Qz9eb Qz377 Qz45f Qz1904 Qz18fe Qz18d5 Qz18bb Qzd Qz15 Qz1e Qz1d0 Qz1dd Qz2ef Qz1a0 Qz1839 Qz819 Qzd77 Qzd80 Qzd7d.
Open Scope N_scope.

Import SourceSemantics.
Import Qz18ea Qz18e8 Qz9cc Qz7ca Qz1847 Qz45e Qzf20 Qza2a Qz9f8 Qzd22 Qzd2e Qz1e3 Qz30f Qz487 Qzb Qz9b Qzd7f.
Import panProps.

Import Qz18e7 Qz26 Qz18d2.
Import finite_map.
Import string.
Import mlstring.
Import Qz18c8 Qz2d97 Qz81c Qz18c4 Qz34d Qzdfe.
Import panLang.
Import Qz78f Qz18fd Qz785 Qz18eb Qz18d7 Qza1 Qz1bd Qz489.
Local Abbreviation getter:=(function_body guestFn_get_account).
Import Qz2d98 Qz18fe.
Local Abbreviation pre_getter:=(function_body guestFn_get_pre_state_account).
Import Qz785 Qz18d7.
Import Qz3ba Qz2d99 Qz1904 Qz18fe Qz248 Qz795 Qz483 Qz819 Qz1bd Qze6e Qze66 Qz848 Qza12 Qzd7b Qzc45 Qzd81 Qz89e Qz84d Qzd78 Qz987 Qz988 Qz49f Qz12dc Qz13d0 Qz1dbd Qz870 Qz788 Qz1e56 Qz869 Qz2d0.
Import Parameters.
Import Qz2da8 Qz1ee4 Qz375.
Import Qz2da9 Qz2daa Qz1b33 Qz197c Qzf0e Qzef0 Qzd9f Qza0 Qz136.
Import Qz2dab RegisteredStackPhrase.
Theorem initialized_getter_observation input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word 64->Prop) root site:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower root site msg packet ->reached Qz15.entry_call start root site ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a /\w2n a+8<=w2n packet) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
forall en mid val key ev rec origin,reached root site getter en ->frame_record ev ->w2n rec+104<=w2n ev ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->
let observed:=registered_stack_observation origin ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch in
observed en ->observed mid.
Proof.
intros D start U P Nib Sponge Bl Arr Floor O Root Room Bounds Includes Cover en mid val key ev rec origin Site Fr Gap Body Time Addr Query observed (R & St & W).
assert(Origin:wrapper_packet_origin start lower getter en msg packet).
{ destruct O as(x & ls & ret & V & E & Ex & C & N & Hp & Earlier);exists x,ls,ret.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Site))))))). }
pose proof(reached_trans _ _ _ _ _ _ Root Site)as At.
destruct(returning_code_account_read input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val key
D U P Nib Sponge Bl Arr Floor Origin At Body Time Room Bounds Includes Cover Addr Query R)as(R1 & W1).
pose proof(registered_getter_stack input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key ev rec
D U P Nib Sponge Bl Arr Floor Origin At Fr Gap St Body Time Room Includes Addr Query R)as St1.
exact(conj R1(conj St1(fun a A=>eq_trans(W1 a A)(W a A)))).
Qed.
End Qz2dac.

Module Qz2dad.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz15 Qz1230 Qzec0 Qz4fb Qz377 Qzb Qz1d0 Qz1e Qz6f Qz206 Qz2c4 Qz96 Qz136 Qzf0e Qz1e3 Qz489 Qz30c Qz7cd Qz12c Qz2e4 Qze92 Qz200.
Import Qzd9f Qza0 Qzf Qzd Qz2ef Qz26 Qz33f Qz1e2.
Open Scope N_scope.
Local Opaque evaluate.
Theorem initialized_preparation_height input ctxt s0 k s child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start preparation s ->active_child s child ->
gas_cell s child 16=panSem.Word(n2w 0).
Proof.
intros D start Site Active.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(preparation_open_field_path start s (proj1 M) Site)as(op & z & msg & ret & Open & Arg & K & Msg & Run & End & Clock).
pose proof(installed_frame_words input ctxt s0 k _ _ op(strlit "cur_cont") D Open ltac:(cbn;auto))as Cur.
destruct(installed_frame_words input ctxt s0 k _ _ op(strlit "ev") D Open ltac:(cbn;auto))as(parent & Ev).
pose proof(installed_frame_words input ctxt s0 k _ _ op(strlit "evm_empty") D Open ltac:(cbn;auto))as Em.
destruct(frame_open_stack_and_output op z parent (n2w 0) msg ret (path_mapped _ _ _ _ M Open) Em Ev Cur K Arg Run)
as(fp & sp & fr & rec & base & _ & _ & _ & Named & _ & _ & _ & _ & _ & _ & Height & _).
unfold active_child in Active;rewrite(f_equal (@globals _ _) End:globals s=globals z),Named in Active.
injection Active as <-;change(gas_cell(state_frame s)fr 16=panSem.Word(n2w 0));now rewrite End.
Qed.
End Qz2dad.

Module RegisteredDispatchFrame.
Import Qz483.
Import Qzfa Qz165 Qz96.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1928 Qz18bb Qz1929 Qz200 Qz206 Qz136 Qz1e Qzf0e Qz13fd Qz1910 Qz1911 Qz1412 Qz1414 Qz1914 Qz9b Qz1a0 Qzdfe Qz1e3 Qz30f Qzd80 Qz12c Qza0.
Import Qz192d Qz1931 Qz15 Qz1d0 Qz2ef Qzf20 Qz18c0 Qzd81 Qz13fc.
Open Scope N_scope.
Import Qz1932 Qz13fe Qzeeb Qze14 Qzeec Qz96 Qz487 Qza1.
Import RegisteredStackPhrase Qz6f Qzeb Qzf0d Qz2e8 Qzf3a Qz4c7 Qz200 Qz202 Qz49f.
Section RegisteredDispatchFrame.
Context {F:Type}(origin:state 64 F)(ev rec bs pl rows n bo arr tx log buf ws dir:word 64)
(floor:N)(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation observe:= (registered_stack_observation origin ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Theorem registered_dispatch_frame s t op:
eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->owns packet bytes ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall z r,evaluate(dispatcher,dispatch_entry s op)=(r,z) ->finish_or_error r ->observe z) ->
evaluate(frame_dispatch_call,s)=(None,t) ->observe t.
Proof.
intros Fetch M Fr Low Gap Owned Room Before Transfer Call;set(en:=dispatch_entry s op)in *.
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t op k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- eapply registered_stack_frame with (s:=z);[reflexivity|exact(Transfer z _ Run Logic.I)].
- destruct(Transfer z _ Run eq_refl)as(R & (Ez & Cz & Bz & Sz) & Words).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof(exception_stack_placement entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(exception_catalog_footprint entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Keys & Wu).
pose proof(proj1 R)as(hp & os & fs & warm & Ptr & Al & Max & _).
change(w2n hp<=scratchStart)in Max.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
destruct(registered_catalog_data_words z u hp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
Mz Ptr Owned Room Before Dom Byte Keys (fun p B=>Wu p ltac:(lia)) R)as(R1 & W1).
eapply registered_stack_frame with (s:=u);[exact End|].
exact(conj R1(conj Su(fun a A=>eq_trans(W1 a A)(Words a A)))).
Qed.
End RegisteredDispatchFrame.
End RegisteredDispatchFrame.

Module Qz2daf.
Import panLang.
Import Qzb Qzf.
Import Qzd Qz1930 Qz1e2 Qz483.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1928 Qz18bb Qz1929 Qz200 Qz206 Qz136 Qz1e Qzf0e Qz13fd Qz1910 Qz1911 Qz1412 Qz1414 Qz1914 Qz9b Qz1a0 Qzdfe Qz1e3 Qz30f Qzd80 Qz12c Qza0.
Import Qz192d Qz1931 Qz15 Qz1d0 Qz2ef Qzf20 Qz18c0 Qzd81 Qz13fc.
Open Scope N_scope.
Import Qz1932 Qz13fe Qzeeb Qze14 Qzeec Qz96 Qz487 Qza1.
Import RegisteredStackPhrase Qz6f Qzeb Qzf0d Qz2e8 Qzf3a Qz4c7 Qz200 Qz202 Qz49f.
Import RegisteredDispatchFrame Qz20e6 Qz1416 Qz1cec Qzeea Qzfa Qz1d0 Qz1dd.
Import Ast.
Section RegisteredBalance.
Context {F:Type}(origin:state 64 F)(ev rec bs pl rows n bo arr tx log buf ws dir:word 64)
(floor:N)(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation observe:= (registered_stack_observation origin ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Theorem registered_balance_dispatch s t current target:
mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->owns packet bytes ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
eval s frame_opcode_fetch=Some(ValWord(n2w 71)) ->
w2n current+40<=scratchStart ->gas_cell s ev 112=Word current ->gas_cell s current 32=Word target ->
(forall x u v,reached frame_dispatch_call s (function_body guestFn_get_account)x ->
has_word x(strlit "addr")target ->observe x ->evaluate(function_body guestFn_get_account,x)=(Some(panSem.Return v),u) ->observe u) ->
observe s ->evaluate(frame_dispatch_call,s)=(None,t) ->observe t.
Proof.
intros M Fr Low Gap Owned Room Before Fetch Fit Ptr Target Getter Live Call.
pose proof(reached_dispatch_entry frame_dispatch_call s s t (n2w 71) (proj1 M) (reached_root _ _) Fetch Call)as At.
set(en:=dispatch_entry s(n2w 71))in *.
eapply registered_dispatch_frame;[exact Fetch|exact M|exact Fr|exact Low|exact Gap|exact Owned|exact Room|exact Before| |exact Call].
intros fin r Run Flow;change(evaluate(dispatcher,en)=(r,fin))in Run.
destruct balance_route as(cost & Route).
pose proof(selected_opcode_reached frame_dispatch_call s en (n2w 71) eq_refl dispatcher cost _ Route At)as Leaf.
eapply(nullary_dispatch_frame en fin (n2w 71) selfbalance_name (function_body guestFn_op_selfbalance) r observe
(registered_stack_frame origin ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch)
(ex_intro _ cost Route) balance_lookup eq_refl M);[|exact Run|exact Flow].
intros last o Tick Body Good.
assert(Look:lookup_code(code en)selfbalance_name (@nil(panSem.v 64))=Some(function_body guestFn_op_selfbalance,(FEMPTY,One)))by(change(code en)with(code s);rewrite(proj1 M);exact balance_lookup).
assert(Inner:reached frame_dispatch_call s(function_body guestFn_op_selfbalance)(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|].
apply(called_run _ _ _ _ _ _ One);exists [];auto. }
eapply(selfbalance_body_preserves _ _ _ _ ev current target _ observe);[exact Inner|exact M|exact Fr|exact Fit|exact Ptr|exact Target| | | |exact Getter| |exact Body|exact Good].
- intros x (_ & St & _);exact(proj1 St).
- intros x y E;now apply registered_stack_frame.
- intros; eapply registered_stack_phrase;eassumption.
- eapply registered_stack_frame with (s:=s);[reflexivity|exact Live].
Qed.
End RegisteredBalance.
End Qz2daf.

Module Qz2db0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1928 Qz18bb Qz1929 Qz200 Qz206 Qz136 Qz1e Qzf0e Qz13fd Qz1910 Qz1911 Qz1412 Qz1414 Qz1914 Qz9b Qz1a0 Qzdfe Qz1e3 Qz30f Qzd80 Qz12c Qza0.
Import Qz192d Qz1931 Qz15 Qz1d0 Qz2ef Qzf20 Qz18c0 Qzd81 Qz13fc.
Open Scope N_scope.
Theorem registered_blob_dispatch {F}(initial a b:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes
(owns:word 64->N->Prop)(watch:word 64->Prop):
mapped initial ->reached Qz15.entry_call initial frame_dispatch_call a ->
blob_words_above initial (w2n pl) ->owns (n2w 88)(w2n bs+80-88) ->owns packet bytes ->
w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x,watch x ->w2n pl<=w2n x /\w2n x+8<=w2n packet) ->
eval a frame_opcode_fetch=Some(ValWord(n2w 74)) ->driver_stack_placed a ->
evaluate(frame_dispatch_call,a)=(None,b) ->
registered_heap a bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
registered_heap b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
(forall x,watch x ->memory b x=memory a x) /\driver_stack_placed b.
Proof.
intros M Site Words Prefix Packet Low Floor Arr Watch Fetch (ev & rec & Fr & Small & Gap & Stack) Call Reg.
pose proof(proj1 Reg)as(hp & os & fs & warm & H & Al & Max & BL & TL & MF & Fst & Limit & BG & TG & Block & Tx & Warm & Gr & ND & Bounds).
change(w2n hp<=scratchStart)in Max.
destruct(blob_interval_dispatch initial a b ev rec (w2n pl) M Site Words ltac:(lia) Fetch Fr Small Gap Stack Call)
as(St & Keys & W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
split.
- refine(registered_heap_above a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes (w2n pl)
(path_mapped _ _ _ _ M Site) Reg Prefix Low Floor Arr _ Dom Byte W).
intros k I;apply Keys;exact I.
- split;[|exists ev,rec;auto].
intros x X;destruct(Watch x X)as(L & Top);pose proof(Bounds _ _ Packet);apply W;lia.
Qed.
End Qz2db0.

Module Qz2db1.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz47c Qz196d Qz121f Qz1971 Qz1929 Qz1e Qz12c Qza0 Qz136 Qz196f.

Open Scope N_scope.

Theorem registered_finish_catch {F}(s t:state 64 F) exn
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes
(owns:word 64->N->Prop)(watch:word 64->Prop):
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->exception_packet_frame s ->
FLOOKUP(locals s)(strlit "err2")=Some exn ->evaluate(child_catch,s)=(None,t) ->
registered_frame_step bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch s t.
Proof.
intros M Owned Room Before (ev & rec & Empty & Ev & Cur & Fr & Low & Gap) Err Call.
destruct(finish_catch_body s t exn (proj1 M) Err Call)as(err & ls & u & rv & _ & Arg & Body & End).
destruct(exception_scratch_frame (set_locals ls(dec_clock s))u ev rec err rv M Empty Ev Cur Fr Low Gap Arg Body)as(Keys & Words).
refine(scratch_registered_step child_catch s t None bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch M Owned Room Before _ Call).
split.
- intros k In;rewrite(f_equal (@globals 64 F) End:globals t=globals u);exact(Keys k In).
- intros a Bound;rewrite(f_equal (@memory 64 F) End:memory t=memory u);exact(Words a Bound).
Qed.
End Qz2db1.

Module Qz2db2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz15 Qzd Qzf Qz1e Qz136 Qz96 Qz2d0 Qz12c Qz9f5 Qz9f4 Qz9f6 Qzd9f Qz312 Qz2c4 Qz1d0 Qz1dd Qz1e3 Qz9e8 Qz207 Qz206 Qz2df Qz6f Qzeb Qz70 Qz4f8 Qz36b Qzda1 Qz964 Qza0 Qz2c1 Qzc7 Qz1e2 Qzb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd80.
Import Qzf15 Qz200 Qzef2 Qzeeb Qz136 Qz96 Qz2ef Qz482 Qz203 Qz206 Qz47f Qz8a Qzf16 Qza1 Qzfa Qzeec.
Import Parameters.
Import Qz47e Qz47d Qzf54 Qzf4f Qz1e3 Qz47c Qz280 Qz22 Qz474 Qz275 Qz47b Qz2de Qzf55 Qzc4.
Import Qz178c Qzf56 Qz257.
Import Qz311 Qz99 Qz33d Qz483 Qz480 Qz143.
Import Qz18bb Qz18c0 Qzf20 Qzdfe Qz1a0 Qz9b Qza14.
Import Qz377 Qz1980 Qz203b Qz1972 Qz1970 Qz2da Qz255 Qzee9 Qzef6 Qz1252 Qz12dc Qz17d0 Qz1929 Qz1971 Qz196f Qz196e Qz2ef Qz30f Qz489 Qz487 Qz197c Qze0d.

Import Qz197b Qz1b51 Qz2045 Qz2046 Qz1977 Qz1720 Qz95a.
Import extra.
Import Qz1b52 Qz1b56.
Local Definition other_names f:=bool_decide(f=strlit "set_retdata") ||bool_decide(f=strlit "state_restore") ||
bool_decide(f=strlit "create_finish") ||bool_decide(f=strlit "rollback_child_access") ||
bool_decide(f=strlit "incorporate_child_on_success").
Local Example other_names_checked:forallb(fun f=>match classify_finish f with finish_other=>other_names f|_=>true end)finish_names=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma all_other_names f:finish_allow f=true ->classify_finish f=finish_other ->other_names f=true.
Proof.
intros P C;unfold finish_allow in P;apply existsb_exists in P as(g & In & Eq);apply bool_decide_spec in Eq;subst g.
pose proof(proj1(forallb_forall _ _)other_names_checked f In)as Name;change (match classify_finish f with finish_other=>other_names f|_=>true end=true) in Name;now rewrite C in Name.
Qed.
Section ChildEffects.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@registered_heap F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).

Local Abbreviation step:=(registered_frame_step bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).

Definition restore_steps(root:prog 64)(start:state 64 F) lower :=
forall q args s body ls rt r z,reached root start q s ->calls_here q(strlit "state_restore")args ->
Qz1d0.entry_call s(strlit "state_restore")args body ls rt ->
let call:=set_locals ls(dec_clock s)in evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->step call z.

Definition live_merge_layout(x call:state 64 F)parent:=
exists child hp,has_word call(strlit "child")child /\w2n child+280<=w2n parent /\heap_ptr_at call hp /\
live_merge_input x call bs tx msg dir hp parent owns watch.
Definition other_finish_site(x call z:state 64 F) f (args:list(exp 64)) lower (r:option(result 64)) :=
if bool_decide(f=strlit "set_retdata") then
reg call ->exists ev,active_child x ev /\frame_record ev /\
(args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->
registered_return_buffer bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns call ev)
else if bool_decide(f=strlit "state_restore") then True
else if bool_decide(f=strlit "create_finish") then reg call ->
(exists child,active_child call child /\frame_record child) /\
(forall ret,r=Some(panSem.Return ret) ->child_deposit_publications call lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch)
else if bool_decide(f=strlit "rollback_child_access") then
(~exists child,has_word call(strlit "child")child /\snapshot_covers(memory call)child 168 264 /\snapshot_covers(memory call)child 176 272) ->
reg call ->access_rollback_layout call bs tx dir msg fence first owns watch
else if bool_decide(f=strlit "incorporate_child_on_success") then reg call ->
exists parent,active_child call parent /\frame_record parent /\
(~empty_merge_input call parent ->~live_merge_layout x call parent ->collection_layouts bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch call lower)
else True.

Definition child_finish_sites(en:state 64 F) lower :=
(forall site f args x body ls rt r z,finish_allow f=true ->reached Qz33d.finish_body en site x ->calls_here site f args ->
Qz1d0.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->classify_finish f<>finish_free ->
match classify_finish f with finish_other=>other_finish_site x call z f args lower r |_=>reg call ->finish_layout x f args end) /\
(forall de dv x r z,return_store(panLang.Store de dv)=true ->reached Qz33d.finish_body en(panLang.Store de dv)x ->
evaluate(panLang.Store de dv,x)=(r,z) ->launch_flow r ->lower<=clock z ->reg x ->
exists ev,active_child x ev /\frame_record ev).

Theorem registered_child_finish(initial en z:state 64 F) r lower:
mapped initial ->reached Qz15.entry_call initial Qz33d.finish_body en ->mapped en ->empty_word en ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->restore_steps Qz33d.finish_body en lower ->child_finish_sites en lower ->
evaluate(Qz33d.finish_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->step en z.
Proof.
intros M0 Root M EmptyAtEntry Owned Room Before Restore (Calls & Stores) Run Flow Cut Init.
set(G:=fun x:state 64 F=>reg x /\forall a,watch a ->memory x a=memory en a).
set(P:=fun x:state 64 F=>exists y,mapped y /\G y /\memory_globals x=memory_globals y /\memaddrs x=memaddrs y /\be x=be y).
assert(Intro:forall x,mapped x ->G x ->P x)by(intros x Mx Gx;exists x;auto).
assert(Move:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y A D B (u & Mu & Gu & Ax & Dx & Bx);exists u;exact(conj Mu(conj Gu(conj(eq_trans A Ax)(conj(eq_trans D Dx)(eq_trans B Bx))))). }
assert(Get:forall x,P x ->G x).
{ intros x(y & My & (Ry & W) & E & D & B);injection E as Mem Gl.
pose proof(proj1 Ry)as(h & os & fs & ws0 & Ptr & Al & Max & _).
assert(H:table_heap_frame y x h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact D|exact B|intros;now rewrite Mem]. }
split;[refine(registered_table_heap_frame y x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h My Ry Owned Room H _ _);now rewrite Gl|intros;now rewrite Mem;apply W]. }
assert(Carry:forall x y,mapped y ->step x y ->P x ->P y).
{ intros x y My S Px;destruct(Get x Px)as(Rx & W);destruct(S Rx)as(Ry & Words);apply(Intro y My);split;[exact Ry|intros a A;exact(eq_trans(Words a A)(W a A))]. }
assert(Time:forall p x o y,reached Qz33d.finish_body en p x ->evaluate(p,x)=(o,y) ->lower<=clock y).
{ intros p x o y At E;pose proof(reached_return_time _ _ _ _ At)as T;rewrite Run,E in T;cbn[snd]in T;lia. }
assert(Plan:preserves_phrase Qz33d.finish_body en P Qz33d.finish_body).
{ refine(finish_child_effects Qz33d.finish_body en P M Move _ _ _ _).
- intros x y E;apply(Move x y);[exact(f_equal (@memory_globals F) E)|exact(f_equal (@memaddrs 64 F) E)|exact(f_equal (@be 64 F) E)].
- intros k e K x o y At Px E Out;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y (mapped_preserved _ _ _ _ E Mx));[|exact Px].
refine(scratch_registered_step _ x y o _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Owned Room Before _ E).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[v|];[|injection E as <- <-;contradiction].
destruct(is_valid_value _ _ _ _);injection E as <- <-;[|contradiction].
split;[|reflexivity]. intros key In;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE.
destruct(decide(k=key));[subst key|reflexivity]. destruct K as[->| ->];cbn in In;
repeat destruct In as[In|In];try contradiction;injection In as In;discriminate In.
- intros de dv H x o y At Px E Out;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y (mapped_preserved _ _ _ _ E Mx));[|exact Px].
refine(scratch_registered_step _ x y o _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Owned Room Before _ E).
split.
2:{ destruct(Stores de dv x o y H At E Out (Time _ _ _ _ At E)(proj1(Get x Px)))as(ev & Ev & Fr).
destruct(reached_global_word _ _ _ _ _ At EmptyAtEntry)as(empty & Name).
intros a Low;cbn[return_store]in H;destruct(ev_offset de)as[k|]eqn:Off in H;[|discriminate H].
destruct(store_step _ _ _ _ _ E)as[(_ & ->)|(_ & dst & val & m & Dst & Val & Write & ->)];[reflexivity|].
assert(Word:w2n k<280 /\exists w,val=ValWord w).
{ destruct dv;cbn[return_value]in H;try discriminate H.
- apply andb_true_iff in H as[O _];apply N.eqb_eq in O;split;[lia|exact(vw_const _ _ _ Val)].
- destruct v;cbn in H;try discriminate H;apply andb_true_iff in H as[O K];apply N.eqb_eq in O;apply bool_decide_spec in K;subst.
split;[lia|exact(vw_global _ _ _ Name _ Val)]. }
destruct Word as(Offset & w & ->);refine(misses_words_sound _ _ _ _ _ _ _ Write).
rewrite(ev_offset_eval x de k ev dst Off Ev Dst);cbn;split;[apply(scratch_frame_slot_disjoint ev (w2n k) a Fr Offset);lia|exact Logic.I]. }
intros key _;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _ <-;reflexivity.
- intros site f args Pick Here x body ls rt o y At Px Enter Body End.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Inside.
apply(Carry (set_locals ls(dec_clock x)) y (mapped_preserved _ _ _ _ Body(path_mapped _ _ _ _ M Inside))).
+ pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(Calls site f args x body ls rt o y Pick At Here Enter Body End(Time _ _ _ _ Inside Body))as Site.
intros R;assert(Choice:finish_layout x f args \/step (set_locals ls(dec_clock x)) y).
{ destruct(classify_finish f)eqn:Kind.
- left;unfold finish_layout;rewrite Kind;exact Logic.I.
- left;exact(Site ltac:(discriminate) R).
- left;exact(Site ltac:(discriminate) R).
- left;exact(Site ltac:(discriminate) R).
- left;exact(Site ltac:(discriminate) R).
- right;specialize(Site ltac:(discriminate));unfold other_finish_site in Site.
destruct(bool_decide(f=strlit "set_retdata"))eqn:Rd.
2:{ destruct(bool_decide(f=strlit "state_restore"))eqn:Undo.
- apply bool_decide_spec in Undo;subst f.
exact(Restore site args x body ls rt o y At Here Enter Body End (Time _ _ _ _ Inside Body)).
- destruct(bool_decide(f=strlit "create_finish"))eqn:Create.
+ apply bool_decide_spec in Create;subst f.
destruct(Site R)as((child & Active & Placed) & Publish).
assert(B:body=function_body guestFn_create_finish)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
subst body;intros AtCall.
exact(registered_child_deposit (set_locals ls(dec_clock x)) lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
y child o Mx Owned Room Before Active Placed Publish Body End (Time _ _ _ _ Inside Body) AtCall).
+ destruct(bool_decide(f=strlit "rollback_child_access"))eqn:UndoAccess.
2:{ destruct(bool_decide(f=strlit "incorporate_child_on_success"))eqn:Success.
2:{ pose proof(all_other_names f Pick Kind)as Name;unfold other_names in Name;rewrite Rd,Undo,Create,UndoAccess,Success in Name;discriminate. }
apply bool_decide_spec in Success;subst f;destruct(Site R)as(parent & Active & Placed & Writes).
destruct(classic(empty_merge_input (set_locals ls(dec_clock x)) parent))as[Empty|Nonempty].
- destruct(quiet_call_finishes_as_return x y (strlit "incorporate_child_on_success") args body ls rt o (proj1 Mx)
ltac:(vm_compute;reflexivity) Enter Body End)as(rv & ->).
assert(B:body=function_body guestFn_incorporate_child_on_success)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
subst body;exact(scratch_registered_step _ (set_locals ls(dec_clock x)) y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Owned Room Before
(proj1(empty_registered_merge (set_locals ls(dec_clock x)) y parent rv Mx Active Placed Empty Body)) Body).
- assert(B:body=function_body guestFn_incorporate_child_on_success)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Root Inside)as Reach;rewrite B in Reach.
destruct(classic(live_merge_layout x (set_locals ls(dec_clock x)) parent))as[Live|Remaining].
+ destruct Live as(child & hp & Name & Gap & Ptr & Geometry).
destruct(quiet_call_finishes_as_return x y (strlit "incorporate_child_on_success") args body ls rt o (proj1 Mx)
ltac:(vm_compute;reflexivity) Enter Body End)as(rv & ->).
pose proof(reached_success_body initial x site args body ls rt M0 (reached_trans _ _ _ _ _ _ Root At) Here Enter)as Origin.
rewrite B in Origin,Body;intros Present.
destruct(registered_live_merge x (set_locals ls(dec_clock x)) bs tx msg dir hp parent owns watch y child rv
pl rows n bo arr log buf ws floor fence first packet bytes Mx Origin Placed Gap Active Active Name
Ptr Ptr Geometry Present Body)as(Post & Words & Capacity);exact(conj Post Words).
+ exact(registered_success_merge bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
x y args body ls rt o parent lower Mx Owned Room Before Active Placed Enter
(collection_sites_from_layout bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch initial _ lower M0 Reach (Writes Nonempty Remaining)) Body End (Time _ _ _ _ Inside Body)). }
apply bool_decide_spec in UndoAccess;subst f.
destruct(quiet_call_finishes_as_return x y (strlit "rollback_child_access") args body ls rt o (proj1 Mx) ltac:(vm_compute;reflexivity) Enter Body End)as(rv & ->).
assert(B:body=function_body guestFn_rollback_child_access)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
subst body.
lazymatch type of Site with (~?P0 ->_)=>destruct(classic P0)as[Matched|Different] end.
* destruct Matched as(child & Ch & Ac & St).
exact(scratch_registered_step _ (set_locals ls(dec_clock x)) y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Owned Room Before
(matched_access_frame (set_locals ls(dec_clock x)) y child rv Mx Ch Ac St Body) Body).
* intros AtCall;exact(registered_access_rollback (set_locals ls(dec_clock x)) bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
y rv Mx (Site Different AtCall) Body AtCall). }
apply bool_decide_spec in Rd;subst f.
destruct(Site R)as(ev & Active & Placed & Reuse).
refine(registered_finish_retdata bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
x y args body ls rt o ev Mx Owned Room Before Active Placed (reached_global_word _ _ _ _ _ At EmptyAtEntry) Enter _ Body End).
intros len cap Arg Cap NZ Fits.
destruct(decide(args=[Var Local(strlit "empty");panLang.Const(n2w 0)]))as[->|Nonliteral].
+ destruct(Qz142c.retdata_arguments x _ body ls rt (proj1 Mx) Enter)as(src & size & Args & _ & N).
cbn[extra.OPT_MMAP]in Args;destruct(eval x (Var Local(strlit "empty")))in Args;[|discriminate].
injection Args as _ E;subst size;change(FLOOKUP ls(strlit "n")=Some(ValWord len))in Arg.
exfalso;apply NZ;unfold ValWord in N,Arg;congruence.
+ exact(registered_buffer_read bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns
(set_locals ls(dec_clock x)) ev len cap Mx Active Placed (Reuse Nonliteral) Cap NZ Fits). }
destruct Choice as[Layout|Keep];[|exact(Keep R)].
exact(scratch_registered_step body (set_locals ls(dec_clock x)) y o _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Owned Room Before
(laid_out_finish_frame x y f args body ls rt o Mx (reached_global_word _ _ _ _ _ At EmptyAtEntry) Enter Layout Body End) Body R).
+ exact(Move x _ eq_refl eq_refl eq_refl Px). }
apply(Get z);refine(Plan _ _ _ (reached_root _ _)(Intro en M(conj Init(fun _ _=>eq_refl))) Run _).
destruct r as[[]|];cbn in Flow|-*;auto.
Qed.
End ChildEffects.
End Qz2db2.

Module Qz2db3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz196d Qz1971 Qz1929 Qz18c0 Qzf20 Qz18bb Qz1e3 Qz200 Qz206 Qzfa Qz6f Qzeb Qzef2 Qz2e8 Qz1d0 Qza0 Qza1 Qz483 Qz136 Qz1e Qz15 Qzb.
Open Scope N_scope.

Section Dispatch.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@registered_heap F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation step:=(registered_frame_step bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Definition registered_opcode_leaf(s:state 64 F)(byte:word 8) lower:=
let entry:=dispatch_entry s(w2w byte) in
forall steps leaf,dispatch_route(w2w byte)dispatcher=Some(steps,Some leaf) ->
forall res z,evaluate(leaf,entry)=(res,z) ->finish_or_error res ->lower<=clock z ->reg entry ->
reg z /\(forall a,watch a ->memory z a=memory entry a) /\
(forall exn,res=Some(Exception(strlit "EvmErr")exn) ->exception_packet_frame z).

Theorem selected_registered_dispatch(s t:state 64 F)(byte:word 8) lower:
eval s frame_opcode_fetch=Some(ValWord(w2w byte)) ->mapped s ->owns packet bytes ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
registered_opcode_leaf s byte lower ->evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->step s t.
Proof.
intros Fetch M Own Room Before Leaf Call Time Reg;set(en:=dispatch_entry s(w2w byte))in *.
assert(In:List.In(N.to_nat(w2n byte))opcode_bytes)by(apply List.in_seq;pose proof(w2n_lt byte);change(dimword 8)with 256 in *;lia).
pose proof checked_dispatch_routes as Check;apply List.forallb_forall with(x:=N.to_nat(w2n byte))in Check;[|exact In].
unfold route_ceiling in Check;rewrite N2Nat.id in Check;change(n2w(w2n byte):word 64)with(w2w byte:word 64)in Check.
destruct(dispatch_route (w2w byte) dispatcher)as[[cost[p|]]|]eqn:R in Check;try discriminate Check.
pose proof(dispatch_route_sound _ _ _ R en (eq_refl:has_word en(strlit "op")(w2w byte)))as(_ & Route & _).
assert(Re:reg en)by exact(registered_message_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Reg).
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t (w2w byte) k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- fold en in Run;rewrite Route in Run.
destruct(Leaf cost p R _ z Run Logic.I Time Re)as(End & Words & _).
split;[exact(registered_message_frame z (set_locals(locals s)z) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl End)|exact Words].
- fold en in Run;pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
assert(Cut:lower<=clock z)by(pose proof(evaluate_clock _ _ _ _ Handler)as T;change(clock t<=clock z)in T;lia).
rewrite Route in Run;destruct(Leaf cost p R _ z Run eq_refl Cut Re)as(Rz & Words & Layout).
destruct(Layout exn eq_refl)as(ev & rec & Empty & Ev & Cur & Fr & Low & Gap).
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(e:=set_locals ls(dec_clock caught))in *.
pose proof(exception_scratch_frame e u ev rec err v Mz Empty Ev Cur Fr Low Gap Arg Body)as Foot.
pose proof(registered_message_frame z e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Rz)as RegE.
destruct(scratch_registered_step _ e u _ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch Mz Own Room Before Foot Body RegE)as(Ru & Older).
split;[exact(registered_message_frame u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Ru)|].
intros a A;exact(eq_trans(f_equal(fun st=>memory st a)End)(eq_trans(Older a A)(Words a A))).
Qed.
End Dispatch.
End Qz2db3.

Module Qz2db4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz47c Qz474 Qz47d Qzf4f Qz280 Qz22 Qz206 Qzb Qz2c4 Qz203 Qz1e Qz2de Qzd Qzf Qz275 Qz47b Qz6f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Lemma done_finish_branches {F}(s t:state 64 F):
has_word s(strlit "done")(n2w 1) ->evaluate(frame_finish_select,s)=(None,t) ->
exists ep,evaluate(Qz47d.epilogue_call,s)=(None,ep) /\
(evaluate(root_finish,ep)=(None,t) \/ (eval ep kind_test=Some(ValWord(n2w 0)) /\evaluate(child_arm,ep)=(None,t))).
Proof.
intros Done Run;change(evaluate(If finish_condition finish_when_done panLang.Skip,s)=(None,t))in Run.
assert(On:eval s finish_condition=Some(ValWord(n2w 1)))by(cbn[finish_condition frame_finish_select frame_iteration function_body guestFn_run_frames body eval];rewrite Done;reflexivity).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite On in Run;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite choose_child_shape in Run.
destruct(seq_done _ _ _ _ Run)as(x & Skip & Tail);rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(seq_done _ _ _ _ Tail)as(ep & Epi & Choose);exists ep;split;[exact Epi|].
unfold choose_child in Choose;rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose.
destruct(eval ep kind_test)as[[[w]| |]|]eqn:Kind;try discriminate Choose.
destruct(bool_decide(w=n2w 0))eqn:Zero;[right;apply bool_decide_spec in Zero;subst w;auto|left;exact Choose].
Qed.
End Qz2db4.

Module Qz2db5.
Import RegisteredStackPhrase Qz2daf Qz81c Qzf0e.
Import Qz2db0 Qz1931.
Import Qz1923 Qz352.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz15 Qzd Qzf Qz1e Qz136 Qz96 Qz2d0 Qz12c Qz9f5 Qz9f4 Qz9f6 Qzd9f Qz312 Qz2c4 Qz1d0 Qz1dd Qz1e3 Qz9e8 Qz207 Qz206 Qz2df Qz6f Qzeb Qz70 Qz4f8 Qz36b Qzda1 Qz964 Qza0 Qz2c1 Qzc7 Qz1e2 Qzb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd80.
Import Qzf15 Qz200 Qzef2 Qzeeb Qz136 Qz96 Qz2ef Qz482 Qz203 Qz206 Qz47f Qz8a Qzf16 Qza1 Qzfa Qzeec.
Import Parameters.
Import Qz47e Qz47d Qzf54 Qzf4f Qz1e3 Qz47c Qz280 Qz22 Qz474 Qz275 Qz47b Qz2de Qzf55 Qzc4.
Import Qz178c Qzf56 Qz257.
Import Qz311 Qz99 Qz33d Qz483 Qz480 Qz143.
Import Qz18bb Qz18c0 Qzf20 Qzdfe Qz1a0 Qz9b Qza14.
Import Qz1929 Qz1971 Qz2db1 Qz2db2 Qz196d Qz2db3 Qz1928 Qz1932 Qz199c Qz1994.
Import Qz1a9a Qz1972 Qz377.
Lemma done_epilogue_site {F}(s:state 64 F):
has_word s(strlit "done")(n2w 1) ->reached frame_finish_select s Qz47d.epilogue_call s.
Proof.
intros Done.
assert(On:eval s finish_condition=Some(ValWord(n2w 1)))by(cbn[finish_condition frame_finish_select frame_iteration function_body guestFn_run_frames body eval];rewrite Done;reflexivity).
assert(At:reached frame_finish_select s finish_when_done s).
{ apply(reached_child _ _ _ _ _ _ (reached_root _ _));change(child_run(If finish_condition finish_when_done panLang.Skip)s finish_when_done s);
exact(branch_run _ _ _ _ _ On). }
rewrite choose_child_shape in At.
eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run].
Qed.
Import Qz2db4.
Lemma done_finish_branches {F}(s t:state 64 F):
has_word s(strlit "done")(n2w 1) ->evaluate(frame_finish_select,s)=(None,t) ->
exists ep,evaluate(Qz47d.epilogue_call,s)=(None,ep) /\
(evaluate(root_finish,ep)=(None,t) \/ (eval ep kind_test=Some(ValWord(n2w 0)) /\evaluate(child_arm,ep)=(None,t))).
Proof. apply Qz2db4.done_finish_branches. Qed.
Section DriverBranches.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@registered_heap F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation step := (registered_frame_step bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Definition driver_finish_writers(s:state 64 F) lower :=
(forall en res z,reached frame_finish_select s Qz33d.finish_body en ->finish_or_error res ->
evaluate(Qz33d.finish_body,en)=(res,z) ->lower<=clock z ->
child_finish_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch en lower) /\
(forall h last exn,reached frame_finish_select s child_catch h ->FLOOKUP(locals h)(strlit "err2")=Some exn ->
evaluate(child_catch,h)=(None,last) ->lower<=clock last ->reg h ->finish_exception_layout h).

Definition balance_target_owned(a:state 64 F):=forall ev,active_child a ev ->
exists current target,w2n current+40<=scratchStart /\gas_cell a ev 112=Word current /\
gas_cell a current 32=Word target /\owned_query 20 owns target.
Definition driver_getter_observation(s:state 64 F) lower:=forall en mid val key ev rec origin,
reached driver s (function_body guestFn_get_account) en ->frame_record ev ->w2n rec+104<=w2n ev ->
evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->
let observed:=registered_stack_observation origin ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch in
observed en ->observed mid.

Definition registered_driver_sites(s:state 64 F) lower :=
(forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,a)=(None,b) ->lower<=clock b ->
forall ep,evaluate(Qz47d.epilogue_call,a)=(None,ep) ->eval ep kind_test=Some(ValWord(n2w 0)) ->evaluate(child_arm,ep)=(None,b) ->reg a ->driver_stack_placed a ->driver_finish_writers a lower /\
(has_word b(strlit "go")(n2w 0) \/driver_stack_placed b)) /\
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->
~priced_stack_at a op ->w2n op<>74 ->(w2n op=71 ->~balance_target_owned a) ->memory_globals a<>memory_globals s ->(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\
(cell_nat a ev 16=0 ->w2n op=71)) ->reg a ->driver_stack_placed a ->
registered_opcode_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch a op lower /\driver_stack_placed b).

Theorem registered_driver_from_sites(initial s t:state 64 F) rv lower:
mapped initial ->reached Qz15.entry_call initial driver s ->mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
blob_words_above initial (w2n pl) ->owns(n2w 88)(w2n bs+80-88) ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall a,watch a ->w2n pl<=w2n a) ->driver_getter_observation s lower ->balance_target_owned s ->(forall ev,active_child s ev ->cell_nat s ev 16=0) ->driver_stack_placed s ->restore_steps bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch driver s lower ->registered_driver_sites s lower ->step s t.
Proof.
intros M0 Root M Owned Room Before Run Cut Blob Prefix PlLow Floor Arr WatchLow Getter TargetAtStart EmptyAtStart Stack Restore (Finish & Dispatch) Init.
set(G:=fun u:state 64 F=>reg u /\forall a,watch a ->memory u a=memory s a).
assert(Pass:forall x y,step x y ->G x ->G y).
{ intros x y Step (R & W);destruct(Step R)as(End & Move);split;[exact End|intros a A;exact(eq_trans(Move a A)(W a A))]. }
change(G t);apply(placed_catalog_driver_return s t rv lower G);[exact M|exact(conj(conj Init(fun _ _=>eq_refl))Stack)| | | | | |exact Run|exact Cut].
- intros x y E (R & W);split;[exact(registered_message_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)).
- intros x (((hp & os & fs & warm & H & Al & Max & _) & _) & _);exists hp;auto.
- intros x y hp At Ex H Keys Words;apply(Pass x y).
exact(registered_catalog_dispatch_words x y hp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
(path_mapped _ _ _ _ M At) H Owned Room Before Ex Keys Words).
- intros a b At Done E Time (Ga & Sa);pose proof(path_mapped _ _ _ _ M At)as Ma.
assert(Rollback:forall ep,evaluate(Qz47d.epilogue_call,a)=(None,ep) ->lower<=clock ep ->step a ep).
{ intros ep Epi TimeEp Ra.
set(Q:=fun y:state 64 F=>reg y /\forall w,watch w ->memory y w=memory a w).
change(Q ep);refine(epilogue_restore_frame a ep Q lower (proj1 Ma) _ _ Epi TimeEp (conj Ra(fun _ _=>eq_refl))).
+ intros x y Same (Rx & W);split;[exact(registered_message_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Same Rx)|].
intros w Ww;exact(eq_trans(f_equal(fun st=>memory st w)Same)(W w Ww)).
+ intros q args x body ls rt v z Visit Here Enter call Eval Tz (Rc & W).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ (done_epilogue_site a Done)Visit))as Hit.
destruct(Restore q args x body ls rt (Some(panSem.Return v)) z Hit Here Enter Eval Logic.I Tz Rc)as(Rz & Words).
split;[exact Rz|intros w Ww;exact(eq_trans(Words w Ww)(W w Ww))]. }
destruct(done_finish_branches a b Done E)as(ep & Epi & [Exit|(Kind & Arm)]).
{ split;[|left;exact(root_finish_clears_go ep b Exit)].
apply(Pass ep b(root_finish_registered bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
ep b (mapped_preserved _ _ _ _ Epi Ma) Owned Room Exit)).
apply(Pass a ep);[apply(Rollback ep Epi);pose proof(evaluate_clock _ _ _ _ Exit);lia|exact Ga]. }
destruct(Finish a b At Done E Time ep Epi Kind Arm (proj1 Ga) Sa)as((Child & Handler) & Next).
assert(EmptyA:empty_word a)by(destruct Sa as(ev & rec & Fr & Low & Gap & Ev & Cur & Empty & _);exact Empty).
assert(Gb:G b).
{ apply(Pass a b);[|exact Ga].
refine(registered_finish_select _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b lower Ma Owned Room Done E Time (conj (fun ep0 E0 _ _=>Rollback ep0 E0)(conj _ _))).
- intros en r z Here Flow Body TimeZ.
exact(registered_child_finish bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
initial en z r lower M0 (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Here)) (path_mapped _ _ _ _ Ma Here) (reached_global_word _ _ _ _ _ Here EmptyA) Owned Room Before (fun q args x body ls rt out fin Hit=>Restore q args x body ls rt out fin (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Here Hit))) (Child en r z Here Flow Body TimeZ) Body Flow TimeZ).
-
intros h last exn Here Err Call TimeH Rh.
exact(registered_finish_catch h last exn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
(path_mapped _ _ _ _ Ma Here) Owned Room Before (finish_exception_packet h (reached_global_word _ _ _ _ _ Here EmptyA)(Handler h last exn Here Err Call TimeH Rh)) Err Call Rh). }
split;[exact Gb|destruct Next as[Stop|Next];[now left|right;exact(conj Gb Next)]].
- intros a b op At Fetch No E Time (Ga & Sa).
destruct(N.eq_dec(w2n op)74)as[Fee|Other].
{ change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Fee in Fetch.
destruct(registered_blob_dispatch initial a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
M0 (reached_trans _ _ _ _ _ _ Root At) Blob Prefix Owned PlLow Floor Arr (fun x X=>conj(WatchLow x X)(Before x X))
Fetch Sa E (proj1 Ga))as(Rb & W & Sb).
exact(conj(conj Rb(fun x X=>eq_trans(W x X)(proj2 Ga x X)))Sb). }
destruct(classic(w2n op=71 /\balance_target_owned a))as[(Byte & Identified)|Missing].
{ destruct Sa as(ev & rec & Fr & Small & Gap & St).
destruct(Identified ev(proj1 St))as(current & target & Fit & Link & Field & Query).
change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Byte in Fetch.
destruct(registered_balance_dispatch a ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
a b current target (path_mapped _ _ _ _ M At) Fr Small Gap Owned Room Before Fetch Fit Link Field
(fun x z v Here Addr Obs Body=>Getter x z v target ev rec a (reached_trans _ _ _ _ _ _ At Here) Fr Gap Body
ltac:(pose proof(reached_return_time _ _ _ _ Here)as T;rewrite E,Body in T;exact(N.le_trans _ _ _ Time T)) Addr Query Obs)
(conj(proj1 Ga)(conj St(fun _ _=>eq_refl))) E)as(Rb & Sb & W).
split;[exact(conj Rb(fun x X=>eq_trans(W x X)(proj2 Ga x X)))|exists ev,rec;auto]. }
assert(Operands:forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\(cell_nat a ev 16=0 ->w2n op=71)).
{ intros ev Active;destruct(unpriced_operands a op ev No Active)as(Enough & Empty).
split;[exact Enough|intro Zero;destruct(Empty Zero)as[Same|[Bad|[]]];congruence]. }
assert(Changed:memory_globals a<>memory_globals s).
{ intro Same;pose proof(f_equal snd Same:globals a=globals s)as Gl;pose proof(f_equal fst Same:memory a=memory s)as Mem.
assert(Active:forall ev,active_child a ev ->active_child s ev)by(unfold active_child;now rewrite Gl).
destruct Sa as(ev & rec & Fr & Small & Gap & St).
pose proof(proj1 St)as Ev;apply Missing;split.
- apply(proj2(Operands ev Ev)).
unfold cell_nat,gas_cell;rewrite Mem;exact(EmptyAtStart ev(Active ev Ev)).
- intros frame Ef;destruct(TargetAtStart frame(Active frame Ef))as(current & target & Fit & Link & Field & Q).
exists current,target;unfold gas_cell in *;now rewrite Mem. }
destruct(Dispatch a b op At Fetch E Time No Other ltac:(tauto) Changed Operands (proj1 Ga) Sa)as(Leaf & Sb);split;[|exact Sb].
apply(Pass a b);[|exact Ga].
exact(selected_registered_dispatch bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
a b op lower Fetch (path_mapped _ _ _ _ M At) Owned Room Before Leaf E Time).
Qed.
End DriverBranches.
End Qz2db5.

Module Qz2db6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qzdfe Qz17aa Qz18ba Qzf20 Qz176e Qz1568 Qz13fc Qz1e Qzf Qzd Qzee5 Qz1574 Qz1572 Qzda3 Qz136 Qz96 Qz2d0 Qz819.
Open Scope N_scope.

Import Qz18bb Qza1.
Import Qz1ee1 Qza0 Qza14 Qz489 Qz30f Qz12dc Qz1d0 Qz1dd Qz1e3 Qz959 Qz95a Qz1e2 Qz2ef Qz1a0 Qz9b Qzb.
Import panProps.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Example get_returns:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",panLang.One)],(getter,panLang.One)) /\evm_quiet_fn(strlit "get_account")=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate guest_table.
Theorem registered_transfer_with_invariant {F}(en t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes (watch:word 64->Prop) (Q:state 64 F->Prop) lower ret:
let reg:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes in
(forall u v h top,mapped u ->reg u ->table_heap_frame u v h top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->Q u ->Q v) ->
mapped en ->Q en ->reg en ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall b u v value,(b=getter \/b=commit) ->reached move en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->
lower<=clock v ->reg u ->Q u ->reg v /\Q v /\forall a,watch a ->memory v a=memory u a) ->
evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
reg t /\Q t /\forall a,watch a ->memory t a=memory en a.
Proof.
intros reg Preserve M InitialQ Init Owned Room Before Sites Run Cut.
set(P:=fun x:state 64 F=>reg x /\Q x /\forall a,watch a ->memory x a=memory en a).
set(R:=fun x:state 64 F=>exists y,mapped y /\P y /\memory_globals x=memory_globals y /\memaddrs x=memaddrs y /\be x=be y).
assert(Intro:forall x,mapped x ->P x ->R x)by(intros x Mx Px;exists x;auto).
assert(Heap:forall x,R x ->exists hp,heap_ptr_at x hp /\alignment.aligned 3 hp /\w2n hp<=w2n heap_limit).
{ intros x(y & My & ((Group & _) & _) & Data & _);destruct Group as(h & os & fs & ws0 & Ptr & Al & Max & _).
exists h;split;[unfold heap_ptr_at;rewrite(f_equal snd Data:globals x=globals y);exact Ptr|auto]. }
assert(Carry:forall u v hp top,mapped u ->P u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->
FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->
FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->P v).
{ intros u v h top Mu (Ru & Qu & Words) Frame High Names Ix;split;[exact(registered_table_heap_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mu Ru Owned Room Frame Names Ix)|].
split;[exact(Preserve u v h top Mu Ru Frame High Qu)|].
pose proof(proj1 Ru)as(h0 & os & fs & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(table_heap_before _ _ _ _ Frame)as H;pose proof(eq_trans(eq_sym Ptr)H)as Equal;injection Equal as <-.
intros a A;rewrite(table_older_words _ _ _ _ Frame);[exact(Words a A)|pose proof(Before a A);pose proof(Fits _ _ Owned);lia]. }
assert(Extract:forall x,R x ->P x).
{ intros x(y & My & Py & Data & Dom & Byte).
destruct(Heap y(Intro y My Py))as(h & Ptr & Al & Max).
pose proof(f_equal snd Data:globals x=globals y)as G;pose proof(f_equal fst Data:memory x=memory y)as Mem.
apply(Carry y x h h My Py);[constructor;[exact Ptr|unfold heap_ptr_at;now rewrite G|exact Al|lia|now rewrite G|now rewrite G|exact Dom|exact Byte|intros;now rewrite Mem]|intros a _;now rewrite Mem|now rewrite G|now rewrite G]. }
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v).
{ intros u v Data Dom Byte(y & My & Py & D & B & E);exists y;exact(conj My(conj Py(conj(eq_trans Data D)(conj(eq_trans Dom B)(eq_trans Byte E))))). }
assert(Act:forall b u v value,(b=getter \/b=commit) ->reached move en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->R u ->R v).
{ intros b u v value Kind At Ex Ru;destruct(Extract u Ru)as(Reg & Q0 & W).
pose proof(reached_return_time _ _ _ _ At)as T;rewrite Run,Ex in T;cbn[snd]in T.
destruct(Sites b u v value Kind At Ex ltac:(lia) Reg Q0)as(End & Qend & Move).
apply(Intro v (mapped_preserved _ _ _ _ Ex(path_mapped _ _ _ _ M At)));exact(conj End(conj Qend(fun a A=>eq_trans(Move a A)(W a A)))). }
apply(Extract t);refine(returning_transfer_observed en t R ret M (Intro en M(conj Init(conj InitialQ(fun _ _=>eq_refl)))) Same Heap _ _ _ Run).
- intros u v h top Mu Mv Ru Frame High A I;exact(Intro v Mv(Carry u v h top Mu(Extract u Ru)Frame High A I)).
- intros site args Here x body ls rt r y At Rx Enter Body Flow;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(quiet_call_finishes_as_return x y _ args body ls rt r C(proj2 get_returns)Enter Body Flow)as(value & ->).
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ C(proj1 get_returns)L)as ->.
exact(Act getter _ y value (or_introl eq_refl)(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)Body(Same x (set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)).
- intros u v value At Ru Body;exact(Act commit u v value(or_intror eq_refl)At Body Ru).
Qed.
End Qz2db6.

Module Qz2db7.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz12c Qzd Qzb Qz1e Qz2ef Qz375 Qz118d Qza1 Qz1dd Qz30f Qz1d0 Qzf.

Import Qz1ee3 Qz1265.
Local Opaque evaluate guest_table.
Local Example prologue_move_decl:
exists amount,FLOOKUP guest_table(strlit "move_ether")=
Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",amount)],
(function_body guestFn_move_ether,One)).
Proof. eexists;vm_compute;reflexivity. Qed.


Local Lemma successful_load_domain {F}(s:state 64 F)msg off value:
has_word s(strlit "msg")msg ->eval s(panLang.Load One(increment(strlit "msg")(n2w off)))=Some(ValWord value) ->
memaddrs s(msg+n2w off)%w.
Proof.
intros M E;cbn[eval]in E;rewrite(increment_eval _ _ _ _ M)in E;cbn[ValWord mem_load mem_load_f is_wf_shape]in E.
destruct(classical_dec _);[assumption|discriminate].
Qed.

Theorem returning_transfer_fields {F}(p x:state 64 F)q args body ls rt ev msg from dst:
mapped p ->reached prologue p q x ->calls_here q(strlit "move_ether")args ->
FLOOKUP(globals p)(strlit "ev")=Some(ValWord ev) ->memaddrs p(ev+n2w 112)%w ->gas_cell p ev 112=Word msg ->
gas_cell p msg 16=Word from ->gas_cell p msg 32=Word dst ->
entry_call x(strlit "move_ether")args body ls rt ->
body=function_body guestFn_move_ether /\has_word(set_locals ls(dec_clock x))(strlit "sender")from /\
has_word(set_locals ls(dec_clock x))(strlit "recipient")dst.
Proof.
intros M At Here Ev Dom Link Src Dst Enter.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(prologue_move_message p x q _ msg (proj1 M) At Here (prologue_loads_message _ _ _ Ev Dom Link))as Named.
pose proof(prologue_move_operands p x q args (proj1 M) At Here)as Eq;subst args.
destruct prologue_move_decl as(amount & Decl).
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 0%nat _ _ (proj1 Mx) Enter Decl eq_refl eq_refl)as(w & _ & S & _).
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 1%nat _ _ (proj1 Mx) Enter Decl eq_refl eq_refl)as(w' & _ & T & _).
assert(D:memaddrs p=memaddrs x)by(now rewrite(proj2 M),(proj2 Mx)).
destruct(prologue_transfer_addresses p x q _ body ls rt ev msg from dst M At Here Ev Dom Link
ltac:(rewrite D;exact(successful_load_domain x msg 16 w Named S)) Src
ltac:(rewrite D;exact(successful_load_domain x msg 32 w' Named T)) Dst Enter)as(B & _ & H).
exact(conj B H).
Qed.
End Qz2db7.

Module Qz2db8.
Import Qzf.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz2d96 Qza14 Qz9eb Qz377 Qz45f Qz1904 Qz18fe Qz190e Qz18d5 Qz18bb Qzd Qz15 Qz1e Qz1d0 Qz1dd Qz2ef Qz1a0 Qz1839 Qz819 Qzd77 Qzd80 Qzd7d.
Open Scope N_scope.

Import SourceSemantics.
Import Qz18ea Qz18e8 Qz9cc Qz7ca Qz1847 Qz45e Qzf20 Qza2a Qz9f8 Qzd22 Qzd2e Qz1e3 Qz30f Qz487 Qzb Qz9b Qzd7f.
Import panProps.

Import Qz18e7 Qz26 Qz18d2.
Import finite_map.
Import string.
Import mlstring.
Import Qzd78 Qz18c8 Qz1906 Qz81c Qz18c4 Qz34d Qzdfe.
Import panLang.
Import Qz78f Qz18fd Qz18eb Qz18d7 Qz785 Qz489.
Import Qz1905 Qz190a Qz18c6 Qza12 Qza0c.
Local Opaque evaluate guest_table guestAst.
Lemma regular_rows_older {F}(s t:state 64 F)bs tx msg fence first owns h:
runtime_tables_owning s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->heap_ptr_at s h ->
commit_rows s tx fence ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a) ->
storage_before t tx fence /\creation_account_row t tx h.
Proof.
intros R Low Ptr (Storage & bound & Hb & Acct) Dom Byte Ts Keep.
pose proof R as(h0 & os & fs & ws & H & _ & _ & Bt & Tf & Fm & Mf & First & _).
unfold heap_ptr_at in Ptr,H,Hb;rewrite Ptr in H,Hb;injection H as <-;injection Hb as <-.
split.
- refine(carried_storage_before s t tx fence Storage Dom Ts _);intros;apply Keep;lia.
- exact(carried_account_at s t bs tx msg fence first owns h R Low ltac:(lia) Acct Dom Byte Keep).
Qed.

Lemma raise_account_row {F}(s:state 64 F)tx h top:
creation_account_row s tx h ->w2n h<=w2n top ->creation_account_row s tx top.
Proof.
intros(r & Slot & L & Wd & Wide & Live) Le;exists r;split;[exact Slot|split;[exact L|split;[exact Wd|split;[exact Wide|]]]].
exact(table_contents_frame s s h top _ _ _ (table_lanes r) _ Live Le Wd eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
Qed.

Lemma commit_rows_heap_frame {F}(s z:state 64 F)bs tx msg fence first owns h top:
runtime_tables_owning s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->
table_heap_frame s z h top ->commit_rows s tx fence ->commit_rows z tx fence.
Proof.
intros R Protect Frame Q.
destruct(regular_rows_older s z bs tx msg fence first owns h R Protect (table_heap_before _ _ _ _ Frame) Q
(table_memory_domain _ _ _ _ Frame)(table_byte_order _ _ _ _ Frame)(table_transaction_pointer _ _ _ _ Frame)
(fun a _ H=>table_older_words _ _ _ _ Frame a H))as(Storage0 & Acct).
split;[exact Storage0|exists top;split;[exact(table_heap_after _ _ _ _ Frame)|exact(raise_account_row z tx h top Acct (proj1(table_heap_span _ _ _ _ Frame)))] ].
Qed.

Theorem regular_account_read (body:prog 64) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val:
creation_read_root body ->invariant_check pure_statement(phrase_tree_check account_witness_site deployable_leaf 7)body=true ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let registered:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
wrapper_packet_origin start lower body en msg packet ->reached Qz15.entry_call start body en ->
evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(exists key,has_word en(strlit "addr")key /\owned_query 20 owns key) ->
read_updates_at en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet) owns watch body ->
registered en ->commit_rows en tx fence ->
commit_rows mid tx fence /\registered mid /\forall a,watch a ->memory mid a=memory en a.
Proof.
intros Source Checked D start registered U P Nib Sponge Pl Root At Run Cut Room Before Sub Key Updates Init Storage.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Protect:owns(n2w 88)(w2n bs+80-88)).
{ apply Sub;left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
refine(read_observed en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns watch Room (Sub _ _ (or_intror(conj eq_refl eq_refl))) Before
body Checked (fun s=>commit_rows s tx fence) mid val _ _ _ Me Run Cut Updates Init Storage).
- intros s z h top Reg Frame Q.
exact(commit_rows_heap_frame s z bs tx msg fence first owns h top (proj1 Reg) Protect Frame Q).
- intros site f args x child ls rt r z -> Visit Here Enter call Ev Flow Cut0 R (S & h & Ptr & A).
destruct(creation_read_setter_rows body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns h Source Me Sub Key site args x child ls rt r z Visit Here Enter Ev Flow Cut0 R (conj S A))as(Sz & Az).
pose proof(proj1(proj1 Updates site _ args x child ls rt r z eq_refl Visit Here Enter Ev Flow Cut0 R))as Rz.
pose proof(proj1 Rz)as(top & _ & _ & _ & H & _).
split;[exact Sz|exists top;exact(conj H(account_row_at_heap z bs tx msg fence first owns h top (proj1 Rz) H Az))].
- intros child x z v Kind To Ev End Reg Q.
destruct(proj2 Updates child x z v Kind To Ev End Reg)as(Rz & _).
pose proof(proj1 Reg)as(h & os & fs & ws0 & Ptr & _ & Max & TxLo & _ & Fm & Ff & Fh & _ & Ts & _).
pose proof(proj1 Rz)as(h0 & os0 & fs0 & ws1 & Top & _ & _ & _ & _ & _ & _ & _ & _ & TsZ & _).
pose proof(reached_trans _ _ _ _ _ _ At To)as Visit.
destruct(wrapper_path_nibble input ctxt s0 k lower body en msg packet child x pl D Root To Nib)as(nib & Bound & Gap).
pose proof(path_code _ _ (proj1 M) _ _ Visit)as Code.
enough(Pair:storage_before z tx fence /\creation_account_row z tx h).
{ split;[exact(proj1 Pair)|exists h0;exact(conj Top(account_row_at_heap z bs tx msg fence first owns h h0 (proj1 Rz) Top(proj2 Pair)))]. }
refine(regular_rows_older x z bs tx msg fence first owns h (proj1 Reg) Protect Ptr Q (proj1(evaluate_invariants _ _ _ _ Ev))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Ev))))(eq_trans TsZ(eq_sym Ts)) _).
intros a L H;destruct Kind as[->| ->].
+ apply(witness_word_kept x z a v Code);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia) Bound);try assumption;lia.
+ apply(witness_word_kept_sr x z a v Code);[|exact Ev].
apply(initialized_witness_word_sr input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia) Bound);try assumption;lia.
Qed.
End Qz2db8.

Module Qz2db9.
Import Qzd78.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qza14 Qz9eb Qz377 Qz45f Qz1904 Qz18fe Qz18d5 Qz18bb Qzd Qz15 Qz1e Qz1d0 Qz1dd Qz2ef Qz1a0 Qz1839 Qz819 Qzd77 Qzd80 Qzd7d.
Open Scope N_scope.

Import SourceSemantics Parameters.
Import Qz18ea Qz18e8 Qz9cc Qz7ca Qz1847 Qz45e Qzf20 Qza2a Qz9f8 Qzd22 Qzd2e Qz1e3 Qz30f Qz487 Qzb Qz9b Qzd7f.
Import panProps.

Import Qz18e7 Qz26 Qz18d2.
Import finite_map.
Import string.
Import mlstring.
Import Qz18c8 Qz2d97 Qz81c Qz18c4 Qz34d Qzdfe.
Import panLang.
Import Qz78f Qz18fd Qz785 Qz18eb Qz18d7 Qza1 Qz1bd Qz489.
Local Abbreviation getter:=(function_body guestFn_get_account).
Import Qz2d98 Qz18fe.
Import Qz2db8 Qz1e8d Qz190a Qz2d99 Qz2db6 Qz2cb2 Qz2da2 Qz1ede Qz190b Qz1ed3 Qz190f Qzd6c Qza01 Qz12c Qz1a7b Qze0e Qzf.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Opaque evaluate guest_table guestAst.
Theorem initialized_regular_transfer_cells input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word64->Prop) (high:word64->Prop) en t ret sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower move en msg packet ->reached Qz15.entry_call start move en ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a /\w2n a+8<=w2n packet) ->
(forall b len,base b len ->owns b len) ->(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->owned_query 20 owns sender ->owned_query 20 owns recipient ->
(forall a,watch a ->~(w2n log<=w2n a<w2n log+journal_bytes)) ->
creation_journal_names en log ->creation_journal_bounds bs tx log bo arr floor ->
(forall a,high a ->scratchStart<=w2n a) ->
(forall u v value key,reached move en getter u ->wrapper_packet_origin start lower getter u msg packet ->
has_word u(strlit "addr")key ->owned_query 20 owns key ->reg u ->evaluate(getter,u)=(Some(panSem.Return value),v) ->lower<=clock v ->
forall a,high a ->memory v a=memory u a) ->
commit_rows en tx fence ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
reg t /\(commit_rows t tx fence /\forall a,high a ->memory t a=memory en a) /\forall a,watch a ->memory t a=memory en a.
Proof.
intros D start base reg U P Nib Sponge Bl Arr Floor Origin Root Room Range Sub Covered Sender Recipient QS QR Away Names Geo High ReadHigh InitialRows Init Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz26.declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Globals:forall b u,reached move en b u ->forall key,List.In key transfer_table_bindings ->FLOOKUP(globals u)key=FLOOKUP(globals en)key).
{ intros b u At;exact(transfer_table_bindings_at_reached en u move b (or_intror(or_intror eq_refl))(proj1 Me)At). }
assert(J:forall b u,reached move en b u ->creation_journal_names u log).
{ intros b u At;destruct Names as(A & B);split;rewrite(Globals b u At);try assumption;cbn[transfer_table_bindings List.map List.In];tauto. }
assert(Protect:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
refine(registered_transfer_with_invariant en t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet _ watch (fun s=>commit_rows s tx fence /\forall a,high a ->memory s a=memory en a) lower ret
ltac:(intros s z h top _ R Frame Upper (C & W);split;[exact(commit_rows_heap_frame s z bs tx msg fence first owns h top (proj1 R) Protect Frame C)|intros a A;exact(eq_trans(Upper a(High a A))(W a A))])
Me (conj InitialRows(fun _ _=>eq_refl)) Init (Sub _ _ (or_intror(conj eq_refl eq_refl))) Room (fun a W=>proj2(Range a W)) _ Run Cut).
intros b u v value [->| ->] At Body Time Reg (Rows & Held).
- assert(O:wrapper_packet_origin start lower getter u msg packet).
{ destruct Origin as(o & ls & ret0 & V & E & Ex & C & N & Hp & Earlier);exists o,ls,ret0.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier At))))))). }
assert(Key:exists key,has_word u(strlit "addr")key /\owned_query 20 owns key).
{ destruct(transfer_getter_address en u sender recipient (proj1 Me)At Sender Recipient)as[A|A];[exists sender|exists recipient];auto. }
destruct Key as(key & Addr & Operand).
pose proof(registered_account_read_updates getter (or_introl eq_refl) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch u v value key D U P Nib Sponge Bl Arr Floor O (reached_trans _ _ _ _ _ _ Root At) Body Time Room Range Sub Covered Addr Operand)as Updates.
destruct(regular_account_read getter input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch u v value
(or_intror(or_introl eq_refl)) nonce_getter_checked D U P Nib Sponge Bl O (reached_trans _ _ _ _ _ _ Root At) Body Time Room
(fun a W=>proj2(Range a W)) Sub (ex_intro _ key(conj Addr Operand)) Updates Reg Rows)as(Next & End & W).
exact(conj End(conj(conj Next(fun a A=>eq_trans(ReadHigh u v value key At O Addr Operand Reg Body Time a A)(Held a A)))W)).
- assert(Key:exists key,has_word u(strlit "addr")key /\owned_query 20 owns key).
{ destruct(transfer_commit_reads_its_address en u sender recipient(proj1 Me)Sender Recipient At)as[A|A];[exists sender|exists recipient];auto. }
destruct Key as(key & Addr & Operand);destruct Geo as(BL & LB & BA & AT & AF);destruct(J _ u At)as(Ju & Cap).
set(keep:=fun a=>watch a \/high a).
assert(Below:w2n tx<=scratchStart).
{ pose proof(proj1 Reg)as(h & os & fs & ws0 & Ptr & _ & Max & Bt & Tf & Fm & Mf & End & _).
change(w2n h<=scratchStart)in Max;lia. }
destruct(registered_regular_commit_cells u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns keep key value
(path_mapped _ _ _ _ Me At) Addr Operand Sub Room
(fun a K=>match K with or_introl A=>or_intror(Covered a A)|or_intror A=>or_introl(High a A)end)
ltac:(intros a [W|A];[exact(Away a W)|pose proof(High a A);lia]) BL ltac:(lia) ltac:(lia) ltac:(lia) Ju Cap Reg Rows Body)as(Next & End & W).
exact(conj End(conj(conj Next(fun a A=>eq_trans(W a(or_intror A))(Held a A)))(fun a A=>W a(or_introl A)))).
Qed.
End Qz2db9.

Module Qz2dba.
Import Base.
Import words.
Import string.
Import Parameters.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz469 Qz2d4 Qzd Qz248 Qz342 Qz310 Qz45a Qz459 Qz462 Qz1e Qz2c4 Qz464 Qz7ca Qz7cd Qza0 Qza1 Qz1dd Qz30f Qz1d0 Qz33f Qz312 Qz7ad Qzf Qz15 Qz45c Qzaf.

Open Scope N_scope.

Local Abbreviation start_body := (function_body guestFn_frame_start).
Local Definition startup_name (f:funname) := bool_decide(f=strlit "frame_start").
Local Definition startup_body_mark (p:prog 64) :=
match p with Dec k _ _ (Dec d _ _ (Seq(Call _ f _) _)) =>
bool_decide(k=strlit "err")&&bool_decide(d=strlit "done")&&bool_decide(f=strlit "frame_prologue")
| _=>false end.
Local Definition startup_call_mark p := discard_named(strlit "frame_start")p.
Definition child_start_tail_mark (p:prog 64) :=
match p with
| Seq a (panLang.Return(Const w))=>discard_named(strlit "frame_start")a && bool_decide(w=n2w 0)
| _=>false end.
Local Definition startup_tail_mark p := at_start_tail p || child_start_tail_mark p.

Local Example startup_origins_checked:
origins_checked startup_body_mark no_origin startup_name /\
origins_checked startup_call_mark startup_tail_mark no_origin /\
excludes_site(disallowed_parent startup_body_mark no_origin)(fun _=>true)Qz15.entry_call=true /\
excludes_site(disallowed_parent startup_call_mark startup_tail_mark)(fun _=>true)Qz15.entry_call=true /\
startup_body_mark Qz15.entry_call=false /\startup_call_mark Qz15.entry_call=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Definition invokes_startup (p:prog 64) :=
match p with Call _ f _ | DecCall _ _ f _ _ =>startup_name f |_=>false end.

Local Example only_startup_call:
List.forallb startup_call_mark(guest_sites invokes_startup Qz15.entry_call)=true.
Proof. vm_compute;reflexivity. Qed.

Local Example startup_body_checked:startup_body_mark start_body=true.
Proof. reflexivity. Qed.

Local Lemma child_start_tail_exact p:
child_start_tail_mark p=true ->p=Qz2d4.start_frame_call.
Proof.
unfold child_start_tail_mark;intro Mark.
repeat match type of Mark with context[match ?q with _=>_ end]=>destruct q;try discriminate Mark end.
apply andb_true_iff in Mark as(Call & Zero).
apply discard_named_exact in Call;apply bool_decide_spec in Zero.
subst;reflexivity.
Qed.

Local Opaque guest_table evaluate.

Theorem frame_start_caller_tail {F}(start entry:state 64 F):
code start=guest_table ->reached Qz15.entry_call start start_body entry ->
exists caller, state_frame entry=state_frame caller /\
(reached Qz15.entry_call start process_launch_tail caller \/
reached Qz15.entry_call start Qz2d4.start_frame_call caller).
Proof.
intros Code Visit.
destruct startup_origins_checked as((D0 & P0) & (D1 & P1) & E0 & E1 & Off0 & Off1).
destruct(reached_incoming _ _ _ D0 P0 _ _ _ _ Code E0 Off0 Visit
startup_body_checked)as(p & s & At & Edge & [Impossible|(f & args & ls & rt & Name & Call & Enter & ->)]);
[discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
assert(Mark:invokes_startup p=true).
{ destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];reflexivity. }
pose proof(reached_selected invokes_startup _ _ _ _ Code At Mark)as Member.
pose proof(proj1(List.forallb_forall _ _)only_startup_call _ Member)as Exact.
apply discard_named_exact in Exact.
change(p=start_call)in Exact;subst p.
destruct(reached_incoming _ _ _ D1 P1 _ _ _ _ Code E1 Off1 At
eq_refl)as(parent & pre & Path & InTail & [Tail|(g & a & l & r & Bad & _)]);[|discriminate Bad].
unfold startup_tail_mark in Tail;apply orb_true_iff in Tail as[Root|Child].
- apply start_tail_exact in Root;subst parent.
exists s;split;[reflexivity|left].
change(child_run(Seq start_call driver_tail)pre start_call s)in InTail.
inversion InTail;subst;exact Path.
- apply child_start_tail_exact in Child;subst parent.
exists s;split;[reflexivity|right].
unfold Qz2d4.start_frame_call in InTail.
inversion InTail;subst;exact Path.
Qed.

Local Example startup_arena_observed:
forallb(excluded_entry startup_body_mark arena_family)(functions guestAst)=true /\
forallb(excluded_entry startup_body_mark init_only)(functions guestAst)=true /\
excludes_site startup_body_mark init_only first_initializer=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem reached_frame_start_arenas {F}(start entry:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start start_body entry ->lower<=clock entry ->guest_arenas entry.
Proof.
intros Map Base Standalone Saved Visit Low.
destruct startup_arena_observed as(A & I & M).
exact(paired_source_arena startup_body_mark start entry start_body lower
A I eq_refl eq_refl M ltac:(intros tag;destruct tag;reflexivity) ltac:(intros;reflexivity)
Map Base Standalone Saved startup_body_checked Visit Low).
Qed.
End Qz2dba.

Module Qz2dbb.
Import Base.
Import list.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzd Qz257 Qz125c Qz16af Qz957 Qz1dd Qz30f Qz1d0 Qz1e3 Qzf Qz1029 Qz15.

Open Scope N_scope.

Local Definition mentions mark p:=List.existsb mark(Qz125c.callees p).






Local Opaque guest_table.






Local Definition prologue_name:=strlit "frame_prologue".
Local Definition dispatch_name:=strlit "run_precompile".
Local Definition named (k f:funname):=bool_decide(f=k).
End Qz2dbb.

Module Qz2dbc.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import Qz9c4 Qz2e3 Qz1d8 Qz2d4 Qzd Qz257 Qz788 Qz45f Qz136 Qz2dba Qz24e Qz26 Qz30c Qz16af Qz50a Qz351 Qz1e Qz869 Qz27d Qz7ca Qz32c Qz2dbb Qz1dd Qz7d9 Qz30f Qz1d0 Qza0 Qza1 Qz89a Qz1e3 Qz33f Qz312 Qzf Qz15 Qz13c7 Qz1e2 Qzc7 Qz255 Qzaf Qz332 Qzf09 Qzeff.

Open Scope N_scope.

Local Abbreviation child_body := (function_body guestFn_start_child).
Local Definition child_start_edges :=
[declaration_tail]++List.repeat seq_second 6++[binding_tail]++List.repeat seq_second 8.

Local Example child_start_route_checked:
unique_route child_start_edges child_start_tail_mark child_body Qz2d4.start_frame_call /\
spine_check child_start_edges child_start_tail_mark frame_start_mark child_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Definition child_preparation := before_mark frame_start_mark after_open.
Local Definition child_prep_callee(f:funname):=bool_decide(f=strlit "state_snapshot").

Local Definition order_keys:=List.map strlit["cur_cont";"frame_mem_ptr";"scratch_ptr"].

Local Example child_prep_keeps_order_keys:
List.forallb (fun k=>List.forallb(entry_ok k child_prep_callee)(functions guestAst) &&
keeps_key k child_prep_callee child_preparation) order_keys=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate guest_table.

Local Lemma child_setup_globals {F}(en caller:state 64 F):
code en=guest_table ->resume_path caller after_open en ->
forall key,List.In key order_keys ->FLOOKUP(globals caller)key=FLOOKUP(globals en)key.
Proof.
intros Code Path key Member.
destruct(before_mark_state _ _ _ _ _ Path)as(finish & Run & Same).
pose proof(proj1(List.forallb_forall _ _)child_prep_keeps_order_keys key Member)as C.
apply andb_true_iff in C as(Table & Kept).
rewrite <-(f_equal snd Same:globals finish=globals caller).
exact(run_keeps_key key child_prep_callee Table (child_preparation,en)Code Kept _ _ Run).
Qed.

Local Lemma reached_child_start_record_order {F}(start caller:state 64 F):
code start=guest_table ->
reached Qz15.entry_call start Qz2d4.start_frame_call caller ->
ordered_record_globals(globals caller).
Proof.
intros Code At.
destruct child_start_route_checked as(Route & Stops).
destruct(recover_route _ _ _ _ _ _ Route Code At)as(en & Origin & Follow).
pose proof(path_code _ _ Code _ _ Origin)as Ce.
pose proof(lexical_prefix _ _ _ _ _ _ _ Route Stops Ce Follow)as Path.
change(resume_path caller (Dec(strlit "csnap")One(Const(n2w 0))
(Seq child_prelude child_after_prelude))en)in Path.
pose proof(word_path_decl frame_start_mark frame_start_leaf caller en (strlit "csnap")One(Const(n2w 0))
(Seq child_prelude child_after_prelude)(n2w 0)eq_refl eq_refl Path)as Enter.
destruct(follow_sequence frame_start_mark frame_start_leaf caller _ child_prelude child_after_prelude
eq_refl Enter)as(checked & Prefix & Rest).
destruct(follow_sequence frame_start_mark frame_start_leaf caller checked child_depth_check _
eq_refl Rest)as(guarded & Guard & Tail).
pose proof(skip_resume_path caller guarded _ Tail)as Before.
destruct(follow_sequence frame_start_mark frame_start_leaf caller guarded open_child_call after_open
eq_refl Before)as(setup & Open & After).
assert(Cguard:code guarded=guest_table).
{ rewrite(evaluate_code_invariant _ _ _ _ Guard),(evaluate_code_invariant _ _ _ _ Prefix);exact Ce. }
destruct(ordinary_call_exit _ _ guarded setup None Open Logic.I)
as(vs & body & ls & rt & value & out & Args & Lookup & Run & _ & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cguard frame_open_lookup Lookup)as ->.
pose proof(frame_open_record_order (set_locals ls(dec_clock guarded))out value Cguard Run)as(_ & rec & Current & Order).
set(z:=set_locals(locals guarded)out)in *.
assert(Cz:code z=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)Cguard).
pose proof(child_setup_globals z caller Cz After)as K.
exists rec;split.
- rewrite K;[exact Current|left;reflexivity].
- destruct Order as(fp & sp & Fp & Sp & Le).
exists fp,sp;split;[rewrite K;[exact Fp|right;left;reflexivity]|split].
+ rewrite K;[exact Sp|right;right;left;reflexivity].
+ exact Le.
Qed.







Local Transparent guest_table.
End Qz2dbc.

Module Qz2dbd.
Import Qz1b01.
Import Qz30f Qz2ef.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1b47 Qz1b4d Qz13c3 Qz1b4a Qz375 Qz15 Qz1dd Qz1d0 Qz1029 Qz174f Qz342 Qzda0 Qz257 Qz1e3 Qz1265 Qz1e Qzd Qzf Qz136.
Open Scope N_scope.
Local Abbreviation emitter:=(function_body guestFn_emit_transfer_log).

Import Qz1b57 Qz754 Qz1b77 Qz1073 Qz505 Qz163 Qza1 Qz1252 Qzb0 Qza0 Qzc7 Qz2c1 Qz1c4 Qz6f Qzeb Qz1978 Qzd9f Qz13c3 Qz1b78 Qz248 Qz5d7 Qz5d5 Qz30a Qz306 Qz5d8 Qz12de Qz633 Qz432 Qz1b43 Qz1b79.
Local Definition tail_test(p:prog 64):=match p with Seq(Call _ f _) _=>bool_decide(f=strlit "log_append")|_=>false end.
Local Definition log_args:list(exp 64):=[Var Global(strlit "ev");Var Local(strlit "log")].
Local Definition log_site:prog 64:=Call(Some(None,None))(strlit "log_append")log_args.
Local Definition payload:=match emitter with DecCall _ _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.
Local Definition test:=match emitter with DecCall _ _ _ _ (Seq p _)=>p|_=>panLang.Skip end.
Local Example tail_checked:returned_tail tail_test payload=Some(Seq log_site(panLang.Return(Const(n2w 0)))).
Proof. reflexivity. Qed.
Local Opaque evaluate guest_table.
Lemma emitter_return_append {F}(en t:state 64 F)rv:
mapped en ->evaluate(emitter,en)=(Some(panSem.Return rv),t) ->
memory t=memory en \/exists x body ls rt v z,reached emitter en log_site x /\
Qz1d0.entry_call x(strlit "log_append")log_args body ls rt /\
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) /\memory t=memory z.
Proof.
intros M Run.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ (reached_root emitter en) Run)
as(vs & b & ls & sh & w & z & last & Args & Look & _ & Reader & At & Tail & ->).
change(evaluate(Seq test payload,set_var(strlit "z")w(set_locals(locals en)z))=(Some(panSem.Return rv),last))in Tail.
change(lookup_code(code en)(strlit "u256_is_zero")vs=Some(b,(ls,sh)))in Look;rewrite(proj1 M)in Look.
pose proof(@arithmetic_functions_sound F 2 (strlit "u256_is_zero")eq_refl vs b ls sh Look (set_locals ls(dec_clock en)) z _ (proj1 M) Reader)as Read.
destruct(seq_some _ _ _ _ _ Tail)as[Zero|(u & Gate & Rest)].
- left;unfold test in Zero;cbn[function_body guestFn_emit_transfer_log body]in Zero.
rewrite evaluate_eqn in Zero;cbn[evaluate_body]in Zero.
lazymatch type of Zero with context[match eval ?s ?e with _=>_ end]=>destruct(eval s e)as[[[k]| |]|]eqn:Cond in Zero end;try discriminate Zero.
destruct(negb _)in Zero;rewrite evaluate_eqn in Zero;cbn[evaluate_body eval]in Zero;injection Zero as <- <- || discriminate Zero.
exact(f_equal(fun o=>fst o) Read).
- right;pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Gate))as Ru.
destruct(returned_tail_with_frame _ _ _ tail_checked _ en u last rv Ru Rest)as(x & fin & Rx & Split & Back).
destruct(returning_sequence log_site _ _ _ _ eq_refl Split)as(done_ & Call & End);apply return_zero_state in End;subst fin.
destruct(source_work_total statement_steps log_site x)as(cost & Work).
destruct(discard_returned_grade _ _ _ _ _ Call Work)as(lvs & lb & ll & lr & v & z' & _ & A & L & B & _ & -> & _).
assert(Tick:clock x<>0).
{ intro C;unfold log_site in Call;rewrite evaluate_eqn in Call;cbn[evaluate_body]in Call;rewrite A,L,C in Call;discriminate. }
exists x,lb,ll,lr,v,z';split;[exact(reached_child _ _ _ _ _ _ Rx(seq_left_run _ _ _))|].
split;[exists lvs;auto|split;[exact B|exact(f_equal memory Back)]].
Qed.

Import Qz96 Qz12c Qzb Qz1a0 Qz9b Qz37d.
Local Example heap_checks:forallb(excluded_entry append_arena_observer writer_family)(functions guestAst)=true /\
check_marks [] emitter=true /\writes_other_heap emitter=true /\excludes_site mem_init_mark after_memory_init emitter=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example ev_check:keeps_key(strlit "ev")leaves_active emitter=true.
Proof. vm_compute;reflexivity. Qed.
Local Example append_decl:FLOOKUP guest_table(strlit "log_append")=
Some([(strlit "e",One);(strlit "log",One)],(function_body guestFn_log_append,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem initialized_transfer_log_vector input ctxt s0 k en t parent cursor hp rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz15.entry_call start emitter en ->frame_record parent ->active_child en parent ->
heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->fresh_logs_above en parent cursor ->scratchStart<=w2n cursor ->
evaluate(emitter,en)=(Some(panSem.Return rv),t) ->scratch_log_vector_from t parent (w2n cursor+1).
Proof.
intros D start M Enter Fr Ev H Hi Fresh Lower Run.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(emitter_return_append en t rv Me Run)as[Same|(x & b & ls & rt & v & z & At & E & Ex & Same)].
- exact(scratch_vector_same en t parent _ Same (fresh_scratch_log_vector en parent cursor Lower Fresh)).
- pose proof(path_code _ _ (proj1 Me) _ _ At)as Cx.
destruct(emitter_append_live input ctxt s0 k en x log_site log_args parent cursor D (proj1 M) Enter Fr Fresh Lower At (conj eq_refl eq_refl))
as(l & data & Lo & Bounds & End & Field & Data & Count & Cap).
destruct(heap_checks)as(Table & Marks & Pure & NoInit).
assert(NoReset:forall q y args,reached emitter en q y ->calls_here q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) _ _ _ _ (proj1 Me) NoInit Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
destruct(runtime_heap_floor emitter en (w2n hp)(proj1 Me) NoReset append_arena_observer Table Marks Pure
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi))) log_site x At eq_refl)as(h & Ptr & Bound).
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 Me) ev_check At)) Ev)as Owner.
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E append_decl eq_refl eq_refl)as(w & -> & Read & Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as <-.
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E append_decl eq_refl eq_refl)as(entry & _ & _ & Log).
destruct(append_spare_scratch_vector (set_locals ls(dec_clock x)) z parent l data 0 4 h entry v
(path_mapped _ _ _ _ Me At) Fr Ptr (proj2 Bound) Field (conj Data(conj Count Cap)) ltac:(lia) ltac:(lia) Bounds End Name Log Ex)
as(_ & Scratch).
apply(scratch_vector_same z t parent _ Same);exact(scratch_vector_weaken z parent (w2n data) (w2n cursor+1) ltac:(lia) Scratch).
Qed.
End Qz2dbd.

Module Qz2dbe.
Import Qz257.
Import Qz12dc Qzc4 Qza0 Qz1e2 Qz312 Qz9b Qz136 Qz2c1.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qza14 Qz9eb Qz377 Qz45f Qz1904 Qz18fe Qz18d5 Qz18bb Qzd Qz15 Qz1e Qz1d0 Qz1dd Qz2ef Qz1a0 Qz1839 Qz819 Qzd77 Qzd80 Qzd7d.
Open Scope N_scope.

Import SourceSemantics.
Import Qz18ea Qz18e8 Qz9cc Qz7ca Qz1847 Qz45e Qzf20 Qza2a Qz9f8 Qzd22 Qzd2e Qz1e3 Qz30f Qz487 Qzb Qz9b Qzd7f.
Import panProps.

Import Qz18e7 Qz26 Qz18d2.
Import finite_map.
Import string.
Import mlstring.
Import Qz18c8 Qz2d97 Qz81c Qz18c4 Qz34d Qzdfe.
Import panLang.
Import Qz78f Qz18fd Qz785 Qz18eb Qz18d7 Qza1 Qz1bd Qz489.
Local Abbreviation getter:=(function_body guestFn_get_account).
Import Qz2d98 Qz18fe.
Import Qz2d99 Qz2db6 Qz2cb2 Qz2da2 Qz1ede Qz190b Qz1ed3 Qz190f Qzd6c Qza01 Qz12c Qz1a7b Qze0e Qzf.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Import Qzd78 Qz118d Qze0d Qz17aa Qz2db7 Qz2db9 Qz2db8 Qz190a Qz1b78 Qz13c3 Qz1b4a Qz1d00 Qz1cfd Qz1ee3 Qz959 Qz9c Qz483 Qz18c0 Qz2d8c Qz136 Qz375 Qz37b Qz2c4 Qz96 Qz2d0 Qz1a0 Qz36b Qz1929 Qz95a Qzd9f Qz1b4d.
Import Qz1c13 Qz1c5e Qz2daa Qz2dba Qz2dbc Qz788 Qz13c4 Qz869 Qz13c7.
Import Parameters.
Import Qz1b57 Qz2dbd.
Local Abbreviation emitter:=(function_body guestFn_emit_transfer_log).
Local Abbreviation startup:=(function_body guestFn_frame_start).
Local Opaque guest_table evaluate guestAst.
Local Example emitter_decl: FLOOKUP guest_table(strlit "emit_transfer_log")=
Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(emitter,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example transfer_quiet:evm_quiet_fn(strlit "move_ether")=true /\evm_quiet_fn(strlit "emit_transfer_log")=true.
Proof. vm_compute;split;reflexivity. Qed.

Import Qz2004 Qz17b6 Qz1c63.

Theorem creation_start_from_transfer_inputs input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word64->Prop) s child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower startup s msg packet ->reached Qz15.entry_call start startup s ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a /\w2n a+8<=w2n packet) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
(exists dst,gas_cell s msg 32=Word dst /\owned_query 20 owns dst) ->
active_child s child ->frame_record child ->gas_cell s child 112=Word msg ->
(forall a,watch a ->~(w2n log<=w2n a<w2n log+journal_bytes)) ->
creation_journal_bounds bs tx log bo arr floor ->
(forall en,reached startup s move en ->creation_journal_names en log) ->
(exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n(rec+n2w 103)%w /\w2n rec+104<=w2n child /\fresh_logs_above s child(rec+n2w 103)%w) ->
commit_rows s tx fence ->message_sender_region s bs tx msg fence first ->
creation_start_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns (fun w=>watch w \/w2n child<=w2n w) s lower.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Room Range Sub Covered (dst & Target & QD) Active Fr Link Away Geo Journal (rec & Cur & Low & Gap & FreshS) RowsStart (from & extra & FromS & FromQuery & GroupS)
p To Frame CutP RegP site f args x body ls rt r z Pick Here Visit Enter Run Flow Cut Reg.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root To)as Rp;pose proof(path_mapped _ _ _ _ M Rp)as Mp.
assert(Ap:active_child p child)by(change(active_child(state_frame p)child);now rewrite Frame).
assert(LinkP:gas_cell p child 112=Word msg)by(exact(eq_trans(f_equal(fun z=>gas_cell z child 112)Frame)Link)).
assert(Dp:memaddrs p(child+n2w 112)%w)by(exact(scalar_frame_access p child 112 Mp Fr ltac:(lia) eq_refl)).
set(decl:=Dec(strlit "msg")One(gas_load(strlit "ev")112)(Seq prologue_prefix prologue_dispatch):prog 64).
assert(Decl:reached prologue p decl p).
{ change(reached(Seq panLang.Skip decl)p decl p);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue p (Seq prologue_prefix prologue_dispatch)(prologue_entry p msg)).
{ eapply reached_child;[exact Decl|apply dec_run;[exact(prologue_loads_message p child msg Ap Dp LinkP)|reflexivity]]. }
assert(Pre:reached prologue p prologue_prefix(prologue_entry p msg))by(eapply reached_child;[exact Both|constructor]).
set(wide:=fun b len=>owns b len \/extra b len).
assert(Extra:runtime_tables_owning p bs tx msg fence first extra)by exact(runtime_tables_frame s p bs tx msg fence first extra Frame GroupS).
pose proof(combine_runtime_regions p bs tx msg fence first owns extra (proj1 RegP) Extra)as Group.
assert(QF:owned_query 20 wide from).
{ destruct FromQuery as(Fit & Words);split;[exact Fit|intros a W;destruct(Words a W)as(b & len & R & Cell);exists b,len;exact(conj(or_intror R)Cell)]. }
assert(From:gas_cell p msg 16=Word from)by(exact(eq_trans(f_equal(fun z=>gas_cell z msg 16)Frame)FromS)).
assert(Order:forall a:word64,w2n(rec+n2w 103)%w<w2n a ->scratch_order(w2n a)(globals p)).
{ intros a Later;rewrite(f_equal (@globals _ _) Frame:globals p=globals s).
destruct(frame_start_caller_tail start s(proj1 M)Root)as(caller & Same & Path).
assert(Ordered:ordered_record_globals(globals s)).
{ change(ordered_record_globals(globals(state_frame s)));rewrite Same;destruct Path as[R|Ch].
- exact(timed_prepared_scratch_cap start caller(proj1 M)R).
- exact(Qz2dbc.reached_child_start_record_order start caller(proj1 M)Ch). }
destruct Ordered as(ptr & Name & fp & sp & Fp & Sp & RangeO);rewrite Cur in Name;injection Name as <-.
rewrite frame_slot_offset in Later by(pose proof(w2n_lt child);lia).
exists fp,sp;repeat split;try assumption;lia. }
assert(Move:forall site args x body ls rt r z,calls_here site(strlit "move_ether")args ->
reached prologue p site x ->Qz1d0.entry_call x(strlit "move_ether")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->lower<=clock z ->
registered_heap z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
(forall w,w2n(rec+n2w 103)%w<w2n w ->memory z w=memory x w) /\forall w,watch w ->memory z w=memory x w).
{ clear site f args x body ls rt r z Pick Here Visit Enter Run Flow Cut Reg.
intros site args x body ls rt r z Here Caller Enter Run Flow Cut.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Caller Here Enter)as At.
pose proof(reached_trans _ _ _ _ _ _ To At)as Nested.
pose proof(path_code _ _ (proj1 Mp) _ _ Caller)as Cx.
set(en:=set_locals ls(dec_clock x)).
assert(Rows:commit_rows p tx fence)by(change(commit_rows(state_frame p)tx fence);now rewrite Frame).
assert(Dst:gas_cell p msg 32=Word dst)by(exact(eq_trans(f_equal(fun z=>gas_cell z msg 32)Frame)Target)).
destruct(returning_transfer_fields p x site args body ls rt child msg from dst Mp Caller Here Ap Dp LinkP From Dst Enter)as(-> & Sender & Recipient).
destruct(quiet_call_finishes_as_return x z _ _ _ _ _ r Cx (proj1 transfer_quiet) Enter Run Flow)as(value & ->).
assert(O:wrapper_packet_origin start lower move en msg packet).
{ destruct Origin as(o & ls0 & rt0 & V & E & Ex & Cl & N & Hp & Earlier);exists o,ls0,rt0.
exact(conj V(conj E(conj Ex(conj Cl(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Nested))))))). }
pose proof(Journal en Nested)as J.
pose proof Group as(h & old & fresh & warm & Ptr & Al & Max & _).
pose proof(prologue_move_memory p x site args (proj1 Mp) Caller Here)as Data.
pose proof(f_equal snd Data:globals en=globals p)as G.
assert(F:table_heap_frame p en h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite G|exact Al|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|
exact(eq_trans(proj2(path_mapped _ _ _ _ Mp At))(eq_sym(proj2 Mp)))|exact(reached_byte_order _ _ _ _ At)|].
intros a _;exact(f_equal(fun m=>m a)(f_equal fst Data:memory en=memory p)). }
assert(Full:registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet)).
{ refine(registered_table_heap_frame p en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Mp (conj Group(proj2 RegP))
(or_introl(Sub _ _ (or_intror(conj eq_refl eq_refl)))) Room F _ _);now rewrite G. }
assert(Protect:wide(n2w 88)(w2n bs+80-88))by(left;apply Sub;left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
pose proof(commit_rows_heap_frame p en bs tx msg fence first wide h h Group Protect F Rows)as RowsEn.
assert(Down:forall st:state 64 HostMemory.HostMemory,
registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) ->
registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ intros st(Gr & Cat);split;[exact(runtime_table_restriction st bs tx msg fence first wide owns (fun b len O=>or_introl O) Gr)|exact Cat]. }
set(high:=fun w:word64=>w2n(rec+n2w 103)%w<w2n w).
enough(B:registered_heap z bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\
(commit_rows z tx fence /\forall w,high w ->memory z w=memory en w) /\forall a,watch a ->memory z a=memory en a)
by(destruct B as(Rz & (_ & Hi) & Wa);exact(conj(Down z Rz)(conj Hi Wa))).
refine(initialized_regular_transfer_cells input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide watch high en z value from dst D U P Nib Sponge Bl Arr Floor O (reached_trans _ _ _ _ _ _ Root Nested) Room Range
(fun b len B=>or_introl(Sub b len B)) _ Sender Recipient QF _ Away J Geo ltac:(unfold high;intros;lia) _ RowsEn Full Run Cut).
+ intros a W;destruct(Covered a W)as(b & len & R & Fit);exists b,len;exact(conj(or_introl R)Fit).
+ destruct QD as(Fit & Words);split;[exact Fit|intros a W;destruct(Words a W)as(b & len & R & Cell);exists b,len;exact(conj(or_introl R)Cell)].
+ intros u v val key Read Ou Addr Operand Ru Body Time a Later.
exact(creation_transfer_read_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide p u v val key a D U P Nib Sponge Bl Arr Floor Ou Rp
(reached_trans _ _ _ _ _ _ At Read)(Order a Later) ltac:(unfold high in Later;lia) Body Time Room (fun b len B=>or_introl(Sub b len B)) Addr Operand Ru). }
pose proof(reached_trans _ _ _ _ _ _ Pre Visit)as Caller;pose proof(entry_reached _ _ _ _ _ _ _ _ _ Caller Here Enter)as At.
pose proof(reached_trans _ _ _ _ _ _ To At)as Nested.
pose proof(path_code _ _ (proj1 Mp) _ _ Caller)as Cx.
set(en:=set_locals ls(dec_clock x)).
assert(Re:registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ exact(registered_message_frame x en bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns eq_refl Reg). }
unfold creation_transfer_call in Pick;apply orb_true_iff in Pick as[Transfer|Emit].
- apply bool_decide_spec in Transfer;subst f;destruct(Move site args x body ls rt r z Here Caller Enter Run Flow Cut)as(Rz & Above & W);split.
+ split;[exact Rz|intros w [Old|High];[exact(W w Old)|apply Above;rewrite frame_slot_offset by(pose proof(w2n_lt child);lia);lia]].
+ intros owner actual A Name;rewrite (f_equal (@globals _ _) Frame:globals p=globals s),Cur in Name;injection Name as <-.
replace (w2n rec+104) with (w2n(rec+n2w 103)%w+1) by(rewrite frame_slot_offset by(pose proof(w2n_lt child);lia);lia).
unfold active_child in Ap,A;rewrite Ap in A;injection A as <-.
apply(fresh_scratch_log_vector z child (rec+n2w 103)%w Low).
apply(fresh_log_fields_memory_frame p z child (rec+n2w 103)%w Fr).
* change(fresh_logs_above(state_frame p)child(rec+n2w 103)%w);now rewrite Frame.
* intros w Later;rewrite(Above w Later);exact(f_equal(fun m=>m w)(f_equal fst(prologue_move_memory p x site args (proj1 Mp) Caller Here))).
- apply bool_decide_spec in Emit;subst f.
destruct(quiet_call_finishes_as_return x z _ _ _ _ _ r Cx (proj2 transfer_quiet) Enter Run Flow)as(value & ->).
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ Cx emitter_decl L)as ->.
set(floorA:=(rec+n2w 103)%w).
assert(Fresh:fresh_logs_above p child floorA)by(change(fresh_logs_above(state_frame p)child floorA);now rewrite Frame).
assert(AtEmitter:forall q u actual,reached prologue p q u ->calls_here q(strlit "emit_transfer_log")actual ->
fresh_logs_above u child floorA).
{ intros q u actual Path H;apply(fresh_log_fields_memory_frame p u child floorA Fr Fresh);intros w Later.
refine(returning_prologue_prefix_cell input ctxt s0 k p u q w lower D Rp CutP _ Path(ex_intro _ actual H)).
intros site0 st moveArgs b ls0 sh o t Path0 H0 E Ex Good Time;exact(proj1(proj2(Move site0 moveArgs st b ls0 sh o t H0 Path0 E Ex Good Time))w Later). }
pose proof(initialized_emitter_log input ctxt s0 k p en z child floorA bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet _ watch value D Rp At Ap Fr (AtEmitter site x args Caller Here) Low Re (Sub _ _ (or_intror(conj eq_refl eq_refl))) Room (fun a W=>proj2(Range a W)) Run)as(Rz & W).
split.
+ split;[exact Rz|intros w [Old|High];[exact(W w Old)|]].
exact(creation_emitter_record input ctxt s0 k p site x args _ ls rt child floorA w D (proj1 M) Rp Ap Fr Low High AtEmitter Caller Here Enter _ z Run Logic.I).
+ intros owner actual A Name;rewrite (f_equal (@globals _ _) Frame:globals p=globals s),Cur in Name;injection Name as <-.
replace (w2n rec+104) with (w2n(rec+n2w 103)%w+1) by(rewrite frame_slot_offset by(pose proof(w2n_lt child);lia);lia).
unfold active_child in Ap,A;rewrite Ap in A;injection A as <-.
destruct(proj1 Re)as(h & os & fs & warm & Ptr & _ & Max & _).
refine(initialized_transfer_log_vector input ctxt s0 k en z child floorA h value D M
(reached_trans _ _ _ _ _ _ Rp At) Fr _ Ptr Max (AtEmitter site x args Caller Here) Low Run).
exact(eq_trans(proj2(reached_keeps_key _ _ (proj1 Qzda0.closed_active_frame) _ _ _ _ (proj1 Mp)
(proj1 Qzda0.prologue_keeps_active) At)) Ap).
Qed.
End Qz2dbe.

Module Qz2dbf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Qzdff Qzf20 Qz1773 Qz18cb Qz18cd Qza12 Qz819 Qzdfe Qz1a0 Qzc42 Qzc45 Qz1770 Qz14d4 Qz1509 Qz14fd Qz14fe Qz176f Qzd8d Qz2ef Qz96 Qz1e Qz15 Qzb Qzd81 Qzd7b Qz1bd Qz9b Qza0c Qz1569 Qz1507 Qz13fc Qz12c Qzf0f Qzd80 Qz84b Qzd78 Qz89e Qzd75 Qz84d Qz848 Qz847 Qz3c6 Qz1566 Qz14ff.
Open Scope N_scope.

Theorem runtime_message_field_frame {F}(s t:state 64 F)bs tx msg fence first owns hp top offset:
offset<=168 ->offset<>152 ->offset<>160 ->
runtime_tables_owning s bs tx msg fence first owns ->owns fence (w2n first-w2n fence) ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
(forall k,k=strlit "bs" \/k=strlit "ts" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w offset)%w ->memory t a=memory s a) ->
runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros OffBound NotAA NotAK Tables Region H Stop Al Span G Dom Byte Keep.
destruct Tables as(h & old & fresh & ws0 & Ptr & A & Max & Bl & Tr & Fence & Msg & Top & Bs & Ts & Block & Tx & Warm & Gr & ND & Fits).
unfold heap_ptr_at in Ptr;unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
assert(Off:w2n(msg+n2w offset)%w=w2n msg+offset)by(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Away:forall b k a,segment_apart b k msg 176 ->contained_word b k a ->a<>(msg+n2w offset)%w).
{ intros b k a S [L U] E;apply(f_equal w2n)in E;rewrite Off in E;destruct S;lia. }
assert(RowWords:forall r,List.In r((old++fresh)++ws0) ->forall b n a,instance_segments r b n ->contained_word b n a ->memory t a=memory s a).
{ intros r I b k a Seg C;destruct(proj1 Gr r I)as((Base & W & Wide & Live) & Avoid).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b k Seg)as(Low & Len & Hi).
specialize(Avoid _ _ _ _ Region Seg);apply Keep;[destruct C;lia|apply(Away b k a);[destruct Avoid;unfold segment_apart;lia|exact C]]. }
assert(Before:forall a,w2n a+8<=w2n msg ->memory t a=memory s a).
{ intros a End;apply Keep;[lia|intros E;apply(f_equal w2n)in E;lia]. }
assert(Bt:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Before;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tt:List.Forall2(represents_block_row t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Before;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Wt:List.Forall2(represents_block_row t msg)message_access_rows ws0).
{ assert(Move:forall row item,List.In row message_access_rows ->represents_block_row s msg row item ->represents_block_row t msg row item).
{ intros row item [<-|[<-|[]]] ((D & Word) & Len & Str);split;try exact(conj Len Str);split;try(now rewrite Dom);unfold gas_cell;rewrite Keep;try exact Word.
all:cbn[record_offset];try(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia);intros E;apply(f_equal w2n)in E;rewrite Off,frame_slot_offset in E by(pose proof(w2n_lt hp);lia);lia. }
clear -Warm Move;induction Warm as[|row item more tail R Rs IH];[constructor|constructor;[apply Move;[now left|exact R]|apply IH;intros;apply Move;[now right|assumption]]]. }
assert(Gt:reusable_instance_group t top owns((old++fresh)++ws0)).
{ apply(runtime_group_data_frame s t hp top _ _ Gr (proj1 Span) Dom Byte);intros r b k a I;exact(RowWords r I b k a). }
exists top,old,fresh,ws0;do 15(split;[shelve|]);intros b k O;specialize(Fits b k O);lia.
Unshelve. all:try assumption;try lia;rewrite G by tauto;assumption.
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
Import Ast.
Import Qzf Qzd Qz1e Qzb Qz136 Qz96 Qz12c Qzd9e Qz9f4 Qzd9f Qzf50 Qz1e2 Qzc4 Qz9d Qz9c Qz3c6 Qz2c1 Qzc7 Qz9f6 Qz1d0 Qz1dd Qz7f7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qzf52 Qzeb2 Qzd8c Qz9b Qz1a0 Qz2ef Qze7e Qz258 Qz362.
Import Qz159f Qz15a1 Qz196e Qze16 Qz3ba Qze91 Qzf53 Qzf51 ProtectedGlobal Qz257 Qz2dbf Qz18bb Qz176e Qz7ca Qz15 Qz1e3 Qza0 Qzdfe.
Lemma cleanup_reservoir_word {F}(s t:state 64 F)child msg bank err rv a:
mapped s ->frame_record child ->active_child s child ->has_word s(strlit "msg")msg ->has_word s(strlit "prep_reservoir")bank ->has_word s(strlit "perr")err ->
w2n a<scratchStart ->(a=(msg+n2w 48)%w ->memory s a=Word bank) ->evaluate(cleanup_stores,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros M Fr Ev Msg Bank Err Low Same Run.
change(evaluate(Seq(Store(increment(strlit "msg")(n2w 48))(Var Local(strlit "prep_reservoir")))
(Seq(Store(gas_addr(strlit "ev")200)(Const(n2w 0)))(Seq refill_call(Seq halt_call restore_parent))),s)=
(Some(panSem.Return rv),t))in Run.
lazymatch type of Run with evaluate(Seq ?a ?b,?st)=_=>destruct(returning_sequence a b st t rv eq_refl Run)as(u & First & Next)end.
lazymatch type of Next with evaluate(Seq ?a ?b,?st)=_=>destruct(returning_sequence a b st t rv eq_refl Next)as(y & Second & Rest)end.
lazymatch type of Rest with evaluate(Seq ?a ?b,?st)=_=>destruct(returning_sequence a b st t rv eq_refl Rest)as(z & Refill & End)end.
lazymatch type of End with evaluate(Seq ?a ?b,?st)=_=>destruct(returning_sequence a b st t rv eq_refl End)as(last & Halt & Restore)end.
destruct(store_keeps_bindings _ _ _ _ First)as(Lu & Gu),(store_keeps_bindings _ _ _ _ Second)as(Ly & Gy).
assert(Eu:active_child u child)by(unfold active_child;rewrite Gu;exact Ev).
assert(Ey:active_child y child)by(unfold active_child;rewrite Gy;exact Eu).
destruct(stored_word _ _ _ _ _ _ (increment_eval s _ msg (n2w 48) Msg) (Bank:eval s(Var Local(strlit "prep_reservoir"))=Some(ValWord bank)) First)as(_ & Written & Wu).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval u _ child 200 Eu) (eq_refl:eval u(Const(n2w 0))=Some(ValWord(n2w 0))) Second)as(_ & _ & Wy).
pose proof(mapped_preserved _ _ _ _ First M)as Mu;pose proof(mapped_preserved _ _ _ _ Second Mu)as My.
destruct(refill_call_heap_word y z child a My Fr Ey Low Refill)as(Lz & Ez & Wz).
assert(Er:has_word z(strlit "perr")err)by(unfold has_word;rewrite Lz,Ly,Lu;exact Err).
pose proof(halt_call_heap_word z last child err a (mapped_preserved _ _ _ _ Refill My) Fr Ez Er Low Halt)as H.
rewrite(checked_normal_effect_body restore_parent last a (proj1(mapped_preserved _ _ _ _ Halt(mapped_preserved _ _ _ _ Refill My)))
(fun _=>false)(fun _ _=>false)(fun _=>false) ltac:(intros f vs b ls rt Bad;discriminate Bad)
ltac:(intros p Bad;discriminate Bad) ltac:(intros x e Bad;discriminate Bad) restore_parent eq_refl _ _ _ (reached_root _ _) Restore Logic.I).
rewrite H,Wz,Wy by(apply(heap_away_child child a Fr Low);lia).
destruct(classic(a=(msg+n2w 48)%w))as[->|Diff];[rewrite Written;now rewrite Same|apply Wu;exact Diff].
Qed.

Theorem matched_reservoir_handler {F}(start h t:state 64 F) lower child msg bank rv:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start(lower+1) ->
saved_pair_words Qz15.entry_call start(lower+1) ->
reached Qz15.entry_call start prep_handler h ->lower<=clock h ->
frame_record child ->active_child h child ->has_word h(strlit "msg")msg ->snapshot_matches h ->
has_word h(strlit "prep_reservoir")bank ->gas_cell h msg 48=Word bank ->
evaluate(prep_handler,h)=(Some(panSem.Return rv),t) ->
(forall k,List.In k registered_handler_keys ->FLOOKUP(globals t)k=FLOOKUP(globals h)k) /\
forall a,w2n a<scratchStart ->memory t a=memory h a.
Proof.
intros M B U P At Time Fr Ev Msg Snap Bank Cell Run.
split;[exact(proj1(matched_handler_footprint start h t lower child msg rv registered_handler_keys registered_handler_keys_checked M B U P At Time Fr Ev Msg Snap Run))|].
pose proof(path_mapped _ _ _ _ M At)as Mh.
destruct(returning_handler_error_word h t _ Run)as(err & Err).
destruct(returning_handler_cleanup h t _ Run)as(Site & End);rewrite(proj2 cleanup_order)in End.
destruct(returning_sequence journal_call cleanup_stores h t _ eq_refl End)as(u & Call & Rest).
destruct(unchanged_journal_call h u (proj1 Mh) Snap Call)as(Frame & Names).
pose proof(f_equal (@memory _ _) Frame:memory u=memory h)as Mem.
intros a Low;rewrite <-Mem;apply(cleanup_reservoir_word u t child msg bank err rv a (mapped_preserved _ _ _ _ Call Mh) Fr).
- change(active_child(state_frame u)child);now rewrite Frame.
- unfold has_word;now rewrite Names.
- unfold has_word;now rewrite Names.
- unfold has_word;now rewrite Names.
- exact Low.
- intros ->;now rewrite Mem.
- exact Rest.
Qed.

Import Qzf20 Qzd80 Qz13fc.
Theorem registered_reservoir_handler {F}(start h t:state 64 F) lower child msg bank rv bs pl rows n bo arr tx log buf ws dir floor fence first owns packet bytes:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start(lower+1) ->
saved_pair_words Qz15.entry_call start(lower+1) ->
reached Qz15.entry_call start prep_handler h ->lower<=clock h ->
frame_record child ->active_child h child ->has_word h(strlit "msg")msg ->snapshot_matches h ->
has_word h(strlit "prep_reservoir")bank ->gas_cell h msg 48=Word bank ->
evaluate(prep_handler,h)=(Some(panSem.Return rv),t) ->
owns packet bytes ->w2n msg+176<=w2n packet ->
registered_heap h bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
registered_heap t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
forall a,w2n a+8<=w2n packet ->memory t a=memory h a.
Proof.
intros M B U P At Time Fr Ev Msg Snap Bank Cell Run O Room Reg.
destruct(matched_reservoir_handler start h t lower child msg bank rv M B U P At Time Fr Ev Msg Snap Bank Cell Run)as(Keys & Words).
pose proof(proj1 Reg)as(hp & os & fs & ws0 & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(Fits _ _ O)as Bound.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Heap:table_heap_frame h t hp hp).
{ constructor;[exact Ptr|unfold heap_ptr_at;rewrite Keys by(now left);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros a End;apply Words;change(w2n hp<=scratchStart)in Max;lia. }
split;[apply(registered_table_heap_frame h t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp (path_mapped _ _ _ _ M At) Reg O Room Heap);apply Keys;cbn;tauto|].
intros a End;apply Words;change(w2n hp<=scratchStart)in Max;lia.
Qed.
End Qz2dc0.

Module Qz2dc1.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import Qz15 Qz1d0 Qz1dd Qz1e Qz30f Qzc4 Qz2ef Qzd Qzf Qzc7 Qz959 Qz483 Qz487 Qz9c9.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz987 Qz18dc Qzd12 Qzd13 Qz9a8 Qz34e Qz7ad Qz9ee Qze83 Qz1e3 Qzb Qz1e2 Qz257 ProtectedGlobal Qz258 Qz197.
Import Qz459 Qz33b Qz1d6 Qzd9d Qz348 Qz190 Qz18dd Qz79a Qzde9 Qzde8 Qz9cf Qzcfe Qz794 Qz248 Qz799 Qz8e Qz509 Qz96 Qz9d Qz12c Qz787 Qzde7 Qzd9f.
Import Qz18de.
Import Qz1bd Qza0 Qz13be Qze8f.
Local Example create_arm_exits: never_normal create_arm=true.
Proof. vm_compute;reflexivity. Qed.

Theorem finished_creation_preparation {F} raised root(start en t:state 64 F) child msg ret:
reached root start dispatch_body en ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->leaf_table_slot en child 112 msg ->
gas_cell en msg 24=Word(n2w 0) ->
evaluate(dispatch_body,en)=(preparation_outcome raised ret,t) ->
exists s last,reached root start create_arm s /\has_word s(strlit "msg")msg /\
state_frame s=state_frame en /\state_frame t=state_frame last /\
evaluate(create_arm,s)=(preparation_outcome raised ret,last).
Proof.
intros At Ev (Dom & Link) Zero Run.
rewrite dispatch_reads_message in At,Run.
destruct(finished_decl raised _ _ _ _ _ _ _ Run)as(v & last & Read & Tail & Exit).
rewrite(frame_slot_read en child 112 msg Ev Dom Link)in Read;injection Read as <-.
set(s:=set_var(strlit "msg")(ValWord msg)en)in *.
assert(M:has_word s(strlit "msg")msg)by(unfold s;apply bind_same).
assert(R:reached root start dispatch_tail s).
{ eapply reached_child;[exact At|apply dec_run;[exact(frame_slot_read en child 112 msg Ev Dom Link)|reflexivity]]. }
rewrite recipient_prefix in Tail,R.
assert(One:forall w,eval s route_guard=Some(ValWord w) ->w=n2w 1).
{ intros w G;change(eval s(Cmp Equal message_target_load(panLang.Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval s message_target_load)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(frame_operand_cell s _ 24 v V)as(m & Ptr & T);unfold has_word in Ptr,M;rewrite M in Ptr;injection Ptr as <-.
change(gas_cell en msg 24=Word v)in T;rewrite Zero in T;injection T as <-.
change(Some(ValWord(n2w 1))=Some(ValWord w))in G;now injection G. }
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval s route_guard)as[[[w]| |]|]eqn:G;try (destruct raised;discriminate Tail).
specialize(One w eq_refl);subst w.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Tail.
exists s,last;split.
- eapply reached_child;[eapply reached_child;[exact R|apply seq_left_run]|].
exact(branch_run route_guard create_arm panLang.Skip s (n2w 1) G).
- split;[exact M|split;[reflexivity|split;[subst t;reflexivity|]]].
destruct(evaluate(create_arm,s))as[[res|]z]eqn:E.
+ now inversion Tail.
+ exact(False_rect _(never_normal_sound _ create_arm_exits _ _ E)).
Qed.

Import Qze93 Qz2e9.
Import extra.
Definition after_creation_read:=match create_arm with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Local Example read_binding:create_arm=DecCall(strlit "pre") One(strlit "get_pre_state_account")[recipient_load]after_creation_read.
Proof. reflexivity. Qed.
Local Example pre_lookup:FLOOKUP guest_table(strlit "get_pre_state_account")=Some([(strlit "addr",One)],(function_body guestFn_get_pre_state_account,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque create_arm after_creation_read function_body.
Theorem finished_creation_read {F} raised root(start s t:state 64 F) msg key ret:
reached root start create_arm s ->code s=guest_table ->has_word s(strlit "msg")msg ->
gas_cell s msg 32=Word key ->evaluate(create_arm,s)=(preparation_outcome raised ret,t) ->
exists en fin v post last,reached root start (function_body guestFn_get_pre_state_account) en /\
has_word en(strlit "addr")key /\state_frame en=state_frame s /\
evaluate(function_body guestFn_get_pre_state_account,en)=(Some(panSem.Return v),fin) /\
reached root start after_creation_read post /\state_frame post=state_frame fin /\
evaluate(after_creation_read,post)=(preparation_outcome raised ret,last) /\state_frame t=state_frame last.
Proof.
rewrite read_binding;intros At C M K Run.
destruct(finished_bind_to_frame raised _ _ _ _ _ _ _ _ _ _ C (no_dispatch_nonfee_error (strlit "get_pre_state_account") eq_refl) At Run)
as(vs & b & ls & rt & v & fin & last & Args & Lookup & In & Read & Post & Tail & Exit).
rewrite C in Lookup;destruct(unary_entry_value _ _ _ _ _ _ _ _ pre_lookup Lookup)as(w & -> & Addr & ->).
change(match eval s recipient_load with Some a=>Some [a]|None=>None end=Some[ValWord w])in Args.
destruct(eval s recipient_load)as[a|]eqn:E;[injection Args as ->|discriminate].
destruct(frame_operand_cell s _ 32 w E)as(m & L & Cell).
unfold has_word in M,L;rewrite M in L;injection L as <-;rewrite K in Cell;injection Cell as <-.
do 5 eexists;split;[exact In|split;[exact Addr|split;[reflexivity|split;[exact Read|split;[exact Post|split;[reflexivity|split;[exact Tail|exact Exit]]]]]]].
Qed.
End Qz2dc1.

Module Qz2dc2.
Import Qz12c.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd9f Qz96 Qz136 Qz9b Qzdfe Qz1a0 Qz1d0 Qz1e Qz15 Qzf Qzd Qz256 Qz85e Qz79d Qz18e1.
Import Qz203e Qz2041 Qz1a84 Qz18d7 Qz489 Qza1 Qz505 Qz483 Qz2042 Qz2ef Qz1e3 Qz2da Qz487 Qz4a6 ProtectedGlobal Qz3bb Qz258 Qz12dc.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_create_finish).
Import Qz1a85 Qzb Qz785 Qz30f.
Import extra.
Local Opaque evaluate guest_table.
Import Qz2dc1 Qze8f Qze93.
Import Qz2044.
Section Caught.
Context {F:Type}(P:state 64 F->Prop)(child:word 64).
Hypothesis Fr:frame_record child.
Hypothesis Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,heap_ptr_at x hp /\aligned 3 hp /\w2n hp<=w2n heap_limit.
Hypothesis Transfer:forall x y hp,mapped x ->table_heap_frame x y hp hp ->
FLOOKUP(globals y)(strlit "bal_accounts")=FLOOKUP(globals x)(strlit "bal_accounts") ->
FLOOKUP(globals y)(strlit "bal_idx_accts")=FLOOKUP(globals x)(strlit "bal_idx_accts") ->(forall a,outside_fee_words child a ->memory y a=memory x a) ->P x ->P y.
Let live(x:state 64 F):=P x /\active_child x child.

Definition creation_fee_tail:=match after_creation_read with DecCall _ _ _ _ tail=>tail|_=>panLang.Skip end.
Local Example emptiness_binding:after_creation_read=DecCall(strlit "e") One(strlit "acct_is_empty")[Var Local(strlit "pre")]creation_fee_tail.
Proof. reflexivity. Qed.

Local Example fee_tail_checked:invariant_check(arithmetic_read_only(arithmetic_reader 5)) fee_entry creation_fee_tail=true.
Proof. vm_compute;reflexivity. Qed.
Theorem creation_after_read raised (s t:state 64 F) ret:
mapped s ->live s ->evaluate(after_creation_read,s)=(preparation_outcome raised ret,t) ->P t.
Proof.
rewrite emptiness_binding;intros M (Ps & Ev) E.
destruct(finished_bind_to_frame raised _ _ _ _ _ _ _ _ _ _ (proj1 M)
(no_dispatch_nonfee_error(strlit "acct_is_empty")eq_refl) (reached_root _ _) E)
as(vs & b & ls & rt & v & fin & last & Args & Lookup & In & Read & Post & Tail & Exit).
rewrite(proj1 M)in Lookup.
pose proof(arithmetic_reader_sound 5 (strlit "acct_is_empty") eq_refl _ _ _ _ Lookup (set_locals ls(dec_clock s)) _ _ (proj1 M) Read)as Same.
destruct(evaluate_invariants _ _ _ _ Read)as(D & _ & Bt & _).
assert(Flow:launch_flow(preparation_outcome raised ret))by(destruct raised;[reflexivity|exact I]).
lazymatch type of Tail with evaluate(_,?post)=_=>set(u:=post)in * end.
assert(U:mapped u)by exact(mapped_preserved _ _ _ _ Read M).
assert(L:live u).
{ split;[apply(Move s u M Same D Bt Ps)|unfold active_child;rewrite(f_equal snd Same:globals u=globals s);exact Ev]. }
destruct(placed_fee_phrase_cells P child Fr Move Heap Transfer _ fee_tail_checked u _ last U L Tail Flow)as(Pl & _).
assert(Ml:mapped last)by exact(mapped_preserved _ _ _ _ Tail U).
apply(Move last t Ml);[exact(f_equal (@memory_globals F)Exit)|exact(f_equal (@memaddrs 64 F)Exit)|exact(f_equal (@be 64 F)Exit)|exact Pl].
Qed.

Import Qz1bd Qza0 Qz79a Qz12c Qz3ba.
Local Example pre_read_active:call_global_check(strlit "ev")(enabled(checked_keys(strlit "ev")))(function_body guestFn_get_pre_state_account)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem creation_dispatch_frame raised(s t:state 64 F) msg key ret:
mapped s ->active_child s child ->leaf_table_slot s child 112 msg ->
gas_cell s msg 24=Word(n2w 0) ->gas_cell s msg 32=Word key ->
evaluate(dispatch_body,s)=(preparation_outcome raised ret,t) ->P s ->
(forall en fin v,reached dispatch_body s (function_body guestFn_get_pre_state_account) en ->
has_word en(strlit "addr")key ->evaluate(function_body guestFn_get_pre_state_account,en)=(Some(panSem.Return v),fin) ->P en ->P fin) ->P t.
Proof.
intros M Ev Link Zero Key Run Ps Read.
assert(Frame:forall u v:state 64 F,mapped u ->state_frame v=state_frame u ->P u ->P v).
{ intros u v Mu E;exact(Move u v Mu (f_equal (@memory_globals F)E)(f_equal (@memaddrs 64 F)E)(f_equal (@be 64 F)E)). }
destruct(finished_creation_preparation raised _ _ s t child msg ret (reached_root _ _) Ev Link Zero Run)
as(arm & end1 & To & Name & Fa & Fend & Body).
pose proof(path_mapped _ _ _ _ M To)as Ma.
assert(Ka:gas_cell arm msg 32=Word key)by(exact(eq_trans(f_equal(fun x=>gas_cell x msg 32)Fa)Key)).
destruct(finished_creation_read raised _ _ arm end1 msg key ret To (proj1 Ma) Name Ka Body)
as(en & fin & v & post & last & At & Addr & EnFrame & Ex & Post & Pf & Tail & Last).
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(mapped_preserved _ _ _ _ Ex Me)as Mf.
pose proof(path_mapped _ _ _ _ M Post)as Mp;pose proof(mapped_preserved _ _ _ _ Tail Mp)as Ml.
assert(Active:active_child post child).
{ unfold active_child in *.
etransitivity;[exact(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))Pf)|].
etransitivity;[exact(full_globals_sound _ _ (@checked_keys_sound F _) _ pre_read_active en fin _ (proj1 Me) Ex)|].
exact(eq_trans(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))(eq_trans EnFrame Fa)) Ev). }
assert(Ppost:P post)by(exact(Frame fin post Mf Pf (Read en fin v At Addr Ex (Frame s en M (eq_trans EnFrame Fa)Ps)))).
exact(Frame last t Ml (eq_trans Fend Last)(creation_after_read raised post last ret Mp (conj Ppost Active)Tail)).
Qed.
End Caught.
End Qz2dc2.

Module Qz2dc3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd9f Qz487 Qz1a84 Qz203c Qz2043 Qz2044 Qz2d95 Qz2041 Qz12c Qzb Qz18c4 Qz2d92 Qz18bb Qz18c0 Qzf20 Qz377 Qz45f Qz7ca Qz9eb Qz1e Qz15 Qz34d Qz1a0 Qz1d0 Qz489 Qza1 Qza0 Qz2ef Qz1e3 Qza14 Qz1dd Qz30f Qz12dc Qz2d93 Qzdfe Qz483 Qzd Qzf Qz136 Qz9b.
Open Scope N_scope.

Import Qza14 Qz9eb Qz377 Qz45f Qz1904 Qz18fe Qz18d5 Qz18bb Qzd Qz15 Qz1e Qz1d0 Qz1dd Qz2ef Qz1a0 Qz1839 Qz819 Qzd77 Qzd80 Qzd7d.
Open Scope N_scope.

Import SourceSemantics.
Import Qz18ea Qz18e8 Qz9cc Qz7ca Qz1847 Qz45e Qzf20 Qza2a Qz9f8 Qzd22 Qzd2e Qz1e3 Qz30f Qz487 Qzb Qz9b Qzd7f.
Import panProps.

Import Qz18e7 Qz26 Qz18d2.
Import finite_map.
Import string.
Import mlstring.
Import Qz18c8 Qz2d97 Qz81c Qz18c4 Qz34d Qzdfe.
Import panLang.
Import Qz78f Qz18fd Qz785 Qz18eb Qz18d7 Qza1 Qz1bd Qz489.

Import Qz2d98 Qz18fe.
Local Abbreviation pre_getter:=(function_body guestFn_get_pre_state_account).

Import Qz2da8 Qz788 Qz96 Qz2d99 Qz2dc2 Qz1bd Qze8f Qz79a Qzea3 Qz3ba.
Import Qz2db8 Qz190a Qzd78 Qz13c4 Qz13c3 Qz2044.
Import Qz197c Qzb4.
Local Opaque evaluate guest_table guestAst function_body.
Theorem registered_empty_creation_depth input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word 64->Prop) en mid val key raised fr te cursor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let reg:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower depth_prepare en msg packet ->reached Qz15.entry_call start depth_prepare en ->
evaluate(depth_prepare,en)=(preparation_outcome raised val,mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a /\w2n a+8<=w2n packet) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
frame_record fr ->scratchStart<=w2n cursor<w2n fr ->fresh_logs_above en fr cursor ->scratch_order(w2n cursor)(globals en) ->active_child en fr ->leaf_table_slot en fr 112 msg ->gas_cell en msg 8=Word te ->gas_cell en te 152=Word(n2w 0) ->gas_cell en msg 24=Word(n2w 0) ->gas_cell en msg 32=Word key ->owned_query 20 owns key ->reg en ->commit_rows en tx fence ->
reg mid /\(forall a,watch a ->memory mid a=memory en a) /\gas_cell mid fr 112=Word msg /\commit_rows mid tx fence /\fresh_logs_above mid fr cursor /\forall a,operand_stack_field fr a ->memory mid a=memory en a.
Proof.
intros D start reg U Pa Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Record Span Logs Order Ev Link Env NoAuth Zero Key Query Init Rows.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
pose proof(Sub _ _ (or_intror(conj eq_refl eq_refl)))as Owned.
set(high:=fun a:word 64=>a=(fr+n2w 112)%w \/(w2n cursor<w2n a /\fresh_log_field_region fr a) \/operand_stack_field fr a).
assert(Fit:w2n fr+280<=dimword 64).
{ destruct Record as(_ & Top & _);change(w2n fr+280<=2965299200)in Top;change(dimword 64)with 18446744073709551616;lia. }
assert(HighRange:forall a,high a ->w2n cursor<=w2n a).
{ intros a [->|[[A _]|(i & In & ->)]];[rewrite frame_slot_offset by lia;lia|lia|].
assert(i<=232)by(destruct In as[<-|[<-|[<-|[]]]];lia);rewrite frame_slot_offset by lia;lia. }
assert(Apart:forall a,high a ->outside_fee_words fr a).
{ intros a [->|[[_ Loc]|(j & J & ->)]];[exact(message_outside_fee_words fr Record)| |].
2:{ intros i I E;destruct J as[<-|[<-|[<-|[]]]],I as[<-|[<-|[<-|[<-|[]]]]];
apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by lia;lia. }
intros i I E;subst a;destruct Loc as[L|E].
- destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset in L by lia;lia.
- apply(f_equal w2n)in E;destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite !frame_slot_offset in E by lia;lia. }
set(P:=fun s=>reg s /\(forall a,watch a ->memory s a=memory en a) /\(forall a,high a ->memory s a=memory en a) /\commit_rows s tx fence).
assert(Before:forall a,watch a ->w2n a+8<=w2n packet)by(exact(fun a W=>proj2(Range a W))).
assert(Same:forall s t,state_frame t=state_frame s ->P s ->P t).
{ intros s t E (R & W & L & Rows0);split;[exact(registered_message_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
split;[intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A))|split;[intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(L a A))|change(commit_rows(state_frame t)tx fence);now rewrite E]]. }
assert(Heap:forall s,P s ->exists h,heap_ptr_at s h /\alignment.aligned 3 h /\w2n h<=w2n heap_limit).
{ intros s ((G & _) & _);destruct G as(h & old & fresh & warm & Ptr & Al & Max & _);exists h;auto. }
assert(Transfer:forall s t h,mapped s ->table_heap_frame s t h h ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->(forall a,outside_fee_words fr a ->memory t a=memory s a) ->P s ->P t).
{ intros s t h Ms Fr A I Cell (R & W & L & Rows0);split;[exact(registered_table_heap_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr A I)|].
split;[|split;[intros a Ha;exact(eq_trans(Cell a(Apart a Ha))(L a Ha))|]].
2:{ refine(commit_rows_heap_frame s t bs tx msg fence first owns h h (proj1 R) _ Fr Rows0).
apply Sub;left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
pose proof(proj1 R)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(table_heap_before _ _ _ _ Fr)as Eq;pose proof(eq_trans(eq_sym Ptr)Eq)as Ident;injection Ident as <-.
intros a K;rewrite(table_older_words _ _ _ _ Fr);[exact(W a K)|pose proof(Before a K);pose proof(Fits packet (w2n stop-w2n packet) Owned);lia]. }
assert(Move:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E Dom B Ps;destruct(Heap _ Ps)as(h & Ptr & Al & Max).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
apply(Transfer s t h Ms);[constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|
now rewrite Gl|now rewrite Gl|exact Dom|exact B|intros a _;now rewrite Mem]|now rewrite Gl|now rewrite Gl|intros a _;now rewrite Mem|exact Ps]. }

destruct(empty_depth_finished_dispatch raised en mid fr msg te val (proj1 M) Ev (proj1 Link)(proj2 Link) Env NoAuth Run)
as(site & last & v & To & Frame & Body & Exit).
pose proof(path_mapped _ _ _ _ M To)as Ms;pose proof(mapped_preserved _ _ _ _ Body Ms)as Ml.
enough(Pmid:P mid).
{ destruct Pmid as(R & W & H & C);split;[exact R|split;[exact W|split;[|split;[exact C|split]]]].
- exact(eq_trans(H _ (or_introl eq_refl))(proj2 Link)).
- apply(fresh_log_fields_memory_frame_bounded en mid fr cursor Record Logs);intros a A Loc;exact(H a(or_intror(or_introl(conj A Loc)))).
- intros a A;exact(H a(or_intror(or_intror A))). }
apply(Same last mid Exit).
refine(creation_dispatch_frame P fr Record Move Heap Transfer raised site last msg key v Ms
(eq_trans(f_equal(fun z=>FLOOKUP(globals z)(strlit "ev"))Frame)Ev) _
(eq_trans(f_equal(fun z=>gas_cell z msg 24)Frame)Zero)(eq_trans(f_equal(fun z=>gas_cell z msg 32)Frame)Key)
Body (Same en site Frame(conj Init(conj (fun _ _=>eq_refl)(conj(fun _ _=>eq_refl)Rows)))) _).
- destruct Link as(Dom & L);split;[rewrite(proj2 Ms);now rewrite <-(proj2 M)|exact(eq_trans(f_equal(fun z=>gas_cell z fr 112)Frame)L)].
- intros x fin v0 Earlier Addr Read (Rx & W & Cellx & RowsX).
pose proof(reached_trans _ _ _ _ _ _ To Earlier)as Nested.
assert(O:wrapper_packet_origin start lower pre_getter x msg packet).
{ destruct Origin as(o & ls & ret & V & E & Ex & C & N & Hp & Earlier0);exists o,ls,ret.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier0 Nested))))))). }
pose proof(reached_return_time _ _ _ _ Nested)as T;rewrite Run,Read in T;cbn[snd]in T.
pose proof(registered_account_read_updates pre_getter (or_intror eq_refl) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch x fin v0 key D U Pa Nib Sponge Bl Arr Floor O (reached_trans _ _ _ _ _ _ Root Nested) Read ltac:(lia) Room Range Sub Covered Addr Query)as Updates.
destruct(regular_account_read pre_getter input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch x fin v0
(or_intror(or_intror eq_refl)) Qz2d99.pre_getter_checked D U Pa Nib Sponge Bl O
(reached_trans _ _ _ _ _ _ Root Nested) Read ltac:(lia) Room Before Sub (ex_intro _ key(conj Addr Query)) Updates Rx RowsX)as(RowsF & Rf & Keep).
split;[exact Rf|split;[exact(fun a A=>eq_trans(Keep a A)(W a A))|split;[|exact RowsF]]].
intros a A;transitivity(memory x a);[|exact(Cellx a A)].
pose proof(HighRange a A)as High.
exact(creation_pre_read_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en x fin v0 key a (w2n cursor) D U Pa Nib Sponge Bl Arr Floor O Root Nested Order High ltac:(lia) Read ltac:(lia) Room Sub Addr Query Rx).
Qed.
End Qz2dc3.

Module Qz2dc4.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qzc4 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d6 Qz1d5 Qz1d1 Qza1.
Import SourceSemantics Parameters.
Import Qz9f5 Qz97d Qz34c Qz13c3 Qz136 Qz377 Qz15 Qz1e Qz2ef Qz1db Qz26 Qz34e Qz96 Qz86f.
Import extra.
Theorem opened_creation_logs input ctxt s0 k after child rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start process_child_tail after ->opened_child_layout after child ->
FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) ->
fresh_logs_above after child(rec+n2w 103)%w.
Proof.
intros D start At (Record & Active & other & Current & Gap) Cur.
rewrite Cur in Current;injection Current as <-.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(recover_sole_parent _ _ _ _ _ (proj2(proj2 preparation_origins)) (proj1 M) At eq_refl)as(x & Open & Call).
pose proof(path_code _ _ (proj1 M) _ _ Open)as Cx.
change(child_run root_open x root_open_cont after)in Call.
unfold root_open in Call;inversion Call;subst.
- exfalso;match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cx open_decl L)as Bad;discriminate Bad end.
- match goal with E:Qz1d0.entry_call _ _ _ _ _ _,Run:evaluate(_,?en)=(Some(panSem.Return _),?z) |- _=>
set(entry:=en)in *;rename E into Enter;rename Run into Body end.
pose proof Enter as(vs & Args & Lookup & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cx open_decl Lookup)as ->.
assert(Visit:reached Qz15.entry_call start frame_open_body entry)by(eapply reached_child;[exact Open|unfold root_open;eapply bound_run;exact Enter]).
destruct(installed_frame_words input ctxt s0 k _ _ entry(strlit "ev") D Visit ltac:(cbn;auto))as(parent & Parent).
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "cur_cont") D Visit ltac:(cbn;auto))as Cont.
cbn[extra.OPT_MMAP eval loc]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[msg|]eqn:Arg in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Lookup;rewrite Cx,open_decl in Lookup.
destruct(_ && _)%bool eqn:Sh in Lookup;[injection Lookup as L _|discriminate Lookup].
apply andb_true_iff in Sh as(_ & S);apply bool_decide_spec in S;inversion S as[|a a' b b' Shape Rest];subst.
destruct(shaped_one msg(eq_sym Shape))as[m ->].
assert(Kind:has_word entry(strlit "kind")(n2w 0))by(reflexivity).
assert(Msg:has_word entry(strlit "msg")m)by(reflexivity).
destruct(frame_open_places_fresh_log_buffer entry _ parent(n2w 0)m _ (path_mapped _ _ _ _ M Visit) Parent Cont Kind Msg Body)
as(c & r & Ret & Ac & Cr & Bound & Cells & Fresh & Order).
cbn[set_var set_locals globals]in Active,Cur;rewrite Active in Ac;injection Ac as <-;rewrite Cur in Cr;injection Cr as <-.
apply fresh_logs_separate_cell;[exact Fresh|].
intros l data H B;pose proof(Order l data H B);rewrite frame_slot_offset by(pose proof(w2n_lt child);lia);lia.
Qed.
End Qz2dc4.

Module Qz2dc5.
Import Qzeb Qz6f.
Import Qz19b5 Qz2da7.
Import Qz2dac Qz352.
Import Qzd44 Qz1bef Qz192c.
Import Qz2dad.
Import Qz197c.
Import Qz870 Qz788.
Import Qz190f Qzd6c Qza01 Qz2db5 Qz1d00 Qz2dbe.
Import Qz2dc0 Qz1e37.
Import Qza14 Qz45f Qz3bb ProtectedGlobal Qz257 Qz258.
Import Qz2d8c Qzdde Qzed2 Qz4f8 Qzf50.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15 Qz1dd Qz1d0 Qza0 Qz1e3 Qz1e Qz34c Qz9f4 Qz9f5 Qz1db Qz2c4 Qz1589 Qz18d5 Qz18c0 Qzf20 Qz176e Qz1568 Qzd80 Qzd7d Qzd77 Qz1839 Qz1a0 Qz17aa Qz18ba Qz12c Qz2ef Qz96 Qzdfe Qz15af Qz9b Qz7ca Qz1e33 Qz26 Qzd Qzf Qzb.
Import Qz848 Qza12 Qzd7b Qzd81 Qzdff Qze9e Qz18bb.
Open Scope N_scope.


Import panLang.
Import Qz1e34 Qz1e39 Qz2d96 Qz18d2 Qz1d1 Qz34d Qz350 Qz483 Qzd9f Qz312 Qz186a Qz81c Qzd75 Qz12dc Qza1 Qz819 Qz3ba Qze16 Qze8f Qz7ce.
Import Qz2dc3 Qz1847 Qz30f Qza2a Qz9f8 Qz45e Qzf20 Qzd77 Qz36b.
Local Opaque evaluate guest_table guestAst.
Import Qz190a Qz2db8 Qzd78 Qz2dc4 Qz13c4 Qz13c3.
Import Qz1230 Qz2659 Qz1b33 Qzf0e Qzef0.
Import Qz1b01 Qz1b57 Qz19b1.
Section Child.
Context {F:Type}(entry start:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop)(watch:word 64->Prop).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition creation_opened_sites:=forall s ls rt fr mid,
caller_path(child_binding(strlit "process_message"))create_route s creation_body entry ->
reached creation_body entry create_route s ->
Qz1d0.entry_call s(strlit "process_message")[Var Local(strlit "msg")]process_body ls rt ->
let call:=set_locals ls(dec_clock s)in has_word call(strlit "msg")msg ->
evaluate(process_body,call)=(Some(panSem.Return(ValWord fr)),mid) ->lower<=clock mid ->
reg call ->(forall a,watch a ->memory call a=memory entry a) ->
forall after last hp,table_heap_frame call after hp hp ->
wrapper_packet_origin start lower process_child_tail after msg packet ->reached Qz15.entry_call start process_child_tail after ->
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord fr)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) ->
has_word after(strlit "child")fr ->has_word after(strlit "msg")msg ->
opened_child_layout after fr ->captured_frame_packet after fr ->gas_cell after fr 112=panSem.Word msg ->
message_warm_handle after fr msg ->reg after ->commit_rows after tx fence ->
gas_cell after msg 24=Word(n2w 0) ->(exists key,gas_cell after msg 32=Word key /\owned_query 20 owns key) ->(forall a,watch a ->memory after a=memory entry a) ->
(forall p u r z,preparation_or_driver_writer after p u fr r ->reached process_child_tail after p u ->
evaluate(p,u)=(r,z) ->lower<=clock z ->p<>depth_prepare ->gas_cell u msg 104=Word(n2w 0) ->
p=driver ->~settled_root_entry u ->~matched_empty_root u ->continuation_log_vector u fr ->gas_cell u fr 16=Word(n2w 0) ->balance_target_owned owns u ->registered_driver_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch u lower).
End Child.

Import Qz2da4 Qz2db2.
Theorem placed_creation_process input ctxt s0 k lower entry bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
wrapper_packet_origin start lower creation_body entry msg packet ->reached Qz15.entry_call start creation_body entry ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
digit_workspace_before start pl ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall a,watch a ->w2n pl<=w2n a) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
watch(msg+n2w 24)%w ->watch(msg+n2w 32)%w ->gas_cell entry msg 24=Word(n2w 0) ->
(exists key,gas_cell entry msg 32=Word key /\owned_query 20 owns key) ->
watch(msg+n2w 16)%w ->(exists sender,gas_cell entry msg 16=Word sender /\owned_query 20 owns sender) ->
watch(msg+n2w 48)%w ->empty_creation entry msg fence ->(forall a,environment_word msg fence a ->watch a) ->
(forall a,watch a ->~(w2n log<=w2n a<w2n log+journal_bytes)) ->
creation_journal_bounds bs tx log bo arr floor ->
creation_journal_names entry log ->
(forall s,caller_path(child_binding(strlit "process_message"))create_route s creation_body entry ->
lower<=clock s ->commit_rows s tx fence) ->
creation_replay_sites entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch ->
creation_opened_sites entry start lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch ->
creation_process_site entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch.
Proof.
intros D start U P Origin Root Owned Room Span Before Cover Digit Nib Sponge Bl Arr Floor Low Includes W24 W32 Zero (key & K & Query) W16 (sender & SCell & SQ) W48 Env0 WatchEnv Away Geo Journal Rows Replay Sites s ls rt fr mid Path At Enter call Name Ev Time R Cells.
pose proof(entry_reached creation_body entry create_route s _ _ process_body ls rt At ltac:(split;reflexivity) Enter)as Inside.
assert(OriginCall:wrapper_packet_origin start lower process_body call msg packet).
{ destruct Origin as(site & ls0 & ret & V & E & Ex & C & N & Hp & Earlier);exists site,ls0,ret;
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Inside))))))). }
set(wide:=add_interval owns packet stop).
assert(Down:forall b len,wide b len ->owns b len)by(intros b len [B|[-> ->]];assumption).
assert(Lift:forall x:state 64 HostMemory.HostMemory,registered_heap x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) <->
registered_heap x bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet)).
{ intros x;split;intros(G & Cat);split;try exact Cat.
- exact(runtime_table_restriction x bs tx msg fence first owns wide Down G).
- exact(runtime_table_restriction x bs tx msg fence first wide owns (fun b len O=>or_introl O) G). }
assert(Below:forall h,heap_ptr_at call h ->forall a,watch a ->w2n a+8<=w2n h).
{ intros h H a W;pose proof(proj1 R)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-;pose proof(Fits _ _ Owned);pose proof(Before a W);lia. }
enough(Broad:registered_heap mid bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\forall a,watch a ->memory mid a=memory call a)by(exact(conj(proj2(Lift mid)(proj1 Broad))(proj2 Broad))).
refine(registered_process_return_reached input ctxt s0 k lower bo arr pl rows n bs ws D U P call mid fr msg tx log buf dir floor fence first packet stop owns watch OriginCall
(reached_trans _ _ _ _ _ _ Root Inside) Ev Time Name Room Span Below (proj1(Lift call)R) _).
intros after last h OpenPath Frame Names Oa Ra Run Cut Cur Child Msg Layout Cap Link Handle _ _ Init.
assert(Wa:forall a,watch a ->memory after a=memory entry a).
{ intros a A;rewrite(table_older_words _ _ _ _ Frame);[exact(Cells a A)|exact(Below h (table_heap_before _ _ _ _ Frame)a A)]. }
assert(AtCall:commit_rows call tx fence).
{ change(commit_rows s tx fence);apply(Rows s Path).
pose proof(evaluate_clock _ _ _ _ Ev);change(clock mid<=clock s-1)in H;lia. }
assert(AfterRows:commit_rows after tx fence).
{ refine(commit_rows_heap_frame call after bs tx msg fence first owns h h (proj1 R) _ Frame AtCall).
apply Includes;left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
pose proof(Sites s ls rt fr mid Path At Enter Name Ev Time R Cells after last h Frame Oa Ra Run Cut Cur Child Msg Layout Cap Link Handle (proj2(Lift after)Init) AfterRows ltac:(unfold gas_cell;rewrite(Wa _ W24);exact Zero) ltac:(exists key;split;[unfold gas_cell;rewrite(Wa _ W32);exact K|exact Query]) Wa)as Writers.
pose proof Cur as(rootRec & RootCur & RootLow & _).
pose proof Layout as(RootRecord & _ & sameRec & RootKey & RootGap).
rewrite RootCur in RootKey;injection RootKey as <-.
set(cursor:=(rootRec+n2w 103)%w).
assert(Address:w2n cursor=w2n rootRec+103)by(unfold cursor;rewrite frame_slot_offset by(pose proof(w2n_lt fr);lia);reflexivity).
set(Seed:=fun st:state 64 HostMemory.HostMemory=>commit_rows st tx fence /\FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rootRec) /\fresh_logs_above st fr cursor /\placed_stack st fr /\gas_cell st fr 16=Word(n2w 0)).
assert(InitialStack:placed_stack after fr /\gas_cell after fr 16=Word(n2w 0)).
{ destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
destruct(initialized_preparation_stack input ctxt s0 k lower after D U1 P1
(reached_trans _ _ _ _ _ _ Ra(child_tail_preparation_site after)) ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia))
as(other & rec0 & _ & _ & _ & Named0 & _ & _ & Stack0).
unfold active_child in Named0;rewrite(proj1(proj2 Layout))in Named0;injection Named0 as <-;split;[exact Stack0|].
exact(initialized_preparation_height input ctxt s0 k after fr D (reached_trans _ _ _ _ _ _ Ra(child_tail_preparation_site after)) (proj1(proj2 Layout))). }
assert(InitialSeed:Seed after)by(exact(conj AfterRows(conj RootCur(conj(opened_creation_logs input ctxt s0 k after fr rootRec D Ra Layout RootCur) InitialStack)))).
refine(registered_child_return_with_link True Seed input ctxt s0 k lower bo arr pl rows n bs ws D U P after last fr msg tx log buf dir floor fence first packet stop owns watch Oa Ra Run Cut Cur Child Msg Layout Cap Link Handle Room Span Init InitialSeed _ _ _ _ _ _ _).
- intros x y E Rx;change(Seed(state_frame y));now rewrite E.
- intros x y hp Reg Frame0 (Gl & Cells0) (Qx & NameX & LogsX & StackX & HeightX);split.
+ refine(commit_rows_heap_frame x y bs tx msg fence first owns hp hp (proj1(proj2(Lift x)Reg)) _ Frame0 Qx).
apply Includes;left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto.
+ split;[now rewrite Gl|split;[|split;[exact(snapshot_placed_fields x y fr rootRec RootRecord RootGap StackX Gl (Cells0 rootRec NameX))|]]].
2:{ rewrite <-HeightX;apply(Cells0 rootRec NameX).
pose proof(proj2(operand_stack_field_offset fr rootRec _ RootRecord RootGap (ex_intro _ 16 (conj (or_intror(or_introl eq_refl)) eq_refl))))as Above.
intro Same;rewrite Same,frame_slot_offset in Above by(pose proof(w2n_lt fr);lia);lia. }
apply(fresh_log_fields_memory_frame x y fr cursor RootRecord LogsX).
intros a Later;apply(Cells0 rootRec NameX);intro Equal;subst a;rewrite frame_slot_offset in Later by(pose proof(w2n_lt fr);lia);lia.
- intros st (_ & _ & _ & S) _;exact S.
- intros st ptr (_ & NamedRec & Fresh & _) _ H;rewrite NamedRec in H;injection H as <-.
replace(w2n rootRec+104)with(w2n cursor+1)by lia;exact(fresh_scratch_log_vector st fr cursor ltac:(lia) Fresh).
- intros a A;destruct(Cover a A)as(b & len & O & Fit);exists b,len;exact(conj(or_introl O)Fit).
- intros p u r z Kind To Ex Tmath AtWords StartLink StartRows Placed G.
destruct(classic(p=depth_prepare))as[->|Remaining].
+ destruct(empty_environment_frame entry after msg fence (proj1 Env0) (fun a W=>Wa a(WatchEnv a W)))as(_ & _ & Env & Empty).
destruct Kind as[(_ & Eq & raised & v & ->)|([Bad|(Bad & _)] & _)];try discriminate Bad.
pose proof(f_equal fst Eq:memory u=memory after)as Mem;pose proof(f_equal snd Eq:globals u=globals after)as Gl.
assert(Ru:reached Qz15.entry_call start depth_prepare u)by(exact(reached_trans _ _ _ _ _ _ Ra To)).
assert(Ou:wrapper_packet_origin start lower depth_prepare u msg packet).
{ destruct Oa as(site & ls0 & ret0 & V & E & Ex0 & C & N & Hp & Earlier);exists site,ls0,ret0.
exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier To))))))). }
pose proof(path_mapped _ _ _ _ (conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D):mapped start) Ru)as Mu.
destruct Layout as(Record & Active & rec & NameRec & GapRec).
destruct(reached_depth_record_order start u (evaluate_decls_functions _ guestAst s0 D) Ru)as(_ & current & NameCur & fp & sp & Fp & Sp & Bound).
rewrite Gl,NameRec in NameCur;injection NameCur as <-.
rewrite RootCur in NameRec;injection NameRec as <-.
destruct(StartRows(or_introl eq_refl))as(RowsU & NameU & FreshU & StackU & HeightU).
assert(NameZ:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rootRec)).
{ rewrite(full_globals_sound _ _ (@checked_keys_sound _ _) _ (proj2 depth_frame_keys) u z _ (proj1 Mu) Ex);exact NameU. }
assert(Order:scratch_order(w2n cursor)(globals u))by(exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]).
enough(B:registered_heap z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet (w2n stop-w2n packet) /\(forall a,watch a ->memory z a=memory u a) /\gas_cell z fr 112=Word msg /\commit_rows z tx fence /\fresh_logs_above z fr cursor /\forall a,operand_stack_field fr a ->memory z a=memory u a).
{ destruct B as(Rz & W & L & Qz & LogsZ & Fields).
pose proof(depth_stack_from_fields u z fr raised v (proj1 Mu) StackU Ex Fields)as StackZ.
refine(conj(conj(proj1(Lift z)Rz)W)(conj(fun _ _=>L)(conj(fun _=>conj Qz(conj NameZ(conj LogsZ (conj StackZ (eq_trans (Fields _ (ex_intro _ 16 (conj (or_intror(or_introl eq_refl)) eq_refl))) HeightU))))) _)));intros _ Bad;discriminate Bad. }
refine(registered_empty_creation_depth input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch u z v key raised fr fence cursor D U P Nib Sponge Bl Arr Floor Ou Ru Ex Tmath Room (fun a W=>conj(Low a W)(Before a W)) Includes Cover Record ltac:(lia) FreshU Order _ _ _ _ _ _ Query (proj2(Lift u)G) RowsU).
* unfold active_child;now rewrite Gl.
* split;[exact(scalar_frame_access u fr 112 Mu Record ltac:(lia) eq_refl)|unfold gas_cell in *;now rewrite Mem].
* unfold gas_cell in *;now rewrite Mem.
* unfold gas_cell in *;now rewrite Mem.
* unfold gas_cell;rewrite Mem,(Wa _ W24);exact Zero.
* unfold gas_cell;rewrite Mem,(Wa _ W32);exact K.
+ assert(Code:gas_cell u msg 104=Word(n2w 0)).
{ unfold gas_cell;pose proof(WatchEnv _ (or_intror(or_intror eq_refl)))as Seen.
rewrite(AtWords _ Seen),(Wa _ Seen);exact(proj2 Env0). }
pose proof(Writers p u r z Kind To Ex Tmath Remaining Code)as SitesAt.
destruct(bool_decide(p=driver))eqn:IsDriver.
* apply bool_decide_spec in IsDriver;subst p.
destruct Kind as[(Wrong & _)|(_ & v & ->)];[contradiction|].
pose proof(path_mapped _ _ _ _ (conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D):mapped start)
(reached_trans _ _ _ _ _ _ Ra To))as Mu.
assert(Restore:restore_steps bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns watch driver u lower).
{ intros q args x body ls0 rt0 out fin Hit.
exact(creation_restore_step entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch
(path_mapped _ _ _ _ (conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D):mapped start) Root)
Includes Room Cover Replay q args x body ls0 rt0 out fin
(reached_trans _ _ _ _ _ _ Inside(reached_trans _ _ _ _ _ _ OpenPath(reached_trans _ _ _ _ _ _ To Hit)))). }
destruct(Placed I eq_refl)as(StackHead & LogsHead & Height & ActiveHead & HeadLink).
assert(TargetOwned:balance_target_owned owns u).
{ intros ev0 A;unfold active_child in A,ActiveHead;rewrite ActiveHead in A;injection A as <-.
exists msg,key;split;[|split;[exact HeadLink|split;[|exact Query]]].
- pose proof(proj1(proj2(Lift u)G))as(hp0 & os & fs & warm & Ptr0 & Al0 & Max0 & BL & TL & MF & Fst & Limit & BG & TG & Block & Tx & Warm & Gr & ND & Bounds).
destruct(Bounds _ _ Owned)as(_ & _ & Top);change(w2n hp0<=scratchStart)in Max0;lia.
- unfold gas_cell;rewrite(AtWords _ W32),(Wa _ W32);exact K. }
assert(Effect:registered_heap z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet (w2n stop-w2n packet) /\forall a,watch a ->memory z a=memory u a).
{ destruct(classic(settled_root_entry u))as[Stopped|ActiveRoot].
- exact(finished_root_registered bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ owns watch u z v Mu Owned Room Stopped Ex (proj2(Lift u)G)).
- destruct(classic(matched_empty_root u))as[Matched|Different].
+ destruct(source_work_total statement_steps driver u)as(cost & Work).
exact(proj2(registered_empty_root u z v cost bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ owns watch
Mu Matched Owned Room Before Ex Work (proj2(Lift u)G))).
+ exact(registered_driver_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns watch start u z v lower
(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D):mapped start) (reached_trans _ _ _ _ _ _ Ra To) Mu Owned Room Before Ex Tmath
(fun en fin rv=>initialized_blob_words input ctxt s0 k en fin pl rv D Digit)
(Includes _ _ (or_introl(message_prefix_region bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)))
Bl Floor Arr Low
(fun en fin val target ev0 rec0 origin Hit=>initialized_getter_observation input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch process_child_tail after
D U P Nib Sponge Bl Arr Floor Oa Ra Room (fun x X=>conj(Low x X)(Before x X)) Includes Cover
en fin val target ev0 rec0 origin (reached_trans _ _ _ _ _ _ To Hit))
TargetOwned ltac:(intros ev0 A;unfold active_child in A,ActiveHead;rewrite ActiveHead in A;injection A as <-;unfold cell_nat;rewrite Height;reflexivity)
StackHead Restore (SitesAt eq_refl ActiveRoot Different LogsHead Height TargetOwned) (proj2(Lift u)G)). }
destruct Effect as(Gr & W).
split;[exact(conj(proj1(Lift z)Gr)W)|split;[intros _ SiteEq;discriminate SiteEq|split;[intros SiteEq;discriminate SiteEq|intros _ SiteEq;discriminate SiteEq]]].
* destruct Kind as[(Wrong & _)|([Wrong|(-> & NQ & Active & Fr & Empty & rec & Cur0 & Low0 & Gap)] & v & ->)].
-- contradiction.
-- subst p;rewrite(proj2(bool_decide_spec _)eq_refl)in IsDriver;discriminate.
-- pose proof(path_mapped _ _ _ _ (conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D):mapped start)
(reached_trans _ _ _ _ _ _ Ra To))as Mu.
assert(Ou:wrapper_packet_origin start lower (function_body guestFn_frame_start) u msg packet).
{ destruct Oa as(site & ls0 & rt0 & V & E & Ex0 & C & N & Hp & Earlier);exists site,ls0,rt0.
exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier To))))))). }
assert(J:forall x,reached (function_body guestFn_frame_start) u (function_body guestFn_move_ether) x ->creation_journal_names x log).
{ intros x Visit;refine(creation_journal_reached creation_body entry _ x log (proj1(path_mapped _ _ _ _ (conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D):mapped start) Root)) ltac:(split;reflexivity) _ Journal).
exact(reached_trans _ _ _ _ _ _ Inside(reached_trans _ _ _ _ _ _ OpenPath(reached_trans _ _ _ _ _ _ To Visit))). }
assert(Target:gas_cell u msg 32=Word key)by(unfold gas_cell;rewrite(AtWords _ W32),(Wa _ W32);exact K).
assert(SenderU:Qz2004.message_sender_region u bs tx msg fence first).
{ exists sender,owns;split;[unfold gas_cell;rewrite(AtWords _ W16),(Wa _ W16);exact SCell|exact(conj SQ(proj1(proj2(Lift u)G)))]. }
destruct(StartRows(or_intror eq_refl))as(ReadyU & CurU & LogsU & _).
assert(StartLogs:exists ptr,FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord ptr) /\scratchStart<=w2n(ptr+n2w 103)%w /\w2n ptr+104<=w2n fr /\fresh_logs_above u fr(ptr+n2w 103)%w).
{ exists rootRec;split;[exact CurU|split;[change(scratchStart<=w2n cursor);lia|exact(conj RootGap LogsU)]]. }
pose proof(creation_start_from_transfer_inputs input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch u fr D U P Nib Sponge Bl Arr Floor Ou (reached_trans _ _ _ _ _ _ Ra To) Room (fun a W=>conj(Low a W)(Before a W)) Includes Cover (ex_intro _ key(conj Target Query)) Active Fr (StartLink I eq_refl) Away Geo J StartLogs ReadyU SenderU)as Actions.
set(seen:=fun a=>watch a \/startup_observed_field fr a).
assert(ActionsFields:creation_start_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns seen u lower).
{ intros en V Fm T0 R0 q f args x b ls0 sh o t Pick H Hq E Run0 Flow Time0 Rx.
destruct(Actions en V Fm T0 R0 q f args x b ls0 sh o t Pick H Hq E Run0 Flow Time0 Rx)as((Rt & Keep) & Logs).
split;[|exact Logs];split;[exact Rt|intros a [Aw|Field];apply Keep;[exact(or_introl Aw)|right;exact(proj2(startup_field_offset fr rec a Fr Gap Field))]]. }
assert(SeedStart:scratch_log_vector_from u fr (w2n rec+104)).
{ rewrite Cur0 in CurU;injection CurU as Erec;subst rec.
replace(w2n rootRec+104)with(w2n cursor+1)by lia;exact(fresh_scratch_log_vector u fr cursor ltac:(lia) LogsU). }
destruct(registered_start_with_vector bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns seen True u z fr rec v lower
Mu Owned Room ltac:(intros a [Old|Field];[exact(or_introl(Before a Old))|exact(or_intror Field)]) Active Fr Empty Cur0 Low0 Gap
(or_intror(conj(or_introl(WatchEnv _ (or_intror(or_intror eq_refl))))(conj Code(conj(StartLink I eq_refl) ActionsFields)))) Ex Tmath (proj2(Lift u)G) (fun _=>SeedStart))as(Gr & W & Vec).
split;[exact(conj(proj1(Lift z)Gr)(fun a A=>W a(or_introl A)))|split;[intros _ SiteEq;discriminate SiteEq|split;[intros SiteEq;discriminate SiteEq|intros _ _;split;[intros a Field;exact(W a(or_intror Field))|intros ptr Found;rewrite Cur0 in Found;injection Found as <-;exact(Vec I)]]]].

- intros depth finish v handler done Dp E Rv Reach Same L Snap (bank & Bank & SavedCell) Kept Ex G.
assert(Md:mapped depth)by(exact(path_mapped _ _ _ _ (conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D):mapped start)(reached_trans _ _ _ _ _ _ Ra Dp))).
destruct(empty_environment_frame entry after msg fence (proj1 Env0) (fun a W=>Wa a(WatchEnv a W)))as(MsgCap & _ & Env & Empty).
pose proof(f_equal fst E:memory depth=memory after)as Mem.
pose proof(f_equal snd E:globals depth=globals after)as Gl.
pose proof(proj1 Layout)as Rec.
assert(Fields:handler_frame_cells fr)by(apply constructor_cells;rewrite <-(proj2 Md);apply(scalar_frame_access depth fr _ Md Rec);[lia|reflexivity|lia|reflexivity]).
assert(Match:snapshot_matches handler).
{ apply Snap;rewrite <-Gl;refine(empty_depth_keeps_journal depth finish fr msg fence _ Md _ Rec Fields _ MsgCap _ _ Rv _);
[rewrite Gl;exact(proj1(proj2 Layout))|unfold gas_cell;now rewrite Mem|unfold gas_cell;now rewrite Mem|unfold gas_cell;now rewrite Mem|reflexivity]. }
assert(Active:active_child handler fr).
{ unfold active_child;rewrite(f_equal (@globals _ _) Same:globals handler=globals finish).
rewrite(full_globals_sound _ _ (@checked_keys_sound _ _) _ (proj1 depth_frame_keys) depth finish _ (proj1 Md) Rv),Gl.
exact(proj1(proj2 Layout)). }
assert(Hmsg:has_word handler(strlit "msg")msg)by(unfold has_word;now rewrite L).
pose proof(proj2(Lift handler)G)as LocalReg.
assert(Cell:gas_cell handler msg 48=Word bank).
{ unfold gas_cell in *;rewrite(Kept _ W48);exact SavedCell. }
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
destruct(registered_reservoir_handler start handler done lower fr msg bank (ValWord fr)
bs pl rows n bo arr tx log buf ws dir floor fence first owns packet (w2n stop-w2n packet)
(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D))
(declaration_base _ _ _ D) U1 P1 (reached_trans _ _ _ _ _ _ Ra Reach)
ltac:(pose proof(reached_return_time _ _ _ _ Reach)as Tdone;rewrite Run,Ex in Tdone;cbn[snd]in Tdone;pose proof(evaluate_clock _ _ _ _ Ex);lia)
Rec Active Hmsg Match Bank Cell Ex Owned Room LocalReg)as(Final & Words).
split;[exact(proj1(Lift done)Final)|intros a W;exact(Words a(Before a W))].
Qed.
End Qz2dc5.

Module Qz2dc6.
Import Base.
Import words.
Import panSem.
Import Qz12c Qz81c Qzf20.

Import Qz2004.
Import Qz1c13 Qz18d2.
Lemma sender_and_operand {F}(s:state 64 F)bs tx msg fence first (owns extra:word 64->N->Prop)key:
let current:=fun b len=>owns b len \/extra b len in
runtime_tables_owning s bs tx msg fence first current ->owned_query 20 current key ->
message_sender_region s bs tx msg fence first ->
exists (both:word 64->N->Prop) sender,let wide:=fun b len=>owns b len \/both b len in
runtime_tables_owning s bs tx msg fence first wide /\owned_query 20 wide key /\
gas_cell s msg 16=Word sender /\owned_query 20 wide sender.
Proof.
intros current Tables (Fit & Cover) (sender & region & Cell & (SFit & SCover) & SGroup).
exists(fun b len=>extra b len \/region b len),sender;cbv zeta.
split.
- refine(runtime_table_restriction s bs tx msg fence first _ _ _
(combine_runtime_regions s bs tx msg fence first current region Tables SGroup)).
unfold current;tauto.
- split;[split;[exact Fit|]|split;[exact Cell|split;[exact SFit|]]].
+ intros a W;destruct(Cover a W)as(b & len & R & C);exists b,len;unfold current in R;tauto.
+ intros a W;destruct(SCover a W)as(b & len & R & C);exists b,len;tauto.
Qed.
End Qz2dc6.

Module Qz2dc7.
Import Qz2d8e.
Import Qzd44 Qz1bef Qz192c.
Import Qz2d8c Qzdde.
Import Qzf20 Qz81c.
Import Qz2d99 Qz2da4 Qz2d9b Qza0 Qz190f Qz1e8d Qzd6c Qz2d95 Qz2d98 Qz2d94.
Import Qz2da5 Qz190a Qz1905 Qz18c6 Qz2041 Qza1.
Import panLang.
Import Qz2da6 Qz2dc5.
Import Qz2d8d Qz96 Qz12c.
Import string.
Import mlstring.
Import Qzb.
Import Qz18c4 Qz2d97.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz2d96 Qza14 Qz9eb Qz377 Qz45f Qz1904 Qz18fe Qz190e Qz18d5 Qz18bb Qzd Qz15 Qz1e Qz1d0 Qz1dd Qz2ef Qz1a0 Qz1839 Qz819 Qzd77 Qzd80 Qzd7d.
Open Scope N_scope.

Section Updates.
Context {F:Type}(start:state 64 F)(lower:N) (bo arr pl rows n bs ws:word 64).
Definition creation_updates_for msg tx log buf dir floor fence first base (watch:word 64->Prop):=
forall en mid val packet stop,
let child:=function_body guestFn_process_create_message in
let owns:=add_interval base packet stop in
let registered:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
wrapper_packet_origin start lower child en msg packet ->reached Qz15.entry_call start child en ->
evaluate(child,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->(forall a,watch a ->w2n a+8<=w2n packet) ->
has_word en(strlit "msg")msg ->gas_cell en msg 24=Word(n2w 0) ->empty_creation en msg fence ->creation_process_seed en bs tx msg fence first owns ->registered en ->
forall key (extra:word 64->N->Prop),let protected:=fun b len=>owns b len \/extra b len in
gas_cell en msg 32=Word key ->runtime_tables_owning en bs tx msg fence first protected ->
owned_query 20 protected key ->
let seen:=fun a=>watch a \/a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/environment_word msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w in
creation_publication_with en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen
(creation_opened_sites en start lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen).




End Updates.
Import SourceSemantics.
Import Qz18ea Qz18e8 Qz9cc Qz7ca Qz1847 Qz45e Qzf20 Qza2a Qz9f8 Qzd22 Qzd2e Qz1e3 Qz30f Qz487 Qzb Qz9b Qzd7f.
Import panProps.

Import Qz18c8 Qz18e7 Qz26 Qz18d2.
Import Qz2004 Qz2d8b Qz2dc6.
Definition creation_journal_seed {F}(s:state 64 F)bs tx log msg fence first owns:=
creation_process_seed s bs tx msg fence first owns /\creation_journal_names s log /\empty_creation s msg fence /\gas_cell s msg 24=Word(n2w 0) /\creation_placement s msg /\message_sender_region s bs tx msg fence first.
Lemma creation_journal_seed_frame {F}(s t:state 64 F)bs tx log msg fence first owns:
state_frame t=state_frame s ->creation_journal_seed s bs tx log msg fence first owns ->creation_journal_seed t bs tx log msg fence first owns.
Proof.
intros E (Rows & J & Env & Z & Loc & Sender);split;[exact(creation_process_seed_frame s t bs tx msg fence first owns E Rows)|].
split;[change(creation_journal_names(state_frame t)log);now rewrite E|].
split;[apply(empty_creation_frame s t msg fence Env);intros;now rewrite(f_equal (@memory 64 F)E : memory t=memory s)|].
split;[unfold gas_cell in *;now rewrite(f_equal (@memory 64 F)E : memory t=memory s)|split;[|exact(message_sender_same_frame s t bs tx msg fence first E Sender)]].
apply(creation_placement_keep s t msg);[unfold gas_cell;now rewrite(f_equal (@memory 64 F)E : memory t=memory s)|exact Loc].
Qed.
Import Qz1e45 Qza01.
Theorem creation_updates_sound input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
digit_workspace_before start pl ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->(forall a,watch a ->w2n pl<=w2n a) ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
(forall a,watch a ->exists b len,base b len /\contained_word b len a) ->
creation_journal_bounds bs tx log bo arr floor ->(forall a,watch a ->~(w2n log<=w2n a<w2n log+journal_bytes)) ->
w2n(block_key_address bs)+52<=w2n arr+128 ->
(forall a,watch a ->w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n a) ->
creation_updates_for start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch ->
creation_child_layouts_between start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch
(fun en packet stop=>creation_deploy_operand en bs tx msg fence first(add_interval base packet stop) /\creation_cold_rows en tx fence /\creation_journal_names en log /\empty_creation en msg fence /\gas_cell en msg 24=Word(n2w 0) /\creation_placement en msg /\message_sender_region en bs tx msg fence first)
(fun st packet stop=>creation_journal_seed st bs tx log msg fence first(add_interval base packet stop)).
Proof.
intros D start U P Digit Nib Sponge Bl Arr Floor Low Included Covered Bounds Away KeyEnd Scratch Sources en mid child val packet stop owns registered [[-> ((KeyRegion & Target) & InitialStorage & InitialNames & Env & Zero & Loc & SenderSeed)]|(-> & Named & Seed & Names & Env & Zero & Loc & SenderSeed)] Origin Root Run Time Room Fit Before Init.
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
destruct Broad as(AfterStorage & (Final & Cat) & Keep);split.
{ intros _;split.
2:{ split;[|split;[apply(empty_creation_frame en mid msg fence Env);intros a W;exact(Keep a(or_intror(or_intror(or_intror(or_introl W)))))|split;[unfold gas_cell;rewrite(Keep _ (or_intror(or_intror(or_introl eq_refl))));exact Zero|split;[exact(creation_placement_keep en mid msg (Keep _ (or_intror(or_introl eq_refl))) Loc)|];exists sender,wide;split;[unfold gas_cell;rewrite(Keep _ (or_intror(or_intror(or_intror(or_intror(or_intror eq_refl))))));exact SenderCell|exact(conj SenderQuery Final)]]]]. exact(creation_journal_run (function_body guestFn_account_deployable) en mid _ log (proj1(path_mapped _ _ _ _ M Root)) ltac:(split;reflexivity) Run InitialNames). }
split;[exact AfterStorage|exists key,extra;split;[|exact(conj Final Operand)]].
unfold gas_cell;rewrite(Keep _ (or_intror(or_introl eq_refl)));exact(Target key Addr). }
split;[split;[|exact Cat]|intros a W;exact(Keep a (or_introl W))].
exact(runtime_table_restriction mid bs tx msg fence first wide owns (fun b len R=>or_introl R) Final).
- destruct(proj2 Seed)as(target & previous & TargetCell & Gr0 & Q0).
destruct(sender_and_operand en bs tx msg fence first owns previous target Gr0 Q0 SenderSeed)
as(key_region & sender & TargetTables & TargetQuery & SenderCell & SenderQuery).
set(protected:=fun b len=>owns b len \/key_region b len).
set(seen:=fun a=>watch a \/a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/environment_word msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w).
pose proof(Sources en mid val packet stop Origin Root Run Time Room Fit Before Named Zero Env Seed Init
target key_region TargetCell TargetTables TargetQuery)as Published.
assert(Protect:forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->protected b len).
{ intros b len [B|I];left;[left;now apply Included|now right]. }
pose proof TargetTables as(h0 & os0 & fs0 & ws0 & Ptr0 & _ & _ & Bt & Tf & Fm & Mf & _).
assert(BoundTarget:w2n(msg+n2w 32)%w=w2n msg+32)by(rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);reflexivity).
assert(BoundRecipient:w2n(msg+n2w 24)%w=w2n msg+24)by(rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);reflexivity).
assert(FieldSpan:forall a,a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/environment_word msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w ->
w2n fence<=w2n a /\w2n a+8<=w2n msg+176).
{ intros a [->|[->|[Field|[->| ->]]]];[lia|lia|exact(environment_word_bounds en msg fence a (proj1 Env) Field)|rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia]. }
assert(BeforeSeen:forall a,seen a ->w2n a+8<=w2n packet)by(intros a [W|Fields];[exact(Before a W)|pose proof(FieldSpan a Fields);lia]).
assert(LowSeen:forall a,seen a ->w2n pl<=w2n a)by(intros a [W|Fields];[exact(Low a W)|pose proof(FieldSpan a Fields);lia]).
assert(AwaySeen:forall a,seen a ->~(w2n log<=w2n a<w2n log+journal_bytes)).
{ intros a [W|Fields];[exact(Away a W)|pose proof(FieldSpan a Fields)as FieldRange;destruct Bounds as(_ & H & BoArr & ArrTx & _);lia]. }
assert(Saved:forall a,seen a ->exists b len,protected b len /\contained_word b len a).
{ intros a [A|Fields].
- destruct(Covered a A)as(b & len & R & C);exists b,len;exact(conj(or_introl(or_introl R))C).
- exists fence,(w2n first-w2n fence);split;[apply Protect;left;right;auto|pose proof(FieldSpan a Fields);unfold contained_word;lia]. }
assert(BroadKey:creation_key_at_route en bs tx msg fence first protected).
{ exists target,(fun _ _=>False);split;[exact TargetCell|split].
- apply(runtime_table_restriction en bs tx msg fence first protected _);[intros b len [O|[]];exact O|exact TargetTables].
- destruct TargetQuery as(FitK & Words);split;[exact FitK|].
intros a W;destruct(Words a W)as(b & len & O & C);exists b,len;exact(conj(or_introl O)C). }
split;[intro Wrong;discriminate Wrong|].
enough(Broad:registered_heap mid bs pl rows n bo arr tx log buf ws dir floor msg fence first protected packet(w2n stop-w2n packet) /\forall a,seen a ->memory mid a=memory en a).
{ destruct Broad as((Gr & Cat) & W);split;[split;[|exact Cat]|intros a K;exact(W a(or_introl K))].
exact(runtime_table_restriction mid bs tx msg fence first protected owns (fun b len O=>or_introl O) Gr). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(Nonce:creation_nonce_children_post en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen (fun st=>commit_rows st tx fence)).
{ intros nonce fin v key extra wide NAt NEv NEnd Key Query Nr Cold;split.
2:{ intros u z value Visit Arg R C Ev.
pose proof(reached_trans _ _ _ _ _ _ NAt Visit)as Path.
destruct(creation_journal_reached (function_body guestFn_process_create_message) en _ u log (proj1(path_mapped _ _ _ _ M Root)) ltac:(split;reflexivity) Path Names)as(J & Cap).
destruct Bounds as(Lo & End & Hi & Tx & Lim).
pose proof(proj1 R)as(h & os & fs & warmRows & Ptr & _).
assert(Ready:commit_rows u tx fence).
{ split;[exact(proj1 C)|exists h;exact(conj Ptr(account_row_at_heap u bs tx msg fence first wide fence h (proj1 R) Ptr (proj2 C)))]. }
refine(registered_regular_commit u z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen key value
(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root Path))(Arg key Key) Query _ Room _ AwaySeen
Lo ltac:(lia) ltac:(lia) ltac:(lia) J Cap R Ready Ev).
- intros b len B;left;exact(Protect b len B).
- intros a W;destruct(Saved a W)as(b & len & Rb & FitB);exists b,len;exact(conj(or_introl Rb)FitB). }
intros getter z value GAt Arg R ColdG Ev.
pose proof(reached_trans _ _ _ _ _ _ NAt GAt)as Path.
pose proof(reached_return_time _ _ _ _ GAt)as T;rewrite NEv,Ev in T;cbn[snd]in T.
refine(nonce_getter_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen getter z value key
D U P Nib Sponge Bl Arr Floor _ (reached_trans _ _ _ _ _ _ Root Path) Ev ltac:(lia) Room
(fun a W=>conj(LowSeen a W)(BeforeSeen a W)) _ _ (Arg key Key) Query R ColdG).
- destruct Origin as(site & ls & ret & V & E & Ex & C & N & Hp & Earlier);exists site,ls,ret;exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Path))))))).
- intros b len B;left;exact(Protect b len B).
- intros a W;destruct(Saved a W)as(b & len & Rb & C);exists b,len;exact(conj(or_introl Rb)C). }
set(reg:=fun st:state 64 HostMemory.HostMemory=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first protected packet(w2n stop-w2n packet)).
assert(Mark:forall s t,mapped s ->memory_globals s=memory_globals en ->memaddrs s=memaddrs en ->be s=be en ->
(forall key,gas_cell en msg 32=Word key ->has_word s(strlit "target")key) ->
evaluate(discard_call(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->
reg s ->marked_creation_target t bs tx msg fence first protected /\reg t /\forall a,seen a ->memory t a=memory s a).
{ intros s t Ms Data Dom Byte Target Eval R.
destruct(mark_creation_target_keeps_query en s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected
Protect Ms R BroadKey Data Dom Byte Target Eval)as(Cold & NamedKey & KeptKey & Rt & Keep).
split;[exact(conj NamedKey(conj KeptKey(Cold(proj1 Seed))))|].
split;[exact Rt|intros a W;destruct(Saved a W)as(b & len & O & C);exact(Keep b len a O C)]. }
assert(Hashed:creation_hashed_sites en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen).
{ refine(registered_code_writers en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen
(path_mapped _ _ _ _ M Root) _ Names Bounds Room BeforeSeen _ AwaySeen _ (fun u V=>wrapper_path_key input ctxt s0 k lower _ en msg packet _ u D Origin V) KeyEnd _ (or_intror(or_introl eq_refl)) (ex_intro _ target(conj TargetCell TargetQuery)) _).
- exact Protect.
- exact Saved.
- intros extra x out key v Cover Visit Arg Query R Ev Cut.
refine(returning_code_account_read input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop extra seen x out v key
D U P Nib Sponge Bl Arr Floor _ (reached_trans _ _ _ _ _ _ Root Visit) Ev Cut Room
(fun a W=>conj(LowSeen a W)(BeforeSeen a W)) _ _ Arg Query R).
+ destruct Origin as(site & ls & ret & V & E & Ex & C & N & Hp & Earlier);exists site,ls,ret;exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Visit))))))).
+ intros b len B;apply Cover,Protect;exact B.
+ intros a W;destruct(Saved a W)as(b & len & Rb & C);exists b,len;exact(conj(Cover _ _ Rb)C).
- intros a [W|Fields];[exact(Scratch a W)|right;pose proof(FieldSpan a Fields)as FieldRange;destruct Bounds as(_ & _ & _ & TxEnd & _);lia].
- destruct Published as((Opened & Replay) & Deposit);split;[split;[|exact Replay]|exact Deposit].
exact(placed_creation_process input ctxt s0 k lower en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen
D U P Origin Root (Protect _ _ (or_intror(conj eq_refl eq_refl))) Room Fit BeforeSeen Saved Digit Nib Sponge Bl Arr Floor LowSeen Protect (or_intror(or_intror(or_introl eq_refl))) (or_intror(or_introl eq_refl)) Zero (ex_intro _ target(conj TargetCell TargetQuery)) (or_intror(or_intror(or_intror(or_intror(or_intror eq_refl))))) (ex_intro _ sender(conj SenderCell SenderQuery)) (or_intror(or_intror(or_intror(or_intror(or_introl eq_refl))))) Env (fun a W=>or_intror(or_intror(or_intror(or_introl W)))) AwaySeen Bounds Names (fun s Path Cut=>creation_route_nonce_post en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) protected seen s (fun st=>commit_rows st tx fence)
(path_mapped _ _ _ _ M Root) Named (proj1(proj1 Seed)) Path Cut (Protect _ _ (or_intror(conj eq_refl eq_refl))) Room BeforeSeen
ltac:(intros x y E Q;change(commit_rows(state_frame y)tx fence);now rewrite E)
ltac:(intros x y Ms Data Dom Byte Bound Eval Rx;destruct(Mark x y Ms Data Dom Byte Bound Eval Rx)as(K & Ry & _);exact(conj K Ry))
Nonce (conj TargetTables(proj2 Init))) Replay Opened). }
assert(Calls:creation_call_sites en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen).
{ refine(registered_hash_publication en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen start
M (declaration_base _ _ _ D) Root _ (Protect _ _ (or_intror(conj eq_refl eq_refl))) ltac:(lia) ltac:(lia) ltac:(lia) _ Hashed).
- left;left;apply Included;left;left;right;right;right;right;right;auto.
- intros a W;pose proof(LowSeen a W);pose proof(BeforeSeen a W);lia. }
refine(placed_registered_return en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) protected seen mid val (path_mapped _ _ _ _ M Root) Run Time
(Protect _ _ (or_intror(conj eq_refl eq_refl))) Room BeforeSeen _ _ Named (proj1(proj1 Seed)) Mark (forget_nonce_post en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) protected seen (fun st=>commit_rows st tx fence) Nonce) Calls (conj TargetTables(proj2 Init))).
+ exact(Qz377.installed_frame_words input ctxt s0 k Qz15.entry_call _ en _ D Root (or_introl eq_refl)).
+ intros s t fr Visit Exec;pose proof(reached_return_time _ _ _ _ Visit)as T;change(clock(snd(evaluate(function_body guestFn_process_create_message,en)))<=clock(snd(evaluate(Qz2c4.process_body,s))))in T;rewrite Run,Exec in T;cbn[snd]in T.
refine(Qz9eb.wrapper_frame_record start s t _ fr lower M (Qz45f.declaration_base _ _ _ D)
_ _ (or_introl eq_refl) (reached_trans _ _ _ _ _ _ Root Visit) Exec ltac:(lia)).
* intros a x f args b ls sh Ok At Here Enter Cut Arena;exact(U a x f args b ls sh Ok At Here Enter ltac:(lia) Arena).
* intros tag x scratch frame At Cut S A;exact(P tag x scratch frame At ltac:(lia) S A).

Qed.
End Qz2dc7.

Module Qz2dc8.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.
Import Qzffd Qz7da Qz7d9 Qz7b1 Qz7b3.
Import Qz12c Qz950 Qz87a Qzffc Qz8e Qz339 Qz33b Qz25e.
Import alignment.
Import Qz248 Qzffe Qz1db Qzb2e Qz1d1 Qz2e3 Qz24e Qz505 Qza1 Qz489 Qz785 Qz30f Qz487 Qz256 Qz255.
Import Qz2ef Qzfff Qz1000 Qz7d2 Qz7b4 Qz5d4 Qz5d8 Qz5d7 Qz5d6 Qz432 Qz7da.
Import Qz310 Qz33f Qz1001.
Import Qz1003 Qz9e8 Qz348 Qz1e2.
Import Qzff3 Qzc4 Qzd6 Qz257 Qz34b Qz7ce.
Import Qz1d4.
Import Qzb4 Qz1006 Qz1855 Qz78e.
Import Qz2a08 Qz14c9 Qz7b1 Qz7d9 Qzffd.
Import Qz351 Qz509 Qz8a Qz24f Qz7cf.
Example settled_output_route:unique_route[binding_tail](decl_name "used_before_refund")invoke_message message_continuation.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem reached_settlement_floor {F}(start s:state 64 F) lower bo:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start(lower+1) ->
saved_pair_words Qz15.entry_call start(lower+1) ->reached Qz15.entry_call start message_continuation s ->
lower<=clock s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
exists out,has_word s(strlit "out")out /\w2n bo+88<=w2n out /\w2n out+96<=dimword 64 /\pointer_property(above_floor(w2n out+96))s.
Proof.
intros M B Prior Saved Site Time Name.
destruct(recover_route _ _ _ _ _ _ settled_output_route (proj1 M) Site)as(c & At & q & u & [= <-] & Edge & _ & <-).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ c u settled_output_route C Edge)as(pc & ls & rt & val & z & Entry & Returned & ->).
pose proof Entry as(vs & Args & Look & Tick).
assert(Fn:FLOOKUP guest_table(strlit "process_message_call")=Some([(strlit "msg",One)],(message_wrapper,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
set(en:=set_locals ls(dec_clock c))in *.
assert(W:reached Qz15.entry_call start message_wrapper en)by(eapply reached_child;[exact At|eapply bound_run;exact Entry]).
destruct(message_buffer_allocated en z val C Returned)as(out & -> & Heap & Room).
destruct(returned_message_after_block_record start en z lower out M B Prior Saved W Time Returned)as(b & Hb & Gap & Fit).
change(FLOOKUP(globals z)(strlit "bo")=Some(ValWord bo))in Name;rewrite Name in Hb;injection Hb as <-.
pose proof(message_wrapper_consumes_clock _ _ _ Returned)as Earlier.
destruct(block_record_before_message start en (lower+1) M B Prior Saved W ltac:(change(lower<=clock z)in Time;lia))as(b & h & _ & Hp & _ & Top).
rewrite Heap in Hp;injection Hp as <-.
exists out;split;[apply bind_same|split;[exact Gap|split;[exact Fit|exact(returned_message_heap_floor en z out C Heap Top Returned)]]].
Qed.
End Qz2dc8.

Module Qz2dc9.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.
Import Qzffd Qz7da Qz7d9 Qz7b1 Qz7b3.
Import Qz12c Qz950 Qz87a Qzffc Qz8e Qz339 Qz33b Qz25e.
Import alignment.
Import Qz248 Qzffe Qz1db Qzb2e Qz1d1 Qz2e3 Qz24e Qz505 Qza1 Qz489 Qz78e Qz785 Qz30f Qz487 Qz256 Qz255.
Import Qz2ef Qz1e2 Qzfff Qz1000 Qz7d2 Qz7b4 Qz5d4 Qz5d8 Qz5d7 Qz5d6 Qz432 Qz7da.
Import Qz310 Qz33f.
Import Qz1003 Qz1c6.
Import Qz1004 Qz1005 Qzff3 Qz9b0 Qz342 Qz459 Qzb1 Qz509 Qz30c.
Import Qz10ae Qz2dc8 Qz1006 Qz1001 Qz186b.
Theorem reached_stable_destination {F}(s u:state 64 F) (out:word 64):
mapped s ->pointer_property(above_floor(w2n out+96))s ->
reached receipt_prefix s stable_element_store u ->
exists dst,eval u(log_index_address(strlit "stable_lp"))=Some(ValWord dst) /\w2n out+96<=w2n dst.
Proof.
intros M Floor At.
destruct stable_element_paths as(Closed & Root & Bad & Shapes & Ex).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Root Bad At)as(p & x & Read & Seen & Path).
pose proof(reached_selected _ _ _ _ _ (proj1 M) Seen Read)as Member.
pose proof(in_map read_signature _ _ Member)as Shape;rewrite Shapes in Shape.
assert(Eq:read_signature p=stable_signature)by(destruct Shape as[<-|[<-|[]]];reflexivity).
destruct(stable_read_spine _ Eq)as(rest & -> & Off).
destruct(reach_first _ _ _ _ Path)as[(E & _)|(q & y & E & Next)];[discriminate E|];inversion E;subst.
match goal with V:eval x stable_ptr_read=Some ?val |- _=>
destruct(stable_buffer_read s x out _ val M Floor Seen V)as(data & -> & Older & Hi) end.
destruct(reach_first _ _ _ _ Next)as[(E0 & _)|(q & z & E0 & R0)];[discriminate E0|];inversion E0;subst.
{ pose proof(excluded_reach _ _ Ex zero_log_index (set_var(strlit "stable_lp")(ValWord data)x) _ _ ltac:(exact(path_code _ _ (proj1 M) _ _ Seen)) eq_refl R0)as X;discriminate X. }
match goal with Zero:evaluate(zero_log_index,_)=(None,?z) |- _ =>
destruct(assignment_state _ _ _ _ Zero)as(v & [= <-] & ->) end.
destruct(reach_first _ _ _ _ R0)as[(E1 & _)|(q & w & E1 & R1)];[discriminate E1|];inversion E1;subst.
- lazymatch type of R1 with reached stable_copy_loop ?st _ _=>assert(Init:stable_cursor st data)end.
{ exists 0;split;[apply bind_other;[discriminate|apply bind_same]|split;[apply bind_same|pose proof(w2n_lt data);lia]]. }
lazymatch type of Init with stable_cursor ?st _=>destruct(reachable_stable_cursor st _ data _ (path_mapped _ _ _ _ M Seen) Init R1)as(i & D & I & Fit) end.
exists(data+n2w(i*8))%w;split;[exact(log_index_value u _ data i D I)|rewrite frame_slot_offset by lia;lia].
- exfalso;lazymatch type of R1 with reached ?tail ?st _ _ =>
pose proof(excluded_reach _ _ Ex tail st stable_element_store u
ltac:(eapply child_code;[|exact E1];exact(path_code _ _ (proj1 M) _ _ Seen)) Off R1)as X;discriminate X end.
Qed.
End Qz2dc9.

Module Qz2dca.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.
Import Qzffd Qz7da Qz7d9 Qz7b1 Qz7b3.
Import Qz12c Qz950 Qz87a Qzffc Qz8e Qz339 Qz33b Qz25e.
Import alignment.
Import Qz248 Qzffe Qz1db Qzb2e Qz1d1 Qz2e3 Qz24e Qz505 Qza1 Qz489 Qz785 Qz30f Qz487 Qz256 Qz255.
Import Qz2ef Qzfff Qz1000 Qz7d2 Qz7b4 Qz5d4 Qz5d8 Qz5d7 Qz5d6 Qz432 Qz7da.
Import Qz310 Qz33f Qz1001.
Import Qz9e8 Qz348 Qz1e2.
Import Qzff3 Qzc4 Qzd6 Qz257 Qz34b Qz7ce.
Import Qz1d4.
Import Qzb4 Qz1006 Qz1855 Qz78e.
Import Qz2dc9 Qz1005 Qz1003 Qz10ae Qz186b Qz2dc8.
Lemma receipt_list_before_output {F}(s:state 64 F) (out:word 64) frame p args:
(forall a,cells frame a ->w2n a+8<=w2n out) ->
mapped s -> pointer_property(above_floor(w2n out+96))s ->
calls_here p (strlit "lst_new") args ->
preserves_invocation receipt_prefix s (fun st=>holds frame(memory st)) p (strlit "lst_new") args.
Proof.
intros Low M Floor Here.
intros u b ls rt r v At Live Enter E Done.
assert(Fn:FLOOKUP guest_table(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(function_body guestFn_lst_new,One)))by(vm_compute;reflexivity).
pose proof(path_code _ _ (proj1 M) _ _ At)as Cu;pose proof Enter as(vs & A & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
set(en:=set_locals ls(dec_clock u))in *.
assert(Re:reached receipt_prefix s (function_body guestFn_lst_new)en).
{ eapply reached_child;[exact At|];destruct p;cbn [calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[eapply called_run;exact Enter|eapply bound_run;exact Enter]. }
destruct(observed_output_floor _ _ _ _ _ _ factory_excludes_heap_primitives (proj1 M) receipt_heap_track Floor Re eq_refl)as(hp & Heap & Old & Limit).
apply(holds_local frame (memory en)(memory v));[|exact Live].
intros a Owned;exact(fresh_list_keeps_cell en v hp r a (path_mapped _ _ _ _ M Re) Heap Limit
ltac:(pose proof(Low a Owned);lia) E).
Qed.

Theorem settlement_existing_writers {F}(s:state 64 F) (out:word 64) frame:
mapped s ->pointer_property(above_floor(w2n out+96))s ->
(forall a,cells frame a ->w2n a+8<=w2n out) ->noncounter_receipt_sites s frame ->
(forall p,List.In p(invariant_sites receipt_leaf receipt_prefix) ->receipt_store p=true ->receipt_block_store p=false ->
preserves_phrase receipt_prefix s (fun st=>holds frame(memory st))p) /\
(forall p f args,List.In p(invariant_sites receipt_leaf receipt_prefix) ->receipt_mutator f=true ->calls_here p f args ->
preserves_invocation receipt_prefix s (fun st=>holds frame(memory st))p f args).
Proof.
intros M Floor Older (Writes & Calls);split.
- intros p In Store Counter;destruct(classical_dec(p=stable_length_write))as[->|Other].
+ intros u r v At Live Run Flow;destruct(stable_binding_pointer s u out M Floor At)as(hp & Ptr & Bound & Cap).
apply(holds_local frame (memory u));[|exact Live]. intros a Own;pose proof(Older a Own)as Earlier.
refine(proj2(proj2(mapped_store_effect_before u v _ _ _ a r (path_mapped _ _ _ _ M At)
(increment_eval _ _ _ (n2w 8) Ptr) _ Run))).
rewrite frame_slot_offset by(change(w2n hp<=2952790016)in Cap;change(dimword 64)with 18446744073709551616;lia);lia.
+ destruct(classical_dec(p=stable_element_store))as[->|NotCopy];[|exact(Writes p In Store Other NotCopy Counter)].
intros u r v At Live Run Flow;destruct(reached_stable_destination s u out M Floor At)as(dst & Addr & Bound).
apply(holds_local frame (memory u));[|exact Live]. intros a Own;pose proof(Older a Own)as Earlier.
exact(proj2(proj2(mapped_store_effect_before u v _ _ dst a r (path_mapped _ _ _ _ M At) Addr ltac:(lia) Run))).
- intros p f args In Writer Here;destruct(classical_dec(f=strlit "lst_new"))as[->|Other];[exact(receipt_list_before_output s out frame p args Older M Floor Here)|exact(Calls p f args In Writer Other Here)].
Qed.
End Qz2dca.

Module Qz2dcb.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.
Import Qzffd Qz7da Qz7d9 Qz7b1 Qz7b3.
Import Qz12c Qz950 Qz87a Qzffc Qz8e Qz339 Qz33b Qz25e.
Import alignment.
Import Qz248 Qzffe Qz1db Qzb2e Qz1d1 Qz2e3 Qz24e Qz505 Qza1 Qz489 Qz78e Qz785 Qz30f Qz487 Qz256 Qz255.
Import Qz2ef Qz1e2 Qzfff Qz1000 Qz7d2 Qz7b4 Qz5d4 Qz5d8 Qz5d7 Qz5d6 Qz432 Qz7da.
Import Qz310 Qz33f Qz1001.
Import Qz1003 Qz1c6.
Import Qz10ad Qz10ae Qz1d6.
Import Qz10af Qz10b4 Qz10b0 Qz9b0 Qz342 Qz4b6 Qz2ec Qz509 Qz1832.
Import Qzc4 Qz12c Qz2c0 Qz96.
Local Opaque gas_load.
Lemma receipt_field_value {F} high (s:state 64 F) j dst:
has_word s(strlit "index")(n2w j) ->eval s(receipt_field_address high)=Some(ValWord dst) ->
exists bo arr,FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\gas_cell s bo 32=panSem.Word arr /\
dst=(arr+n2w(16*j+(if high then 8 else 0)))%w.
Proof.
intros Id V;destruct high;cbn [receipt_field_address List.app eval extra.OPT_MMAP] in V;rewrite Id in V;
destruct(eval s(gas_load(strlit "bo")32))as[[[a]|xs|nm xs]|]eqn:A;try discriminate V.
all:destruct(output_read_pointer _ _ _ A)as(bo & Bo & Cell);exists bo,a;split;[exact Bo|split;[exact Cell|]].
- change(Some(ValWord(a+((n2w j*n2w 16)+(n2w 8+n2w 0)))%w)=Some(ValWord dst))in V.
rewrite (proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w in V;injection V as <-;replace(16*j)with(j*16)by lia;reflexivity.
- change(Some(ValWord(a+((n2w j*n2w 16)+n2w 0))%w)=Some(ValWord dst))in V.
rewrite (proj1 WORD_ADD_0),word_mul_n2w in V;injection V as <-;replace(16*j+0)with(j*16)by lia;reflexivity.
Qed.
End Qz2dcb.

Module Qz2dcc.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzf Qzd Qz1dd Qz1d0 Qz15 Qz248 Qz9af Qz7b0 Qz342.
Import words.
Import Qz7d2 Qz7b4 Qz5d5.
Import Qz348 Qz2be Qz9b0 Qz342.
Import Qzff3 Qz7cd Qz7ca Qz33b Qz25e Qzc96 Qzaf Qz9b Qz1e Qz5d4 Qz5d6 Qz1db Qz248 Qz30f Qza14 Qz2ef Qz509 Qz30c Qz459 Qz469 Qz464 Qz1002 Qz10c4 Qzb0 Qzb Qz1a0.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import Qz10db Qzc93 Qzc92 Qz1d4 Qz9c Qz12c Qzc4 Qz8e Qz8a Qz257 Qz197.
Import Qz10dc Qz2790 Qz2dcb Qz10b4 Qz10b0 Qzfff Qz7ce Qz34b Qz1e3.
Local Opaque guestAst guest_table message_wrapper message_continuation.


Import Qzc4 Qz1006 Qzc92.
Example receipt_keeps_block_name:keeps_key(strlit "bo")outside_block_callers receipt_prefix=true.
Proof. vm_compute;reflexivity. Qed.
End Qz2dcc.

Module Qz2dcd.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzf Qzd Qz1dd Qz1d0 Qz15 Qz248 Qz9af Qz7b0 Qz342.
Import words.
Import Qz7d2 Qz7b4 Qz5d5.
Import Qz348 Qz2be Qz9b0 Qz342.
Import Qzff3 Qz7cd Qz7ca Qz33b Qz25e Qzc96 Qzaf Qz9b Qz1e Qz5d4 Qz5d6 Qz1db Qz248 Qz30f Qza14 Qz2ef Qz509 Qz30c Qz459 Qz469 Qz464 Qz1002 Qz10c4 Qzb0 Qzb Qz1a0.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import Qz10db Qzc93 Qzc92 Qz1d4 Qz9c Qz12c Qzc4 Qz8e Qz8a Qz257 Qz197.
Import Qz10dc Qz2790 Qz2dcb Qz10b4 Qz10b0 Qzfff Qz7ce Qz34b Qz1e3.
Local Opaque guestAst guest_table message_wrapper message_continuation.
Import Qz2dcc Qz1833 Qz2790 Qz10be Qz10f8 Qz10f7 Qz1006 Qz954 Qz10d3 Qzff8 Qzff3 Qz96 Qz489 Qz5d6.
Local Opaque guestAst guest_table message_wrapper message_continuation.
(* The two marked receipt field stores are the only field_store_mark sites reachable from the
   receipt prefix. *)
Example field_store_sites:guest_sites field_store_mark receipt_prefix=
[panLang.Store(receipt_field_address false)(receipt_field_source false);panLang.Store(receipt_field_address true)(receipt_field_source true);
panLang.Store(receipt_field_address false)(receipt_field_source false);panLang.Store(receipt_field_address true)(receipt_field_source true)].
Proof. vm_compute;reflexivity. Qed.
Lemma field_site_shape {F}(s w:state 64 F) a e:code s=guest_table ->reached receipt_prefix s (panLang.Store a e) w ->
field_store_mark(panLang.Store a e)=true ->exists high,a=receipt_field_address high /\e=receipt_field_source high.
Proof.
intros C At Mark;pose proof(reached_selected field_store_mark receipt_prefix s w _ C At Mark)as I.
rewrite field_store_sites in I;destruct I as[E|[E|[E|[E|[]]]]];injection E as <- <-;
[exists false|exists true|exists false|exists true];auto.
Qed.
(* Field destinations: both field stores read the caller's index j<n, and the published array
   lies above the block record and below the message output. *)
Lemma field_destinations_from_room {F}(caller:state 64 F)(bo arr out:word 64)(j n:N):
code caller=guest_table ->FLOOKUP(globals caller)(strlit "bo")=Some(ValWord bo) ->has_word caller(strlit "index")(n2w j) ->j<n ->
w2n bo+88<=w2n arr ->w2n arr+16*n+16<=w2n out ->field_destinations caller bo arr.
Proof.
intros C Bo Id Count Above Room a e w dst At Mark Fw D.
destruct(field_site_shape caller w a e C At Mark)as(high & -> & ->).
assert(Iw:has_word w(strlit "index")(n2w j))by(unfold has_word;rewrite(reached_receipt_index high caller w C At);exact Id).
destruct(receipt_field_value high w j dst Iw D)as(b & p & B & Cell & ->).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ C receipt_keeps_block_name At)),Bo in B.
injection B as <-;unfold gas_cell in Cell;unfold field_word in Fw;rewrite Fw in Cell;injection Cell as <-.
intro E;apply(f_equal w2n)in E;pose proof(w2n_lt out)as Top.
destruct high;rewrite !frame_slot_offset in E by lia;lia.
Qed.






(* The receipt array addresses of the matched transaction, with the published array word carried
   from after_receipt_array through the factories, first_system_site (window A), the message
   wrapper (window B) and the receipt prefix (window C, with field_destinations discharged). *)
End Qz2dcd.

Module Qz2dce.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.
Import Qzffd Qz7da Qz7d9 Qz7b1 Qz7b3.
Import Qz12c Qz950 Qz87a Qzffc Qz8e Qz339 Qz33b Qz25e.
Import alignment.
Import Qz248 Qzffe Qz1db Qzb2e Qz1d1 Qz2e3 Qz24e Qz505 Qza1 Qz489 Qz785 Qz30f Qz487 Qz256 Qz255.
Import Qz2ef Qzfff Qz1000 Qz7d2 Qz7b4 Qz5d4 Qz5d8 Qz5d7 Qz5d6 Qz432 Qz7da.
Import Qz310 Qz33f Qz1001.
Import Qz9e8 Qz348 Qz1e2.
Import Qzff3 Qzc4 Qzd6 Qz257 Qz34b Qz7ce.
Import Qz1d4.
Import Qzb4 Qz1006 Qz1855 Qz78e.
Import Qz2dc9 Qz1005 Qz1003 Qz10ae Qz186b Qz2dc8.
Import Qz2dcc Qz1004 Qz2dcb Qz10b0 Qz10b4 Qz10b2 Qz2dcd Qz10d3 Qz10af Qz1833.
Definition receipt_fields_separate {F}(s:state 64 F) frame:=forall high u dst,
reached receipt_prefix s (Store(receipt_field_address high)(receipt_field_source high))u ->
eval u (receipt_field_address high)=Some(ValWord dst) ->forall a,cells frame a ->a<>dst.
Theorem receipt_log_and_array_stores {F}(s:state 64 F) frame:
code s=guest_table ->receipt_fields_separate s frame ->receipt_vector_slots s frame ->
forall p,List.In p(invariant_sites receipt_leaf receipt_prefix) ->receipt_store p=true ->p<>stable_length_write ->
p<>stable_element_store ->receipt_block_store p=false ->preserves_phrase receipt_prefix s(fun st=>holds frame(memory st))p.
Proof.
intros C Fields Slots p In Store Length Element Counter.
assert(L:stable_write_mark p=false)by(destruct(stable_write_mark p)eqn:Test;[apply stable_store_syntax in Test;contradiction|reflexivity]).
assert(El:stable_element_mark p=false).
{ destruct(stable_element_mark p)eqn:Test;[|reflexivity].
assert(J:List.In p(filter stable_element_mark(invariant_sites receipt_leaf receipt_prefix)))by(apply filter_In;auto).
rewrite(proj2 remaining_stores_checked)in J;destruct J as[<-|[]];contradiction. }
assert(J:List.In p(filter direct_receipt_store(invariant_sites receipt_leaf receipt_prefix))).
{ apply filter_In;split;[exact In|unfold direct_receipt_store;now rewrite Store,Counter,L,El]. }
rewrite(proj1 remaining_stores_checked)in J;apply in_map_iff in J as([a e] & <- & Member).
intros u r v At Live Run Flow;cbn [fst snd]in *.
apply(holds_local frame (memory u)(memory v));[|exact Live];intros addr Own.
rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run.
destruct(eval u a)as[[[dst]| |]|]eqn:A;try solve[injection Run as _ <-;reflexivity].
destruct(eval u e)as[value|]eqn:V;[|injection Run as _ <-;reflexivity].
destruct(remaining_receipt_store_shape s u a e value C At Member V)as[w ->].
cbn [ValWord flatten mem_stores]in Run;unfold mem_store in Run.
destruct(classical_dec (pred_set.IN dst (memaddrs u)));injection Run as _ <-;[|reflexivity].
cbn [set_memory memory];rewrite combin.APPLY_UPDATE_THM.
destruct(decide _)as[Eq|Ne];[|reflexivity].
assert(Ne:addr<>dst).
{ destruct Member as[H|[H|[H|[H|[]]]]];injection H as <- <-.
- exact(Fields false _ _ At A addr Own).
- exact(Fields true _ _ At A addr Own).
- exact(pushed_destination_separate false s u frame dst C Slots At A addr Own).
- exact(pushed_destination_separate true s u frame dst C Slots At A addr Own). }
congruence.
Qed.
End Qz2dce.

Module Qz2dcf.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.
Import Qzffd Qz7da Qz7d9 Qz7b1 Qz7b3.
Import Qz12c Qz950 Qz87a Qzffc Qz8e Qz339 Qz33b Qz25e.
Import alignment.
Import Qzffe Qz1db Qzb2e Qz1d1 Qz2e3 Qz24e Qza1 Qz30f Qz487 Qz256 Qz255.
Import Qzfff Qz348 Qz1e2 Qz7b5 Qz9e8.
Import Qz7cf Qz7ce Qz34b Qz2ef.
Import Qz1006 Qz10c5.
Import Qzff3 Qz9b0 Qz9af Qz9f7 Qz342 Qz84f Qz1b8 Qzd5 Qz1dd.
Import Qz248 Qz7d2 Qz5d5 Qz30b Qz30a Qz5d1 Qz309 Qz306 Qz7b4 Qz5d6 ProtectedGlobal Qz30c Qz5d4 Qz5d7 Qz5d8 Qz1001.
Import Qz10be Qz10ce Qz10ba Qz45d Qz257 Qz428 Qz45e Qz10b4 Qz10bb Qz3c6.
Import Qz10af Qz10cf Qz1d4 Qz505 Qz1000 Qz10b3 Qz10d2 Qz489 Qz785 Qz78e Qz9c Qzc4 Qzd6 Qz10b0.
(* The receipt array word bo+32 from the message return to either receipt field store. *)
Import Qz10d3 Qz10d4 Qz2dce Qz10b2.
Lemma receipt_encoder_window {F}(s:state 64 F) (out:word 64) frame p args:
mapped s ->pointer_property(above_floor(w2n out+96))s ->receipt_sponge s out ->
frame_window frame (w2n sponge_frontier)(w2n out) ->calls_here p (strlit "encode_receipt") args ->
preserves_invocation receipt_prefix s (fun st=>holds frame(memory st))p (strlit "encode_receipt") args.
Proof.
intros M Floor Sponge Window Here u b ls rt r v At Live Enter E Done.
assert(Fn:FLOOKUP guest_table(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(function_body guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_code _ _ (proj1 M) _ _ At)as Cu;pose proof Enter as(vs & A & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
assert(Re:reached receipt_prefix s (function_body guestFn_encode_receipt)(set_locals ls(dec_clock u))).
{ eapply reached_child;[exact At|];destruct p;cbn [calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[eapply called_run;exact Enter|eapply bound_run;exact Enter]. }
destruct r as [[| | | |rv|tag err|ev]|];try contradiction.
- destruct(encoder_entry_heap s out M Floor _ Re)as(hp & H & Low & Hi).
pose proof(encoder_entry_layout s M _ Re (proj2 Sponge))as Actual.
apply(holds_local frame (memory(set_locals ls(dec_clock u))));[|exact Live].
intros a Owned;destruct(Window a Owned)as(Bottom & Top).
exact(encoded_receipt_frame _ v hp _ _ _ rv (path_mapped _ _ _ _ M Re) H Hi Actual E a Bottom ltac:(lia)).
- change(tag=strlit "EvmErr")in Done;subst tag.
exfalso;exact(encoder_no_error u args ls rt err v Cu Enter E).
Qed.
Theorem receipt_mutations_and_fields {F}(s:state 64 F) (out:word 64) frame:
mapped s ->pointer_property(above_floor(w2n out+96))s ->receipt_sponge s out ->
frame_window frame (w2n sponge_frontier)(w2n out) ->receipt_fields_separate s frame ->receipt_vector_slots s frame ->
(forall p f args,List.In p(invariant_sites receipt_leaf receipt_prefix) ->(f=strlit "create_ether" \/f=strlit "clear_account_preserving_balance") ->
calls_here p f args ->preserves_invocation receipt_prefix s(fun st=>holds frame(memory st))p f args) ->
noncounter_receipt_sites s frame.
Proof.
intros M Floor Sponge Window Fields Slots Mutators;split;[exact(receipt_log_and_array_stores s frame (proj1 M) Fields Slots)|].
intros p f args In Writer Other Here;unfold receipt_mutator,receipt_writers in Writer.
apply existsb_exists in Writer as(k & K & Eq);apply bool_decide_spec in Eq;subst f.
change(List.In k [strlit "create_ether";strlit "lst_new";strlit "encode_receipt";strlit "lst_push";strlit "clear_account_preserving_balance"])in K.
destruct K as[<-|[<-|[<-|[<-|[<-|[]]]]]].
- exact(Mutators _ _ _ In (or_introl eq_refl) Here).
- contradiction.
- exact(receipt_encoder_window s out frame p args M Floor Sponge Window Here).
- exact(receipt_push_invocation s frame p args (proj1 M) Slots In Here).
- exact(Mutators _ _ _ In (or_intror eq_refl) Here).
Qed.
End Qz2dcf.

Module Qz2dd0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz1e Qz3c6 Qz1d0 Qz1dd Qzf Qz1006 Qz2dca Qz186b Qz1855 Qzb0 Qz96 Qz257 Qzff3 Qzfff Qz78e Qz489 Qz5d4 Qz5d8 Qz30f Qzc4 Qz2ef Qz5d6 Qz1d4 Qz7d2 Qza0 Qz2dcf Qz10be Qz10d4 Qz10b2 Qz45e Qz2dce Qz10b4 Qz10cf.
Open Scope N_scope.
Local Opaque evaluate.




Definition older_receipt_field_accounts {F}(s:state 64 F) frame :=
receipt_fields_separate s frame /\
forall p f args,List.In p(invariant_sites receipt_leaf receipt_prefix) ->
(f=strlit "create_ether" \/f=strlit "clear_account_preserving_balance") ->
calls_here p f args ->preserves_invocation receipt_prefix s(fun st=>holds frame(memory st))p f args.
End Qz2dd0.

Module Qz2dd1.
Import Qz3c6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz14d4 Qz13fc Qz14fe Qz14fd Qz14ff Qz150a Qz150b Qz1459 Qzd71 Qzc9d Qzca8 Qz3ce Qz1d0 Qz1a0 Qz96 Qz45f Qz30c Qz7ca Qza0 Qz9d9 Qz9d Qz45e Qz1e Qz15 Qzf Qzd Qz1dd Qz2ef Qz7cd Qz9b Qzaf Qz957 Qz257 Qz84f Qzd39 Qz432 Qzd16 Qza07 Qzd0b.
Open Scope N_scope.

Import Qz819 Qzc4 Qz12c Qz150d Qz17f6 Qz17f7.

Import Qz17f8 Qz1d4 Qz1006 Qz1755 Qz17fa Qzfff Qz78e.

Import Qz17fc Qzd16 Qza07 Qzd6a.
Import Qz17fb Qzc42 Qza0c Qza12 Qz1457 Qz1448 Qzd78 Qzd7e Qz848 Qzc45 Qz84d Qz1509 Qz13fc.
Import Qz17fd Qzd7b Qz145a Qzf0f Qz14ff.

Import Qz17fe Qz14dd Qz10c4 Qz10c3 Qz970 ProtectedGlobal Qz258 Qz257 Qz9d Qz9c.
Local Abbreviation body:=(function_body guestFn_lst_push).
Import Qz1860.
Definition receipt_read_set {F}(s:state 64 F)(hp:word 64) bs pl rows n bo arr cell(read:word 64->Prop):Prop:=
(forall a,read a ->w2n a+8<=w2n hp) /\ read(bo+n2w 64)%w /\
forall(t:state 64 F)top,heap_ptr_at t top ->w2n hp<=w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,read a ->memory t a=memory s a) ->
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
prior_withdrawal_catalog t bo arr pl rows n bs cell.




Definition separated_receipt_vector {F}(s:state 64 F)l bs pl rows n bo arr cells:=
exists hp data count cap,heap_ptr_at s hp /\w2n hp<=w2n heap_limit /\16*cap<dimword 64 /\count<=cap /\
vector_words s l data count cap /\forall c,cells c ->exists read,
receipt_read_set s hp bs pl rows n bo arr c read /\
(forall off,List.In off [0;8;16] ->~read(l+n2w off)%w) /\
(count<cap ->~read(data+n2w count*n2w 8)%w).
End Qz2dd1.

Module Qz2dd2.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dd Qz26 Qz10d8 Qz1059 Qz953 Qz108e Qzc97 Qz105a Qz1038 Qz102a Qzc93 Qzc92 Qz1d0 Qz30f Qz1029 Qzb Qz15 Qz1e Qzf Qzd Qz1e3 Qz45f Qz7ca Qz87a Qz87e Qz9b Qz1a0 Qz381 Qzb0 Qz1068 Qz96.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz10dc Qz34e Qz310 Qz248 Qz2be Qzff8 Qz9c Qzc4 Qz12c Qz45e Qz7ad Qz459 Qzff3 Qz96.
Import Qz10fc Qz208 Qz1e2 Qzc92.
Import Qz1108 Qz1109 Qz33b Qz2ef Qz10d9 Qz428 Qz3d5.
Import Qz7f8 Qz10e5 Qz1000 Qz7d2 Qz1104 Qz10f2 Qz1b5c Qz5d5 Qz5d6 Qz432 Qz1005 Qz1003 Qz7f7.
Import Qz10e9 Qzd6 Qz1105 Qz1106 Qz1d1 Qza0.
Import Qz12f2 Qz1b60 Qz1b61 Qz1b62 Qzbfc Qzbfd Qz110a Qz108b Qz10ff Qzba4.
Import Qz10e2 Qz174f Qz5dc Qze82 Qzc0 Qz197.

Import Qz1b63 Qz1b64 Qz10b2 Qz10c5 Qz10c3 Qz10c4 Qz10ae Qz970 Qz1004.

Import Qz1b65 Qz10db Qz1002.
Import Qz1b6d Qz1b6c Qz14dd Qz1bd Qz202.
Import Qz1b6e Qz8a Qz2fc Qz5f2.
Import Qz22 Qz2c0 Qzb1.
Import Qz1b6f Qz1b1c.
Import Qz2dd1 Qz150d Qz1b70 ProtectedGlobal Qz258 Qz257 Qz9d Qz3c6.
Example raw_row_catalog_globals:forallb(fun k=>call_global_check k(preserves_key k 5)raw_log_row)decoder_catalog_globals=true.
Proof. vm_compute;reflexivity. Qed.

Lemma receipt_read_set_transport {F}(s t:state 64 F)hp top bs pl rows n bo arr cell read:
receipt_read_set s hp bs pl rows n bo arr cell read ->w2n hp<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,read a ->memory t a=memory s a) ->
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
receipt_read_set t top bs pl rows n bo arr cell read.
Proof.
intros(Below & Count & Frame) Grow D B W K;split;[intros a R;specialize(Below a R);lia|split;[exact Count|]].
intros u stop H Range Du Bu Wu Ku;apply(Frame u stop H ltac:(lia)(eq_trans Du D)(eq_trans Bu B)).
- intros a R;exact(eq_trans(Wu a R)(W a R)).
- intros k In;exact(eq_trans(Ku k In)(K k In)).
Qed.

Definition raw_catalog_storage {F}(s:state 64 F)bo arr pl rows n bs cell l (read:footprint):=
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\leaf_table_slot s bo 40 l /\
read(bo+n2w 40)%w /\vector_storage_frame s l read /\
exists hp,heap_ptr_at s hp /\receipt_read_set s hp bs pl rows n bo arr cell read.

Lemma raw_row_heap_growth {F}(s t:state 64 F)bo l read hp:
mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->leaf_table_slot s bo 40 l ->
vector_storage_frame s l read ->heap_ptr_at s hp ->evaluate(raw_log_row,s)=(None,t) ->
exists top,heap_ptr_at t top /\w2n hp<=w2n top.
Proof.
intros M Bo (Dom & Ptr) (old & data & count & cap & H & Words & Pos & Size & Head & (End & Limit) & _) Hp Run.
unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
destruct(normal_bind _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & rv & z & u & Args & Look & Call & Tail & ->).
assert(Enter:Qz1d0.entry_call s(strlit "lst_push")(receipt_list_args false)pc ls rt).
{ exists vs;split;[exact Args|split;[exact Look|exact(normal_bind_clock _ _ _ _ _ _ _ Run)]]. }
destruct(seq_done _ _ _ _ Tail)as(mid & Store & Step).
destruct(receipt_push_entry false s pc ls rt (proj1 M) Enter)as(actual & Operand & -> & Eq).
pose proof(read_stored_scalar s _ _ _ (gas_address_eval s _ _ _ Bo) Dom Ptr)as Read.
change(eval s(gas_load(strlit "bo")(list_slot_offset false))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
rewrite Eq in Call;destruct Words as(Base & Len & K).
assert(Fit:16*cap<dimword 64)by(change(w2n heap_limit)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct(pushed_list_frontier (log_push_entry s l) z l hp count cap 8 rv M Hp Limit ltac:(lia) Size ltac:(lia)
eq_refl eq_refl Len K Call)as(Frontier & Gain).
destruct(assignment_state _ _ _ _ Step)as(value & _ & ->).
set(stop:=if count<?cap then hp else heap_next hp(n2w(8*cap*2)))in *.
exists stop;split;[unfold heap_ptr_at;change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord stop));rewrite(proj2(store_keeps_bindings _ _ _ _ Store));exact Frontier|lia].
Qed.

Theorem raw_row_catalog_storage {F}(s t:state 64 F)bo arr pl rows n bs cell l read:
mapped s ->raw_catalog_storage s bo arr pl rows n bs cell l read ->
evaluate(raw_log_row,s)=(None,t) ->raw_catalog_storage t bo arr pl rows n bs cell l read.
Proof.
intros M (Bo & Slot & R & Live & hp & H & Reads) Run.
destruct(raw_row_heap_growth s t bo l read hp M Bo Slot Live H Run)as(top & T & Grow).
destruct(raw_log_row_separated s t bo l read M Bo Slot Live Run)as(New & Keep).
assert(Keys:forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof raw_row_catalog_globals as All;rewrite forallb_forall in All.
exact(full_globals_sound k _ (preserves_key_sound k 5) raw_log_row (All k In)s t _ (proj1 M) Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split;[rewrite Keys by(unfold decoder_catalog_globals;cbn;tauto);exact Bo|split].
- destruct Slot as(Dom & V);split;[now rewrite D|unfold gas_cell;rewrite Keep by exact R;exact V].
- split;[exact R|split;[exact New|exists top;split;[exact T|exact(receipt_read_set_transport s t hp top bs pl rows n bo arr cell read Reads Grow D B Keep Keys)]]].
Qed.
End Qz2dd2.

Module Qz2dd3.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dd Qz26 Qz10d8 Qz1059 Qz953 Qz108e Qzc97 Qz105a Qz1038 Qz102a Qzc93 Qzc92 Qz1d0 Qz30f Qz1029 Qzb Qz15 Qz1e Qzf Qzd Qz1e3 Qz45f Qz7ca Qz87a Qz87e Qz9b Qz1a0 Qz381 Qzb0 Qz1068 Qz96.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz10dc Qz34e Qz310 Qz248 Qz2be Qzff8 Qz9c Qzc4 Qz12c Qz45e Qz7ad Qz459 Qzff3 Qz96.
Import Qz10fc Qz208 Qz1e2 Qzc92.
Import Qz1108 Qz1109 Qz33b Qz2ef Qz10d9 Qz428 Qz3d5.
Import Qz7f8 Qz10e5 Qz1000 Qz7d2 Qz1104 Qz10f2 Qz1b5c Qz5d5 Qz5d6 Qz432 Qz1005 Qz1003 Qz7f7.
Import Qz10e9 Qzd6 Qz1105 Qz1106 Qz1d1 Qza0.
Import Qz12f2 Qz1b60 Qz1b61 Qz1b62 Qzbfc Qzbfd Qz110a Qz108b Qz10ff Qzba4.
Import Qz10e2 Qz174f Qz5dc Qze82 Qzc0 Qz197.

Import Qz1b63 Qz1b64 Qz10b2 Qz10c5 Qz10c3 Qz10c4 Qz10ae Qz970 Qz1004.

Import Qz1b65 Qz10db Qz1002.
Import Qz1b6d Qz1b6c Qz14dd Qz1bd Qz202.
Import Qz1b6e Qz8a Qz2fc Qz5f2.
Import Qz22 Qz2c0 Qzb1.
Import Qz1b6f Qz1b1c.
Import Qz2dd1 Qz150d Qz1b70 ProtectedGlobal Qz258 Qz257 Qz9d Qz3c6.
Import Qz2dd2 Qz1b71 Qz1b72 Qz5cd.
Definition receipt_catalog_pair {F}(s:state 64 F)bo arr pl rows n bs c raw stable read:=
raw_catalog_storage s bo arr pl rows n bs c raw read /\leaf_table_slot s bo 72 stable /\
vector_storage_frame s raw(receipt_vector_cells bo stable) /\vector_storage_frame s stable read.

Lemma raw_row_catalog_pair {F}(s t:state 64 F)bo arr pl rows n bs c raw stable read:
mapped s ->receipt_catalog_pair s bo arr pl rows n bs c raw stable read ->
evaluate(raw_log_row,s)=(None,t) ->receipt_catalog_pair t bo arr pl rows n bs c raw stable read.
Proof.
intros M (Raw & Slot & Peer & Stable) Run.
pose proof(raw_row_catalog_storage s t bo arr pl rows n bs c raw read M Raw Run)as New.
destruct Raw as(Bo & RawSlot & _ & Vec & hp & H & _).
destruct(raw_row_heap_growth s t bo raw read hp M Bo RawSlot Vec H Run)as(top & Top & Grow).
destruct(raw_log_row_separated s t bo raw _ M Bo RawSlot Peer Run)as(Next & Keep).
assert(Credit:allocated_through(w2n hp)(globals t)).
{ destruct Next as(last & data & count & cap & L & _ & _ & _ & _ & (_ & Limit) & _).
unfold heap_ptr_at in L,Top;rewrite Top in L;injection L as <-;exists top;auto. }
split;[exact New|split;[split|split]].
- rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 Slot).
- unfold gas_cell;rewrite Keep by(right;left;reflexivity);exact(proj2 Slot).
- exact Next.
- apply(transport_vector_frame s t stable read hp Stable H Credit).
intros off In;apply Keep;right;right;exists off;auto.
Qed.

Theorem raw_loop_catalog_pair {F}(s t:state 64 F)bo arr pl rows n bs c raw stable read:
mapped s ->receipt_catalog_pair s bo arr pl rows n bs c raw stable read ->
evaluate(raw_log_loop,s)=(None,t) ->receipt_catalog_pair t bo arr pl rows n bs c raw stable read.
Proof.
intros M Live Run.
set(I:=fun u:state 64 F=>mapped u /\receipt_catalog_pair u bo arr pl rows n bs c raw stable read).
enough(Final:I t)by exact(proj2 Final).
refine(normal_while_invariant I _ raw_log_row eq_refl _ _ s t (conj M Live) Run).
- intros u Inv;exact Inv.
- intros u z (Mu & Pair) E;exact(conj(mapped_preserved _ _ _ _ E Mu)(raw_row_catalog_pair u z _ _ _ _ _ _ _ _ _ _ Mu Pair E)).
Qed.
End Qz2dd3.

Module Qz2dd4.
Import Qzc4 Qz150d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15 Qz1d0 Qzf Qzd Qzb Qz1e Qz2ef Qz1e3 Qz45f Qz26 Qz459 Qz1dd Qz7ca Qz953 Qz30c Qz1e2 Qzcfb Qz208 Qzd37 Qzd35 Qz9ab Qz150d Qz1752 Qz1753 Qzd6a Qz12c Qz1a0 Qz9b Qza16 Qz248.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import Qz1855 Qz2ab Qz250 Qz257 ProtectedGlobal Qz256 Qz17fa Qz1755 Qz9d9 Qzb0.
Import extra.
Import Qz1488 Qz1856 Qza1 Qz1e Qz30f Qz505 Qza2 Qz15 Qz1006 Qz78e Qz487 Qz10af.

Import Qz1857 Qz1000 Qz30a Qz306 Qz5d8 Qz633 Qz432 Qz483 Qz96.
Import Qz1858 Qz10ce Qz428 Qz45e Qz10d3 Qz10cf Qz10ba.

Import Qz185b Qz185c Qz10b0 Qz10be Qzfff Qz489 Qz1003 Qz1005.
Import Qz1d4 Qz785 Qz45d.
Local Abbreviation encoder:=(function_body guestFn_encode_receipt).
Import Qz185d Qz180e Qz157f Qz24e Qz10af Qz185b Qz10ae.
Import Qz185e Qz10b3 Qz10b4 Qz10b1 Qz1000 Qz10ba Qz10b2.
Import Qz10c4 Qz185f.
Import Qz1860 Qz1ba Qzc4 Qz17fe Qz10b0.

Import Qz785.
Definition push_unit stable tail:=DecCall(list_slot_name stable) One(strlit "lst_push")(receipt_list_args stable)(Seq(pushed_store stable)tail).
Definition vector_tail stable:=match filter push_command(invariant_sites receipt_leaf(receipt_part stable))with
|[DecCall _ _ _ _ (Seq _ q)]=>q|_=>Skip end.






Definition residual_field_stores:=List.firstn 2 Qz185d.residual_stores.
End Qz2dd4.

Module Qz2dd5.
Import Qz2dd1.
Import Qzc4 Qz150d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15 Qz1d0 Qzf Qzd Qzb Qz1e Qz2ef Qz1e3 Qz45f Qz26 Qz459 Qz1dd Qz7ca Qz953 Qz30c Qz1e2 Qzcfb Qz208 Qzd37 Qzd35 Qz9ab Qz150d Qz1752 Qz1753 Qzd6a Qz12c Qz1a0 Qz9b Qza16 Qz248.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import Qz1855 Qz2ab Qz250 Qz257 ProtectedGlobal Qz256 Qz17fa Qz1755 Qz9d9 Qzb0.
Import extra.
Import Qz1488 Qz1856 Qza1 Qz1e Qz30f Qz505 Qza2 Qz15 Qz1006 Qz78e Qz487 Qz10af.

Import Qz1857 Qz1000 Qz30a Qz306 Qz5d8 Qz633 Qz432 Qz483 Qz96.
Import Qz1858 Qz10ce Qz428 Qz45e Qz10d3 Qz10cf Qz10ba.

Import Qz185b Qz185c Qz10b0 Qz10be Qzfff Qz489 Qz1003 Qz1005.
Import Qz1d4 Qz785 Qz45d.
Local Abbreviation encoder:=(function_body guestFn_encode_receipt).
Import Qz185d Qz180e Qz157f Qz24e Qz10af Qz185b Qz10ae.
Import Qz185e Qz10b3 Qz10b4 Qz10b1 Qz1000 Qz10ba Qz10b2.
Import Qz10c4 Qz185f.
Import Qz1860 Qz1ba Qzc4 Qz17fe Qz10b0.
Import Qz2dd4 Qz1757 Qz1859 Qz1856 Qz1e Qz785 Qz489.
Section Walk.
Context {F:Type}(stable:bool)(caller x:state 64 F)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation root:=(receipt_part stable).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs cells).
Hypothesis Mc:mapped caller.
Hypothesis Cells:exists c,cells c.
Hypothesis Piece:if stable then reached receipt_prefix caller stable_push x else x=caller.
Hypothesis Pl:w2n sponge_frontier<=w2n pl.
Hypothesis Order:w2n pl+64<=w2n bo.
Hypothesis Scratch:keccak_scratch_layout x sponge_state_address sponge_pad_address sponge_frontier.
Hypothesis Fields:forall q,List.In q residual_field_stores ->preserves_phrase root x inv q.
Hypothesis Accounts:forall p f args,
(f=strlit "create_ether" \/ f=strlit "clear_account_preserving_balance") ->
calls_here p f args ->forall s pc ls rt rv z,reached root x p s ->inv s ->
Qz1d0.entry_call s f args pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) ->inv z.
Hypothesis Geo:forall s l,reached root x (push_unit stable(vector_tail stable))s ->inv s ->
eval s(gas_load(strlit "bo")(list_slot_offset stable))=Some(ValWord l) ->separated_receipt_vector s l bs pl rows n bo arr cells.




End Walk.
End Qz2dd5.

Module Qz2dd6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2dd1.
Import Qz15 Qz1d0 Qzf Qzd Qzb Qz1e Qz2ef Qz1e3 Qz45f Qz26 Qz459 Qz1dd Qz7ca Qz953 Qz30c Qz1e2 Qzcfb Qz208 Qzd37 Qzd35 Qz9ab Qz150d Qz1752 Qz1753 Qzd6a Qz12c Qz1a0 Qz9b Qza16 Qz248.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import Qz1855 Qz2ab Qz250 Qz257 ProtectedGlobal Qz256 Qz17fa Qz1755 Qz9d9 Qzb0.
Import extra.
Import Qzfff Qz1488 Qz1856 Qza1 Qz1e Qz30f Qz505 Qza2 Qz15 Qz1006 Qz78e Qz489 Qz487.

Import Qz1857 Qz1000 Qz30a Qz306 Qz5d8 Qz633 Qz432 Qz483 Qz96.
Import Qz1858 Qz10ce Qz428 Qz45e Qz10d3 Qz10cf Qz10ba.
Import Qz1757 Qz185c Qz1756 Qz1db Qz10be Qz34b Qz348 Qz250 Qz7b0 Qz2c1.
Import Qz185d.
Import Qz185e.
Import Qz2dd5 Qz2dd4 Qz1860 Qz2d73 Qz1862 Qz1e33 Qz180e Qz10b4 Qz10b0 Qz185b Qzc4 Qz10af Qz10b2 Qzd83.
Section Settlement.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop)(first:state 64 F).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs cells).










End Settlement.
End Qz2dd6.

Module Qz2dd7.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d0 Qz1d1 Qz509 Qz34e Qz248 Qzf Qzd Qz3bc Qz459.

Local Opaque evaluate guest_table guestAst.
Section Enclosing.
Variables owner mark:prog 64->bool.
Variable allowed:funname->bool.
Fixpoint enclosing_on_spine(p:prog 64):option(prog 64):=
if owner p then Some p else if mark p then None else match p with
|Dec _ _ _ b=>enclosing_on_spine b
|Seq a b=>if excludes_site mark allowed a then enclosing_on_spine b else None
|DecCall _ _ f _ b=>if allowed f then enclosing_on_spine b else None
|_=>None end.
Hypothesis closed:forallb(excluded_entry mark allowed)(functions guestAst)=true.
Theorem enclosing_on_spine_sound {F} p outer:enclosing_on_spine p=Some outer ->
forall(s u:state 64 F)q,code s=guest_table ->reached p s q u ->mark q=true ->
exists v,caller_path owner outer v p s /\reached outer v q u.
Proof.
revert outer;induction p;intros outer Check st last goal Code Path Hit;cbn[enclosing_on_spine]in Check;
destruct(owner _)eqn:Own in Check;try solve[injection Check as <-;exists st;split;[now apply at_mark|exact Path]];
destruct(mark _)eqn:Miss in Check;try discriminate Check;
destruct(reach_first _ _ _ _ Path)as[(<- & <-)|(body & t & Edge & Within)];try solve[rewrite Miss in Hit;discriminate];
pose proof(child_code _ _ _ _ Code Edge)as Ct.
- inversion Edge;subst;destruct(IHp outer Check _ _ _ Ct Within Hit)as(v & Before & Inside).
exists v;split;[eapply after_dec;[exact Own|eassumption|reflexivity|exact Before]|exact Inside].
- destruct(excludes_site mark allowed p1)eqn:Safe in Check;[|discriminate Check].
inversion Edge;subst.
+ pose proof(excluded_reach mark allowed closed _ _ _ _ Ct Safe Within);congruence.
+ destruct(IHp2 outer Check _ _ _ Ct Within Hit)as(v & Before & Inside).
exists v;split;[eapply after_seq;[exact Own|eassumption|exact Before]|exact Inside].
- destruct(allowed _)eqn:Safe in Check;[|discriminate Check].
inversion Edge;subst.
+ match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body mark allowed closed _ _ _ _ _ _ Code E Safe)as Bad end.
pose proof(excluded_reach mark allowed closed _ _ _ _ Ct Bad Within);congruence.
+ destruct(IHp outer Check _ _ _ Ct Within Hit)as(v & Before & Inside).
exists v;split;[eapply after_bind;[exact Own|eassumption|eassumption|reflexivity|reflexivity|exact Before]|exact Inside].
Qed.
End Enclosing.
End Qz2dd7.

Module Qz2dd8.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dd Qz26 Qz10d8 Qz1059 Qz953 Qz108e Qzc97 Qz105a Qz1038 Qz102a Qzc93 Qzc92 Qz1d0 Qz30f Qz1029 Qzb Qz15 Qz1e Qzf Qzd Qz1e3 Qz45f Qz7ca Qz87a Qz87e Qz9b Qz1a0 Qz381 Qzb0 Qz1068 Qz96.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz10dc Qz34e Qz310 Qz2be Qzff8 Qz9d Qz9c Qzc4 Qz12c Qz45e Qz7ad Qz459 Qzff3 Qz257 Qz96.
Import Qz10fc Qz208 Qz1e2 Qzc92.
Import Qz1108 Qz1109 Qz33b Qz2ef Qz10d9 Qz428 Qz3d5.
Import Qz7f8 Qz10e5 Qz1000 Qz7d2 Qz1104 Qz10f2 Qz1b5c Qz5d5 Qz5d6 Qz432 Qz1005 Qz1003 Qz7f7.
Import Qz10e9 Qzd6 Qz1105 Qz1106 Qz1d1 Qza0.
Import Qz12f2 Qz1b60 Qz1b61 Qz1b62 Qzbfc Qzbfd Qz110a Qz108b Qz10ff Qzba4.
Import Qz10e2 Qz174f Qz5dc Qze82 Qzc0 Qz197.

Import Qz1b63 Qz1b64 Qz10b2 Qz10c5 Qz10c3 Qz10c4 Qz10ae Qz970 Qz1004.

Import Qz1b65 Qz10db Qz1002.
Import Qz1b6d Qz1b6c Qz14dd Qz1bd Qz202.
Import Qz1b6e Qz8a Qz2fc Qz5f2.
Import Qz22 Qzb1.
Import Qz1b6f Qz5cd Qz2c0 Qz248.
Import Qz509.
Import Qz1b73 Qz2dd2 Qz2dd1 Qz1b1c Qz3c6.
Local Lemma at_raw_binding {F}(s u:state 64 F)q:
code s=guest_table ->reached raw_log_row s q u ->raw_push_mark q=true ->u=s.
Proof.
intros C At Mark;destruct(reach_first _ _ _ _ At)as[(_ & Eq)|(child & v & E & Next)];[congruence|].
exfalso;enough(Off:excludes_site raw_push_mark outside_transaction child=true).
{ pose proof(excluded_reach _ _ (proj1 raw_push_closed) child v q u (child_code _ _ _ _ C E) Off Next);congruence. }
unfold raw_log_row in E;inversion E;subst;[eapply excluded_body;[exact(proj1 raw_push_closed)|exact C|eassumption|reflexivity]|reflexivity].
Qed.
Theorem reached_raw_catalog_storage {F}(s u:state 64 F)q bo arr pl rows n bs c l read:
mapped s ->raw_catalog_storage s bo arr pl rows n bs c l read ->
reached raw_log_loop s q u ->raw_push_mark q=true ->raw_catalog_storage u bo arr pl rows n bs c l read.
Proof.
intros M Live At Mark;remember(clock s)as fuel;revert s M Live At Heqfuel.
induction fuel as[n0 IH]using(well_founded_induction N.lt_wf_0);intros s M Live At ->.
destruct(reach_first _ _ _ _ At)as[(Eq & _)|(child & v & E & Next)];[subst q;discriminate Mark|].
unfold raw_log_loop in E;inversion E;subst.
- rewrite(at_raw_binding(dec_clock s)u q(proj1 M)Next Mark);exact Live.
- match goal with H:?r=None \/?r=Some panSem.Continue |- _=>destruct H as[->| ->]end.
+ match goal with Run:evaluate(raw_log_row,dec_clock s)=(None,?z) |- _=>
pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock z<=clock s-1)in Drop;
exact(IH(clock z) ltac:(lia) z (mapped_preserved _ _ _ _ Run M)
(raw_row_catalog_storage(dec_clock s) z bo arr pl rows n bs c l read M Live Run) Next eq_refl)end.
+ exfalso;match goal with H:evaluate(raw_log_row,_)=(Some panSem.Continue,_) |- _=>exact(byte_flow_sound raw_log_row eq_refl _ _ _ H)end.
Qed.
Local Opaque raw_log_tail.
End Qz2dd8.

Module Qz2dd9.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dd Qz26 Qz10d8 Qz1059 Qz953 Qz108e Qzc97 Qz105a Qz1038 Qz102a Qzc93 Qzc92 Qz1d0 Qz30f Qz1029 Qzb Qz15 Qz1e Qzf Qzd Qz1e3 Qz45f Qz7ca Qz87a Qz87e Qz9b Qz1a0 Qz381 Qzb0 Qz1068 Qz96.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz10dc Qz34e Qz310 Qz2be Qzff8 Qz9d Qz9c Qzc4 Qz12c Qz45e Qz7ad Qz459 Qzff3 Qz257 Qz96.
Import Qz10fc Qz208 Qz1e2 Qzc92.
Import Qz1108 Qz1109 Qz33b Qz2ef Qz10d9 Qz428 Qz3d5.
Import Qz7f8 Qz10e5 Qz1000 Qz7d2 Qz1104 Qz10f2 Qz1b5c Qz5d5 Qz5d6 Qz432 Qz1005 Qz1003 Qz7f7.
Import Qz10e9 Qzd6 Qz1105 Qz1106 Qz1d1 Qza0.
Import Qz12f2 Qz1b60 Qz1b61 Qz1b62 Qzbfc Qzbfd Qz110a Qz108b Qz10ff Qzba4.
Import Qz10e2 Qz174f Qz5dc Qze82 Qzc0 Qz197.

Import Qz1b63 Qz1b64 Qz10b2 Qz10c5 Qz10c3 Qz10c4 Qz10ae Qz970 Qz1004.

Import Qz1b65 Qz10db Qz1002.
Import Qz1b6d Qz1b6c Qz14dd Qz1bd Qz202.
Import Qz1b6e Qz8a Qz2fc Qz5f2.
Import Qz22 Qzb1.
Import Qz1b6f Qz5cd Qz2c0 Qz248.
Import Qz509.
Import Qz1b73 Qz2dd2 Qz2dd1 Qz1b1c Qz3c6.
Import Qz2dd4 Qz185d Qz2dd7 Qz2dd8 Qz17f3.
Definition raw_loop_parent(p:prog 64):=match p with Seq(While _ row) _=>raw_push_mark row|_=>false end.
Definition enclosing_raw_site:=enclosing_on_spine raw_loop_parent raw_push_mark outside_transaction(receipt_part false).
Definition after_raw_loop:=match enclosing_raw_site with Some(Seq _ tail)=>tail|_=>Skip end.
End Qz2dd9.

Module Qz2dda.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d0 Qz1d1 Qz509 Qz34e Qz248 Qzf Qzd Qz3bc Qz459.

Local Opaque evaluate guest_table guestAst.
Section Replace.
Variable mark:prog 64->bool.
Variable replacement:prog 64.
Definition rebuild_unmarked(build:prog 64->prog 64)(rest:option(prog 64)):=
match rest with Some q=>if mark(build q)then None else Some(build q)|None=>None end.
Fixpoint replace_spine(p:prog 64):option(prog 64):=
if mark p then Some replacement else match p with
|Dec k sh e b=>rebuild_unmarked(Dec k sh e)(replace_spine b)
|Seq a b=>rebuild_unmarked(Seq a)(replace_spine b)
|DecCall k sh f args b=>rebuild_unmarked(DecCall k sh f args)(replace_spine b)
|_=>None end.

Theorem replaced_caller_path {F} target(u s:state 64 F)p:
caller_path mark target u p s ->mark replacement=true ->
forall new,replace_spine p=Some new ->caller_path mark replacement u new s.
Proof.
intros Path Hit;induction Path;intros new Check;cbn[replace_spine]in Check;try rewrite H in Check.
- destruct target;cbn[replace_spine]in Check;rewrite H in Check;injection Check as <-;apply at_mark;exact Hit.
- destruct(replace_spine b)as[next|]eqn:R;cbn[rebuild_unmarked]in Check;[|discriminate Check].
destruct(mark(Dec k sh e next))eqn:Off in Check;[discriminate Check|injection Check as <-].
eapply after_dec;[exact Off|eassumption|assumption|apply IHPath;reflexivity].
- destruct(replace_spine b)as[next|]eqn:R;cbn[rebuild_unmarked]in Check;[|discriminate Check].
destruct(mark(Seq a next))eqn:Off in Check;[discriminate Check|injection Check as <-].
eapply after_seq;[exact Off|eassumption|apply IHPath;reflexivity].
- destruct(replace_spine q)as[next|]eqn:R;cbn[rebuild_unmarked]in Check;[|discriminate Check].
destruct(mark(DecCall k sh f args next))eqn:Off in Check;[discriminate Check|injection Check as <-].
eapply after_bind;[exact Off|eassumption|eassumption|assumption|assumption|apply IHPath;reflexivity].
Qed.
End Replace.
End Qz2dda.

Module Qz2ddb.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dd Qz26 Qz10d8 Qz1059 Qz953 Qz108e Qzc97 Qz105a Qz1038 Qz102a Qzc93 Qzc92 Qz1d0 Qz30f Qz1029 Qzb Qz15 Qz1e Qzf Qzd Qz1e3 Qz45f Qz7ca Qz87a Qz87e Qz9b Qz1a0 Qz381 Qzb0 Qz1068 Qz96.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz10dc Qz34e Qz310 Qz2be Qzff8 Qz9d Qz9c Qzc4 Qz12c Qz45e Qz7ad Qz459 Qzff3 Qz257 Qz96.
Import Qz10fc Qz208 Qz1e2 Qzc92.
Import Qz1108 Qz1109 Qz33b Qz2ef Qz10d9 Qz428 Qz3d5.
Import Qz7f8 Qz10e5 Qz1000 Qz7d2 Qz1104 Qz10f2 Qz1b5c Qz5d5 Qz5d6 Qz432 Qz1005 Qz1003 Qz7f7.
Import Qz10e9 Qzd6 Qz1105 Qz1106 Qz1d1 Qza0.
Import Qz12f2 Qz1b60 Qz1b61 Qz1b62 Qzbfc Qzbfd Qz110a Qz108b Qz10ff Qzba4.
Import Qz10e2 Qz174f Qz5dc Qze82 Qzc0 Qz197.

Import Qz1b63 Qz1b64 Qz10b2 Qz10c5 Qz10c3 Qz10c4 Qz10ae Qz970 Qz1004.

Import Qz1b65 Qz10db Qz1002.
Import Qz1b6d Qz1b6c Qz14dd Qz1bd Qz202.
Import Qz1b6e Qz8a Qz2fc Qz5f2.
Import Qz22 Qzb1.
Import Qz1b6f Qz5cd Qz2c0 Qz248.
Import Qz509.
Import Qz1b73 Qz2dd2 Qz2dd1 Qz1b1c Qz3c6.
Import Qz2dd4 Qz185d Qz2dd7 Qz2dd8 Qz17f3.
Import Qz2dd9 Qz1b75 Qz2dda Qz2dd3 Qz185b Qzfff Qz24e ProtectedGlobal Qz258 Qz348 Qz1b74 Qz1b72 Qze0d Qz150d.
Definition stable_loop_owner:=enclosing_on_spine raw_loop_parent stable_push_mark outside_transaction receipt_prefix.
Definition after_receipt_rows:=match stable_loop_owner with Some(Seq _ tail)=>tail|_=>Skip end.
Example stable_loop_routes:
stable_loop_owner=Some(Seq raw_log_loop after_receipt_rows) /\
replace_spine raw_loop_parent(Seq raw_log_loop after_raw_loop)receipt_prefix=Some(receipt_part false) /\
enclosing_on_spine stable_push_mark stable_push_mark outside_transaction after_receipt_rows=Some stable_push /\
replace_spine stable_push_mark stable_site after_receipt_rows=Some raw_log_tail /\
excludes_site stable_push_mark outside_transaction raw_log_loop=true /\
excludes_site stable_push_mark outside_transaction(Seq(pushed_store true)(vector_tail true))=true /\
stable_push=push_unit true(vector_tail true).
Proof. vm_compute;repeat split;reflexivity. Qed.

Example stable_copy_keys:
forallb(fun k=>globals_check k(preserves_key k 5)(before_mark stable_push_mark after_receipt_rows))decoder_catalog_globals=true.
Proof. vm_compute;reflexivity. Qed.

Lemma stable_root_only {F}(s t:state 64 F)q:code s=guest_table ->
reached stable_push s q t ->stable_push_mark q=true ->t=s.
Proof.
intros C At Mark;destruct(reach_first _ _ _ _ At)as[(_ & Eq)|(child & v & E & Next)];[congruence|].
destruct stable_loop_routes as(_ & _ & _ & _ & _ & Safe & Shape).
exfalso;enough(Off:excludes_site stable_push_mark outside_transaction child=true).
{ pose proof(excluded_reach _ _ (proj1 ProofBatch0081.Qz1b75.exclude_stable_push) child v q t (child_code _ _ _ _ C E) Off Next);congruence. }
rewrite Shape in E;unfold push_unit in E;inversion E;subst;
[eapply excluded_body;[exact(proj1 ProofBatch0081.Qz1b75.exclude_stable_push)|exact C|eassumption|reflexivity]|exact Safe].
Qed.
End Qz2ddb.

Module Qz2ddc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2dd1.
Import Qz15 Qz1d0 Qzf Qzd Qzb Qz1e Qz2ef Qz1e3 Qz45f Qz26 Qz459 Qz1dd Qz7ca Qz953 Qz30c Qz1e2 Qzcfb Qz208 Qzd37 Qzd35 Qz9ab Qz150d Qz1752 Qz1753 Qzd6a Qz12c Qz1a0 Qz9b Qza16 Qz248.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import Qz1855 Qz2ab Qz250 Qz257 ProtectedGlobal Qz256 Qz17fa Qz1755 Qz9d9 Qzb0.
Import extra.
Import Qzfff Qz1488 Qz1856 Qza1 Qz1e Qz30f Qz505 Qza2 Qz15 Qz1006 Qz78e Qz489 Qz487.

Import Qz1857 Qz1000 Qz30a Qz306 Qz5d8 Qz633 Qz432 Qz483 Qz96.
Import Qz1858 Qz10ce Qz428 Qz45e Qz10d3 Qz10cf Qz10ba.
Import Qz1757 Qz185c Qz1756 Qz1db Qz10be Qz34b Qz348 Qz250 Qz7b0 Qz2c1.
Import Qz185d.
Import Qz185e.
Import Qz2dd5 Qz2dd4 Qz1860 Qz2d73 Qz1862 Qz1e33 Qz180e Qz10b4 Qz10b0 Qz185b Qzc4 Qz10af Qz10b2 Qzd83.
Import Qz2ddb Qz2dd3 Qz1b75 Qz2dd6 Qz2dd9 Qz2dd2 Qz1b73 Qz1b6f Qz1d1.
Section Sites.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64)(first:state 64 F).
Local Abbreviation cells:=(fun c:word 64=>c=ws).




End Sites.
End Qz2ddc.

Module Qz2ddd.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Open Scope N_scope.

Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Local Opaque guestAst guest_table.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzc44 Qza01.
Import Qz1148 Qzb05.
Import Qz114a Qz114b Qzcfb Qzcf9 Qza0.
Import Qz312.
Definition system_launch_operand {F}(sys:state 64 F):=forall target,has_word sys(strlit "target")target ->forall launch,
reached(function_body guestFn_process_unchecked_system_transaction)sys process_launch_tail launch ->
memory launch target=memory sys target ->installed_index_miss launch target.
Definition prior_system_operand {F}(start sys:state 64 F):=forall b first target,
reached Qz15.entry_call start beacon_call_site b ->reached beacon_call_site b (function_body guestFn_process_unchecked_system_transaction)first ->
state_frame first=state_frame b ->after_system_return beacon_args b after_beacon first sys ->
has_word sys(strlit "target")target ->memory sys target=memory first target.
Theorem initialized_system_launch_operand input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock sys ->prior_system_operand start sys ->system_launch_operand sys.
Proof.
intros D start Sys U P T Prior target Name launch R E.
destruct(system_beacon_operand input ctxt s0 k sys lower target D Sys Name T U P)as(b & B & From & Miss).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(direct_system_entry beacon_args after_beacon b sys (path_mapped _ _ _ _ M B) From)as(first & First & Frame & Cases).
apply(Miss process_launch_tail launch (reached_trans _ _ _ _ _ _ Sys R));rewrite E.
destruct Cases as[<-|Later];[|rewrite(Prior b first target B First Frame Later Name)].
all:exact(f_equal(fun st:state 64 _=>memory st target)Frame).
Qed.
End Qz2ddd.

Module Qz2dde.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.
Import Qzffd Qz7da Qz7d9 Qz7b1 Qz7b3.
Import Qz12c Qz950 Qz87a Qzffc Qz8e Qz339 Qz33b Qz25e.
Import alignment.
Import Qz248 Qzffe Qz1db Qzb2e Qz1d1 Qz2e3 Qz24e Qz505 Qza1 Qz489 Qz785 Qz30f Qz487 Qz256 Qz255.
Import Qz2ef Qzfff Qz1000 Qz7d2 Qz7b4 Qz5d4 Qz5d8 Qz5d7 Qz5d6 Qz432 Qz7da.
Import Qz310 Qz33f Qz1001.
Import Qz1003 Qz9e8 Qz348 Qz1e2.
Import Qzff3 Qzc4 Qzd6 Qz257 Qz34b Qz7ce.
Import Qz1d4.
Import Qzb4 Qz1006 Qz1855 Qz78e.
Lemma receipt_counter_other_word {F}(s t:state 64 F) bo off n name r:
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->off<dimword 64 ->n<dimword 64 ->off<>n ->
evaluate(accumulate n name,s)=(r,t) ->memory t(bo+n2w off)%w=memory s(bo+n2w off)%w.
Proof.
intros Bo Fit Bound Apart W;unfold accumulate in W.
set(e:=Op asm.Add [gas_load(strlit "bo")n;Var Local name]:exp 64)in *.
pose proof(gas_address_eval s (strlit "bo") bo n Bo) as A.
destruct(eval s e)as[v|]eqn:V.
2:{ rewrite evaluate_eqn in W;cbn [evaluate_body]in W;rewrite A,V in W;injection W as _ <-;reflexivity. }
destruct(op_returns_word s _ _ _ V)as[w ->].
destruct r as [res|].
- rewrite evaluate_eqn in W;cbn [evaluate_body]in W;rewrite A,V in W;cbn [ValWord]in W.
destruct(mem_stores _ _ _ _)in W;[discriminate W|injection W as _ <-;reflexivity].
- destruct(stored_word _ _ _ _ _ _ A V W)as(_ & _ & Keep);apply Keep.
intro Eq;apply Apart;exact(proj1(offset_equal bo off n Fit Bound) Eq).
Qed.
End Qz2dde.

Module Qz2ddf.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15 Qz1d0 Qzf Qzd Qzb Qz1e Qz2ef Qz1e3 Qz45f Qz26 Qz459 Qz1dd Qz7ca Qz953 Qz30c Qz1e2 Qzcfb Qz208 Qzd37 Qzd35 Qz9ab Qz150d Qz1752 Qz1753 Qzd6a Qz12c Qz1a0 Qz9b Qza16 Qz248.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=prior_withdrawal_catalog.
Local Abbreviation heap_bound s:=(forall hp,heap_ptr_at s hp ->w2n hp<=w2n heap_limit).

Import Qz3ce Qza0 Qz150c Qz1754 Qz1488.
Import Qz157b Qz1755 Qzd83 Qzd7f Qzd77 Qz1564 Qz1d1 Qz250 Qz1db Qz822 Qzb0 Qz24f Qz1d5 Qz348 Qz2c1 Qza14 Qz7b0.
Import Qz1756 Qzdaa Qz2e3 Qz24e.
Import Qz1757 Qz1865.
Import Qz18cf.
Import Qz2d74 Qz1e33 Qz2dde Qz2dca Qz2dc8 Qz3c6 Qz7b1 Qz9f1 Qzff3 Qz257 Qz96 Qz7ce Qz34b.



Section Pointer.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation layout s:=(transaction_request_invariant bo arr pl rows n bs cells s /\block_receipt_rows s bs bo arr).






End Pointer.
End Qz2ddf.

Module Qz2de0.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dd Qz26 Qz10d8 Qz1059 Qz953 Qz108e Qzc97 Qz105a Qz1038 Qz102a Qzc93 Qzc92 Qz1d0 Qz30f Qz1029 Qzb Qz15 Qz1e Qzf Qzd Qz1e3 Qz45f Qz7ca Qz87a Qz87e Qz9b Qz1a0 Qz381 Qzb0 Qz1068 Qz96.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz10dc Qz34e Qz310 Qz2be Qzff8 Qz9d Qz9c Qzc4 Qz12c Qz45e Qz7ad Qz459 Qzff3 Qz257 Qz96.
Import Qz10fc Qz208 Qz1e2 Qzc92.
Import Qz1108 Qz1109 Qz33b Qz2ef Qz10d9 Qz428 Qz3d5.
Import Qz7f8 Qz10e5 Qz1000 Qz7d2 Qz1104 Qz10f2 Qz1b5c Qz5d5 Qz5d6 Qz432 Qz1005 Qz1003 Qz7f7.
Import Qz10e9 Qzd6 Qz1105 Qz1106 Qz1d1 Qza0.
Import Qz12f2 Qz1b60 Qz1b61 Qz1b62 Qzbfc Qzbfd Qz110a Qz108b Qz10ff Qzba4.
Import Qz10e2 Qz174f Qz5dc Qze82 Qzc0 Qz197.

Import Qz1b63 Qz1b64 Qz10b2 Qz10c5 Qz10c4 Qz10ae Qz970 Qz1004.

Import Qz1b65 Qz10db Qz1002.
Import Qz1b6d Qz1b6c Qz14dd Qz1bd Qz202.
Import Qz1b6e Qz8a Qz2fc Qz5f2.
Import Qz22 Qzb1.
Import Qz1b6f Qz5cd Qz2c0 Qz248.
Import Qz509.
Import Qz1b73 Qz2dd2 Qz2dd1 Qz1b1c Qz3c6.
Import Qz2dd4 Qz185d Qz2dd7 Qz2dd8 Qz17f3.
Import Qz2dd9 Qz1b75 Qz2dda Qz2dd3 Qz185b Qzfff Qz24e ProtectedGlobal Qz258 Qz348 Qz1b74 Qz1b72 Qze0d Qz150d.
Import Qz2ddb Qz10c3.
Lemma stable_storage_after_rows {F}(s u:state 64 F) bo arr pl rows n bs c raw stable read ptr:
mapped s ->receipt_catalog_pair s bo arr pl rows n bs c raw stable read ->
caller_path stable_push_mark stable_push u after_receipt_rows s ->
eval u(gas_load(strlit "bo")(list_slot_offset true))=Some(ValWord ptr) ->
vector_storage_frame u ptr read.
Proof.
intros M ((Bo & _ & _ & _ & hp & H & Foot) & Slot & Peer & Stable) Path Operand.
destruct stable_loop_routes as(_ & _ & _ & Replace & _).
pose proof(replaced_caller_path stable_push_mark stable_site _ _ _ _ Path eq_refl _ Replace)as Full.
pose proof(cut_path_reaches _ _ _ _ _ Full)as At.
pose proof Stable as(old & data & count & cap & Ho & Words & Pos & Size & Head & (End & Limit) & Sep).
unfold heap_ptr_at in Ho;rewrite H in Ho;injection Ho as <-.
destruct(stable_push_after_copy s u stable_site hp M H Limit At eq_refl)as(Credit & Keep).
assert(Keys:forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k In;pose proof stable_copy_keys as K;rewrite forallb_forall in K.
exact(prefix_global_binding k _ (preserves_key_sound k 5) _ _ _ _ _ Path (proj1 M)(K k In)). }
assert(D:memaddrs u=memaddrs s)by(rewrite(proj2(path_mapped _ _ _ _ M At));exact(eq_sym(proj2 M))).
destruct Credit as(top & T & Gain & TopLimit).
pose proof Peer as(h & pdata & pn & pc & Hpeer & _ & _ & _ & _ & _ & Psep).
unfold heap_ptr_at in Hpeer;rewrite H in Hpeer;injection Hpeer as <-.
assert(CU:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo))by(rewrite Keys by(unfold decoder_catalog_globals;cbn;tauto);exact Bo).
assert(SU:gas_cell u bo 72=Word stable).
{ unfold gas_cell;rewrite Keep by(apply(proj1(Psep _ (or_intror(or_introl eq_refl)))));exact(proj2 Slot). }
pose proof(read_stored_scalar u _ _ _ (gas_address_eval u _ _ _ CU) ltac:(rewrite D;exact(proj1 Slot)) SU)as E.
change(eval u(gas_load(strlit "bo")(list_slot_offset true))=Some(ValWord stable))in E;rewrite E in Operand;injection Operand as <-.
exists top,data,count,cap;split;[exact T|split].
- destruct Words as(W & X & Y);unfold vector_words,gas_cell;split;[|split];rewrite Keep;
try assumption;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Pos|split;[exact Size|split;[exact Head|split;[lia|]]]].
intros x R;destruct(Sep x R)as(Old & Hdr & Buf);split;[exact(N.le_trans _ _ _ Old Gain)|exact(conj Hdr Buf)].
Qed.

Lemma separated_storage_slot {F}(s:state 64 F)l P:
mapped s ->vector_storage_frame s l P ->returning_log_slot s l P.
Proof.
intros M (hp & data & n & cap & Heap & Words & Pos & Size & Header & (End & Limit) & Sep).
assert(Fit:16*cap<dimword 64)by(change(w2n heap_limit)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct Words as(B & Len & K).
apply(log_slot_from_layout s l data hp n cap P M Heap Limit Fit Size B Len K).
- intros Spare a A[Eq|Eq];destruct(Sep a A)as(_ & Head & Buffer);apply(f_equal w2n)in Eq.
+ rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia.
+ rewrite word_mul_n2w,frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia.
- intros Full Span a A[(off & In & Eq)|(Over & _)];destruct(Sep a A)as(Old & Head & _);[|lia].
destruct In as[<-|[<-|[<-|[]]]];apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia.
Qed.

Example raw_loop_receipt_path:
enclosing_on_spine raw_loop_parent raw_push_mark outside_transaction receipt_prefix=Some(Seq raw_log_loop after_receipt_rows) /\
excludes_site raw_push_mark outside_transaction after_receipt_rows=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qz2de0.

Module Qz2de1.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dd Qz26 Qz10d8 Qz1059 Qz953 Qz108e Qzc97 Qz105a Qz1038 Qz102a Qzc93 Qzc92 Qz1d0 Qz30f Qz1029 Qzb Qz15 Qz1e Qzf Qzd Qz1e3 Qz45f Qz7ca Qz87a Qz87e Qz9b Qz1a0 Qz381 Qzb0 Qz1068 Qz96.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz10dc Qz34e Qz310 Qz2be Qzff8 Qz9d Qz9c Qzc4 Qz12c Qz7ad Qz459 Qzff3 Qz257 Qz96.
Import Qz10fc Qz208 Qz1e2 Qzc92.
Import Qz1108 Qz1109 Qz33b Qz2ef Qz10d9 Qz3d5.
Import Qz7f8 Qz10e5 Qz1000 Qz1104 Qz10f2 Qz1b5c Qz5d5 Qz5d6 Qz432 Qz7f7.
Import Qz10e9 Qzd6 Qz1105 Qz1106 Qz1d1 Qza0.
Import Qz12f2 Qz1b60 Qz1b61 Qz1b62 Qzbfc Qzbfd Qz110a Qz108b Qz10ff Qzba4.
Import Qz10e2 Qz174f Qz5dc Qze82 Qzc0 Qz197.

Import Qz1b63 Qz1b64 Qz10b2 Qz10c5 Qz10c4 Qz10ae Qz970 Qz1004.

Import Qz1b65 Qz10db Qz1002.
Import Qz1b6d Qz1b6c Qz14dd Qz1bd Qz202.
Import Qz1b6e Qz8a Qz2fc Qz5f2.
Import Qz22 Qzb1.
Import Qz1b6f Qz5cd Qz2c0 Qz248.
Import Qz509.
Import Qz1b73 Qz2dd2 Qz2dd1 Qz1b1c Qz3c6.
Import Qz2dd4 Qz185d Qz2dd7 Qz2dd8 Qz17f3.
Import Qz2dd9 Qz1b75 Qz2dda Qz2dd3 Qz185b Qzfff Qz24e ProtectedGlobal Qz258 Qz348 Qz1b74 Qz1b72 Qze0d Qz150d.
Import Qz2ddb Qz10c3.
Import Qz2de0 Qz2dde Qz10b0 Qz10af Qz10cf Qz10d3 Qz10ce Qz10ba Qz10bb Qz1006 Qz1005 Qz1003 Qz10b4 Qz7b4 Qz428 Qz45e Qz5d8 Qz5d4 Qz7d2 Qz1001 Qz78e Qz489.



Section Receipt.
Context {F:Type}(s:state 64 F)(bo arr pl rows n bs c out:word 64).
Local Abbreviation word:=(bo+n2w 24)%w.
Local Abbreviation frame:=(word_points_to word(memory s word)).










End Receipt.
End Qz2de1.

Module Qz2de2.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15 Qz1d0 Qzf Qzd Qzb Qz1e Qz2ef Qz1e3 Qz45f Qz26 Qz459 Qz1dd Qz7ca Qz953 Qz30c Qz1e2 Qzcfb Qz208 Qzd37 Qzd35 Qz9ab Qz150d Qz1752 Qz1753 Qzd6a Qz12c Qz1a0 Qz9b Qza16 Qz248.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=prior_withdrawal_catalog.
Local Abbreviation heap_bound s:=(forall hp,heap_ptr_at s hp ->w2n hp<=w2n heap_limit).

Import Qz3ce Qza0 Qz150c Qz1754 Qz1488.
Import Qz157b Qz1755 Qzd83 Qzd7f Qzd77 Qz1564 Qz1d1 Qz250 Qz1db Qz822 Qzb0 Qz24f Qz1d5 Qz348 Qz2c1 Qza14 Qz7b0.
Import Qz1756 Qzdaa Qz2e3 Qz24e.
Import Qz1757 Qz1865.
Import Qz18cf.
Import Qz2d74 Qz1e33 Qz2dde Qz2dca Qz2dc8 Qz3c6 Qz7b1 Qz9f1 Qzff3 Qz257 Qz96 Qz7ce Qz34b.
Import Qz2ddf Qz2de1 Qz10be Qz45e Qz26 Qz2ab Qzffd.
Section Pointer.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation layout s:=(transaction_request_invariant bo arr pl rows n bs cells s /\block_receipt_rows s bs bo arr).










End Pointer.
End Qz2de2.

Module Qz2de3.
Import Base.
Import words.
Import panLang.
Import panSem.
Import Qz2dd6 Qz2de2 Qz2de1 Qz2ddc Qz2dd9 Qz185d Qz1d1 Qz2dd3 Qz1b6f Qz2de0 Qz10b2 Qz3c6 Qz1e.
Open Scope N_scope.

Section SharedLoop.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64)(first:state 64 F).
Local Abbreviation cells:=(fun c:word 64=>c=ws).













End SharedLoop.
End Qz2de3.

Module Qz2de4.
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
Import Qz18d5 Qzd80 Qzd8c Qz1567 Qz1583 Qz348 Qz250 Qz7ce Qz4b2 Qzff3 Qz2be Qz1493 Qz1580 Qz342 Qz9b0 Qz15 Qz1d0 Qz1e Qz45f Qz1e3 Qz26 Qz30c Qz7ca Qzb Qzaf Qz9b Qza0 Qz12c Qz1755 Qz1865 Qzd69 Qzd77 Qz96 Qz2ef Qze13 Qzd6c Qz1db Qza01 Qz13fa Qzf Qzd Qz1dd Qz150d Qz1839 Qz1459 Qz1a0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition ordinary_wrapper_fields {F}(site:state 64 F) bo arr pl rows n bs ws msg ptr tx log buf dir floor fence first:=
has_word site(strlit "m")msg /\gas_cell site msg 24=Word ptr /\(ptr=n2w 0 \/sourceBase<=w2n ptr) /\
FLOOKUP(globals site)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals site)builder_key=Some(ValWord buf) /\
w2n buf+64<=w2n tx /\w2n arr+128<=floor /\
message_tables_owning site bs tx msg fence first(fun b len=>
message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/ (b=bo /\len=receipt_region_size bo arr)) /\
withdrawal_catalog_before site bs pl rows n bo arr tx log buf ws dir floor(w2n fence).




Theorem initialized_wrapper_entry_fields input ctxt s0 k lower bo arr pl rows n bs ws site ls ret val msg ptr tx log buf dir floor fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start invoke_message site ->
Qz1d0.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]message_wrapper ls One ->
let s:=set_locals ls(dec_clock site)in evaluate(message_wrapper,s)=(Some(panSem.Return val),ret) ->
lower<=clock ret ->transaction_request_invariant bo arr pl rows n bs (fun c=>c=ws)site ->
ordinary_wrapper_fields site bo arr pl rows n bs ws msg ptr tx log buf dir floor fence first ->
wrapper_entry_layout bo arr pl rows n bs ws s msg ptr tx log buf dir floor fence first.
Proof.
intros D start U P At Enter s Run Cut Inv (Named & Target & Low & Journal & Buffer & Top & Floor & Tables & Cat).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(Here:reached Qz15.entry_call start message_wrapper s)by(eapply reached_child;[exact At|eapply bound_run;exact Enter]).
destruct(block_output_dominates_messages)as(Closed & Root & Bad & Only & _).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Root Bad Here)as(q & out & Mark & Out & Path).
pose proof(reached_selected _ _ _ _ _ (proj1 M) Out Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
pose proof Tables as(hp & old & fresh & warm & Hp & _ & _ & _ & _ & _ & MsgEnd & FirstEnd & Bs & _).
destruct(output_storage_key_binding input ctxt s0 k out _ s D Out Path)as(owner & Owner & Key).
change(FLOOKUP(globals site)(strlit "bs")=Some(ValWord owner))in Owner;rewrite Bs in Owner;injection Owner as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out _ s bs _ D Out Path Bs Key)as Base.
pose proof(proj2 Inv ws eq_refl)as(_ & _ & Ix & hp0 & d & parts & records & zones & keybuf & fl & _ & _ & _ & _ & _ & KeyEnd & _).
destruct Ix as(hi & journal & kb & items & row & _ & _ & Buf0 & Align & Order & _).
change(FLOOKUP(globals site)builder_key=Some(ValWord kb))in Buf0;rewrite Buffer in Buf0;injection Buf0 as <-.
destruct(message_entry_arenas start s lower M (declaration_base _ _ _ D) U P Here ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia))
as(h & fp & sp & A & O).
assert(Eq:h=hp)by(pose proof(proj1 A)as H;pose proof(eq_trans(eq_sym H)Hp)as E;now injection E).
subst h.
assert(SName:has_word s(strlit "msg")msg).
{ destruct Enter as(vs & Args & Look & _);cbn[extra.OPT_MMAP eval]in Args;rewrite Named in Args;injection Args as <-.
rewrite(path_code _ _ (proj1 M) _ _ At)in Look.
assert(Fn:FLOOKUP guest_table(strlit "process_message_call")=Some([(strlit "msg",One)],(message_wrapper,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look.
rewrite Fn in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
pose proof(f_equal (fun v=>option_map (fun data=>fst(snd data)) v) Look)as Ls.
cbn[option_map fst snd]in Ls.
change(FLOOKUP ls(strlit "msg")=Some(ValWord msg)).
injection Ls as Ls;rewrite <-Ls.
reflexivity. }
split;[exact SName|split].
- exists hp,fp,sp;exact(conj A(conj O (ltac:(lia):w2n msg+176<=w2n hp))).
- split;[exact Target|split;[exact Low|split]].
+ constructor;try assumption;[split;lia].
+ split;[exact Key|split;[exact Journal|split]].
* exact Tables.
* exact(withdrawal_catalog_before_same_frame site s bs pl rows n bo arr tx log buf ws dir floor(w2n fence) eq_refl Cat).
Qed.
End Qz2de4.

Module Qz2de5.
Import Qz2d8e.
Import Qzd44 Qz1bef Qz192c.
Import Qzdfe Qz2004 Qz2d8b.
Import Qz2d8c Qzdde.
Import Qz1757 Qzd7d Qz18c4.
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
Import Qz18d5 Qzd80 Qzd8c Qz1567 Qz1583 Qz348 Qz250 Qz7ce Qz4b2 Qzff3 Qz2be Qz1493 Qz1580 Qz342 Qz9b0 Qz15 Qz1d0 Qz1e Qz45f Qz1e3 Qz26 Qz30c Qz7ca Qzb Qzaf Qz9b Qza0 Qz12c Qz1755 Qz1865 Qzd69 Qzd77 Qz96 Qz2ef Qze13 Qzd6c Qz1db Qza01 Qz13fa Qzf Qzd Qz1dd Qz150d Qz1839 Qz1459 Qz1a0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz2de4 Qz2d83 Qz2d81 Qz2d74 Qz2005 Qz2d20 Qz1869 Qzf20 Qz18d2 Qz34b Qza14 Qz19c5 Qz1e3a Qz2d1f Qz19c3 Qz257.

Import Qz9af Qza12 Qz819 Qzd6e.

Lemma message_interval_shrink {F}(s:state 64 F)bs tx msg fence first regular lo base arr:
w2n lo<=w2n base ->w2n base<=w2n arr ->
message_tables_owning s bs tx msg fence first(with_receipt_region regular lo arr) ->
message_tables_owning s bs tx msg fence first(with_receipt_region regular base arr).
Proof.
intros Low Hi (hp & old & fresh & warm & Ptr & A & Cap & Bs & Tx & Fence & Msg & End & B & T & Bl & Tr & W & Group & ND & Bounds).
exists hp,old,fresh,warm;split;[exact Ptr|split;[exact A|split;[exact Cap|split;[exact Bs|split;[exact Tx|split;[exact Fence|split;[exact Msg|split;[exact End|]]]]]]]].
split;[exact B|split;[exact T|split;[exact Bl|split;[exact Tr|split;[exact W|split;[|split;[exact ND|]]]]]]].
- split;[|exact(proj2 Group)];intros item I;destruct(proj1 Group item I)as(R & Apart);split;[exact R|].
intros b len d size [Reg|(-> & ->)] Seg;[exact(Apart b len d size (or_introl Reg) Seg)|].
pose proof(Apart lo (receipt_region_size lo arr)d size (or_intror(conj eq_refl eq_refl)) Seg).
unfold segment_apart,receipt_region_size in *;lia.
- intros b len [Reg|(-> & ->)];[exact(Bounds b len (or_introl Reg))|].
pose proof(Bounds lo (receipt_region_size lo arr)(or_intror(conj eq_refl eq_refl))).
unfold receipt_region_size in *;lia.
Qed.

Definition beneficiary_watch {F}(s:state 64 F)(a:word 64):=
exists env,FLOOKUP(globals s)(strlit "be")=Some(ValWord env) /\a=(env+n2w 32)%w.

Import Qz190f Qz18c8 Qz2d8d Qz186a Qz45e Qz1847 Qzd78 Qz2dc7 Qz1e3d Qz1e3c Qz190e Qz18dd Qz377.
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
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.
Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz33f.
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Import Qz1890 Qz2d58 Qz2d57 Qz19ba Qz1865 Qz9ab Qz19a3 Qz208 Qz3ce Qzc8f Qz150d Qzd83.
Import Qz2d1a Qz188a Qzff3 Qz257 Qzd6e Qz9af Qzd14 Qz2d4a Qz2d47.
Import Qz1e33.
Import Qz2d59.
Import words.
Import Qz19ba Qz3ce Qz19bb Qz1866 Qz1812 Qz150d Qz157b Qz2ef Qz1e3 Qz7ca Qz1e2 Qzc8f Qz208 Qz1754 Qz1755.
Import Qz19bc Qzcf9 Qzd73 Qzcf0 Qz1865 Qzc44 Qz1839 Qz1db Qz15ac.
Import Qz19bd Qz10f8 Qz19be Qzd83 Qzd14 Qz9ab Qz1753 Qzd35 Qz17fa Qz50a Qz351 Qz114a Qz9c9 Qz1757 Qz24e Qz30c Qzc7 Qz822 Qza16.
Import Qz1577 Qz1564 Qz1567 Qzd80 Qzd8c Qza12 Qz9a8 Qz9a9 Qzd7b Qzd79 Qzd78 Qzc45 Qz848 Qz84d Qza01 Qz12c Qzb Qza0 Qz1bd Qzf Qzd Qz1d0 Qz1dd Qz1e Qz15 Qz1a0 Qz80b Qz819.
Import Qz158d Qz9cc Qzd0f Qz2c1 Qz84b Qz9a7 Qz849 Qzd8b Qz145a Qzd7a Qzd8a Qzd97 Qz89e Qz3c6 Qz1578 Qz1576 Qzd7f Qzd75 Qza0c Qzc42 Qz9b Qz96.
Import Qzd77.
Import panSem.
Import Qzd7f Qzd78 Qzd79 Qzd7b Qza12 Qzd81 Qz89e Qzc45 Qz84d Qz1a0 Qza0f Qza0c Qz819 Qzd75 Qz987 Qz988 Qzd69 Qzd71 Qzf12 Qz1e Qz12c Qz848 Qz26 Qz2ef Qz1db Qzc4 Qz9b.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Import Qz9d9.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qzc44.
Import Qzd73 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzd76.
Import Qzd78 Qzc45 Qza12 Qza01 Qzd81 Qz81b Qza11 Qz819 Qz80b Qz9b.
Import alignment.
Import Qz174d Qz1df3 Qz988 Qzd81 Qzd7f.
Import Qz2d5a Qz19c0 Qz2d7e Qz19bb Qz1865 Qz1866.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14.
Import extra.
Import Qz1895 Qz189f Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6 Qz2be.
Import Qz18a0 Qz5f6.
Import Qz18a1 Qz1485.
Import Qz18a4 Qzff3 Qz9b0 Qz342 Qz157f Qz1862.
Import Qz2d04 Qz2d18 Qz2d1a Qz188a Qz257 Qzd6e Qz9af Qz1837 Qz188f.
Import Qz2d10 Qz2217 Qz1847 Qzd44 Qz1580 Qzd02 Qz2226.
Import Qzb4d.
Import Qzb Qz45f Qz26 Qz459 Qz953 Qz30c Qzcfb Qz208 Qzd37 Qzd35 Qz1752 Qz1753 Qzd6a Qz12c Qz9b Qza16 Qz248.
Import Qz3ce Qza0 Qz150c Qz1754 Qz1488.
Import Qz1755 Qzd83 Qz1d1 Qz250 Qz1db Qzdaa Qz822 Qzb0 Qz24f Qz1d5 Qz348 Qz7b0.
Import Qz157a Qz1564 Qzd7f Qzd77 Qz15 Qzf Qzd Qz1d0 Qz1dd Qz1e Qz2ef Qz1e3 Qza14 Qzb1 Qz1a0.

Import Qz2d1b Qz1756.
Import Qz1e2 Qz157b Qz150d Qz9ab Qz2c1 Qzc7 Qz9c9 Qz7ca.
Import Qz2d5a Qz1e33.
Import Qz2d7f Qz2d6f Qz2d25 Qz2d24.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation mark:=(binding_name "sender").
Local Abbreviation price := (binding_name "price").

(* guarded_price_gap_layout without the current transaction's return. *)
Theorem guarded_price_gap_layout_reach input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=guarded_transaction_state first bo arr pl rows n bs ws in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
(forall init,reached Qz15.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init) ->
(forall u v r,reached Qz15.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached Qz15.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
reached Qz15.entry_call start tx_body en ->has_word en(strlit "tx")decoded ->

evaluate(Qz9ab.fresh_tx_call,en)=(None,m) ->
caller_path price admission_binding p(transaction_after_fresh false)m ->lower<=clock p ->
mapped first ->encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->w2n bs<=w2n arr ->
block_environment_rows en bs bo ->88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+24<=w2n bo ->w2n bo<=w2n arr ->
exists key ts log buf dir floor,
let regions:=sender_regions(fun b len=>receipt_decoded_regions bs pl rows n bo arr ts log buf decoded b len \/environment_gap bs bo b len)key in
has_word p(strlit "sender")key /\w2n bs+80<=w2n key /\query_owned regions key /\
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\w2n buf+64<=w2n ts /\
ordinary_mark_layout bs pl rows n bo arr ts log buf regions p /\withdrawal_scan_catalog p bs pl rows n bo arr ts log buf ws dir floor /\
FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo) /\FLOOKUP(globals p)(strlit "journal")=Some(ValWord log) /\
query_owned(sender_regions(high_account_regions bs pl rows n bo arr ts log buf)key)key /\
ordinary_mark_layout bs pl rows n bo arr ts log buf (sender_regions(high_account_regions bs pl rows n bo arr ts log buf)key)p /\
heap_ptr_at en ts /\(forall a,w2n bs<=w2n a ->(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->w2n a+8<=w2n ts ->memory p a=memory en a) /\
exists storage,w2n ts+72<=w2n storage /\storage_root_cells ts storage p.
Proof.
intros D start guard U P Seed Body Input At Name Fresh Path Time Mf Output Low Sponge Bo Arr EnvRows KeyLo KeyBo BoArr.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
assert(Tm:lower<=clock m)by(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia).
assert(Te:lower<=clock en)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(raised_transaction_cut _ _ _ U P)as(Up & Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(fresh_call_strict_clock _ _ Fresh);lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached Qz15.entry_call start tx_iteration iter ->iteration_input_bounded iter)
by(intros iter T R;exact(Input iter ltac:(lia) R)).
destruct(guarded_transaction_entry start first (lower+1) bo arr pl rows n bs ws en M B Up Spair Seed Body At Earlier)
as(_ & Inv & Word & Rows).
set(cells:=fun c:word 64=>c=ws).
destruct(ordinary_fresh_invariant_reach start lower bo arr pl rows n bs cells en m M B U P At Fresh Tm
ltac:(exists ws;reflexivity) ltac:(intros c ->;exact Low) Inv)as(Im & Tabs).
assert(Seen:reached tx_body en(transaction_after_fresh false)m)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Mid.
assert(Site:reached Qz15.entry_call start Qz9ab.fresh_tx_call en)
by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(ordinary_fresh_receipt_guards start en m lower bs pl rows n bo arr ws M B U P Te Site Fresh (proj2 Inv ws eq_refl) Rows)as(Old & Gap).
destruct(fresh_transaction_catalog_with_journal start en m false lower bo arr pl rows n bs ws
M B U P At Fresh Tm (proj2 Inv ws eq_refl) Low)as(ts & log & buf & dir & floor & J & _ & _ & Fl & Buf & Al & Size & G & Cat & _).
pose proof(guarded_fresh_decoded start first (lower+1) bo arr pl rows n bs ws M B Up Spair Seed Body en m decoded ts log buf Ip At Earlier Name Fresh G)as Region.
destruct(ordinary_admission_route_layout input ctxt s0 k m p lower D U P Mid Time Path)as(alloc & key & Head & Heap & Sender & Lift).
destruct(ordinary_sender_allocation_layout start first m alloc lower bs pl rows n bo arr cells ts log buf ws dir floor
M B U P Mid Head ltac:(pose proof Tm;lia) Mf Output Im Fl Buf Size G Cat Bo(eq_trans Old Word) Gap)as(Ga & Ca & Words & La).
destruct(Lift bs pl rows n bo arr ts log buf ws dir floor _ Sponge ltac:(lia)
(La _ (layout_add_gap m bs pl rows n bo arr ts log buf _
(include_receipt_layout m bs pl rows n bo arr ts log buf _ (decoded_account_layout m bs pl rows n bo arr ts log buf decoded Region) ltac:(pose proof(proj1 Im)as(_ & _ & _ & _ & _ & _ & _ & Span & _);lia) (Gap ts log buf G))
(fresh_tables_avoid_gap start en m lower bs pl rows n bo arr ws M B U P Te Site Fresh (proj2 Inv ws eq_refl) EnvRows ltac:(lia) BoArr ts log buf G)
KeyLo KeyBo)) Ca)as(Fit & Q & L & C & RecoverWords).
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
Import Qz19ba Qz2d7d Qz2d7f Qz2d80 Qz2d6e Qz19c3 Qz222b Qz19c0 Qz1864 Qz1db Qz2225 Qz1830 Qz2d5a Qz2d4a Qz2d5f Qz1887 Qz19bb Qz9ab Qz2d04 Qz1d0 Qz1dd Qz15 Qzb Qzf Qzd Qz1e33 Qz1e Qz2ef Qz1e3 Qz26 Qz45f Qz5f6 Qz1837 Qz1d1 Qz17f3 Qzff3 Qza01 Qze0e Qz819 Qz1580 Qz5f5 Qzff8 Qz2228 Qz30f Qz9b Qz1a0 Qz157b Qz1e2 Qz7ca Qz45e Qzd9f Qz208 Qz2224 Qz2d7c Qzd02 Qzd6c Qzd7f.
Import Qz30c Qz19a3 Qz222a Qz33f Qz9b0 Qz2be Qz342 Qz1890.
Import Qz2d20 Qz1839 Qza12 Qz174d Qz145a Qz1866.
Import List.
Import words alignment.
Import lemmas.
Import Qz174d Qz155b Qz1559 Qz14ff Qz14d4 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d.
Import Qz1830 Qza1.
Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz33f.
Import Qz183c Qz183d Qz1756 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc.
Import Qz1890 Qz2d58 Qz2d57 Qz19a3.
Import Qz2d1a Qz188a Qzff3 Qz257 Qzd6e Qz9af Qz2d4a Qz2d47.
Import Qz1e33.
Import Qz2d59.
Import Qz19ba Qz3ce Qz19bb Qz1866 Qz1812 Qz150d Qz157b Qz2ef Qz1e3 Qz7ca Qz1e2 Qzc8f Qz208 Qz1754 Qz1755.
Import Qz19bc Qzcf9 Qzd73 Qzcf0 Qz1865 Qzc44 Qz1839 Qz1db Qz15ac.
Import Qz19bd Qz10f8 Qz19be Qzd83 Qzd14 Qz9ab Qz1753 Qzd35 Qz17fa Qz50a Qz351 Qz114a Qz9c9 Qz1757 Qz24e Qz30c Qzc7 Qz822 Qza16.
Import Qz1577 Qz1564 Qz1567 Qzd80 Qzd8c Qza12 Qz9a8 Qz9a9 Qzd7b Qzd79 Qzd78 Qzc45 Qz848 Qz84d Qza01 Qz12c Qzb Qza0 Qz1bd Qzf Qzd Qz1d0 Qz1dd Qz1e Qz15 Qz1a0 Qz80b Qz819.
Import Qz158d Qz9cc Qzd0f Qz2c1 Qz84b Qz9a7 Qz849 Qzd8b Qz145a Qzd7a Qzd8a Qzd97 Qz89e Qz3c6 Qz1578 Qz1576 Qzd7f Qzd75 Qza0c Qzc42 Qz9b Qz96.
Import Qzd77.
Import panSem.
Import Qzd7f Qzd78 Qzd79 Qzd7b Qza12 Qzd81 Qz89e Qzc45 Qz84d Qz1a0 Qza0f Qza0c Qz819 Qzd75 Qz987 Qz988 Qzd69 Qzd71 Qzf12 Qz1e Qz12c Qz848 Qz26 Qz2ef Qz1db Qzc4 Qz9b.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Import Qz9d9.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qzc44.
Import Qzd73 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzd76.
Import Qzd78 Qzc45 Qza12 Qza01 Qzd81 Qz81b Qza11 Qz819 Qz80b Qz9b.
Import alignment.
Import Qz174d Qz1df3 Qz988 Qzd81 Qzd7f.
Import Qz2d5a Qz19c0 Qz2d7e Qz19bb Qz1865 Qz1866.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14.
Import extra.
Import Qz1895 Qz189f Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6 Qz2be.
Import Qz18a0 Qz5f6.
Import Qz18a1 Qz1485.
Import Qz18a4 Qzff3 Qz9b0 Qz342 Qz157f Qz1862.
Import Qz2d04 Qz2d18 Qz2d1a Qz188a Qz257 Qzd6e Qz9af Qz1837 Qz188f.
Import Qz2d10 Qz2217 Qz1847 Qzd44 Qz1580 Qzd02 Qz2226.
Import Qzb4d.
Import Qzb Qz45f Qz26 Qz459 Qz953 Qz30c Qzcfb Qz208 Qzd37 Qzd35 Qz1752 Qz1753 Qzd6a Qz12c Qz9b Qza16 Qz248.
Import Qz3ce Qza0 Qz150c Qz1754 Qz1488.
Import Qz1755 Qzd83 Qz1d1 Qz250 Qz1db Qzdaa Qz822 Qzb0 Qz24f Qz1d5 Qz348 Qz7b0.
Import Qz157a Qz1564 Qzd7f Qzd77 Qz15 Qzf Qzd Qz1d0 Qz1dd Qz1e Qz2ef Qz1e3 Qza14 Qzb1 Qz1a0.

Import Qz2d1b Qz1756.
Import Qz1e2 Qz157b Qz150d Qz9ab Qz2c1 Qzc7 Qz9c9 Qz7ca.
Import Qz2d5a Qz1e33.
Import Qz2d7f Qz2d25 Qz2d24.
Import Qz2d81 Qz2d6f Qz2de6.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Example price_before_environment: first_before(binding_name "price")environment_mark(transaction_after_fresh false)=Some admission_binding.
Proof. vm_compute;reflexivity. Qed.

(* Guarded beneficiary environment and allocation without the current transaction's return. *)
Theorem guarded_beneficiary_environment_reach input ctxt s0 k first en m e lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=guarded_transaction_state first bo arr pl rows n bs ws in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
(forall init,reached Qz15.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init) ->
(forall x z r,reached Qz15.entry_call start tx_body x ->evaluate(tx_body,x)=(Some(panSem.Return r),z) ->
lower+1<=clock z ->guard x ->guard z) ->
(forall iter,lower<=clock iter ->reached Qz15.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
reached Qz15.entry_call start tx_body en ->
evaluate(Qz9ab.fresh_tx_call,en)=(None,m) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->
lower<=clock e ->
mapped first ->encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->w2n sponge_frontier<=w2n bs ->
88<=w2n bs ->w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+52<=w2n bo ->w2n bo<=w2n arr ->
block_environment_rows en bs bo ->block_environment_rows e bs bo /\environment_table_interval e bs arr /\
exists be he,let a:=(be+n2w 32)%w in
memory e a=memory en a /\
w2n sponge_frontier<=w2n a /\w2n a+8<=w2n he /\heap_ptr_at e he /\w2n he<=w2n heap_limit /\
forall q t,reached tx_body en q t ->FLOOKUP(globals t)(strlit "be")=Some(ValWord be) /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\beneficiary_position t bs bo.
Proof.
intros D start guard U P Init Prior Input At Fresh Path Time Mf Seed Low Sponge BaseBs KeyLo KeyHi Arr Rows.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
assert(Te:lower<=clock en)by(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(raised_transaction_cut _ _ _ U P)as(Up & Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(fresh_call_strict_clock _ _ Fresh);pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached Qz15.entry_call start tx_iteration iter ->iteration_input_bounded iter)
by(intros iter T R;exact(Input iter ltac:(lia) R)).
destruct(guarded_decoder_origin start first (lower+1) bo arr pl rows n bs ws M B Up Spair Init Prior en At Earlier Ip)
as(decoded & recipient & Dec & (Named & Rc & Rng & RF & hp & fp & sp & Ap & _ & Room) & Al & KR).
destruct(split_caller_path (binding_name "price") environment_mark _ _ _ _ _ Path price_before_environment)as(p & Head & Tail).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct(guarded_price_gap_layout_reach input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded
D U P Init Prior Input At Named Fresh Head ltac:(lia) Mf Seed Low Sponge ltac:(lia) ltac:(lia) Rows ltac:(lia) ltac:(lia) Arr)
as(key & ts & log & buf & dir & floor & Sender & Fit & Q & Fl & Buf & Size & L & C & BoP & J & Qs & Ls & Hts & PriceWords & storage & Above & Empty).
assert(ToM:reached tx_body en(transaction_after_fresh false)m)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ ToM(cut_path_reaches _ _ _ _ _ Head))as ToP.
pose proof(reached_trans _ _ _ _ _ _ ToP(cut_path_reaches _ _ _ _ _ Tail))as ToE.
pose proof(reached_trans _ _ _ _ _ _ At ToP)as Rp.
destruct ProofBatch0117.Qz2d04.admission_after_output as(Closed & Allowed & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Allowed Bad Rp)as(cmd & out & Marked & Ro & Site).
pose proof(reached_selected alloc_output_mark _ _ _ _ (proj1 M) Ro Marked)as I;destruct block_output_dominates_messages as(_ & _ & _ & Only & _).
rewrite Only in I;destruct I as[<-|[]].
destruct(entry_beneficiary_geometry input ctxt s0 k lower en D U P At Te)
as(be & actual & ben & Word0 & BenLo & BenHi & BeEnd & Loc).
set(a:=(be+n2w 32)%w)in *.
destruct(Loc _ _ ToP)as(BeP & Bo0 & Lbs & Lsk & Lj).
rewrite BoP in Bo0;injection Bo0 as <-.
pose proof (proj1 L)as(h & old & fresh & Ptr & Align & Cap & BsTop & TxTop & BsName & TsName & _).
destruct(output_storage_key_binding input ctxt s0 k out admission_binding p D Ro Site)as(owner & Owner & Sk).
rewrite BsName in Owner;injection Owner as <-.
pose proof(Lbs bs BsName)as BsA;pose proof(Lsk _ Sk)as KeyA;pose proof(Lj _ J)as LogA.
set(reg:=sender_regions(fun b len=>receipt_decoded_regions bs pl rows n bo arr ts log buf decoded b len \/environment_gap bs bo b len)key).
assert(High:forall b len,reg b len ->w2n bs<=w2n b).
{ intros b len [[[[[_ H]|[-> _]]|[-> _]]|[-> _]]|[-> _]];lia. }
assert(Own:w2n bs<=w2n(block_key_address bs) ->reg(block_key_address bs)64).
{ intro H;left;left;left;left;split;[apply Qze0e.active_key_region|exact H]. }
destruct(price_environment_gap_regions input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf ws dir floor key storage reg
D U P Ro Site Tail ltac:(lia) BoP J Sponge ltac:(lia) Arr ltac:(lia) Fl ltac:(lia) Low Size Fit Sender High Own Q L Qs Ls C Above Empty)
as(Le & Frame).
assert(Covers:reg(block_key_address bs)(w2n bo-w2n(block_key_address bs)))by(left;right;split;reflexivity).
assert(Inside:contained_word(block_key_address bs)(w2n bo-w2n(block_key_address bs))a)by(unfold contained_word;lia).
pose proof(Frame _ _ a Covers Inside ltac:(lia) (or_intror LogA) ltac:(lia))as Ke.
assert(BeforeOutput:w2n a<w2n bo+88)by lia.
pose proof(PriceWords a ltac:(lia) (or_introl BeforeOutput) ltac:(lia))as Kp.
pose proof(proj1 Le)as(he & _ & _ & He & _ & HeCap & _ & TsEnd & _).
split.
- intros h0 xs Bind Ready r In b0 len c size Owned Seg.
exact(mark_block_rows e bs pl rows n bo arr ts log buf reg Le h0 xs Bind Ready r In b0 len c size (or_introl(or_intror Owned)) Seg).
- split.
{ refine(layout_environment_interval e bs pl rows n bo arr ts log buf reg Le Covers _ ltac:(lia) Arr).
left;left;right;split;reflexivity. }
exists be,he;fold a.
repeat first [split;[assumption|]|split;[lia|]|split;[exact(eq_trans Ke Kp)|]].
intros q t R;destruct(Loc q t R)as(X & Y & _ & _ & Journal).
split;[exact X|split;[exact Y|]];intros env Name;rewrite X in Name;injection Name as <-.
exact(conj BeEnd(conj KeyA Journal)).
Qed.
End Qz2de7.

Module Qz2de8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15ac Qz150d Qzd71 Qzd5b Qz15 Qzcf9 Qzcf0 Qz1db Qzcfb Qz112f Qz9d1 Qz9d3 Qzd1a Qzd02 Qzd04 Qz9af Qz257 Qz1e Qz26 Qz1dd Qz1d0 Qzf Qzd Qz2ef Qz1e3 Qzb Qz45f Qz7ca Qz45e Qza01 Qzd6c Qz12c.
Import Qz114a Qz131b Qz1301 Qzebb.
Import Qza0.
Import Qz24e.
Import Qz1d1.
Import lemmas.
Import extra.
Import asm.
Import panLang.
Import Parameters SourceSemantics.
Import Qz50f Qz19bd Qz2227 Qz188d Qz50a Qz257 Qzc94 Qz10f8 Qz208 Qz351 Qz15 Qz1e Qzf Qzd Qz1d0 Qz30c Qz7ca Qz2ef Qzff3 Qz1e3 Qza1 Qz1db.
Import alignment.
Import Qzcf9 Qzcfb Qzcfa Qz188e Qza2.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Import Qz9d9.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz45e Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qz2c1 Qzcad Qz351 Qzcaa.
Import Qzce7 Qzcf0 Qza16.
Import words alignment.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qz1bd Qz9cc Qz3c6.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz182e Qz182f Qzdfc Qze0d Qz80b.

Import Qz174e Qzbfc Qz1836 Qz1831 Qz3d5 Qz13fc Qz156d ProtectedGlobal Qz258 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz33f.
Import Qz183c Qz183d Qz1864 Qzd39.
Import Qz188b Qz188c Qz1883 Qz1887 Qz1dc.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9.
Import Qz1895 Qz189f Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6.
Import Qz18a0 Qz5f6.
Import Qz18a1 Qz1485.
Import Qz18a4 Qz157f.
Import Qz2d04 Qz2d18 Qz2d1a Qz188a Qzd6e Qz9af Qz1837 Qz188f.
Import Qz2d1b Qz2d1c Qz1580 Qzd02.
Import Qz2d1d Qz1757 Qz19a8 Qz184e Qzd73 Qzcf0 Qz1865.
Import Qz18b2 Qz186a Qz187d Qz187e Qz1874.
Import Qz18a5 Qz189a Qz1830 Qzb4d Qz2d1e.
Import Qz18b1.
Import Qz2d5f Qz19ba Qz2d4a Qz2d56 Qz19a3 Qz221f Qz2d5c.
Import Qz19bf Qz2d71 Qz2d73 Qz2d72 Qz1862.
Import Qz1e33 Qz18cf Qz2d74.
Import Qz2d83 Qz19bd Qz114a Qz10f8.
Import Qz2005.
Import Qz2d7a Qz2d7c.
Import Qzca8 Qzeb Qz6f Qza1 Qzff3 Qzaf Qz7cd Qz5d5 Qz2be Qz96 Qz9b0.
Import Qz19c1 Qzc94 Qzc8e Qz6c5 Qz70 Qz257.
Import Qzc8f Qzc91 Qz351 Qz34e.
Import Qz24e Qz342 Qz2790 Qz1833 Qz1832 Qz2e3 Qz30f.
Import Qz15 Qz1d0 Qzf Qzd Qzb Qz1e Qz2ef Qz1e3 Qz45f Qz26 Qz459 Qz1dd Qz7ca Qz953 Qz30c Qzcfb Qz208 Qzd37 Qzd35 Qz150d Qz1752 Qz1753 Qzd6a Qz12c Qz1a0 Qz9b Qza16 Qz248.
Import Qz3ce Qza0 Qz150c Qz1754 Qz1488.
Import Qz1755 Qzd83 Qzd7f Qzd77 Qz1564 Qz250 Qzdaa Qz822 Qzb0 Qz24f Qz1d5 Qz348 Qz2c1 Qza14 Qz7b0.
Import Qz1756 Qz157b Qz9ab Qz1db Qz1d1 Qz4b6 Qz1e2.

Import Qzc94 Qz19bd.
Import Qz2d86 Qz2d87 Qzcf9 Qz2791.


Open Scope N_scope.

(* timed_beacon_system_at_invoke also exporting that the system entry state shares globals and memory with b. *)
Theorem timed_beacon_system_at_invoke2 input ctxt s0 k(sc:state 64 HostMemory.HostMemory)lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start invoke_message sc ->lower<=clock sc ->
exists b sys bo arr pl rows n bs cell,reached Qz15.entry_call start beacon_call_site b /\lower<=clock b /\
reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)sys /\lower<=clock sys /\
globals sys=globals b /\memory sys=memory b /\
FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) /\has_word b(strlit "pl")pl /\
w2n sponge_frontier<=w2n cell /\w2n cell+8<=w2n bs /\prior_withdrawal_catalog b bo arr pl rows n bs cell.
Proof.
intros D start U P Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
destruct(invoke_site_origin start sc M Site)as(en & mid & Ren & Fresh & Path).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Te.
destruct(reached_transaction_history_path start en M Ren)as(init & head & ordinal & ls0 & val & last & Seen & ToEn & _).
pose proof(path_clock_bound _ _ _ _ ToEn)as Ti.
destruct(before_loop_system_returns input ctxt s0 k init lower(n2w 0)0 D M B U P Seen ltac:(lia) ltac:(lia))
as(b & bret & h & hret & Rb & _ & Beacon & _ & _ & Ch & Hist & Ci & _).
pose proof(evaluate_clock _ _ _ _ Hist)as Th.
destruct beacon_call_shape as(S & A).
pose proof Beacon as Run;rewrite A in Run.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & mid0 & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(function_body guestFn_process_unchecked_system_transaction,One)))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mb) Fn Look)as Eq;subst pc.
assert(Rsys:reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)(set_locals ls(dec_clock b))).
{ assert(CallAt:reached beacon_call_site b beacon_call b)by(rewrite S;eapply reached_child;[apply reached_root|apply seq_left_run]).
eapply reached_child;[exact CallAt|];rewrite A;apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Run)]]. }
pose proof(evaluate_clock _ _ _ _ Body)as Tb.
assert(Cb:clock(set_locals(locals b)mid0)=clock mid0)by reflexivity.
pose proof(path_clock_bound _ _ _ _ Rsys)as Tsb.
destruct(timed_beacon_witness_catalog input ctxt s0 k b _ lower D Rb Rsys ltac:(lia) U P)as(bo & arr & pl & rows & n & bs & cell & Ws & Pl & Sp & Lo & Cat).
exists b,(set_locals ls(dec_clock b)),bo,arr,pl,rows,n,bs,cell;split;[exact Rb|split;[lia|split;[exact Rsys|split;[lia|split;[reflexivity|split;[reflexivity|]]]]]].
exact(conj Ws(conj Pl(conj Sp(conj Lo Cat)))).
Qed.
End Qz2de8.

Module Qz2de9.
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
Import Qz2c1 Qz222b Qz2208 Qzff3 Qz257 Qz50f Qz45f Qz222d Qz19c3 Qz220f Qz45e Qz26 Qz30c Qz9af Qzd6c Qz2229 Qz1e Qz2ef Qz7ca Qz1d0 Qz10f8 Qz1e3 Qz15 Qz84f Qz1a0 Qz1e2.
Import Qzf.
Import Qzc94 Qz19bf.
Import Qz2d7d Qz208.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* The beneficiary word across the system prefix, at the actual beacon and loop entry, replacing the global system_environment_word. *)
Definition kloop_word {F}(start:state 64 F)lower:=forall b initial be,
reached Qz15.entry_call start first_system_site b ->reached Qz15.entry_call start(Seq tx_loop tx_loop_tail)initial ->
lower<=clock initial ->FLOOKUP(globals b)(strlit "be")=Some(ValWord be) ->memory initial(be+n2w 32)%w=memory b(be+n2w 32)%w.

Theorem entry_beneficiary_geometry_k input ctxt s0 k lower en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start tx_body en ->lower<=clock en ->
exists be bo key,(returning_environment_word start lower ->kloop_word start lower ->memory en(be+n2w 32)%w=Word key) /\w2n sponge_frontier<=w2n key /\w2n key+27<=w2n bo /\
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
assert(KeepAt:forall key allowed q t,forallb(Qz257.entry_ok key allowed)(functions guestAst)=true ->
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
{ intros Ret KW.
destruct(reached_entry_word input ctxt s0 k en lower D M Base U Pv Ret En Cut)as(earlier & Init2 & _ & _ & Words).
assert(earlier=initial)by(exact(unique_transaction_loop_entry start earlier initial M Init2 Init));subst earlier.
(* the word, from the allocation back to the execute_block call *)
assert(Kloop:memory initial(be+n2w 32)%w=memory b(be+n2w 32)%w)
by exact(KW b initial be Rb Init ltac:(lia)(KeepBe _ _(reached_root _ _))).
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

Theorem entry_beneficiary_word_k input ctxt s0 k lower en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
returning_environment_word start lower ->kloop_word start lower ->
reached Qz15.entry_call start tx_body en ->lower<=clock en ->
exists be bo key,memory en(be+n2w 32)%w=Word key /\w2n sponge_frontier<=w2n key /\w2n key+27<=w2n bo /\
w2n(be+n2w 32)%w+8<=w2n bo /\forall q t,reached tx_body en q t ->
FLOOKUP(globals t)(strlit "be")=Some(ValWord be) /\FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\
(forall bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->w2n bs+72<=w2n(be+n2w 32)%w) /\
(forall sk,FLOOKUP(globals t)sk_key=Some(ValWord sk) ->w2n sk+64<=w2n(be+n2w 32)%w) /\
(forall log,FLOOKUP(globals t)(strlit "journal")=Some(ValWord log) ->w2n log+journal_bytes<=w2n(be+n2w 32)%w).
Proof.
intros D start U P Ret KW At Cut.
destruct(entry_beneficiary_geometry_k input ctxt s0 k lower en D U P At Cut)as(be & bo & key & W & H).
exists be,bo,key;exact(conj(W Ret KW)H).
Qed.
End Qz2de9.

Module Qz2dea.
Import Qz12c.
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
Import Qzede Qz95c Qz2df Qz377 Qz45f Qz33e Qz2c4 Qz207 Qz206.
Import Qz13d3 Qz111c Qz70 Qzf58 Qz6de.
Import Qz13e8 Qz1230 Qz197c Qz1b33 Qz122f Qzf0e Qz7cd Qzaf Qz13c8 Qz869 Qz13d6 Qz5dd Qz3bb Qz340 Qzef0 Qz36b Qzec0 Qz34e Qz9d.
Import Qz1b34 Qz6f Qzeb Qzda1 Qzee5 Qz378 Qza1 Qzda3 Qzc7 Qz4af.
Import Qz786 Qz785 Qz487 Qz505 Qza2 Qz30c Qz489 Qz1930.
Import Qz1f77.
Import Qzb.
Import Qz1c64 Qz2d4 Qzf02 Qz9c Qz96 Qz483 Qz2d0 Qzd9f Qz1029 Qz95b Qz1e3 Qz97d Qz955 Qz18e.
Import Qz1c65 Qz1b97 Qz16d1 Qz78f Qz257 Qz37d Qz255 Qz125c.
Import Qz1b3b Qz341 Qz1e2 Qz1c63 Qz1ee3.
Import Qz362.
Import Qzf68.
Import Qz12c Qzd Qz2e6 Qz136 Qzc4 Qz1ba0 Qz7ca Qz375 Qz1c62 Qz1ee8 Qz1dd Qz1d0 Qza0 Qz312 Qz37b Qzf Qz15 Qz13c7 Qz95e Qz787 Qz1ee9.
Import Qz1eea Qz1b40 Qz1b3f Qz782 Qz791 Qz3ba Qz4f8 Qz13c3 Qz13c4 Qz876 Qz1b41 Qze6e Qz79a Qz1e Qz26 Qz2ef Qz30f Qz13cc.
Import Qzda0 Qzee1 Qz1cb9.
Import Qz1b4a Qz788.
Import Base.
Import SourceSemantics.
Import Qz1ac0 Qzd Qz1ed1 Qzb Qz45e Qz26 Qz1ed4 Qz1ed6 Qz1eda Qzd6c Qz1e Qz95b Qze13 Qz959 Qz2ef Qz7ca Qz95a Qz1191 Qz1dd Qz30f Qz1d0 Qz489 Qz1e3 Qzf Qz1197 Qz15 Qza01 Qz84f Qz1e2 Qz1ede.
Import Qz1abb Qz1ee2 Qz12c Qz136 Qz36b Qzd9f Qz375 Qz1ee3 Qz1b4a Qz202 Qz12dc Qz788 Qz1ee4 Qz9cc Qza1.
Import Parameters.
Import extra.
Import Qz12ca Qz118d Qze0d.
Import Qz1ee8 Qz1b41 Qz13cc.
Import Qz1ca6 Qz1eeb Qz861 Qz860 Qz85f Qz12dc Qz255 Qz85c Qz85b Qz85e Qz85a Qzb4 Qz45f.

Import Qz1eec.
Import Qz2008 Qz95e Qz95d.
Import Qz95a Qz1c61 Qz1b4d Qz1b49 Qz16db Qz2e6 Qz787 Qz16ca Qz959 Qzfe8 Qz957 Qz248 Qz13c7 Qz1b4c Qz7ca Qz87a Qz312 Qz37b Qz788 Qz782.
Import Qza0 Qz95b.
Import Qz13c3 Qz1029.
Import Qz1b83 Qz1c63 Qz1c5e Qz786 Qz13c4 Qz96 Qz1b4a Qzd9f Qz1e.
Import Qz1b3b Qz362 Qz2d0 Qz953 Qz9c Qza14 Qz6f.
Import Qz785 Qz489 Qza1 Qz375 Qz4bc Qz15 Qz1d0 Qz1dd Qzf Qzd Qz30f Qz1e3 Qz483 Qz487 Qz78f Qz1b97 Qz1ba0 Qz136 Qz257 Qz37d.
Import Qzc4 Qzee1 Qz12c Qz1cb8.
Import Qz200a Qz2011.
Import Qz16d1.
Import list.
Import Qz1b85 Qz78f Qz13ba Qz13c0 Qz16c5 Qz1b86 Qz1b87 Qz1b88 Qz1b89 Qz1b8b Qz1b90 Qz1b96 Qz16db Qz16ca Qz16af Qz1257 Qz125c Qzfe8 SiteEm.
Import Qz1b97 Qz200a Qz200b Qz200c Qz200d Qz200e Qz200f.
Import Qz1ba0.
Import Qz1c62 Qz1c64 Qz2012 Qz2010 Qz1b4a Qz1eec Qz13c7 Qz13c4.
Import Qz1b34.
Import Qz37c Qz1b83 Qz11ad Qzede Qz11bf.

Import Qz9f5 Qz9f6 Qz312 Qz9e8 Qz964 Qz2c1 Qzc7.

Import Qz482 Qz47f Qz8a Qzf16.
Import Qzf4d Qzf4f Qzf33 Qzf38 Qzf4b Qzf54 Qzf40 Qzd81.
Import Qzf57.
Import Qz11c0 Qz11be Qzef1.
Import Qz11c1 Qz11c3.
Import Qz11c5.
Import Qz11c6.

Import Qz1b3d Qz95b Qz111c.
Import Qz1c81 Qz1c82.
Import Qz1c85.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qzd9f Qzda2 Qz2c4 Qz206 Qz1d0 Qza0.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Import Qzf0d.
Import Qzf1a Qzf15.
Import Qzf1d Qzf56 Qzf55.
Import Qz122e Qz9c Qz362 Qz37d Qzda1 Qzf0e Qz965 Qz4f8 Qz36b.
Import Qz122f Qz13d9 Qz274 Qz203 Qzb4.
Import Qz13da Qz13dc Qz13d3.
Import Qz13e2 Qz13e1 Qz13e3 Qz13e0 Qz352 Qz13b8 Qzee5 Qz2e6 Qz13e4 Qz13e6.
Import Qz13e7 Qz13e8 Qz13eb Qz13d6 Qzf58 Qz15 Qz1dd Qz45f Qz70 Qz26 Qz2df Qzaf.
Import Qz13ff Qz1400.
Import Qz981 Qz983 Qz1b7e Qz476 Qz6de Qz207 Qz782 Qz1b7f Qz13cc Qz1239 Qz7cd Qz36a Qz275 Qz6f7 Qz6e7 Qz6df Qz777 Qz774 Qz369 Qz202 Qz35c Qz2dc Qz87e Qz87a Qz6e8.
Import Qz1c74 Qz357 Qz4c6 Qz1b7d Qz363.
Import Qz1c75 Qz1c76 Qz1c01 Qz377 Qz1c77 Qz1c79 Qz1c7a Qz1bf8 Qz1c7b Qz1c7e.
Import Qz1c72 Qz1bf2 Qz1414 Qz1418.
Import Qz1c80 Qz1c0f Qzfc5.
Import Qzf59 Qz30c.
Import Qz1fe8 Qz1923 Qz2013 Qz1ff0 Qz1c84.
Import Qz191c.
Import Qz2014.
Import Qz2015 Qz1ffb Qz1ffc Qz1f62 Qz2016.
Import Qz1b41 Qz7ca Qz1b3c Qz1c83 Qz1c73.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qz1fe7 Qz1fe0 Qz13d4 Qz13d3 Qz87a Qz111c Qz777 Qz1eec Qz1ee8 Qz1eeb Qz1ff1 Qz1ff2 Qz782 Qz1ff3 Qz783 Qz13e8 Qz1b7f Qz1fef Qz139 Qz11c Qz11d Qz0 Qz1308 Qz130b Qz12f2 Qzcf0 Qz87e.
Import Qz2017.
Import Qz2008 Qz2018 Qz2007.

Import Qz1ca6 Qz9f5 Qz1b40 Qz1b3d Qz861 Qz12dc Qz1b41 Qz15 Qz1e Qzd Qzf Qz1d0 Qz96 Qz45f Qz26 Qzb Qz12c Qz1e3 Qza0 Qz375 Qz791 Qz79a Qz85a Qz85e Qz85d Qz85c Qz858 Qz1ca5 Qz1ca1 Qz7a3 Qz79c Qz7a2 Qz30f Qz7a4 Qz789 Qz1b3c Qz1c84 Qz13cc Qz1c85 Qz7ca Qz3ba Qz255 Qz1dd Qz85b Qz85f Qz860 Qz257 Qz37d Qz1c83 Qz1c73.
Import Qzd9f Qza1 Qz1fe9 Qz1923 Qz1925 Qzc4 Qz206 Qz203 Qz275 Qz200 Qz274 Qz1418 Qz13e7 Qz13e3 Qz2c4 Qz6f Qzeb Qz136 Qz2e6 Qzaf Qzfa.
Import Qz1feb Qz1fea Qz1f62.

Import Relations.
Import Qzfce Qz1c1a Qzf58 Qz1fea Qz7ca Qz87a Qz30c Qz13d6 Qzf59 Qz207 Qz206 Qzb Qzd9f Qz96 Qz769 Qz2dc Qz275 Qz352 Qz1e3 Qz2ef Qz1ff0 Qz12c Qz70 Qz2df Qz377 Qz1feb Qz368 Qz2e5 Qz2c4.
Import Qz2015.
Import Qz1b7d Qz1b7e Qz782 Qz111c Qz13d4 Qz980 Qz981 Qz36a.
Import panSem.
Import Qz760 Qz769 Qz981 Qz980 Qz13b8 Qzaf Qz869 Qz788 Qzef0 Qz122f Qz136 Qz96 Qz12c Qz352 Qz9c Qza0.
Import Qz13e4 Qzf0e.
Import lemmas.
Import Qzd Qzf Qzb Qz14 Qz20 Qz1e Qz7b Qz7c Qz22 Qz11 Qz13 Qze Qz1f.
Import asm.
Import Qzee Qz77 Qz25 Qz71 Qz73 Qz8d Qz84 Qzed.
Import Qz122 Qzf6 Qz127 Qz117 Qz116 Qz6f Qzeb Qzfc.
Import Qz99 Qzb0 Qza8 Qzc4 Qz9c.
Import Qz9d Qzb4.
Import Qz129.
Import Qz12a.

Import Qz12b.
Import Qz12c Qz96 Qz9a Qzaf Qzd7 Qz135 Qz8e Qzbf.
Import alignment.


Import Qz18f Qz37d.
Import Qz472 Qz477 Qz313 Qz255 Qz1de.
Import Qz33d.

Import Qz497 Qz121d Qzef0 Qz120c Qz11e9 Qzd9f Qze74.
Import Qz121e Qz1219 Qzf0d Qz1218 Qz121f Qzf4f Qz47c Qz2dc Qz206 Qz274.
Import Qz2d9 Qz47d Qzeeb Qz171 Qze14 Qzeec Qz487 Qz8a Qz197 Qz120e Qz488.
Import Qz1207.
Import Qz973 Qz4a2 Qz4a4 Qz49c Qz1221 Qz314.
Import Qz4a6 Qz256 Qz2d7 Qz1222.
Import Qz1ae2 Qz122c Qz1ade Qz1adf Qz1227 Qz1223 Qz1ae1 Qz1ae0 Qz1720 Qz499 Qz49e.
Import Qz11ad Qz1ae4.
Import Qz1ae7 Qz1aeb Qz1aec Qzee9 Qz171d.

Import Qz49a.
Import Qz11be Qz7ca.
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qza8 Qz278.
Import Qz982 Qz27b Qz2e3 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0 Qz4f8.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qzdff Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza12 Qza0c Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz279 Qz1d1 Qz24e Qzf7a.
Import Qzf80 Qz2da Qzf81 Qzf83 Qz30f Qz489.
Import Qzf85 Qzf9d.
Import Qzf9e Qzfa9.
Import Qzfac Qzfaa.
Import Qzfae.

Import Qzfb4.
Import Qz1b7e Qzfc5.
Import Qz1f71 Qz1c84 Qzf58.
Import Qz1418.
Import Qz1b7f Qz1b7d Qz13e2.
Import finite_map alist.
Import Qzf Qzd Qz1d0 Qz1dd Qzb.
Import Qz305.
Import Qz8e.
Import Qz306.
Import Qz314 Qz1ee.
Import Qz315 Qz309.
Import Qz316 Qz15.
Import Qz336 Qz337 Qz338.
Import Qz339 Qz30f Qz313.
Import Qz33b Qz1d6 Qz82 Qz8a Qz12c.
Import Qz128 Qz136 Qz37e Qz1e2.
Import Qz37f Qz2d4 Qza1 Qz377.
Import Qz1e Qz380 Qz471 Qz2d0.
Import Qz33d.
Import Qz18f Qz18e Qz256 Qz255 Qz1de.
Import Qz473 Qz475.
Import Qz476 Qz478 Qz477 Qz472.
Import Qz33e Qz459 Qz1e3 Qz207 Qz206 Qz37a.
Import Qz479 Qz2ef.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qz0 Qz15 Qzaf Qz233 Qz246 Qz268 Qz26c Qz26a.
Import Qz26e Qz26d Qz208 Qz26f Qz270 Qz262 Qz264.
Import Qz271 Qz272 Qz299 Qz29a.
Import Qz29b Qz2a0.
Import Qz2b4 Qz2b3 Qz2b5 Qz2b0 Qz2ab.
Import Qz2b6 Qz2b7.
Import Qz2ad Qz2ac Qz144 Qz29d Qz1e2.
Import Qz116 Qz2c5 Qz1fc Qz285 Qz298.
Import Qz207 Qz206 Qz2d3 Qz2d6 Qz12c Qzfc Qz70 Qzbf.
Import Qz2db.
Import Qz2dc Qz352.
Import Qz2e4 Qz35b Qz368 Qz364.
Import Qz36a Qz119 Qz145 Qz18d Qz104.
Import Qz781 Qz479 Qz379.
Import Qz782 Qz13e7.
Import Qz1c83.
Import Qz1f72.
Import Qz30f Qz1dd Qz30a Qz468 Qz466 Qz871 Qz795 Qz3ba Qz259 ProtectedGlobal Qz30d Qz788 Qz46c Qz46f Qz37c Qz248.
Import Qz256 Qz1e3 Qz30c Qz872 Qz463 Qz469 Qz957 Qzefd.
Import Qz9b Qzb0 Qzf Qzb.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Import Qz343 Qzc7 Qz250.
Import Qz128 Qz137 Qz3de.
Import alist.
Import panProps.
Import Qz3ab Qz3b2 Qzb2 Qzc.
Import Qz3df.
Import Qz3e0 Qz3e1.
Import Qzf2 Qz76 Qz3d6 Qz32d.

Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Import Qz3ec Qz3ed.
Import Qz3ee.
Import Qz3ef Qz3f0 Qz3aa.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz45d Qz45c Qz45a.
Import Qz307 Qz308.

Import Qz336 Qz317 Qz313 Qz25e.
Import Qz46b Qz46f Qz464.
Import Qz207.
Import Qz7cc Qz7aa.
Import Qz773 Qz747 Qz470.



Import Qz129 Qz13a Qza8 Qz1d9.
Import Qz1da Qz162.
Import MessageFields Qz9a.
Import Qz25b Qz1c6.
Import Qz25c.


Import Qz25f.


Import Qz10f9.
Import Qz1149.
Import Qz10fa.
Import Qz3ba.
Import Qz1159 Qz33f.
Import Qzd4 Qz8a Qz9c Qz9d.
Import Qz1e5 Qz1e9 Qz1fe Qz1e7.
Import Qz1ae Qz1c4 Qzec.
Import Qzfc3 Qz1237.
Import Qz201.
Import Qz202.
Import Qz203 Qz205.
Import Qz479.



Import Qz1f72 Qz2019 Qz47f.
Import Qz11c1.
Import Qz1b7f Qz1bf1.
Import Qz1c70 Qz1c04 Qz1bfd Qz1c00 Qz1c02.
Import Qz1c17 Qz1c0f Qzfc5.
Import Qz1c1d.
Import Qz1c1a Qzfc2.
Import Qz1401 Qz140f Qz4a1 Qz49e Qz1416.
Import Qz201a Qz1bf2 Qz1c72 Qz1c84 Qz1c83.

Import Qz201b Qz482 Qz1c01.
Import Qz1910 Qz1911.
Import Qz1412 Qz1914.
Import Qzef1 Qz1410 Qz1915 Qz1918 Qz1919.

Import Qz1928 Qz1ba7 Qz17aa.
Import Qz1c05 Qz1ba8 Qz1b30 Qz13e7 Qz1b20 Qz1b1f Qz13b8 Qz1b27 Qz13eb Qz13e3 Qz1b21.
Import Qzf15.
Import Qzf17 Qz504 Qz500 Qz6f3 Qz502 Qzf18 Qz506.
Import Qz6eb Qz6ec Qz6f5.
Import Qzf1b Qzf1c.
Import Qz1c06 Qzf1d Qzf40 Qz1418.
Import Qz1c82 Qz1c73 Qz7cd Qz13d6.
Import Qz201d Qz201e Qz1414.
Import BBJump Qz2020 Qz1417.
Import BBSwap Qz2022.
Import Qz2023 Qz2024 Qz1fea Qz1925.
Import Qz2025 Qz2026.
Import Qz2027 BBPc.
Import Qz2028 Qz2029 Qz1bd9.
Import Qz202a Qz202b Qz202c Qz202d Qz1cb1 Qz1429 Qz1c85 Qz1c22 Qz1c2b.
Import BBCopy Qz2084.
Import Qz12f2 Qz7f8 Qz13c1.

Import Qze15 Qz17cf Qz785.
Import Qz1974.
Import Qz174a Qz17ce Qz17d1 Qz17d2 Qz1936 Qz13fd Qz281.
Import Qz1973 Qz1983 Qz1982 Qz1793 Qz191 Qzd93 Qzdd1 Qz1976 Qz1984 Qz1985.
Import Qz1c41 Qz125c.
Import Qz1c44 Qz1c42 Qz1c43 Qz16f3.



Import Qz47e Qz47d Qzf54 Qzf4f Qz47c Qz280 Qz22 Qz474 Qz47b Qz2de Qzf55.
Import Qz178c Qzf56.
Import Qz311 Qz33d Qz480 Qz143.
Import Qz18bb Qz18c0 Qzf20.
Import Qz1980 Qz203b Qz1972 Qz12dc Qz1929 Qz1971 Qz196f Qz196e Qz197c.
Import Qz197b Qz1b51 Qz2045 Qz2046 Qz1977 Qz1720 Qz95a.
Import Qz1b52 Qz1b56.
Import Qz1975 Qz13e2 Qz17d0 Qz1248.
Import Qz16c9 Qz13e1.

Import Qz2048 Qz1ebb Qz2047 Qz1970 Qz337 Qz1c45.


Import Qz1eb9 Qz1ebc Qz1c9c Qz1c9b Qz18f Qz477 Qz49c Qz4a4 Qz2d7 Qz4a2 Qz1223 Qz12a Qzf0e Qz314 Qz2c0 Qz11ad.
Import Qz101 Qza2 Qzed.
Import Qz1eba Qz2038 Qz1c6b.
Import Qz1257 Qz165e Qz5d7 Qz463 Qz248 Qz633 Qzc8c Qz432 Qz168e Qz348 Qz255.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136.
Import Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0 Qze04 Qzd80.
Import Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz1a0 Qz9b Qz1e3 Qze74 Qzee7 Qz2e8 Qz2d0.
Import Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0 Qz4c7.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0 Qzef2 Qz505 Qzf0a Qzf09 PlacedSites.
Import Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4 Qz190 Qz36b Qzfec RunInvCont Qzfe3.
Import Qz959 Qzfe5 SiteEm Qzfd7 Qzfd6 Qzfbb Qzfc1 Qzfaa Qzfc9.
Import Qzfd5 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469 Qz468 Qz46c Qzefe Qz957 Qzfef.
Import Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz956 CoreSites3.
Import Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzaf Qzb0 Qz2e9 Qz1028 Qz953 Qz509 Qz1029.
Import Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0 Qz102a Qz1032 Qz1033 Qz1034.
Import Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99 Qz2c1 Qz1038 Qz8ee Qz1252.
Import Qz1253 Qz1254 Qz1255 Qz1256 Qz1053 Qz7b0 Qz14c9 Qz5d4 Qz5d5 Qz306 Qz15 Qz5d6.
Import Qz30a Qz5d8 Qz168a Qz1684 Qz1685 Qz1688 Qze8a Qz350 Qz1022 Qz168b Qz852.
Import Qz98a Qz862 Qz987 Qz988 Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qzff4.
Import Qzd23 Qzff6 Qzff7 Qz98c Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz45e.
Import Qz342 Qz26 Qz30c Qz310 Qz9af Qz993 Qz459 Qz46a Qz858 Qz377 Qz428 Qz7f3.
Import Qz7f2 Qz7b2 Qz7a8 Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd28 Qz7b4.
Import Qzff9 Qz7ca Qz5d1 Qz795 Qz7d9 Qz7ce Qz9c8 Qz7d0 Qz339 Qz7ad.
Import Qz7d1 Qz7f7 Qz3d4 Qz34e Qz341 Qzd81 Qz7d6 Qz969 Qz850 Qz7ae Qz7d2 Qz7f0.
Import Qz1009 Qz1008 Qz100a Qz1de Qzc7 Qz5cb Qz647 Qzd25 Qzaff Qzff5.
Import Qz1007 Qzffa Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz1d7 Qz98 Qz8e Qz18e Qz3eb.
Import Qz1d8 Qz2d4 Qz4f8 Qz789 Qz2e6 Qz37d Qz954 Qz9c5 Qzef5 Qz955 Qzefb.
Import Qzefc Qz869 Qz466 Qz259 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d.
Import Qz327 Qzfb9 Qzfe9 Qz100b Qz1011 Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qz1018 Qzddd.
Import Qz769 Qz1019 Qz101a Qz101b Qz4b2 Qz101c Qz1020 Qz45f Qz4b6.
Import Qz4b5 Qz168c Qz168d Qz101d Qz101f Qzd9b Qz4b1 Qz101e Qz1689 Qz1687 Qz9ab.
Import Qzcef Qzd78 Qzd7f Qzd79 Qzd77 Qza01 Qz1518 Qz822 Qzc41 Qz157f Qza14 Qza27.
Import Qz157e Qz1150 Qz9cc Qz1537 Qz1509 Qz14eb Qzd02 Qz9b0 Qz84f Qzd04 Qz1493 Qzd6b.
Import Qz157d Qz156d Qzafe Qz1487 Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qz1532.
Import Qz1508 Qzdf8 Qz9a8 Qzdfa Qzd0f Qz1485 Qz155a Qze78 Qzd7b Qz819 Qzd97 Qz89e.
Import Qz84d Qz848 Qzc45 Qzebc Qzf46 Qz1576 Qza12 Qz1bd Qz80b Qz15b1 Qza2a Qzb48.
Import Qzb49 Qzb33 Qz1d1 Qz7b1 Qz9b1 Qz50f Qz9c9 Qz9d4 Qz9dd Qz351 Qz1db Qz462.
Import Qz9e1 Qz847 Qz849 Qz9ca Qz9d8 Qz81f Qz9d9 Qz9fb Qz9fa Qza02 Qz9f9.
Import Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4 Qza16 Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4.
Import Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf.
Import Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5.
Import Qz208 Qzce8 Qzce7 Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f.
Import Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qzc44 Qzd73 Qzd74 Qzd69.
Import Qzd6c Qzc42 Qzd75 Qz5bd Qza0c Qz80c Qza11 Qzd7a Qzd8a Qz84b Qzdfb Qz465.
Import Qz309 Qz1ee Qzd22 Qzd2e Qzd2d Qzdfc Qzeba Qz8a6 Qzebb Qzb1 Qz15b2 Qz1580.
Import Qz15b3 Qze76.
Import Qz169f.
Import words alignment.
Import Qz100d Qz1692 Qz1695 Qz1694 Qz16a0 Qz16a1.
Import Qz16a2 Qz1696 Qz1258 Qz16a4 Qz16a7 Qz16a5 Qz16a8.
Import Qzcac Qz16ab Qz1697 Qz1698 Qz1699 Qz169a.
Import Qzf02 Qz1690 Qz168f Qz1691 Qz4ae Qz169b Qzc1 Qzed Qzecf Qz7cd Qz1693.
Import Qz381 Qzff Qz9a Qz382 Qz383 Qz8a Qz100 Qz159 Qzf2 Qz384 Qz385.
Import Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6 Qz343 Qz250 Qz137.
Import Qz3de Qz3ab Qz3b2 Qz9d Qzb2 Qzc Qz3df Qz9c Qz3e0 Qz3e1.
Import Qz22 Qz76 Qz2c0 Qz3e3 Qz3d6 Qz32d Qz112 Qz3e4 Qzf0 Qz3e5 Qz3e7.
Import Qz3e6 Qz3e8 Qz3e9 Qz3ea Qz3ec Qz3ed Qz3ee Qz3ef Qz3f0 Qz3aa Qz3f1 Qz3f4.
Import Qzcb Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f Qz45d Qz45c Qz45a Qz307 Qz308 Qz336 Qz317 Qz313.
Import Qz25e Qz46b Qz46f Qz464 Qz207 Qz7cc Qz7aa Qz773 Qz747 Qz470.
Import Qzf06 Qz491 Qz37f Qz100c Qze07 Qz100f Qz1010 Qz169c Qz169d Qz9e8 Qz1021 Qz169e.
Import Qz476 Qz312 Qz33e Qz33f Qz340 Qz2e4 Qz1d5 Qz34d Qz34f Qz352 Qz353.
Import Qzd7 Qz355 Qz4b0 Qz2e2 Qz1d9 Qzc0 Qz3c4 Qz3d0 Qz3cf Qz4b7 Qz4b8 Qz9cf.
Import Qz9d3 Qz9d5 Qz9d1 Qz9cb Qz9d6 Qz5e2 Qz305 Qz7f8 Qz311 Qzd9c Qzde4.
Import Qz16ac Qz16b2.
Import Qz16a6 Qzb45 Qzb42 Qz16a9 Qz16aa Qz16af Qz16b1 Qz16b0 Qze Qz16ae Qz1259.
Import Qz7a6 Qz20e Qz12 Qz3d7 Qz429.
Import Qz16b4 Qz16b3.
Import Parameters SourceSemantics.
Import option.
Import Qz13bb Qz125a Qz125b Qz125c Qzcc9 Qzcc7 Qz2ed Qzcca Qzcc5 Qzcc6 Qz1e0 Qz1df.
Import Qz209 Qz3da Qz90 Qz8f Qzcc2 Qza2 Qz17 Qzcc8 Qza Qz77 Qzfb Qzf7.
Import Qz2ee Qz4c4 Qzcc3 Qzcc4 Qz78 Qz79.
Import Qz130d Qza35 Qza36 Qz9e1 Qz7a5 Qz1259 Qz9af Qz7a6 Qz16b3 Qz16b5.
Import Qz8a5 Qz19b Qz7d8 Qz7da Qz7db Qz7ee Qz7ef Qz7e9 Qz5be Qz19f.
Import Qz1c0 Qz1b6 Qz7f1 Qz51e Qz5da Qz5bf Qz55b Qz7f4 Qz7f5 Qz5c9 Qz7f6 Qz525.
Import Qz5c7 Qz7fc Qz7fb Qz7fd Qz802 Qz803 Qz81b Qz818 Qz81c.
Import Qz19a Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz81e Qz83a Qz838 Qz82c Qz834 Qz83b Qz5ca Qz823 Qz83c Qz820 Qz846.
Import Qz845 Qz84a Qz84c Qz9de Qz9df Qz9e0 Qz9c7 Qz9e2 Qza34.
Import Qz16b6 Qz16b8 Qzcbd.
Import Qzcbc Qzcff Qzcfe Qz16b7.
Import Qz16c3 Qz16c2.
Import Qz16c1 Qz30b Qz30d Qz30e Qz95 Qz16bf LinRel Qz16be Qz16b9 Qz16ba Qz16bb LinDom.
Import Qz3b1 Qz123 Qz16c0.
Import Qz16c4 Qz16c8 Qz16db Qz16da Qz16af.
Import ZArith.
Import Qz1264 Qz13ba Qz16c5 Qz16c6 Qz16c7 Qz16cc Qz16cb Qz16d0 Qz16d2 Qz1265 Qz16ca Qz16ce.
Import Qz95a Qz502 Qz7a0 Qz98b Qz16d6 Qz16d5 RmdEffect ShaEffect.
Import Qz16dc.
Import Qz16f0 Qzce0 Qz16b3 Qz16b6 Qz16b8 Qzcbd Qz1697.
Import Qz427 Qz16dd Qz16e0 Qzbfc Qzcba Qz16e2 Qz5ef Qz16e4 Qz102e Qz16e5 Qzff8.
Import Qz10d5 Qz16e6 Qz16e7 Qz16ea Qzccc Qzce1 Qz16eb Qz16ec Qzcdf Qz16ed Qz16ee.
Import Qz16ef Qzccb Qz13c1 Qz13be Qz13bf Qz13c0 Qz13bd Qzcd3 Qz16f1.
Import Qz16f2 Qz16f3 Qz16f4 Qz16f5 Qz16f6 Qz16f7 Qz16f8 Qz16fa Qz16fb Qz16fc.
Import Qz125a Qz1257 Qz1255 Qz1034 Qz953 Qz1029 Qz1038 Qz1011.
Import Qz1c0 Qz1be Qza0d Qz19c Qz1bb Qz1b6 Qz1a0 Qz1bd Qz1b9 Qz1ae Qz195 Qz19a Qz12c.
Import Qz7b2 Qz7a8 Qz258 Qz248 Qz256 Qz957.
Import Classical.

Import Qzdeb Qz169d.

Import Qz428 Qz429.
Import Qz170b.
Import Qz1706 Qz1705 Qz84d.
Import Qz171b Qz1716 Qz170c Qzf1f Qz348 Qz1709 Qze13 Qz84f Qzd6c.
Import Qz171c Qz1724 Qzf32 Qz1725 Qz1726 Qz170a Qzf95 Qzf26 Qz1701 Qzf2b.
Import Qz1727 Qz170f Qz170e Qz170d Qz16fb Qzd77 Qze02.
Import Qz1728 Qz160a Qz1609 Qz163d Qz5cd Qz1633 Qz1631 Qz1638 Qz1607 Qz1636 Qz162b.
Import Qz1707.
Import Qzd80 Qzd7d Qzd79 Qzd78 Qzdff.
Import Qzf20 Qzf0f.
Import Qz172b.
Import Qz15ea Qz822 Qz846 Qzd81.
Import Qzdf4 Qz1612 Qz1613 Qz161c Qzd6e Qz9af Qz15cf Qz161b Qz15da Qz15f2.
Import Qz172e.
Import Qzf8d Qzf8f Qz123c Qzf8b.
Import Qz1730 Qz162f.
Import Qz1732.
Import Qzc45 Qze6a Qze6d.
Import Qz1734.
Import Qz172f Qz1615 Qz162e Qze35.


Import Qz1738 Qz1736 Qzd7b.
Import Qz1739.
Import Qz173a Qz1733 Qz1634.
Import Qz162c Qz1629 Qz163a.
Import Qz173e Qz173f.
Import Qz1731 Qz1735 Qz817.
Import Qz1741 Qzdee Qz1666.
Import Qz1742 Qz1744 Qz142d Qzdec.
Import Qz1737 Qze03 Qze2a.
Import Qz1745 Qz1740 Qz173c Qz173b Qz15fd.
Import Qz849 Qz848 Qz81f Qz89e Qz84a.
Import Qz1747 Qz172c Qz172d Qz172a Qz1210.
Import Qz1746 Qz1657 Qz1639 Qz1650 Qz1748 Qz169b Qz1729 Qz281.
Import Qz174a Qz17ce Qz17cd Qz174c Qz17d1.
Import Qze14 Qze15.
Import Qzdfe.
Import Qzee9 Qz4d0.
Import Qz1025.
Import Qzee8 Qz17d2.



Import Qz1c6.
Import Qzec Qz1205 Qz972 Qzf9.
Import Qz1208 Qz1e7 Qz1225 Qz1c4.
Import Qz71e.

Import Qz1c98.
Import Qz1226 Qz1c9d Qz204b Qz192f.
Import SiteEm Qzfed Qzfea Qz469 Qzfef PlacedSites Qzf0a HandlerFam3 Qzf09 Qzff0 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz509 Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz956 Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz1037 Qzfd8 Qz1031 Qz1e4 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz2c1 Qz1026 Qz8ee Qz1252 Qz1253 Qz1254 Qz953 Qz958 Qz1255 Qz1257 Qz1264 Qz1258 Qz1259 Qz13ba.
Import Qz16c5 Qz16c6 Qz125a Qz16b9 Qz16ba Qz16bb LinDom LinRel Qz16be Qz3d4 Qzcc5 Qz16c7.
Import Qz204a Qz16c8.
Import Qz1973 Qz2034.


Import Qz204e Qz204f Qz2050 Qz2051.
Import Qz2039 Qz2052 Qz2053 Qz1c45.
Import Qz2054 Qz2055 Qz49b.
Import Qz2e9 Qz2056 Qz2058 Qz1afd.
Import Qz2059 Qz2049.
Import Qz310 Qz342.
Import Qzf59.
Import Qzf5a.
Import Qzf5d Qze73.

Import Qz7f8 Qz7f7 Qz7b2.

Import Qz46a.



Import Qz205a Qz13db Qze0d Qz1a84.
Import Qz1ea1 Qz1ea2 Qz1ea4 Qz1ee6 Qz1e56 Qz205b.
Import Qz205e.
Import Qz205f Qz2061 Qz2038.
Import Qz13b6 Qzf5b Qz13b7.
Import Qz364 Qz775.


Import Qzf4e.
Import Qzb1 Qz47f Qz274 Qz482 Qz499.

Import Qz481 Qz280 Qz47e.
Import Qz49d Qz95.
Import Qz49e.
Import Qz49f Qz4a1 Qz4a9.
Import Qz975.
Import Qz2062 Qz1a86 Qz976 Qz20.
Import Qz125c Qz1708 Qz2063 Qz960 Qz16f2 Qz11.
Import Qz2065.
Import Qza14.

Import Qz468 Qz46c Qzefe Qz957 Qz45e Qz6de.
Import Qz785 Qz10b3 Qz487 Qz12dc.
Import Qz13b4 Qz955 Qz47c.
Import Qz13b9 Qzf5f Qzf5e Qz13c1.
Import Qz47b Qz47a.
Import Qzf63.


Import Qz4fb Qz4f9 Qz4c7.
Import Qz4d4 Qz4ce Qz4c9 Qzeee Qzeef Qz4cf Qz4cd Qz4cc.
Import Qz78 Qz79.

Import Qz1eb9 Qz1c6b Qz1eba Qz1ebb Qz1029 Qz1c9c Qz102a Qz1c9b Qz1038 Qz18f Qz477 Qz2d9 Qz49c Qz4a4 Qz2d7 Qz4a2 Qz1223 Qz12a Qzeec Qz314 Qz2c0 Qz11ad.
Import Qzf11 Qz1720 Qz197a Qzf60 Qz1ae1 Qz496 Qze32 Qza12 Qze00.
Import Qz143a Qzf46.
Import Qz122d Qzfc5.
Import Qz1192 Qz309 Qz463 Qz248 Qz45c Qz464 Qz462 Qz459.
Import Qz1ebd Qz1ebc Qz2035 Qz2085.
Import Qz2069 Qz2086.
Import Qz87e.
Import Qz7ca Qz95f Qz777 Qz111c Qz87a Qz1e3 Qzf58 Qzf5c Qzf61 Qz47d Qzf62 Qzf54 Qzf4f Qz350 Qz50f Qz7ad Qz339 Qz351 Qz30c Qz473 Qzd9f Qz380.
Import Qz878 Qz25e Qz13c2 Qz13d2 Qz7d9 Qz13c8 Qzede Qz95c Qz33b Qz950 Qz13c7 Qzda1.
Import Qz1c6d Qz1b7f.
Import Qzef0.
Import Qz2d1 Qz2ce Qz2bb Qz25c.
Import Qz2d2.

Import Qz97c Qz869.

Import Qz1b08.
Import Qz2cb Qz978 Qz979.
Import Qz2cc Qz1b09 Qzda5 Qzed Qz97b Qz977.


Import Qz2dd Qz2da Qz2d6.
Import Qz165 Qz164 Qz203 Qzfa.
Import Qz356 Qz2e5 Qz206 Qz275 Qz2e4.
Import Qz2d3 Qz190.
Import Qz358.
Import Qz359.
Import Qz2e7 Qz35a Qz35b Qz2db Qz2dc.
Import Qz258 ProtectedGlobal Qz202 Qz35d Qz360 Qz35c.
Import Qz361 Qz362.
Import Qz36a Qz366.
Import Qz36c Qz376 Qz374 Qz375 Qz2e8 Qz200 Qza1.
Import Qz378 Qz37a.
Import Qz2c4 Qz312 Qz33e Qz209 Qz1dd Qz15.
Import Qz26.
Import Qz257 Qz37d Qz256 Qz255 Qz489 Qz30f Qz483.
Import Qz782 Qz786 Qz37b Qz33f Qz781 Qz479.
Import Qz787 Qz951 Qz78a.
Import Qz12b Qz4f8 Qz2d0 Qz377 Qz967.
Import Qz1ad4 Qz2cd Qz2c6.
Import Qz1b0b Qzaf.
Import Qz1b0a Qz1b0c Qz1b0d Qz1add Qz1b01 Qz769.
Import Qz1b0e Qz1b16 Qz1af5 Qz97d Qz97a Qz1b14 Qz1af3 Qz1af1 Qz3c6 Qz10c4.
Import Qz1b17 Qz1b19 Qz1b1a.

Import Qzf33 Qzf34 Qzf37.
Import Qzf76 Qzf38.
Import Qz122e Qz13d7 Qz13d8.
Import Qz13de Qz13df Qz13dd Qz13d4 Qz13dc.
Import Qz13e0 Qz363 Qz357 Qz4c6 Qz2e6.
Import Qz965 Qz207.
Import Qz1b1f Qz13e7 Qz13e1.
Import Qz204c Qz788 Qz981 Qz980.
Import Qz33c Qz1d6 Qz1e2.
Import Qz33d.
Import Qz474.
Import Qz2068 Qz204d Qz2064 Qz475 Qz13d6 Qz2df Qzda6.
Import Qz13d3 Qz36b.
Import Qz1f71 Qz1b80 Qz1c6e Qz1b7e Qz13e2 Qz352 Qz476 Qz13b8 Qz122f Qzf0e Qz13e3.
Import Qz2087 Qz2028 Qz45f Qz2047.
Import Qz2088.
Import Qz128 Qzd9 Qzb0 Qz25 Qz191 Qz8e.
Import Qz1f Qz171.
Import Qz193 Qz13a Qz129.
Import Qz194 Qz8b.


Import Qz1a7.
Import Qz196 Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.

Import Qz18e.
Import Qz572 Qz571 Qz52e.
Import Qz1a0 Qz5c8 Qz9b Qz1ae Qz1b9 Qz19d Qzd5 Qz9c Qz9d Qzc4 Qzb Qzc7 Qz136 Qz1b8 Qzfe Qz1bd Qz819 Qz12c Qzb4 Qz96 Qz199 Qz99 Qz8a Qzf Qzd Qz318 Qz1700 Qz1ad8 Qz198 Qz195.
Import Qz1b5 Qz19c Qz7e2 Qz1bb Qz22 Qz99e.
Import Qz7e3 Qz512 Qz5a4 Qz514 Qz16fe Qz16fd Qz1ac9 Qz16ff Qz1b7 Qz1bc Qz1ad0 Qz515 Qz197 Qz564 Qz1b6 Qz1e Qz19a Qz59c Qz594 Qz1c3 Qz1b0 Qz1b3 Qz54d Qza0 Qz1ad9 Qz534 Qz192 Qz1ad Qz1ad7.
Import Qz1adc Qz1adb Qz5ca Qz432 Qz1aca Qz19f Qz1acd Qz1ada Qz53d Qz7fc Qz7fe Qz2ef Qz1ad3 Qz1acb Qz1ad2.
Import SourceAllocation.
Import Qz1b02.
Import Qz1b06.
Import Qz1b07 Qz1adc Qz1b25.
Import Qz7f5.



Import Qz4cd.
Import Qz13fd Qzeed.

Import Qzf76.
Import Qzfcb Qz13dd Qz13d4.
Import Qz13de Qzee8 Qzeef Qzf35 Qzeee Qz4d4 Qz4d0 Qzf36.
Import Qz1e8 Qz4d6.


Import Qz19ce.
Import Qz1210.
Import Qz1ba8.

Import Qz1c30.
Import Qzc1.
Import Qz1c3c Qz1c33 Qz13fe Qz2e9 Qz186a Qz1c3b Qz1c32 Qz1b42 Qzfc9 Qz1265 Qz1c1d Qz95.
Import Qz4c5 Qz1c24.
Import Qz1c40 Qz17aa.
Import Qz1c4b Qz1c50.

Import Qze14 Qz1c4f Qz277 Qz1ba9.


Import Qz1c2f Qzfe5 Qz1ff Qz157f Qz1bd3 Qzeeb Qz1e4 Qz192f Qzfaa.
Import Qz1c53.
Import Qz1c56.


Import Qz1c57 Qze8f Qz1c58.

Import Qz1bff.
Import Qz1d7f.
Import Qz1bf0 Qz1414 Qzf45.

Import Qzf39.
Import Qz11bf Qzef1.
Import Qz11c0.
Import Qz480 Qz9f4.
Import Qz2089.
Import Qz208a Qz208b Qz202a Qz2088.
Import Qz1bd7.
Import Qz959.
Import Qz102a Qz8e0 Qz1cbf Qz3bd.

Import Qz4cc Qz129 Qz135 Qz4c9 Qz9d.
Import Qzf33 Qzf19.
Import Qz120e Qz120c.
Import Qz1c4c Qz49b Qz35f Qz4f8 Qz876.
Import Qz1c5c Qz1156.
Import Qzf73 Qzf38.
Import Qz11e9 Qz191f Qze74.
Import Qz1c47 Qz1c5f Qzddd.
Import Qzf6b.
Import Qzf69 Qzf6e.
Import Qzf6f.
Import Qz1b14 Qz1b0d Qz196e.

Import Qz1b33 Qz1b80 Qz473.

Import Qz1b34 Qz1b3c Qz788 Qzefe Qz468 Qz46c Qz1192 Qz312.
Import Qz1b82.
Import Qz1b81 Qz471 Qz2d4.

Import Qz1b3b.
Import Qzf0c Qz4ae Qz2d2 Qzecf Qz4c6 Qz3c6 Qzb4 Qz2d0 Qz965 Qzef3 Qzda6.

Import Qzda3 Qzf70 Qzef5 Qzd9 Qz1d8 Qz99.

Import Qzf68.
Import Qz9c5.

Import Qz27b Qz27c Qz37f Qz380 Qz37e MessageFields.


Import Qz1c60 Qz1c65 Qz13c4 Qzf02 Qz1b17 Qz1ba5 Qz13c3.
Import Qz1c66 Qz1b4a Qz375 Qz1ba6 Qz143a.
Import Qzf7d Qz982 Qz2ce.
Import Qzd9f.

Import Qz1acd Qz1b03 Qz1acb Qz1add Qz1adb Qz16fe.
Import Qz1b2b Qz1b2d Qz1401 Qz13ff Qz1b2a Qz1b1d Qzef0 Qz4c7.
Import Qz1b2e Qz1b2f Qz1403 Qz1417 Qz2e8 Qz361 Qzee5 Qz362.
Import Qz13e9 Qz13d9 Qz122e Qz122f.
Import Qz13e0 Qz13d3 Qz769.

Import Qz1b26.
Import Qz1b31 Qz13eb.
Import Qz1c59 Qz1b20 Qz1b27 Qz1b1a Qz1b21 Qz1b29.
Import Qz13b8.
Import Qz1c67 Qz1cb7.
Import Qz1cb9 Qz16d1 Qzee1 Qz197c.




Import Qz1c54 Qz4a1 Qz49e Qz49f Qz4a0 Qz27a Qz1252 Qzdaa.
Import Qz1c52 Qz1f40 Qz1c51 Qz972 Qz22.
Import Qz13e1 Qzf58.
Import Qz1ba7 Qz1c4a.
Import Qz1cb6 Qz1cb4 Qz95b Qz1c5b.

Import Qz1cbc Qz1cbb Qz1930.
Import Qz986 Qz489 Qz980.
Import Qz2df.
Import Qz1c6c Qz18e Qz274 Qz1ae7 Qzf1f Qz122d Qz1b0f.
Import Qz1b7f Qz1c6e Qz121e Qz13e3 Qz1b1f.
Import Qz1c06 Qz13e2 Qz1b7d Qz1b30 Qz1418.
Import Qz1c07 Qz1bf2 Qz1bf1.
Import Qz1b7e Qz1c5a Qz13e7 Qz1c68.
Import Qz1c10 Qz1c04 Qz1c02 Qz207.
Import Qz1c6f Qz1bb9 Qz1c00 Qzf20 Qz1a68 Qz1bfd.
Import Qz1c18 Qz1bc8.
Import Qz1c71 Qz1c70.
Import Qz1c19 Qz1c17 Qz1c73 Qz7cd.
Import Qz1c23 Qz1c22 Qz1c85.
Import Qz1c25 Qz1bd9.
Import Qz1c2c.
Import Qz1c2b.
Import Qz1c8c.
Import Qz1cb3 Qz1cb2 Qz1cb1.
Import Qz1c3e Qz1c3d Qz1c31 Qz1c2e Qz1029.
Import Qz1cbe.

Import Qz47d.
Import Qz203 Qz481 Qz482 Qz47f Qz47c Qz8a.

Import Qz483.
Import Qz256 Qz1de Qz255 Qz476.
Import Qz484 Qz479 Qz206 Qzfa Qz200.
Import Qz485 Qz486.

Import Qz487.
Import Qz488.
Import Qz48c.
Import Qz48d.
Import Qz48e Qz48f.
Import Qz490 Qz492.
Import Qz352 Qz2dc.
Import Qz35c Qz2da Qz12a Qz190 Qz357 Qz2e6 Qz36b Qz136.
Import Qz496 Qz12b.
Import Qz498 Qz499 Qz2d9 Qz2d7 Qz472.
Import Qz49a.
Import Qz49c.
Import Qz4a5 Qz37d Qz378.
Import Qz258 Qz4a6 Qz4a7 Qz359 Qz35e Qz1d2 Qz358 Qz36a Qz2dd.


Import Qz1cba Qz1cb5 Qz1c55 Qz171 Qz377 Qze0d.
Import Qz4a8.
Import Qz11ad Qzf0e.
Import Qz278 Qz253 Qz24b Qz252 Qz251 Qz6f Qzeb Qzec Qz116 Qzfc Qz127 Qz144.
Import Qz279 Qz209.

Import Qz1cc0 Qz1c2d.
Import Qz826.

Import Qz1f42 Qz1f41 Qz11be Qz1f43 Qz1cc1.
Import Qz1cc3 Qz1cc2 Qz1cc4.
Import Qz1cc5 Qz1cc8 Qz1cc9 Qz1cc7 Qz1cc6.
Import Qz1cca.
Import Qz1f44 Qz1ccb.
Import Qz9a8 Qz525.
Import Qz5be Qz51e Qz5c7 Qz7e9 Qz7e7.
Import Qz1b6 Qz987 Qz9c Qz5c2 Qz5c6 Qz1c0 Qz55b.
Import Qz822 Qz3cf Qz1a1 Qz5c0.
Import Qz9a9 Qz81b Qz80b Qz989.
Import Qz353 Qz9cb Qz9cd Qz350.
Import Qz818.
Import Qz197 Qzd12 Qzafd Qz505 Qz1b8 Qzafb Qz34d Qz1d6 Qza27.
Import Qzd13 Qza07 Qzd5.
Import Qzd1f Qzd19.
Import Qze82 Qzb1b.
Import Qze83.
Import Qzdfc Qze0e Qze84.
Import Qze85.
Import Qzfc5 Qz37c Qz5eb.
Import Qzf2c Qzf88 Qze02 Qz19f.
Import Qze66.

Import Qzf95 Qze32.
Import Qz1169 Qz116a.
Import Qz116b.
Import Qze6d Qzf0f Qzf12 Qzf8b Qzf96 Qzf8d Qze6a.
Import Qz116e.
Import Qz116f.
Import Qz119a.
Import Qzd77.
Import Qzd80 Qzdff.
Import Qz309 Qz1ee Qz1198 Qz465 Qz1187 Qz1197 Qzd8a Qzdfb Qzd22 Qzd2e.

Import Qzd01 Qz9cc Qzd2d Qz9f8 Qz957 Qz8a5 Qzcac Qzaff.
Import Qz1885.
Import Qz84b.
Import Qzd78.
Import Qza2a.
Import Qz7ca Qzb48 Qzb49 Qzb33.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Import Qz9af Qz9b1 Qz7ad Qz9c8 Qz11 Qz1e.
Import Qz1e3 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Import Qz9d9.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd Qza0c.
Import Qzd76 Qzd79 Qzd7b.
Import Qzd7c Qzd7d Qzc45 Qzd7f.
Import Qzd8c.
Import Qz819 Qzd81 Qza0f Qzd8d.
Import Qzdfe.
Import Ast HostMemory.
Import Qz1876 Qz118c Qzc41 Qz1197.
Import Qzf80 Qz2da Qzf81 Qzf83.
Import Qze33 Qze5d Qzf88 Qze6a Qzd7d Qz4f8.
Import Qzf8c Qzf0f Qze5e Qza0f.
Import Qze35 Qzf8e.
Import Qze6d Qzf8f Qzf8d Qzf27 Qzf26 Qzf28.
Import Qzf95.




Import Qz1abb.
Import Qz9a9.
Import Qz80c Qza11.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7f Qzd8a.
Import Qzd97.
Import Qze02 Qzd7b.

Import Qze10.
Import Qzf22.

Import Qzf12.
Import Qzea5.
Import Qzdfb Qz1ee Qz9cc Qzd2d.
Import Qzdfc.
Import Qze79 Qze0f Qzd0f.
Import Qzea6 Qzdfd Qze13 Qzd0e Qzcf7 Qzd02 Qze7b Qze0e.

Import Qzebd Qzebe Qzecb.
Import Qzecd Qzf11 Qzf1f Qz1172 Qz1173 Qzf14 Qz1163 Qzf2e Qz1174 Qzf2b.
Import Qza01 Qz1171.
Import Qzea8.

Import Qz1183.
Import Qz11a0 Qz119f Qz11a4.
Import Qz11a6 Qz11a7 Qz1177.
Import Qz11a8 Qz1175 Qz11aa.
Import Qze29.
Import Qzd8d Qz196f Qz196e Qzc45 Qzd80 Qz89e Qz1700 Qza12 Qza0c Qz1607.
Import Qz1178 Qz117a Qz1179 Qz117e Qze32.
Import Qz1186 Qz1185 Qz1169 Qz11ab Qz1180 Qz117f Qz1a68 Qz1abc Qz1abd.
Import Qzf96.

Import Qza2 Qz8e Qz3c6 Qz19b Qz3cf Qz7b2 Qzc0.
Import Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad.
Import Qz7da Qz7d9 Qz7b1.
Import Qz7db Qz7ee Qz7ef Qz7e9 Qz5bd Qz19f Qz1c0 Qz1b6.
Import Qz7f0 Qz7f2 Qz7f1.
Import Qz7f3 Qz51e.
Import Qz5bf Qz5be Qz55b.
Import Qz7f4.
Import Qz5c9.
Import Qz7f6 Qz525 Qz5c7.
Import Qz7fc Qz7fb.
Import Qz7fd Qz802.
Import Qz803 Qz81b Qz818.
Import Qz81c Qz19a Qz80b.
Import Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz81e Qz81f Qz83a Qz838 Qz82c Qz834.
Import Qz83b Qz822 Qz5ca Qz823 Qz83c.
Import Qz847 Qz1bd.
Import Qz848.
Import Qz849 Qz845 Qz846.
Import Qz84a Qz84b Qz84c Qz7f5.
Import Qz84d Qz820.
Import Qz9de Qz9df.
Import Qz9e0 Qz24e Qz2e3 Qz9c7 Qz311.
Import Qz9e2 Qz9fa Qz9af Qz4b6.
Import Qz9fb Qzc2c.
Import Qzcfd Qz9d1 Qz5d1 Qz9d5.
Import Qzcfe.
Import Qzcff Qz8a5 Qz9f8 Qzd00 Qzaff.


Import Qzd01 Qz1187.
Import Qz11b6 Qz1ac3 Qz1ac4 Qz1ac2 Qz1ac1 Qz1abe Qz1abf Qz1ac0 Qzdff Qz1184 Qz1182.

Import Qzea7 Qze11 Qzd22 Qzd2e Qzeb8 Qz876 Qz79a Qz819.
Import Qz1199 Qzd81 Qz116e Qz116d Qz116b Qzf2c.
Import Qz116f Qz1170 Qz119b Qz119e.
Import Qz1ac5 Qz1aba Qz1ac6 Qzf8b.
Import Qz13d0.
Import Qz197 Qz640 Qz5cb Qz3d4.
Import Qz969 Qz508 Qz1d5 Qzb1 Qz2c1.
Import Qza03 Qzcf3 Qzcf4 Qzc81.
Import Qzb1b.
Import Qz15 Qzec9.
Import Qz1d1 Qza0.
Import Qz1ac8 Qz1ac7 Qzeca Qza27 Qzafe Qz1886 Qz95b.

Import Qz258 Qz3ba Qz2c4 Qza1 Qz6f Qzeb.
Import Qzed Qz98c Qz11b2 Qz382 Qz11b1.
Import Qz465 Qz464 Qz5ec Qz348.
Import Qz255.
Import Qz309.
Import Qz30a Qz30b Qz30c Qz30d Qz30e.
Import Qz30f Qz306 Qz307 Qz308 Qz248.
Import Qz1a0 Qz5ce Qz5ed Qz5da Qz5d8 Qz5cf Qz5cc.
Import Qz5ef Qz45e Qz45d Qz462.
Import Qz5f0 Qz1e2 Qz432 Qz428 Qz5d7 Qz5d6.
Import Qz633 Qz9e1.
Import Qza17 Qz3b0 Qz1df.
Import Qz5d5 Qz5d4 Qz463 Qza1f.
Import Qz1ba8 Qz1b2e Qz1b30 Qz1ba9.
Import Qz17aa Qz1ba7 Qz1b1f Qz1b0d Qzf20 Qzdfe.
Import Qz9b Qz2e9 Qz186a Qz1c2d.
Import Qz102a Qz1c2c.
Import Qz1c24 Qzfaa Qz1bd3 Qz1c25 Qz1e3 Qz95.

Import Qz257 Qz13e9 Qz13d9 Qz13ea Qzf1a Qzf1d Qz274.
Import Qz1cca Qz1ccb Qz1cc8.
Import Qz1c2f Qz13eb Qz1b27 Qz1cb5.
Import Qz3bb Qz11b3 Qzc8c Qz1ccc.

Import Qzf46 Qzf48.
Import Qz130d Qz1bef Qz45f Qz26 Qz7a5 Qz7a6 Qz16b6.
Import Qz1bf7 Qz505 Qz4cb Qz22 Qz27c Qz1e5 Qz1bfa Qz1bf9.
Import Qz13e6 Qzeeb Qze14 Qz1bfe.
Import Qz1c00 Qz1c03 Qz1915 Qz486.
Import Qz489.
Import Qz1c04 Qz1bf3.
Import Qzeef Qz4d4 Qz256 ProtectedGlobal.
Import Qz1bf4 Qz1bf5 Qz4d6 Qz4a1.
Import Qzc4 Qz166 Qz6e2 Qz164 Qz206 Qz203 Qz275 Qzd9.
Import Qz1bf8 Qzb0 Qz4c5 Qzf1c Qz165.
Import Qz8a.
Import Qz754.
Import Qz438 Qz1bf6 Qz1e8.
Import Qz1bee Qzf47 Qz1c0f Qz1bf0 Qz1bff Qz785.
Import Qz1c10 Qz1c11 Qz1c12 Qz1c0e Qz1c0b Qz1c0d Qz1b2b Qz1c07 Qz13e0 Qz13fe Qz13fd Qz1412 Qz1414 Qzf0d.
Import Qz1c19 Qz1c1d Qz1c21 Qz1c22 Qz1bd7.
Import Qzf Qzd Qzb Qz16 Qzfab Qz96 Qz12c Qz136 Qz1e Qz15d Qz15e Qzfc5 Qzef0 Qz769 Qz35c Qzaf Qzf0e Qz2d0 Qz99 Qzb4 Qz1e6 Qz9c Qzd9f.
Import Qz1418 Qz13e7 Qz13e2 Qz13e1 Qz13d3 Qz13e3 Qz122f Qz2e6.
Import Qz11ad Qzd5 Qz352.
Import Qz1419 Qzfda Qz1427 Qzfd9 Qz1d0 Qz1dd Qz2ef Qzda6 Qz9d Qz36b Qz12b Qz190.
Import Qz1c1a Qz1c1b.
Import Qz1c1c Qz192f Qz12ca.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Qz11c Qz11d Qz139 Qz37a Qz8e2 Qz10f1 Qz1057 Qz77f Qz94f Qz71c Qz0 Qz751 Qz746 Qz73f.
Import Qz13b3 Qz1308 Qz130b Qz12f2.
Import Qz1bae.




Import Qz1bc8.

Import Qz1bd0.
Import Qz1bd2 Qz1bd5 Qzfaa Qzfb4 Qz1bd4.
Import Qz1bd6 Qz1bd9.
Import Qz1bda Qz1bdb.
Import Qz1bcb Qz1bdc.
Import Qz506 Qzeed Qzef2 Qzef4.
Import Qz1e4.
Import Qz1bdd Qz1bde Qz1bd8 Qz1bd7 Qz11c0 Qz11be.
Import Qz1bdf Qz1031 Qz160 Qz133 Qz1be0 Qz1be3 Qz1915 Qz48f Qz1416 Qzfda Qz1427 Qzfac Qzfc2.
Import Qz102a.
Import Qz1c23 Qz1c26 Qz1be7 Qz1be5.
Import Qz1bd3 Qz1c24 Qz1c1d Qz95 Qz1bea.

Import Qza07.
Import Qz192c.
Import Qz1bc6 Qz1c19 Qz1c18.
Import Qz1c25.
Import Qz1c27 Qz502 Qz1c28 Qz1c29 Qz1c2a Qz1c2b.

Import Qz1c06 Qz1928.


Import Qz1b13 Qz1af5 Qz1af3.
Import Qz383.
Import Qz1b1b Qz1b07 Qz1acd Qz1700.
Import Qz129.
Import Qz970 Qz1b1c.
Import Qz14dd.
Import Qz1af2 Qz1c6 Qz1b1e Qz1b19.

Import Qzdee Qzdf4.



Import Qz1b2c Qz1212 Qz1add Qz1b03.
Import Qz18f.
Import Qz1b0d Qz1b14.

Import Qz1a68.


Import Qzf02 Qz143a.
Import Qz1b32 Qz1b3b Qzda0.
Import Qz17aa.
Import Qz1b47 Qz1b46.
Import Qz1b25.
Import Qz15d0.
Import Qz1ae Qz175.
Import Qz19b Qz19d Qz199 Qzfe.
Import Qz19c Qz1b5 Qz1b9.

Import Qz1bb Qz1b7.
Import Qz195.
Import Qz1bc.
Import Qz1be Qz1bf.

Import Qz510.
Import Qz511 Qz1ad.

Import Qz51f Qz5c1.
Import Qz19a Qz1ac9 Qz16fe.
Import Qz1aca Qz16fd Qz579.
Import Qz1ccf Qz1acb.
Import Qz519 Qz517 Qz1ac Qz51d Qz51c Qz1ab.
Import Qz524 Qz1aa.
Import Qz198 Qz52c Qz515.
Import Qza10 Qza0e.
Import Qza13 Qze03 Qz592 Qze19.
Import Qzd90 Qz53c Qz55d Qz531 Qze1a Qze1b Qze1c Qza0d Qze1e Qz53d Qz318 Qze24 Qz537.
Import Qze25 Qze2c Qze1f.
Import Qze2d.
Import Qze2e Qze2f.

Import Qze52 Qze4e Qze51.
Import Qze59 Qze34.
Import Qz9a2.
Import Qze61.
Import Qze65 Qze62.
Import Qz7f5 Qz382.
Import Qz1cca Qz1ccb.
Import Qzf41 Qzf42 Qzf44 Qz798.
Import Qzf45 Qz1411.
Import Qz13e0 Qz13e7 Qz13d3.
Import Qz1bcf Qz1bb6 Qz1bef Qz16b6 Qz98d.

Import Qz1c6f Qz1bfc.
Import Qz1c07 Qz1b2b Qz1bf3 Qz121f Qz486.
Import Qz1c00 Qz13b8 Qz1bfd.
Import Qz16b7 Qz130d Qz8a6 Qzd44.
Import Qz1412 Qz13fe Qz1410 Qzeec Qz13fd Qz192e Qzef3 Qz192f.
Import Qz1931.
Import Qz1c10 Qz1b2e Qz1b1f Qz1b26 Qz1b1d Qz1b21.
Import Qz19ce Qz1c13 Qz1a35.
Import Qz1cef.
Import Qz1c78.




Import Qz9ea Qzda4 Qz7cd.

Import Qz97d Qz97a Qz13c3 Qz13c4 Qz13c5.

Import Qz1cf1 Qz1ba6 Qz1b20 Qz1b17 Qz1c60 Qz1b29 Qz1b1a.
Import Qz1b4a Qz1b31.
Import Qz1b27 Qz1b30 Qz13e3.
Import Qz111c Qz13e8 Qz1b7d.
Import Qz1cb4 Qz1ba7 Qz1c5b.
Import Qzd08.
Import Qza2a Qzb48 Qzb49 Qzb33.





Import Qz9d8 Qz9d9.

Import Qzb2d Qzb2e Qzb4a Qzb2f.
Import Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7.
Import Qzcb8 Qzcad Qzc81.
Import Qzce8 Qzce7 Qz2be Qzceb.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f Qzd5d Qzd5b Qzd60 Qzd71 Qzd72.
Import Qzd73 Qzcef Qzd74.
Import Qzd69.
Import Qzd8a Qzd97.
Import Qze79 Qze0f Qzd0f.

Import Qz1173 Qz1163.
Import Qz1174 Qz1171 Qz1177 Qz116d.
Import Qz1182 Qz1184 Qz11a0 Qz119f Qz11a4 Qz11a6 Qz11a7.
Import Qz4cf Qz4ff Qz423.
Import Qz1ba Qz972 Qz277 Qza8.
Import Qz278 Qz982 Qz27b Qz4fe Qz2ce Qze07.
Import Qze08 Qze09 Qzdac Qzdab.
Import Qze0a Qze05 Qz4f7 Qze0c Qzddc Qzdd4.
Import Qzf65 Qzf67 Qzf74.
Import Qzf73 Qzf77 Qzf78 Qzf76 Qzf75.
Import Qzf7d Qzf7f.

Import Qzfa6 Qzfa7.
Import Qz11bd Qz11c9 Qz11c6 Qz11ce Qz11d3.


Import Qz11d5 Qz11b9.


Import Qzf86 Qz985.
Import Qzf87.


Import Qzfa2.
Import Qzfa4.
Import Qzfa5 Qzfa3.
Import Qzfa8.
Import Qz11d7.
Import Qz10bb Qz11e7 Qz11d6.

Import Qz1cf6 Qz11e8.

Import Qz13d0.

Import Qzf56 Qz1cf7.
Import Qz1d5f.
Import Qz1cbb Qz1d60.
Import Qz1d61 Qz1d64.
Import Qz1d65 Qz1d66 Qz1d5d Qzf69.
Import Qz1d67 Qz1d6b.
Import Qz1d6e Qz11d4 Qz1d54.
Import Qz1d73.
Import Qz1d74 Qz357.
Import Qz1b7f Qz1d75.
Import Qz1d76 Qz11c1.

Import Qz1d77.
Import Qz1d78 Qz482 Qz2df Qz47f.
Import Qz1d84.

Import Qz1ced Qz1cee Qz1cf0.

Import Qz25f.

Import Qz116f Qz116e.
Import Qz1cce Qz1ac0 Qz1ccd.
Import Qz166 Qz4c5.

Import Qz1219 Qz1cea.

Import Qz120d.
Import Qz1cec Qz120e Qz1ceb Qz1cb5 Qz1cc8.
Import Qzf4d Qzf4b.
Import Qz1ae6 Qz121d Qz121b Qz11e9 Qz121c Qzf4f Qzf54.
Import Qz1ae7.
Import Qz13eb Qz11f0.
Import Qz1abe.
Import Qzf88.

Import Qzf89 Qzf24.
Import Qzf98 Qzf99 Qzf8a.
Import Qzf9a.
Import Qz1183 Qz1186.
Import Qz11a8 Qz11ca Qz116c Qz116b Qz1170 Qz11d0.
Import Qz11d2.
Import Qz1c4.
Import Qzf96 Qz11d1.
Import Qz1ccc Qz1418 Qz11ad Qzfc5 Qz13e2 Qz13e1.


Import Qz192 Qze01 Qze00.
Import Qze5e Qze33 Qze5d.
Import Qzf13.
Import Qz165a Qz1650 Qz15fd Qz1659.
Import Qz1639 Qz1657 Qz163d Qz160b.
Import Qz163a Qz17c6 Qz1651 Qz1635.




Import Qz951 Qz952.
Import Qz95a.
Import Qz7d9.
Import Qz1f44 Qz1d86 Qz1725 Qz1f45 Qz1cd0 Qz1a87 Qz157f.
Import Qz30d Qz467 Qz259.
Import Qz469.

Import Qz46b Qz7aa Qz7ac Qz7a9 Qz7c6 Qz7c9 Qz337 Qz7c8 Qz7c5.
Import Qzed Qzc1 Qz12 Qze.
Import Qz14 Qz45b Qz13 Qz1f1.
Import Qz468.

Import Qzec3.
Import Qz488.

Import Qzec4.
Import Qzf80.
Import ReachReturning Qzf9c.


Import Qzf30.
Import Qz208d Qz1f46 Qz1d85.
Import Qzf9b.
Import Qzee9.
Import Qzf82 Qze15 Qze14.

Import Qzdaa.
Import Qz1ff Qze06 Qzf34 Qz963.

Import Qzf84.
Import Qzd6 Qz2d9.
Import Qz2d6.
Import ReachKey Qzfa9 Qzf9e Qzf9d Qzf83 Qz2da.
Import Qz5ef Qz85d Qz30e Qz79e Qz381.
Import Qz463 Qz464.
Import Qz98a Qz1f2 Qzd2.
Import Qz98b Qz79f.
Import Qz98c Qz990 Qz994 Qz7fa.

Import Qz995.
Import Qz4d4 Qz4a4.
Import Qz960 Qz1e8.
Import Qz961 Qz250 Qz490.
Import Qz962.
Import Qz986 Qz279.


Import Qz19e Qzfc.
Import Qz2091 Qzf7e Qz1e5 Qzf85.


Import Qze29 Qz518.
Import Qzf10 Qze6c Qze73.


Import Qz2093 Qz2092 Qz2090 Qz208f Qz1930 Qz1f40 Qzf81.
Import Qzf58 Qz70 Qzf64 Qzf3a Qzeeb Qzf63.

Import Qz1bb0 Qz1bb3 Qz1bb4 Qz1bb2 Qz47d Qzf62 Qz33d.

Import Qz1bb9 Qz1719.
Import Qz1bc0 Qz1bc3 Qz171a Qz1bc4.



Import Qz209c Qz209a Qz2099 Qz2098 BBCall Qz2095 Qz2094 Qz209d Qz1bb5 Qz1bd1 Qz1bcc Qz1bca Qz1bc5 Qz1bba Qz1bc9 Qz1bb1 Qz95c.


























Import Qz2c88.




Import Qz7b3 Qz7ce Qz34b Qz7b1.
Import Qz9b0 Qz9b1 Qz9c8 Qz11.
Import Qz9d4 Qz9dd Qz4b5.
Import Qz462 Qz9e1 Qz849 Qz7f3 Qz988.
Import Qz9fb.
Import Qza02 Qz9f9 Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd.
Import Qza16 Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz50a.
Import Qzce5 Qz208.
Import Qzc44.



Import Qze77 Qze7a.


Import Qze9f.




Import Qzec Qz27c.

Import Qz1579 Qz1585 Qzc41 Qz1567.
Import Qz1583.
Import Qz1777 Qz1779 Qz1789.
Import Qz178a.
Import Qz178b.
Import Qzd9e Qz12e4.
Import Qzc46 Qz125c Qzee5.





Import Qze7c Qze76 Qze7d.
Import Qze86 Qze8a Qz7b0 Qz7b5.

Import Qzed0 Qzea3.






Import Qz112f Qzaff Qz5d1.
Import Qze98 Qzeaa Qz918 Qze9d.

Import Qzf2c Qzf2d Qzf2e.



Import Qzebc.
Import Qzeae.
Import Qz1164 Qz1162 Qzf14 Qzeb0.
Import Qz1165 Qz1166 Qz1167 Qz1168.
Import Qzed4 Qzed3.
Import Qzed6 Qzed8.
Import Qz115a.
Import Qz1150.
Import Qze12.


Import Qzdfb Qz465 Qz30a Qzd22 Qzd2e Qz9f8 Qzd2d.

Import Qz5be Qz51e Qz5c7 Qz7e9 Qz7e7.
Import Qz1b6 Qz5c6 Qz55b.
Import Qz3cf Qz1a1.
Import Qz989.
Import Qz9cd.
Import Qzafd.
Import Qze84.

Import Qze11.
Import Qzea5.
Import Qzeb8.

Import Qzebe Qzecb.
Import Qzecc.

Import Qze02 Qz9a9.

Import Qzea7 Qze13 Qzea8 Qze0e.
Import Qzeaf Qzeb1 Qzeb3 Qzeb5 Qze96.
Import Qz339 Qz9ec Qz7d6 Qz25e Qz87a Qz950 Qz7da Qz7b2 Qz9f0.
Import Qz9f1 Qz7f1 Qz9f2.
Import Qz9e8 Qz9f3 Qz345 Qz349 Qz7f7.
Import Qzd9a Qz9f6.
Import Qzd24.
Import Qzde2 Qzde3 Qzda1 Qz206.
Import Qz9e7.
Import Qzb17 Qz9ad.
Import Qzde5.
Import Qzde6 Qz10f Qz112.

Import Qz99.
Import Qza27.
Import Qz105.
Import Qz13b Qz1b8.
Import Qze97 Qz1e6.
Import Qz525 Qz5c2 Qz5c0.
Import Qze99.
Import Qzeab.
Import Qzead.
Import Qz165 Qz164 Qz203 Qz200 Qz275 Qzfa Qz6f.
Import Qz356 Qz2dc.
Import Qz18e Qz2d3.
Import Qz207 Qz2e7 Qz35a Qz35b Qz2db.
Import Qz35d Qz360 Qz35c.
Import Qz361 Qz362 Qz363.
Import Qz366.
Import Qz36c Qz374.
Import Qz37b.

Import Qz782 Qz786 Qz781 Qz479.
Import Qz4af.
Import Qz78a.




Import Qz1df.




Import Qz858.

Import Qz85f Qz860.






Import Qzeb2.



Import Qz1c0.
Import Qz5d8 Qz633 Qzc8c Qz432.
Import Qz17db.
Import Qz17df.
Import Qzea4 Qze8c Qzdea Qze94.
Import Qzf2b.



Import Qz114f Qzea6 Qzea9 Qzeb6 Qzebd Qz1172 Qzecd Qz11ee Qzed9 Qzeda Qz115b Qzed5 Qzeb7 Qz115e Qz17dc Qz17e0 Qzece Qz115c Qz115f Qzedb.
Import Qz17e1.
Import Qz2c8a Qz2c89.



Import Qz13c7 Qz87e.






















Import Qz17e3 Qz17da.



Import Qz50f.

Import Qz9ca.



Import Qzcf0.

Import Qzd02.



Import Qze75 Qz9aa Qz9d5 Qz9d3 Qzd1a Qz822.
Import Qzafb Qzd0e.
Import Qzdfc Qze7b.
Import Qze7e Qze80 Qze81 Qze85.
Import Qze89.
Import Qzea2.


Import Qzd7c.




Import Qz9e9.

Import Qzd04.
Import Qz17e8.

Import Qz9ab.

Import Qzcf7.
Import Qzd76.





Import Qzd14.


Import Qzd7e Qz1459.
Import Qz17ec Qz17ed.


Import Qz9af.

Import Qz9fa.
Import Qzcf9 Qzcfb Qzcfa.
Import Qz9cb.

Import Qz17eb Qz17ea.


Import Qz310 Qz33e.
Import Qz33f.
Import Qz341 Qz342 Qz1d5.
Import Qz34d Qz1d4.
Import Qz34f.
Import Qz306 Qz307.
Import Qz308 Qz309.
Import Qz17f0 Qz17f1 Qz2c86.

Import Qz209f Qz209e.
Import Qzddd Qz2e4.
Import Qz17e9 Qzd9b Qzde0.
Import Qz9d6 Qz2005 Qzd8c.
Import Qz1e3a Qz18bf Qz156e.


Import Qz1ffd.

Import Qz2000.
Import Qz2003 Qz2008 Qz2c8d Qz1dc9 Qz1ebe Qz1b3f.
Import Qz5e2 Qz2002 Qz1fff.
Import Qzea0.
Import Qzf66 Qz18d2 Qz191.

Import Qz2007 Qzf57.
Import Qz2c8e.


Import Qz2c90.
Import Qz2c8f.
Import Qz859 Qz2e6.
Import Qz13c6 Qzef8 Qz4c7.
Import Qz1b3d Qz1b3e Qz1b40 Qz11fa Qz1b41 Qze6e Qz85a Qz853 Qzef7.
Import Qz48a Qz78d Qz790 Qz78b Qz9c.
Import Qz12b Qz795.
Import Qz789 Qz796.
Import Qz79b.

Import Qz7a4 Qz84f Qz850 Qz852 Qz377 Qz7a6.
Import Qz863.
Import Qzda2 Qz999.
Import Qze95 Qzb12.
Import Qz861 Qz866 Qz867 Qz868 Qz865.
Import Qz870 Qz869 Qz875.
Import Qz4db.
Import Qz2ca Qz1ee.
Import Qzebf Qzddf.
Import Qz324 Qz9eb Qzec0 Qzd29 Qzec1 Qz2e3.
Import Qzdfd Qz5dd.
Import Qzedd Qz86f Qz340.
Import Qzf0c Qzda6 Qz4ae Qzecf.
Import Qz122f.
Import Qz197c Qz115d Qz873 Qz872 Qz788 Qz466 Qz46c.
Import Qz1b3c Qz1b34 Qz1feb Qz2018 Qz1230 Qz1b33 Qzeb.

Import Qzf11 Qz19b8 Qz1ae8 Qzf31 Qzf32 Qzf0e Qz27d Qzef0 Qz17e2 Qz1762.
Import Qzf33.
Import Qz2d2 Qz2c6.
Import Qz2d4 Qz373.
Import Qz375 Qz202 Qz378 Qz36a.
Import Qz4b9 Qz4bc Qz285 Qz2e8.
Import Qz4bb.
Import Qzee3 Qzb04 Qzee2 Qzee1.
Import Qzee4 Qzf79 Qzf7a Qz376.
Import Qz2c87 Qzf7b Qzf38 Qz1ae5.
Import Qz256 Qz78e.



Import Qz18d6 Qz1e3d Qz791 Qzde1 Qz85b Qz793 Qz37d Qz255 Qz1e39 Qz1e3c Qzed2 Qz4f8 Qz36b Qz45f Qz196e Qze16 Qz18bb Qz18c0 Qz1e32 Qz1e34 Qz18d5 Qz1839 Qz9f5 Qz9f4 Qze9e Qzdfe Qze92 Qzed1 Qz3bb Qze91 Qzda3 Qz312 Qz3ba Qz2c4 Qz34c Qz26 Qz7ca Qz1e33.
Import Qz18de Qz1e42.
Import Qz1e3b.
Import Qz1e41 Qz1e44 Qz18ea Qz1847 Qz1518 Qz9cc Qz1e45 Qza01 Qz18fd Qz1e46 Qzeb4 Qz1e47 Qz18e1 Qz876 Qz79d Qz79c Qz7a2 Qz7a3.
Import Qz1e48 Qz1e50 Qz1e5b Qz1dbd Qz1e51 Qz1e53 Qz1e4e Qzec5 Qz864 Qz1e4b Qz1e4a Qz1e49 Qz1e4d Qz1e54 Qz7a1 Qz18df.

Import Qzf43 Qz489 Qz785.
Import Qz18d7 Qz78f Qza2 Qz12dc.


Import Qz144a Qzd79 Qzd78 Qz89e Qz84b Qz848 Qz84d Qzd8b Qzd7f Qz9a7.
Import Qz1532 Qz1508 Qz1457.

Import Qz15db Qz15de Qz15d3 Qz15df Qz1454 Qz15af.
Import Qz844 Qz15d2 Qz846.
Import Qz1da7 Qz15e2.
Import Qz1da9 Qz49f Qz4a1 Qze8f.
Import Qz85c.
Import Qz1dc1 Qz1da8 Qz49e.
Import Qz1dc2.
Import Qz209 Qz505.
Import Qz1dc6.
Import Qz1dc7 Qza14.
Import Qz1de3 Qz1f78 Qz95b Qz1790.

Import Qz350 Qz351.
Import Qz352 Qzb4 Qz353 Qzaf Qzd7 Qz355 Qz4b0 Qz2e2.
Import Qz4b1 Qz4b6 Qz137 Qz311.
Import Qzde4 Qz957 Qz1008.
Import Qz1019 Qzefa Qz2d0.
Import Qz30f Qzc4 Qz959 Qz487 Qz9c9.
Import Qz987 Qz18dc Qzd12 Qzd13 Qz9a8 Qz34e Qz7ad Qz9ee Qze83 ProtectedGlobal Qz258.
Import Qz459 Qz1d6 Qz348 Qz190 Qz18dd Qz79a Qzde9 Qzde8 Qz9cf Qzcfe Qz794 Qz799 Qz8e Qz509 Qz9d Qz787 Qzde7 Qzd9f.
Import Qz101c Qz2006 Qz2c8b Qz101b Qzd9c Qzd9d Qz33b Qz4b2 Qzdde.
Import Qz1e5c.
Import Qz85e.
Import Qz1e87 Qz1deb Qz1dec Qz1cae Qz1e5d Qz197e.
Import Qz1de4 Qz1de5 Qze0d.
Import Qz1974 Qz1029.
Import Qz1e60 Qz2c91 Qz1de2 Qzd5 Qz1dc4 Qz1daa Qzd77.
Import Qz2c92 Qz2c94 Qz1e5e Qz1e5f.
Import Qz1dac Qzd75 Qz1dab Qz483 Qze93 Qz87b.
Import Qza1 Qz1791 Qz1265 Qz2c1 Qzfc9 Qz17d9.
Import Qze6d.
Import Qz1e08.
Import Qz1739 Qz172c.
Import Qz174a Qz1794 Qz1793 Qz162b Qz1629 Qz170b Qz281 Qzd6c.
Import Qzd7b.
Import Qz1607 Qzf1f Qz769 Qz136.
Import Qzc42 Qz2e9 Qz2c0 Qzd9 Qz17f3 Qz17fe Qz150d Qz197 Qz81f Qz248 Qz17f5 Qz1800 Qz17ff Qz1810 Qz180c Qz45e Qz96 Qz953 Qz128 Qz5d6 Qz5d4 Qz5d5 Qz30c Qz5cd Qz428 Qz1d1 Qzb0 Qz12a5 Qzc45 Qz7b4 Qz8a Qz5ce Qz157b Qz22 Qzb1 Qz847 Qz818 Qz1db Qzc0 Qz7d2 Qz1e2 Qz1755 Qz5cc Qz1867 Qz1869 Qz1d9 Qz12ce.
Import Qz186a Qzc7 Qz81e Qz19f Qz1450 Qz1ae9.
Import Qz1e61 Qz1795 Qz1e62 Qz1e63 Qz1210 Qze6a.
Import Qz17de Qze66 Qz13fc.
Import Qz15dc Qz15da Qzf20 Qzd80 Qz156a Qz15d1 Qzd7d Qz15dd Qz1564.

Import Qz18c5 Qz1773 Qz1900 Qz1770.
Import Qz1509 Qz18ff Qz176d Qz18cb Qz18cc Qz1e64 Qz176e.
Import Qz1e65 Qz1e66 Qz1e67.
Import Qz15d4 Qzd7a Qz14fe Qz14fd Qz1507 Qz14d4 Qz1505 Qz152a Qz14eb Qz1445 Qz143e Qz15d5 Qz257 Qz1dd Qz2ef.
Import Qz15d6 Qz15d9.
Import Qz15d7 Qz143c.
Import Qz1938.
Import Qza12 Qzd81 Qzd8d Qza0c Qz1502 Qza11 Qz145a Qzdff Qz80c Qz819 Qz1a0 Qz1d0 Qz12c Qz9b Qz1bd Qz1e3 Qza0 Qz1e Qz15 Qzf Qzd Qzb Qz3c6.
Import Qz1615 Qze35 Qzf12 Qz1605 Qz1731 Qz81a Qz81b Qz5bd Qza0f Qzf8b.
Import Qz18b4.
Import Qz1939.

Import Qz15e4 Qz15e9 Qz80b Qz81c.
Import Qz18c3 Qz1569.
Import Qz1e68 Qz193a Qze32 Qz817 Qze2a.
Import Qz1e69 Qz1e6a.
Import Qz19cf Qz19cd Qz1565.
Import Qz1e6b Qz1e6c Qz17dd Qzf0f.
Import Qz18ce Qz1e76.
Import pan_commonProps.
Import Qza01 Qz150d Qzd71 Qzd5b.
Import Qzd7f Qzd77 Qz1508 Qz1532 Qz150a Qz1459 Qzd74 Qzd79 Qz1448 Qz1457 Qzcef.
Import Qz1568.
Import Qze00 Qze01 Qze03 Qz14aa.
Import Qz14fe Qzd6c Qzdee Qz1566.
Import Qz1565.
Import Qz156a Qz176d.
Import Qzd8d.




Import Qz1569.
Import Qz1a17 Qz1a16 Qz1683 Qz19f9 Qz19a Qz19e7.
Import Qz1a18 Qz1770 Qz1564 Qz1507 Qz1509 Qzd78 Qz197e.
Import Qz849.


Import Qz1dec Qz1dea Qz1e5e Qz1daa Qz1deb Qz1de9 Qz1de3 Qz989 Qz5c2 Qz5c0 Qz1c Qz1a79 Qz7f2 Qz9a2.
Import Qz1a25.
Import Qzf0f Qz1a23.


Import Qza0f Qzd8c.
Import Qz1e61 Qz19cd.

Import Qz1e6b Qz1e7c Qz1ef5 Qze9e.
Import Qzf11.
Import Qz1e77.
Import Qz1efc.
Import Qz1efd Qz1efb Qz1f78 Qz1790.
Import Qz2c93 Qz2c96 Qz1f02 Qz174f Qz1e01 Qz2c94.

Import Qz2c99 Qz2c98 Qz2c97.


Import Qzf1f Qz769.
Import Qz18d6 Qz18d7 Qz18ce Qz1773 Qz18d5 Qz15af Qz79a Qz79c Qz799 Qz18d9 Qz12dc Qz95a Qz17d4 Qz13fc Qz3bb Qz7a2 Qz7a3.
Import Qz7a1 Qz18da.
Import Qz18db Qz18de Qz18e0.
Import Qz18d2 Qzd7d.
Import Qz137.
Import Qz1d1 Qz1cad.
Import Qz3ce ProtectedGlobal Qz348 Qz24e Qz754 Qzdaa.
Import Qz258 Qz1030.
Import Qz18e1.
Import Qz970 Qza2d Qzd5 Qz13b Qz8a.
Import Qz10c1 Qz2c1.
Import Qz13f1.
Import Qz13f2 Qz3c6 Qz10c4.
Import Qz13f3 Qz1002.
Import Qz142f Qz10c5 Qz7d6.
Import Qz1430 Qz9c Qzc4.
Import Qz1000 Qz822.
Import Qz7da Qz19d.
Import Qz1432 Qz7ce.
Import Qz1433 Qz1437.

Import Qz1438 Qz82b.
Import Qz1439.
Import Qz143d Qz1436 Qz1431.
Import Qz143e Qz143b.
Import Qz83a Qz143f Qz1444.
Import Qz1445.
Import Qz1447 Qz14d3.

Import Qz14d5 Qz14b3.
Import Qz14d6 Qz14c5 Qz14d7.
Import Qz14d8 Qz14da Qz14d9 Qz14e1.
Import Qz14e6 Qz14e9 Qz14ed Qz14f4 Qz143c Qz13fa.
Import Qz14f5 Qz14ca Qz14cf Qz143a Qz14ce.
Import Qz14f9 Qz14e7.
Import Qz14fa Qz14fb Qz1b8.
Import Qz14fc Qz14d4 Qz14eb Qz1446.
Import Qz197f Qz19cf Qz18cb Qz18e3.
Import Qz14fd Qz1e5d Qz145a.
Import Qz1ef7 Qz1e78 Qz14ff.
Import Qzd80 Qz84d Qz84b Qzc45 Qzd81 Qzd7b Qz89e.
Import Qz1210 Qzdff Qzf20.
Import Qz1e62 Qz176f Qz192c Qz1ae9 Qz1ef6.
Import Qz9d9 Qz9a9 Qz818 Qz817.
Import Qza02.
Import Qza04 Qza05 Qza03 Qz80b Qz80c.
Import Qza06.
Import Qza08 Qza0a.
Import Qza0b Qz83c.
Import Qz1b6 Qz19f Qz81b Qz1c0 Qz1bd.

Import Qza11.
Import Qza07 Qz848 Qz81f.

Import Qz1efa Qz1ef9 Qz1e5f.
Import Qz1dc0 Qz1da9 Qz1dc1 Qz1dc2 Qz1da8 Qz85c Qz847 Qz1dc3 Qz1dc4 Qz1dab Qz505 Qz1700 Qz180c Qz45f.
Import Qz1dc5 Qz1dc8 Qz1dac Qz1dc7.
Import Qz1dc9 Qz1dde Qz186a Qzc42 Qza12 Qz819 Qz81e Qza0c.
Import Qz1de0 Qz1de1 Qz1de2 Qz1de4 Qz1de5 Qza2 Qz78f Qza0 Qze0d.
Import Qz1de6 Qz85b Qz79d Qz85e Qz257 Qz37d Qz5bd Qz2da Qz79b.
Import Qz1de7 Qz17de Qze32 Qz1791 Qzd75.
Import Qz1de8 Qz1e02 Qz1e03 Qz1e04 Qz1e0a.
Import Qz1e29 Qz1e22 Qz1e23 Qz1e25 Qz5d8.
Import Qz1e27.
Import Qzc7 Qz1ee Qz3d4 Qz2e9 Qz11 Qz509 Qz181b.
Import Qz110d Qz351 Qz16e9.
Import Qz1821 Qz1818 Qz16e0 Qz34e Qz310 Qz342 Qzcc5 Qz1d4.
Import Qz16eb Qz8d0 Qz16df.
Import Qz1824 Qz16dd.
Import Qz1826 Qz1827 Qz1031.
Import Qz1828 Qz1829.
Import Qz1822 Qz1823.
Import Qz1e2a Qz1e2b Qz182a Qz16ee Qz16e7 Qz1825 Qz7a5 Qz7a6 Qz7b2 Qz16de Qz427 Qzefb Qz1265 Qz192f Qz4a1 Qz49f.
Import Qz1192 Qzf Qzd Qz1d0 Qz1dd Qz30f Qz1e3 Qz9b Qz255 Qz2ef Qz16fb Qz1c9f Qz79f Qz1029 Qz1697 Qz1e2 Qz1ca8 Qz1ca5 Qz1ca9 Qz1a0 Qz96 Qz125c Qzb Qz12c.
Import Qz1c9c Qz1c9b Qzfc9 Qz102a Qz3de Qz16c8 Qz1e Qz169d Qz136 Qz16f8 Qz16a3 Qz1cac Qz1c95 Qz8e Qz9d Qz306 Qz13ba Qz1038 Qzb0.
Import Qz7d2 Qz953 Qz5d4 Qz7b4 Qz5d5 Qz5d6 Qz432 Qz1283 Qz248 Qz459 Qz1cae.
Import Qz45c Qz5ef Qz15 Qz462 Qz45e Qz26 Qz45d Qz428 Qz5d7 Qz633.
Import Qz785 Qz1248 Qz1974 Qza1 Qz483 Qz487 Qz1e1e Qz1e1f Qz1e0b Qz1e0c Qz954 Qz256.
Import Qz1e2d Qz1e2c Qz1e20 Qz1e21.

Import Qz1e16 Qzefb Qz1e1a Qz1e1d Qz1e19 Qz3d8 Qz1e12 Qz1e14 Qz1caa Qz1c92 Qz1c91 Qz1ca7.
Import Qz1791 Qzfc9 Qze32 Qz87b.
Import Qzf12 Qz7f5 Qz17d9 Qzd8d Qza0f.
Import Qz1a0e Qzd7b Qz1bd Qz163e Qze93.
Import Qz459 Qz1248.

Import Qz2be Qz9af Qz84f Qz7d2.
Import Qz1e27 Qz1dc0 Qz1dc1 Qz1e5f Qz1e7c Qz1e7b Qz1dac Qz1e03 Qz85c Qz1e81 Qze0e Qzd6c Qzd6e Qz45f Qza01 Qzd02 Qz5d5 Qze13 Qzd77.
Import Qz1e82.
Import Qzcbc Qz7a6 Qz9fb Qz9f7 Qz34e.
Import Qz200.
Import Qz1033 Qz1283 Qz953 Qz102a Qz1029 Qz1038.
Import Qz1de3 Qz10e2 Qz1dff Qz1974.
Import Qz1e00 Qz8a Qz4a3 Qz2fc Qz16f2.
Import Qz7ad Qz1dc7 Qz1e06 Qz310 Qz342 Qz174f Qz1e05.
Import Qz1265.
Import Qz1efc Qz1e07 Qz17de Qz1a25 Qz1a23.
Import Qzd81 Qzd80 Qz89e Qz848 Qzd79 Qzd78 Qzd7d.
Import Qz1eff Qzcbd Qza02 Qz9fa Qz7a5 Qz9b0 Qz1dcb.
Import Qz1f01 Qz1efe Qz1e1e Qz1de8 Qz1b7c Qz125c Qz1ef6 Qzf1f Qz769 Qz19cd.
Import Qz1dab Qz847 Qza12 Qzd75 Qza0c Qz5bd.
Import Qzd7a.
Import Qz1efa Qzdff.
Import Qz7a1 Qz186a Qz13fc Qz180c Qz1b8 Qz1d1.
Import Qz754 Qz5cd Qz343 Qzbf.
Import Qz137.
Import Qz8e Qz16e8 Qzdaa.
Import Qz2c1 Qz2e9 Qz1d9 Qz80b.
Import Qz251b Qz1cad Qz1cae.
Import Qz1e77 Qz1e6a.
Import Qz1efd Qz2c9a.
Import Qz2c9b Qz1de9 Qz176f.
Import Qz865 Qz988 Qz989 Qz994 Qz1db Qz209 Qz990 Qz993 Qz998 Qz876 Qz991.
Import Qzd21 Qzec7 Qzec6 Qzec5 Qzec8.
Import Qz250 Qzafe Qz822 Qza27.
Import Qz18e1 Qzaf Qz2ca Qz4db Qz867 Qz4a1 Qz49f Qz49e Qzb0 Qz1e Qz785 Qzf20 Qz18d5 Qz15af Qz819 Qz18ce Qz1773 Qz18cb Qzc42 Qzc45 Qz96 Qz255 Qz2ef Qz26 Qz864.
Import Qz79d Qz18eb Qz505 Qza0 Qz18d7 Qze0d Qz18fb Qz969 Qz17d4 Qz1e2.
Import Qz9cc Qz487 Qz987 Qz18dc.
Import Qz18fc.
Import Qz787 Qz37b Qz782 Qz786 Qz489 Qz483 Qz1d0 Qz1dd Qz30f Qz257 Qz37d Qz3c6 Qz375 Qz959.
Import Qzf Qzb Qz9a.
Import Qza1 Qza2 Qzd.
Import ProtectedGlobal.
Import Qz22 Qz18e Qz136 Qz99 Qz9d Qz12c.
Import Qz2c9c Qz18fd Qz1f00 Qz95a Qz258.
Import Qz30a Qz1857 Qz306 Qz5d7 Qz633 Qz5d8 Qz5d6 Qz432 Qz5d4.
Import Qz30c Qz15 Qz79e Qz463 Qz464 Qz1ee Qz309 Qz248 Qz12dc Qza14 Qz1e3 Qz9b Qz1a0.
Import Qz1f02 Qz1e01.
Import HostMemory.
Import Qz1bec Qz1beb Qz1be9 Qz207 Qz2df Qzf59 Qzfe5 Qz959 Qz1026.
Import Qz1bed Qz487 Qzef0 Qz10e5.
Import Qz344.
Import Qz7b Qz22 Qz8e Qz9c Qzd6 Qzbf Qz8a Qzb1 Qz99 Qzd9 Qz171 Qz2c1.
Import Qz420 Qz7c Qz343 Qz10.
Import Qz421 Qz13b Qz1df Qz2c0.
Import Qz2bb Qz2bd Qz2bc Qz258 Qzd4 Qzc4 Qz9d.

Import Qz425.
Import Qz426 Qz427 Qz3da Qz3d7 Qz3d8 Qzd7 Qz1b8.


Import Qz1bee Qz4cb Qz3d4 Qz1ee Qz2e9 Qz506 Qzfd5 Qz16c3 Qz102a Qz1be8.


Import Qzfc9.

Import Qzed Qz3f6 Qz4d4.
Import Qzeec Qz11ad Qz1c24 Qz1bff Qz1bd7 Qz1c2c Qz1418 Qz13e3 Qzfaa Qzfc5 Qz1bd3 Qzeeb Qz1c25 Qz4c5 Qz1c1d Qz95.
Import Qzf2c Qz1175.
Import Qz116b.
Import Qz4a0.
Import Qz16b7.

Import Qz18e2 Qz176e.
Import Qz1e6c.
Import Qz1efb Qz19cf.

Import Qz1901 Qz1e3f Qz18d5 Qz15af Qz18cb.
Import Qz2c9e Qz2c9d Qz1e40 Qzf12 Qz1e7c Qz1569 Qz18c3 Qz1457 Qz19cd Qz1a23.
Import Qz1dac Qz1e5f Qz186a.
Import Qzf20.
Import Qz592 Qza0f Qza0d.
Import Qzdb5 Qzdb0 Qze24 Qzd81 Qze2a Qze32 Qze29 Qzd8d Qzdbe Qz76f.
Import Qze69 Qze01 Qze00 Qzdff.
Import Qz2c9f Qze6a Qzf1f Qz769 Qz1ae9 Qz1c13 Qz18d2 Qz136.

Import Qz174d Qz155b Qz1559 Qz14d4 Qz1564 Qz1508 Qze78 Qzc42 Qzc45 Qzd7b Qz84b Qzd78 Qz848 Qzd79 Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz1bd Qza0.
Import Qz14fe Qz14fd Qz1531 Qz14eb Qz13fc Qz1532 Qz156d.
Import Qz183a Qz1839 Qz150a Qza0c.
Import Qz1813 Qz1529 Qz1580 Qz1537 Qz1591 Qzd12 Qzafd Qzafb Qz1578.
Import Qz9a9 Qz80b.
Import Qz1888 Qz188a Qz1889 Qz19f.
Import Qz1899 Qz1898 Qz1897 Qzd7a Qzf8b Qz145a Qz849 Qz89e.
Import Qz81e Qz9a4 Qz839.
Import Qz817 Qz81a.
Import Qz9a5.

Import Qz83c Qz525 Qz81f.


Import Qz9a7 Qz822.
Import Qz1e78 Qz1ef6 Qz14ff Qz1ef8 Qzf0f.
Import Qz1ef9 Qz1ef7.
Import Qz1f01.
Import Qz1efa.
Import Qz1d86.
Import Qz1169 Qz1176.
Import Qza07.
Import Qz1e62 Qz2ca0 Qz1d8e Qz116a Qze0e.
Import Qz2ca1 Qz2ca2 Qz9a8.
Import Qz1177.
Import Qz7a5 Qz1de8 Qz1e02 Qz1e03 Qz1e04 Qz1e0a.
Import Qz1e79 Qz18fb Qz969 Qz192f Qzefb Qz30a.
Import Qz1e7a.
Import Qz46a Qzd5.
Import Qzff7 Qz10ba Qzffe ProtectedGlobal Qz7b5.
Import Qz1e28 Qz1e27 Qze93 Qz87b Qzc7 Qz7f7.
Import Qz1e0c Qz1e2d Qz1dc2 Qz1dc1 Qz1cae Qz1029 Qz85c Qz1dc7.


Import Qzd24 Qzff5 Qz428 Qz7d6.
Import Qzff6 Qz10bd Qzfff Qz45d Qz34b.
Import Qzc93 Qz10dc Qz10be Qz10bf Qz1107.


Import Qz1f00 Qz18e1.
Import Qzcff Qzcfe Qz9d3 Qz9d1 Qz5d1 Qz9d4 Qzcac.
Import Qz8a5.
Import Qzd2d Qz1f02 Qzd01.
Import Qz1f03.
Import Qz79e Qz7a0.
Import Qz5ef.
Import Qz648 Qz647 Qz422 Qz424 Qz11 Qz49e Qz49f.


Import Qz876 Qz4b2 Qzd29 Qz79a Qz96.
Import Qz852 Qz312 Qz79d Qz867 Qz4a1.

Import Qz34e Qz342 Qz310 Qz348 Qz5ec Qzb0 Qzb Qz9b0 Qz7b0.
Import Qz1dad Qz10d1 Qzd28 Qzd25 Qz377 Qz7f8 Qz10d0 Qz10c0 Qz1db Qzffb.
Import Qz98c Qzff4 Qz2e3.


Import Qz1e2e.
Import Qz468 Qz872 Qz788 Qz259 Qz3ba Qz463 Qz469 Qz46c.
Import Qz873 Qz869 Qz870 Qz9f5.
Import Qz1dbd Qz18fd.
Import Qz1dbe Qz862.
Import Qzd23 Qz349 Qz5d6 Qz5d4.

Import Qz7d2 Qz7b4 Qz7cd.
Import Qz78f Qza2 Qz505 Qz255 Qz785 Qz489 Qza1 Qz256 Qz795.
Import Qz7a6 Qz7a7 Qz466 Qz84d Qz341 Qz1d6.
Import Qz84e.
Import Qz857 Qz79c.
Import Qz12c Qz5d5 Qz84f Qz2c4 Qzd21 Qzb12 Qz9f7 Qz9af Qzaff Qz858 Qz7a4 Qz850 Qz350.
Import Qz9d8 Qz9cd.
Import Qzeba Qz1314 Qz130e Qzc46 Qz9c3 Qzc8c Qz30c Qz432 Qz9f9 Qzd Qz459 Qz2ef Qz45e Qz8a6 Qzc76 Qzebc.
Import Qz863.
Import Qz7ad Qzb2e Qz1d1 Qzd2a Qz248.
Import Qz18e7.
Import Qz98a Qz9cc Qz257 Qz990 Qz85d Qz45f Qz26 Qz3c6 Qz1e Qz864 Qz9f8 Qz7ca Qz13ce Qz1dd Qz7d9 Qz30f Qz1d0 Qz1e3 Qzf Qz1a0 Qz483 Qz15 Qz1e2 Qzd22 Qzd2c Qz13cf Qz9b Qzd2e.
Import Qz1e2f Qz13d0 Qz991 Qz998 Qz993 Qzaf.
Import Qz1e30.

Import Qz136.
Import Qz2ca3 Qz993.
Import Qz1e31 Qz1f04.
Import Qz18fe Qz1901 Qz1903 Qz18c3 Qz81c Qzd80 Qzd7d Qzd77 Qzd24 Qzc45 Qz848 Qz84d Qz89e Qz96 Qz819 Qz1bd.
Import Qz18df Qz18dc Qz7f2 Qz310 Qz850.
Import Qz202 Qz375 Qz983 Qz1ba.

Import Qz2ca1 Qz1904 Qz988 Qz987.
Import Qz18ea Qz9cc Qz785 Qz489 Qz505 Qza2 Qza0 Qz487 Qz483 Qz78f Qz1e Qz15 Qz1dd Qz2ef Qzdfe Qz1a0 Qz18bb Qzf20 Qz13fc Qzb Qzf Qzd Qzb0 Qz18fd Qz18fb Qz969 Qz18e1 Qz95a Qz258 ProtectedGlobal Qz49f Qz12dc.
Import Qz2ca5 Qz2ca4.
Import Qz2ca6 Qz18eb.
Import Qz18d7.
Import Qz1e83.
Import Qzefd Qz9b Qz327 Qzc4 Qz459 Qz98 Qz99 Qz25d Qz248 Qz98b Qz954.
Import Qz1d0 Qz1e3 Qz30f Qz957 Qz257 Qz12c Qz8e Qz256 Qz1e2 Qz2e9 Qz255.
Import Qz2ca7 Qz2ca8 Qz1e01 Qz1c2d Qzfc9.
Import Qza1 Qz8a Qz22 Qz2fc Qz186a Qza14 Qz1265.
Import Classical_Prop FunctionalExtensionality PropExtensionality.

Import Qz2ca9 Qz2cac Qz49f Qz1efb Qz1db5 Qz2ca7 Qz1e2 Qz1265.


Import Qz988 Qz987 Qz5c6 Qz5be Qz5bd Qz55b Qz5c0 Qz1c0 Qz5c2 Qz5b4 Qz248 Qz87b Qz795 Qz202 Qza1 Qz255 Qz483.
Import Qz2cad Qz2ca1 Qzf8b Qz989 Qz1ae9 Qz2c9f.
Import Qz85c Qz12ca Qz192f Qze9a.
Import Qz1029.
Import Qz18ce Qz1773 Qz18cb.
Import Qz2c94 Qz1efa Qz176f.
Import Qz1de4 Qz1e01.
Import Qz2c93 Qz1e00.
Import Qz34e.
Import Qz2cae Qz1de5 Qz1de2 Qz18d7 Qza14.

Import Qz251b.
Import Qz1a86 Qz4a9 Qz477 Qz13db Qze0d Qz209.
Import Qz2da Qz4a6 Qz256 ProtectedGlobal Qz258 Qzc4.
Import Qz1a84 Qz822 Qzf11 Qz1163 Qz13b Qzd5 Qzf60 Qz1bd Qz9d.
Import Qz11 Qz424 Qz422 Qz648 Qz428 Qz647 Qz426 Qz3c6 Qz17c2 Qza12 Qza0c Qzdff Qze32 Qze6a Qz769.
Import Qz101.
Import Qz13fc.
Import Qz251c Qz1ea8 Qz186a.
Import Qz15 Qzd Qzf Qz1d0 Qz1dd Qz1e3 Qz1e Qz136 Qzf63 Qz1ea0 Qz1ea1 Qz953 Qzb1 Qzc7 Qz754 Qz7f8.
Import Qz1a88.
Import Qz1ea2 Qz1ea4 Qz1ea5 Qzdfe Qza0 Qz12c Qz314 Qzb Qz2ef Qz9b Qz1a0 Qz96 Qz1ea3.
Import Parameters.

Import Qzdfc Qzdfd.
Import Qz2caf Qz1ea6.
Import Qz7d9.
Import Qz2ca6 Qz2ca5.
Import Qz176e Qz18b8 Qz18bb Qz18bc.
Import Qz18c8 Qz18c6 Qz18c5 Qz1906 Qz1901 Qz18c0 Qz1907 Qz1908 Qz1909 Qz18c4 Qz81c.
Import Qz190a Qz7f8 Qz190b Qzd85 Qzdfe.
Import Qz1e92.
Import Qz1939 Qz1659.
Import Qz1a7c Qz2c9d.
Import Qz14bb Qz145a Qz13fc Qz1457.
Import Qz1532 Qz155a.
Import Qz18e2 Qz1773 Qzf20 Qzd80 Qzd81 Qzd77 Qzd7d Qz155b Qz1559 Qz1770.
Import Qzdff Qzd7b Qz1530 Qz13fb Qz176a Qz2ef.
Import Qz1210 Qz1569 Qz18cb Qz176f.
Import Qz18cd Qz18cc Qzd8d.
Import Qz18e3 Qz1e3e Qz18c3 Qzf12.
Import Qz2c9f Qz2cb0 Qz1e3f Qzf8b.
Import Qz2ca1.
Import Qz2ca0.
Import Qzd98.
Import Qz2cb1 Qz2cad.
Import Qz1e Qz1bd Qz19f Qz829 Qz1dd Qz163 Qzd Qzf Qz827 Qz197 Qzb Qz12c.
Import Qz1d0 Qz15 Qz1e3 Qz5f2 Qz5cd Qz489 Qza0 Qz8e Qzc7.
Import Qzd99 Qz822 Qz171 Qzdea Qz1d1 Qz351.
Import Qz820 Qzd6c Qz96 Qz9d.
Import Qz95 Qzdeb.
Import Qzdec Qz8a.
Import Qzc41 Qz19d Qz13b Qzdf1 Qz1a0 Qzfe Qz1b8 Qzded.

Import Qzdee Qzdf2 Qz1d6.
Import Qzdf3 Qz9c9.
Import Qz190f Qz18d2.
Import Qz1a7b Qze6a Qze32 Qz1605.
Import Qzdf4 Qz1e91.
Import Qz2cb2 Qz1e8d.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a Qz958 HandlerFam3 Qzf09 Qzff0 Qz257 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz953 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qz3c6 Qz1037 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz99 Qz2c1 Qz1026 Qz256.
Import Qz1904.
Import Qz785.
Import Qz78f.
Import Qz2ca4 Qz18eb Qz18d7 Qza14.
Import list rich_list.
Import Qz1264 Qz1257 Qz1d6 Qz98b Qz7a0 Qz502.
Import Qz2ca5 Qz2ca6 Qz2ca4.
Import Qz2ca8.

Import Qz1265.
Import Qz1e79 Qz1dad Qz18fb Qz969 Qze93 Qz4a1 Qz192f Qz483 Qzefb Qz30a Qz432.
Import Qz1ca2 Qz1e8a Qz1e8e Qz795 Qz87b.
Import Qz1ea7 Qz1ea1 Qz1ea8.
Import Qz30f.
Import Qz79b.
Import Qz85c Qz859 Qz858 Qz3f8.
Import Qz1c95 Qz16c3.
Import Qz248 Qz45e Qz15.
Import Qz459 Qz45d Qz428 Qz45f Qza Qz5ef Qz45c.
Import Qz469 Qz7cd Qz7ca Qzaf Qz7ad Qz5d5 Qz464.
Import Qz1eaa Qz1ca0 Qz1ea9.
Import Qz2c1 Qzd Qzb Qz96 Qz1d1 Qzc58 Qz1e Qzb0 Qz2ef Qza8 Qza0 Qz1dd Qz1d0 Qz822 Qz1e3 Qz1a0 Qz1e2 Qzc7 Qz255 Qz9b.
Import Qzf.
Import Qz1194.
Import Qz258 Qz2e9 Qz8e.
Import Qz2cb5 Qzdfe.
Import Qz1e8f Qz2cb4.

Import Qz2cb6 Qz2cb7 Qz2cb3 Qz1de4 Qz2cae Qz1038.
Import Qz2c93 Qz1e00 Qz125c.
Import Qz2cb8 Qz2cb9 Qz2caa Qz2cab Qz2cac.
Import FunctionalExtensionality PropExtensionality.
Import Qz2caa.

Import Qz2001 Qz86a Qz3ba Qz17e3 Qz18d5.
Import Qz377 Qz2e4 Qz5dd Qz9ea Qz9d6 Qz25e Qz9eb Qz9f4 Qz34c Qz373 Qz4ae Qz2d0 Qz34d Qz86f Qz2c4 Qz34f Qz375.
Import Qz136 Qz2d2.
Import Qzff9 Qzd1b.
Import Qzeba Qz8a6.
Import Qz2002 Qz9f5 Qzd2d.
Import Qzcfc Qzcf9 Qzce7.
Import Qzcfa.
Import Qza0b Qzd04.

Import Qzd70.
Import Qzc4.
Import Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qz2c6.
Import Qza2d Qza2e Qza31 Qz8a Qz22.
Import Qzd61 Qzb39 Qzd16 Qza08 Qzd0b.
Import Qzd62 Qzd65 Qzd33 Qzd38 Qz9d2 Qzd1e Qzd09 Qzd68.
Import Qz350 Qza03 Qzcf4.
Import Qzafd Qz9d8 Qzd03.
Import Qz9cb Qz9e8.
Import Qzd07 Qza07.
Import Qzd69 Qzd08.
Import Qz2cba Qz1e5f.

Import Qz1e80 Qz1dcb Qz9f7 Qz9fa Qz5d6 Qz5d4 Qz1bc1 Qz1bc2.

Import Qz9c8 Qz432 Qz7ad Qzd6d Qzd6b Qz84f Qz7d2 Qz9c9 Qzc7.
Import Qz1e83 Qz190f Qz18bb Qz1ea7 Qz1e8e Qzd7d Qz190a Qz19cd Qz19cf Qz176e Qz1a7b Qz81c Qzd81.
Import Qz1e81 Qz1518 Qz1f02.

Import Qz2007.
Import Qz2c8f.

Import Qz2c92.
Import Qzd85 Qz19f Qz849 Qzdfe.
Import Qz2c97 Qz101c Qzddd Qz2c8b.
Import Qz2c99 Qz2c98.
Import Qz2cbb.

Import Qz2cc0 Qz2d00 Qz2cc9 Qz2cbe Qz2cbf.
Import Qz2d01 Qz2d03 Qz2d02.

Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qz1bd Qz9cc Qz3c6.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz182f Qze0d Qz80b.

Import Qz174e Qzbfc Qz1836 Qz1831 Qz3d5 Qz156d ProtectedGlobal Qz258 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz33f.
Import Qz183c Qz183d Qz1864 Qzd39.
Import Qz188b Qz188c Qz1883 Qz1887 Qz1dc.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9.
Import Qz1895 Qz189f Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6.
Import Qz18a0.
Import Qz18a1 Qz1485.
Import Qz18a4 Qz157f Qz1862.
Import Qz2d04 Qz2d18 Qz2d1a Qz188a Qzd6e Qz9af Qz1837 Qz188f.
Import Qz2d1c.
Import Qz2d1d Qz1757 Qz19a8 Qz184e Qzd73 Qzcf0 Qz1865.
Import Qz187d Qz187e Qz1874.
Import Qz18a5 Qz1830 Qz2d1e.

Import Qz183a Qzd6c.
Import Qz2d1f Qz1866 Qz2d20.
Import Qz2d21.
Import Qz2d23 Qzf20.

Import Qz2d10 Qz2217 Qz1847 Qzd44 Qz1580 Qzd02 Qz2226.
Import Qzb4d.
Import Qz45f Qz459 Qz953 Qzcfb Qzd37 Qzd35 Qz1752 Qz1753 Qzd6a Qza16.
Import Qza0 Qz150c Qz1754 Qz1488.
Import Qzd83 Qzdaa Qz822 Qzb0 Qz24f Qz1d5 Qz7b0.
Import Qz157a Qzb1 Qz2c1.

Import Qz2d1b.

Import Qz1894 Qz2d2b Qz2d2c Qz1897.
Import Qz2d36 Qz189a Qz2d0d.
Import Qz2d25 Qz2d24.
Import Qz18b2 Qz182e Qz1567 Qzdfc Qzd7f Qzd77 Qz1564 Qz45e Qz1a0 Qz7ce Qz348 Qz13fc Qzb Qz26 Qz1dd.
Import Qz13fa Qz1e3a.
Import Qz5f6 Qz186a Qz18b1 Qz9b.
Import Qz18c4 Qz1839 Qzd8c Qzd80.
Import Qzdde Qz12c.
Import Qz2004.
Import Qz2005 Qz1869.
Import Qz2d37 Qz2d38 Qz2d39.
Import Qz2d3a Qz1ae9.
Import Qz1755 Qz150d Qzd71.
Import Qzd Qzf Qz1d0 Qzca8 Qz208 Qzeb Qz6f Qza1 Qzff3 Qz248 Qz2ef Qz1e Qzaf Qz7cd Qz7ca Qz5d5 Qz2be Qz96 Qz9b0 Qz1e3 Qz15.
Import Qz19c1 Qzc94 Qzc8e Qza14 Qz6c5 Qz70 Qz30c Qz257.
Import Qzc8f Qzc91 Qz351 Qz34e Qz3ce.
Import Qz24e Qz342 Qz2790 Qz1833 Qz1832 Qz2e3 Qz250 Qz30f.
Import Qz1756 Qz157b Qz9ab Qz1db Qz1d1 Qz4b6 Qz1e2.

Import Qzc4 Qz3d5 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Import Qz509.
Import Qzc8e Qzc91 Qz150c Qz70 Qz34e.
Import Qz1812 Qz1757 Qz1755 Qz1754.
Import Qz2d3b Qz2d3c.
Import Qz18a4 Qz2226.
Import Qz2d14 Qz2d3d Qz2d0d.
Import Qz2d5b Qz248 Qz157f.
Import Qz2d5d Qz2d5e.
Import Qz2d49.
Import Qz2d6c Qz2d6d Qz2d60 Qzef9 Qz958 Qz186a.
Import Qz188c Qz183a.
Import Qz2d58 Qz2d57.
Import Qz2d1a Qz188a Qzd6e Qzd14 Qz2d47.

Import Qz2d59.
Import Qzc7 Qz9c9.
Import Qz2d25 Qz2d24.


Import Qz18b1.
Import Qz2d56 Qzc8f Qz3ce Qz221f Qz2d5c.
Import Qz2d71 Qz2d73 Qz2d72.




Import Qz2d21.
Import Qz2d82 Qz2d70 Qz2d6f.
Import Qz2d84 Qz2d85.
Import Qz15ac Qzd5b Qz112f Qz9d1 Qz9d3 Qzd1a Qz9af.
Import Qz1301 Qzebb.
Import Qz24e.

Import Qz50f Qz2227 Qz188d Qz50a Qz257 Qza1.
Import Qz188e Qza2.
Import Qz2c1 Qzcad Qzcaa.
Import Qzce7 Qzcf0 Qza16.
Import Qz2d83 Qz351 Qz10f8.
Import Qzc94 Qz19bd.
Import Qz2d86 Qz2d87 Qz2791.
Import Qz2d88 Qz2d89 Qz19bf.

Import Qz114a Qz131b Qz183e Qz184e Qz96 Qz1847.
Import Qz1838 Qz1852 Qz180e Qz10dc Qzc93 Qzd73.
Import Qz1854 Qz1861 Qz1860 Qz10c4 Qzd60.
Import Qz1863 Qz1834.
Import Qz1865 Qzc45 Qz848 Qzc42 Qz849 Qz84d.
Import Qzcf9 Qzcfa Qza0.
Import Qzcfb Qzd09 Qzd16 Qzd17 Qza14.
Import Qzd35 Qz17f9 Qzd83 Qzd6a Qzd6f Qzd3c Qzd39 Qzd04.
Import Qz150d Qzd71 Qz12c.
Import Qz1862.
Import Qzdfe Qz2004 Qz2d8b.
Import Qz2d8c.
Import Qzd7d Qz18c4.
Import Qz190f Qz18c8 Qz2d8d Qz2dc7 Qzd80.
Import Qzfff Qz2dd0 Qz2dc8 Qz10be Qz3c6.
Import Qz1e3c Qz1e3d Qz1e47.
Import Qz2dd3 Qz2dd6 Qz2ddc Qz2d8a Qz17fa Qz2ddd.
Import Qz19c4 Qz18d5 Qz190e Qz377 Qz7b1 Qz18cf.
Import Qz2d74 Qz2de2 Qz2de3 Qz7b0 Qz2de4.
Import Qz1ffc Qz1e5c Qz876.
Import Qz2d7a Qz18dd.
Import Qz15cb Qz2d6b.
Import Qz34b Qz2de5 Qz2005 Qz2d81 Qz19bc Qzc44.
Import Qz19ba Qz2d7d Qz2d7f Qz2d80 Qz2d6e Qz19c3 Qz222b Qz19c0 Qz1864 Qz1db Qz2225 Qz1830 Qz2d5a Qz2d4a Qz2d5f Qz1887 Qz19bb Qz9ab Qz2d04 Qz1d0 Qz1dd Qz15 Qzb Qzf Qzd Qz1e33 Qz1e Qz2ef Qz1e3 Qz26 Qz45f Qz5f6 Qz1837 Qz1d1 Qz17f3 Qzff3 Qza01 Qze0e Qz819 Qz1580 Qz5f5 Qzff8 Qz2228 Qz30f Qz9b Qz1a0 Qz157b Qz1e2 Qz7ca Qz45e Qzd9f Qz208 Qz2224 Qz2d7c Qzd02 Qzd6c Qzd7f.
Import Qz30c Qz19a3 Qz222a Qz33f Qz9b0 Qz2be Qz342 Qz1890.
Import Qz2d20 Qz1839 Qza12 Qz174d Qz145a Qz1866.
Import List.
Import Qz19ba Qz3ce Qz1812 Qz150d Qzc8f Qz1754 Qz1755.
Import Qz19bc Qzcf9 Qzd73 Qzcf0 Qzc44 Qz1839 Qz15ac.
Import Qz19bd Qz19be Qzd83 Qzd14 Qz9ab Qz1753 Qzd35 Qz17fa Qz114a Qz9c9 Qz1757 Qz24e Qzc7 Qz822 Qza16.
Import Qz1577 Qz1564 Qzd77 Qz1567 Qzd80 Qzd8c Qz9a8 Qz9a9 Qza0 Qz1bd.
Import Qz158d Qz9cc Qzd0f Qz84b Qz9a7 Qz849 Qzd8b Qz145a Qzd7a Qzd8a Qzd97 Qz3c6 Qz1578 Qz1576 Qzc42.
Import Qzd79 Qzd7b Qz89e Qz84d Qza0f Qza0c Qzd75 Qz987 Qzd69 Qzd71 Qzf12 Qz848 Qzc4.
Import Qzd78 Qzc45 Qza12 Qza01 Qz81b Qza11 Qz819 Qz80b.
Import Qz174d Qz1df3 Qz988 Qzd81 Qzd7f.
Import Qz2d5a Qz19c0 Qz2d7e Qz19bb Qz1865 Qz1866.
Import Qz2d7f Qz2d25 Qz2d24.
Import Qz2d81 Qz2de6.
Import Qz157b Qzb Qz102e Qzb4d Qz1837 Qz17f3 Qz1d1 Qz351 Qz50a Qz16e4 Qzbfd Qz2217 Qzd44 Qzaf Qzca2 Qz221f Qz8b Qzf Qzd Qz12c Qz3cc Qz96 Qzbfe Qzbfc.
Import Qz2d5c Qz3ca Qz3c3 Qz3bc.
Import Qz2d5d Qz2225 Qz2d55 Qz221d Qz221e Qz5e4 Qz5f5 Qz5f6 Qz2219 Qz2224 Qz5f7 Qz5f0 Qz221b Qz2223 Qz2d5e Qz7cd Qz248 Qz1db Qz19a3 Qz2d53 Qz1d5.
Import Qz469 Qz464 Qz197 Qz1dd Qz9b.
Import Qz2d6d Qz2d6b Qz2d60 Qz18b2 Qz186a Qz15cb Qz958 Qz256.
Import Qz2d70 Qz2d6e Qz2d6f.

Import Qz2de8 Qzd02.
Import Qz2c1 Qz222b Qz2208 Qzff3 Qz257 Qz50f Qz45f Qz222d Qz19c3 Qz220f Qz45e Qz26 Qz30c Qz9af Qzd6c Qz2229 Qz1e Qz2ef Qz7ca Qz1d0 Qz10f8 Qz1e3 Qz15 Qz84f Qz1a0 Qz1e2.
Import Qzc94 Qz19bf.
Import Qz2d7d Qz208.
Import Qz2de7 Qz2de9.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Opaque guestAst guest_table.

(* The beneficiary allocation and Warm with kloop_word in place of the global system environment word. *)
Theorem guarded_beneficiary_allocation_reach_k input ctxt s0 k first en m e u lower bs pl rows n bo arr ws array:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=guarded_transaction_state first bo arr pl rows n bs ws in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
returning_environment_word start (lower+1) ->kloop_word start (lower+1) ->
(forall init,reached Qz15.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init) ->
(forall x z r,reached Qz15.entry_call start tx_body x ->evaluate(tx_body,x)=(Some(panSem.Return r),z) ->
lower+1<=clock z ->guard x ->guard z) ->
(forall iter,lower<=clock iter ->reached Qz15.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
reached Qz15.entry_call start tx_body en ->
evaluate(Qz9ab.fresh_tx_call,en)=(None,m) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->
caller_path array_mark address_array_allocation u environment_allocation e ->lower<=clock u ->heap_ptr_at u array ->
mapped first ->encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->w2n sponge_frontier<=w2n bs ->
88<=w2n bs ->w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+52<=w2n bo ->w2n bo<=w2n arr ->
block_environment_rows en bs bo ->reservation_beneficiary u array.
Proof.
intros D start guard U P Ret KW Init Prior Input At Fresh Path Au Time Hp Mf Seed Low Sponge BaseBs KeyLo KeyHi Arr Rows.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(ToM:reached tx_body en(transaction_after_fresh false)m)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ ToM(cut_path_reaches _ _ _ _ _ Path))as ToE.
pose proof(reached_trans _ _ _ _ _ _ ToE(cut_path_reaches _ _ _ _ _ Au))as ToU.
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Au))as Tu.
destruct(guarded_beneficiary_environment_reach input ctxt s0 k first en m e lower bs pl rows n bo arr ws
D U P Init Prior Input At Fresh Path ltac:(lia) Mf Seed Low Sponge BaseBs KeyLo KeyHi Arr Rows)
as(_ & _ & be & he & Ke & _ & Before & He & HeCap & Loc).
destruct(raised_transaction_cut _ _ _ U P)as(Up & Spair).
destruct(entry_beneficiary_word_k input ctxt s0 k (lower+1) en D Up Spair Ret KW At
ltac:(pose proof(fresh_call_strict_clock _ _ Fresh);pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia))
as(env & output0 & ben & Word0 & BenLo & BenHi & _ & Names).
destruct(Names _ _ ToU)as(En & Out & _);destruct(Loc _ _ ToU)as(En0 & Out0 & _).
rewrite En0 in En;injection En as <-;rewrite Out0 in Out;injection Out as <-.
set(a:=(be+n2w 32)%w)in *.
pose proof(environment_to_array_cell start e u a he M (reached_trans _ _ _ _ _ _ At ToE) Au He Before HeCap)as Ku.
destruct(block_record_above_sponge _ _ start u lower address_allocation_after_record M (declaration_base _ _ _ D) U P (reached_trans _ _ _ _ _ _ At ToU) Time)
as(output & top & BoU & Htop & _ & Limit).
destruct(Loc _ _ ToU)as(BeU & Output & _);rewrite Output in BoU;injection BoU as <-.
unfold heap_ptr_at in Hp;rewrite Hp in Htop;injection Htop as <-.
exists be,ben;split;[exact BeU|split;[change(memory u a=Word ben);rewrite Ku,Ke;exact Word0|split;[exact BenLo|lia]]].
Qed.

Theorem guarded_warm_k input ctxt s0 k(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=guarded_transaction_state first bo arr pl rows n bs ws in
let inv:=transaction_request_invariant bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory) in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
returning_environment_word start(lower+1) ->kloop_word start(lower+1) ->
(forall init,reached Qz15.entry_call start(Seq tx_loop tx_loop_tail)init ->guard init) ->
(forall u v r,reached Qz15.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached Qz15.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
mapped first ->encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->w2n sponge_frontier<=w2n bs ->88<=w2n bs ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+52<=w2n bo ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->
w2n(block_key_address bs)+64<=w2n arr+128 ->
(forall pre,reached Qz15.entry_call start tx_body pre ->lower+1<=clock pre ->inv pre ->block_environment_rows pre bs bo) ->
forall pre mid e a mv,reached Qz15.entry_call start tx_body pre ->inv pre ->evaluate(Qz9ab.fresh_tx_call,pre)=(None,mid) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->lower<=clock e ->
caller_path mark_msg msg_node a environment_allocation e ->caller_path mark_msg msg_node a(transaction_after_fresh false)mid ->
lower<=clock a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->warming_anchor_inputs a /\environment_recipient_seed e.
Proof.
intros D start guard inv U P RetAt KW Init Body Input Mf Seed Low Sponge Bs88 BeforeKey KeyBound BsBo BoArr Code EnvRows
pre mid e a mv At Ipre Fresh Path TimeE Msg MsgMid TimeA Ha Limit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tf.
destruct(guarded_environment_layout_reach input ctxt s0 k first pre mid e lower bs pl rows n bo arr ws
D U P Init Body Input At Fresh Path TimeE Mf Seed Low Sponge BsBo BoArr Code)
as(Gap & RowsE & Kept & RecipientSeed & tx & ts & Name & Ne & H & Ts & Keep & Keys & Band).
split;[|exact RecipientSeed].
assert(Mid:reached Qz15.entry_call start(transaction_after_fresh false)mid)
by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof(EnvRows pre At ltac:(pose proof(fresh_call_strict_clock _ _ Fresh);lia) Ipre)as GapPre.
refine(initialized_warming_anchor input ctxt s0 k pre e a lower tx ts mv D U P Input At ltac:(lia) Name H
(reached_trans _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ Path))Ne Keys Band Keep Msg TimeA Ha Limit _).
intros u array Ou Hp.
destruct(split_caller_path _ _ _ _ _ _ _ Msg(proj1 lr_checks))as(other & Early & Tail).
pose proof(caller_path_deterministic _ _ other u _ _ Early Ou)as ->.
exact(guarded_beneficiary_allocation_reach_k input ctxt s0 k first pre mid e u lower bs pl rows n bo arr ws array
D U P RetAt KW Init Body Input At Fresh Path Ou
ltac:(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail));lia)
Hp Mf Seed Low Sponge Bs88 BeforeKey KeyBound BoArr GapPre).
Qed.
End Qz2dea.

Module Qz2deb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz12c Qze6d Qzd Qz96 Qz131a Qz1714 Qzd79 Qz116e Qz1e Qz7ca Qz9ab Qz1d0 Qzdff Qzf Qz15 Qz848 Qz9ca Qzd14 Qz1a0 Qz89e Qze6a Qz18b3 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Local Abbreviation getcode:=(function_body guestFn_get_code).
Theorem fresh_caller_links {F}(start s t:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz15.entry_call start Qz9ab.fresh_tx_call s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock s ->evaluate(Qz9ab.fresh_tx_call,s)=(None,t) ->
(forall bs h,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->heap_ptr_at s h ->
sourceBase<=w2n bs /\w2n bs+80<=w2n h /\linked_block_index s bs) ->
caller_table_links t.
Proof.
intros M B At U P Time Run Prior bs tx BG TG.
destruct(fresh_call_block_frame start s t lower M B At U P Time Run)as(base & H & Ts & G & Dom & Byte & Mem).
rewrite TG in Ts;injection Ts as <-;rewrite G in BG.
destruct(Prior bs tx BG H)as(Low & Above & h & r & Hr & (D & Cell) & R & W).
unfold heap_ptr_at in Hr;rewrite H in Hr;injection Hr as <-.
destruct(fresh_record_geometry start s t M B At Run)as(owner & stop & _ & Floor & Tx & Ptr & A & Cap & Rows).
rewrite TG in Tx;injection Tx as <-.
destruct(returning_fresh_transaction_fields_after_record start s t M B At Run)as(owner & Tx & Fl).
rewrite TG in Tx;injection Tx as <-.
split;[exact Fl|split].
- intros spec I.
destruct(ordered_linked_row t tx (heap_next tx(n2w 72)) stop stop tx_rows spec ltac:(lia)
(N.le_refl _) (tx_row_compatible _ I) I Rows)as(q & Sq & Tq & _).
exists stop,q;exact(conj Ptr(conj(proj2 Sq)Tq)).
- exists stop,r;split;[exact Ptr|split;[split;[now rewrite Dom|]|split;[|exact W]]].
+ unfold sourceBase in Low;unfold gas_cell in *;rewrite Mem;[exact Cell| |];rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia.
+ apply(widen_truncate_row t tx stop r ltac:(lia));apply(truncate_row_segments s t tx r R Dom Byte).
intros b len x Seg [L End];pose proof(proj1 R)as(Base & Width & Str & Contents).
destruct(reusable_table_contents_segments s tx _ _ _ _ Contents Base Str b len Seg)as(Lb & _ & Roof).
apply Mem;lia.
Qed.
End Qz2deb.

Module Qz2dec.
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
Import Qzd7f Qz183a Qzd77 Qz17f3 Qz12c Qz150d Qz5f6 Qz1864 Qz45e Qz2deb Qz30c Qz116e Qz1d1 Qz1e Qz7ca Qz157b Qz9ab Qz1d0 Qz1862 Qzf Qz15 Qz1a0 Qz1e2 Qz1755 Qz18b3.
Open Scope N_scope.
Local Opaque guestAst guest_table.

(* ordinary_prefix_layout_reach also exporting the warm links at 152/160 (shared Ca/links producer). *)

Import alignment.
Definition admission_index_path (start pre m e first:state 64 HostMemory.HostMemory)
lower bs pl rows n bo arr ws (cells:word 64->Prop):Prop:=
reached Qz15.entry_call start tx_body pre /\
evaluate(Qz9ab.fresh_tx_call,pre)=(None,m) /\
caller_path environment_mark environment_allocation e (transaction_after_fresh false)m /\lower<=clock e /\
mapped first /\prior_withdrawal_catalog first bo arr pl rows n bs ws /\receipt_catalog_seed start first bs pl rows n bo arr /\
encoded_descriptor_seed start first bo arr /\w2n sponge_frontier<=w2n pl /\
(exists c,cells c) /\(forall c,cells c ->w2n c+8<=w2n bs) /\
transaction_request_invariant bo arr pl rows n bs cells pre /\
gas_cell m bo 24=gas_cell first bo 24 /\
(forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).

Theorem admission_fresh_index start pre m e first lower bs pl rows n bo arr ws cells:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
admission_index_path start pre m e first lower bs pl rows n bo arr ws cells ->
linked_block_index pre bs ->caller_table_links m.
Proof.
intros M B U P (At & Fresh & Path & Time & _ & _ & _ & _ & Sponge & (c & C) & _ & (_ & Cats) & _) Link.
assert(Fsite:reached Qz15.entry_call start Qz9ab.fresh_tx_call pre)
by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Cut:lower<=clock pre)by( pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
apply(fresh_caller_links start pre m lower M B Fsite U P Cut Fresh).
intros block h Bg H.
destruct(Cats c C)as((Bg0 & _ & Pl & _) & _ & (hp & log & buf & items & r & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & Bounds & _) & _).
rewrite Bg0 in Bg;injection Bg as <-.
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
assert(Base:sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate).
pose proof(Bounds bs 80 (or_introl(conj eq_refl eq_refl)))as(_ & _ & End).
split;[lia|exact(conj End Link)].
Qed.
End Qz2dec.

Module Qz2ded.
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
Import Qz15cb Qzb4d Qz12c Qzb Qz5f6 Qz186a Qz1d1 Qz157b Qzd8c Qz1db Qzf20 Qzf Qz1837 Qz2586 Qz2d21.
Open Scope N_scope.
Local Opaque guestAst guest_table.

(* ordinary_prefix_layout_reach also exporting the warm links at 152/160 (shared Ca/links producer). *)

Import alignment.
Local Example sender_after_environment:
spine_slot mark_msg (strlit "sender") environment_allocation=true /\
spine_slot process_message_binding (strlit "sender") msg_node=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma sender_local_at_invoke {F}(m e site:state 64 F):
caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->
caller_path process_message_binding invoke_message site(transaction_after_fresh false)m ->
FLOOKUP(locals site)(strlit "sender")=FLOOKUP(locals e)(strlit "sender").
Proof.
intros ToE Path.
destruct(split_caller_path mark_msg process_message_binding _ _ _ _ _ Path(proj1 ordinary_message_cuts))as(a & ToA & After).
destruct(split_caller_path environment_mark mark_msg _ _ _ _ _ ToA(proj2 ordinary_message_cuts))as(e0 & Env & Tail).
pose proof(caller_path_deterministic _ _ _ _ _ _ Env ToE)as ->.
exact(eq_trans(spine_slot_sound _ _ _ _ _ _ After(proj2 sender_after_environment))
(spine_slot_sound _ _ _ _ _ _ Tail(proj1 sender_after_environment))).
Qed.

Definition sender_reservation {F}(site:state 64 F):=
exists bs tx msg fence first key,
FLOOKUP(globals site)(strlit "bs")=Some(ValWord bs) /\
FLOOKUP(globals site)(strlit "ts")=Some(ValWord tx) /\
has_word site(strlit "m")msg /\has_word site(strlit "sender")key /\
gas_cell site msg 16=Word key /\reserved_address_key site bs tx msg fence first key.

Lemma reserve_sender_at_invoke {F}(site:state 64 F)bs tx msg fence first key owns:
message_tables_owning site bs tx msg fence first owns ->owns key 24 ->aligned 3 key ->
has_word site(strlit "m")msg ->has_word site(strlit "sender")key ->
gas_cell site msg 16=Word key ->sender_reservation site.
Proof.
intros Tables Region Align M Name Cell.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & T & _).
exists bs,tx,msg,fence,first,key.
refine(conj B(conj T(conj M(conj Name(conj Cell(conj Align _)))))).
exists owns;exact(conj(seed_owned_runtime_tables site bs tx msg fence first owns Tables) Region).
Qed.
End Qz2ded.

Module Qz2dee.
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
Import Qz19a8 Qzcf0 Qz17f3 Qzb4d Qz2d1e Qz12c Qzb Qz187d Qz150d Qz1866 Qz45f Qz5f6 Qz1864 Qz186a Qz45e Qz96 Qz26 Qz30c Qz184e Qz1d1 Qz1e Qz2d25 Qz2d37 Qz18b2 Qz1865 Qz1756 Qz2d3a Qz7ca Qz157b Qz1dd Qz9ab Qz1d0 Qz1862 Qz1db Qz1e3 Qzf Qz18a5 Qz189a Qz15 Qz1a0 Qz1e2 Qz1755 Qz2d38 Qz1ae9 Qz18b1 Qz2d23 Qz2d21 Qz2d20 Qz2005 Qz2d1f Qz9b.
Open Scope N_scope.
Local Opaque guestAst guest_table.

(* ordinary_prefix_layout_reach also exporting the warm links at 152/160 (shared Ca/links producer). *)

Import alignment.
Import Qz18b3 Qz2dec.
Definition sender_aligned_at {F}(sc:state 64 F):Prop:=
forall msg key,has_word sc(strlit "m")msg ->gas_cell sc msg 16=Word key ->aligned 3 key.

Import Qz2ded.
Definition sender_at_invocation (start site:state 64 HostMemory.HostMemory)lower:=
sender_aligned_at site /\
exists e,reached Qz15.entry_call start environment_allocation e /\
reached environment_allocation e invoke_message site /\lower<=clock e /\
(caller_table_links e ->caller_table_links site) /\
sender_reservation site /\
exists pre m first bs pl rows n bo arr ws cells,
admission_index_path start pre m e first lower bs pl rows n bo arr ws cells.

Theorem ordinary_prefix_sender_reach input ctxt s0 k b first lower bs pl rows n bo arr ws cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=transaction_request_invariant bo arr pl rows n bs cells (F:=HostMemory.HostMemory) in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start beacon_call_site b ->lower<=clock b ->has_word b(strlit "pl")pl ->
mapped first ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->receipt_catalog_seed start first bs pl rows n bo arr ->
encoded_descriptor_seed start first bo arr ->(exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->
(forall pre mid e a mv,reached Qz15.entry_call start tx_body pre ->inv pre ->evaluate(Qz9ab.fresh_tx_call,pre)=(None,mid) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->lower<=clock e ->
caller_path mark_msg msg_node a environment_allocation e ->caller_path mark_msg msg_node a(transaction_after_fresh false)mid ->
lower<=clock a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->warming_anchor_inputs a /\environment_recipient_seed e) ->
forall pre m site,reached Qz15.entry_call start tx_body pre ->inv pre ->
gas_cell pre bo 24=gas_cell first bo 24 /\block_receipt_rows pre bs bo arr ->
evaluate(Qz9ab.fresh_tx_call,pre)=(None,m) ->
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
creation_count_source e lower ->forall c,cells c ->sender_at_invocation start site lower).

Proof.
intros D start inv U P Beacon Cut Name Mf Catalog Receipt Seed Cells Low Warm.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(beacon_payload_digits input ctxt s0 k b lower pl D U P Beacon Cut Name)as Digits.
destruct(initialized_beacon_spans input ctxt s0 k b lower D U P Cut Beacon)as(other & hdr & block & count & _ & Nib & Sponge & Pl & _).
unfold has_word in Name,Pl;rewrite Name in Pl;injection Pl as <-.
intros pre m site At Initial ReceiptPre Fresh Path TimeS Im Tables.
assert(Mid:reached Qz15.entry_call start(transaction_after_fresh false)m)
by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof Receipt as(pub & rcs & receipt_count & _ & _ & _ & Order & Before & RcEnd & _).
destruct ReceiptPre as(PtrPre & SepPre).
pose proof Cells as(c & C);pose proof Initial as(_ & Cats).
assert(Fsite:reached Qz15.entry_call start Qz9ab.fresh_tx_call pre)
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
destruct(AtMessage fence Fence RecipientSeed)as(msg & first_table & Named & WarmTables & Value & Origin).
pose proof Data as(_ & _ & Dom & Byte & Globals).
destruct(warmed_admission_sender e site bs pl rows n bo arr tx log buf msg fence first_table _ key L Fence
SenderE SenderQuery Dom Byte ltac:(apply Globals;cbn[List.In decoder_catalog_globals];tauto)
ltac:(apply Globals;left;reflexivity) ltac:(intros x Lo Hi;apply(Older fence x Fence);lia)
WarmTables Origin)as(SenderCell & Query & Owned).

destruct(transaction_sender_before_nonce_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells
D U P At Fresh ToE TimeE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap d Dd)
as(out & p & q & tx0 & log0 & buf0 & dir0 & floor0 & key0 & _ & _ & _ & Tail & Align & _ & Sq & _).
assert(Se:has_word e(strlit "sender")key0)by(unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Tail (proj1 environment_sender_slots));exact Sq).
assert(Aligned:aligned 3 key).
{ unfold has_word in SenderE,Se;rewrite SenderE in Se;now injection Se as <-. }
assert(Reserve:sender_reservation site).
{ refine(reserve_sender_at_invoke site bs tx msg fence first_table key _ Owned _ Aligned Named _ SenderCell).
- right;right;auto.
- unfold has_word;rewrite(sender_local_at_invoke m e site ToE Path);exact SenderE. }
split;[|exists e;split;[exact(reached_trans _ _ _ _ _ _ Mid Env)|split;[exact(proj1(proj2 Data))|split;[exact TimeE|]]]].
2:{ split.
2:{ split;[exact Reserve|];exists pre,m,first,bs,pl,rows,n,bo,arr,ws,cells.
exact(conj At(conj Fresh(conj ToE(conj TimeE(conj Mf(conj Catalog(conj Receipt(conj Seed
(conj Sponge(conj Cells(conj Low(conj Initial(conj Ptr Gap))))))))))))). }
apply(warmed_caller_links e site bs pl rows n bo arr tx log _ Group Data).
intros hh x H LowX;apply(Older hh x H);lia. }
intros m0 k0 Nm Cell.
unfold has_word in Nm,Named.
rewrite Named in Nm;injection Nm as <-.
rewrite SenderCell in Cell;now injection Cell as <-. }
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
End Qz2dee.

Module Qz2def.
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

Import Qzcf0 Qz208 Qz17f3 Qzb Qz150d Qz45f Qz5f6 Qz1864 Qz186a Qz45e Qz2d85 Qz2dee Qz26 Qz30c Qz2791 Qz19a3 Qz2d7a Qz1d1 Qz1e Qz2d25 Qz19ba Qz7ca Qz157b Qz9ab Qz1d0 Qz1862 Qz1db Qzf Qz15 Qza01 Qz1a0 Qz1e2 Qz1755 Qz18b1 Qz2d21 Qz2d20 Qz2005 Qz9b.
Open Scope N_scope.
Local Opaque guestAst guest_table.

(* guarded_sender_site with the environment seeds discharged. *)

Theorem guarded_sender_site input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=transaction_request_invariant bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory) in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start beacon_call_site b ->lower<=clock b ->has_word b(strlit "pl")pl ->
mapped first ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->receipt_catalog_seed start first bs pl rows n bo arr ->
encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr ->
(forall init,reached Qz15.entry_call start(Seq tx_loop tx_loop_tail)init ->guarded_transaction_state first bo arr pl rows n bs ws init) ->
(forall u v rv,reached Qz15.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guarded_transaction_state first bo arr pl rows n bs ws u ->guarded_transaction_state first bo arr pl rows n bs ws v) ->
(forall pre mid e a mv,reached Qz15.entry_call start tx_body pre ->inv pre ->evaluate(Qz9ab.fresh_tx_call,pre)=(None,mid) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->lower<=clock e ->
caller_path mark_msg msg_node a environment_allocation e ->caller_path mark_msg msg_node a(transaction_after_fresh false)mid ->
lower<=clock a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->warming_anchor_inputs a /\environment_recipient_seed e) ->
(forall pre mid e,reached Qz15.entry_call start tx_body pre ->inv pre ->evaluate(Qz9ab.fresh_tx_call,pre)=(None,mid) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->lower<=clock e ->
environment_protects_interval e bs pl rows n bo arr bo /\environment_recipient_seed e /\environment_input_recipient e bs /\creation_count_source e lower) ->
forall sc,reached Qz15.entry_call start invoke_message sc ->lower<=clock sc ->
sender_at_invocation start sc lower.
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
destruct(ordinary_prefix_sender_reach input ctxt s0 k b first lower bs pl rows n bo arr ws(fun c=>c=ws)D U P Beacon TimeB Name
Mf Catalog Receipt Seed(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Warm en mid sc Ren Ien(conj Word Rows)Fresh Path TimeS Im Tables)
as(Lk & _ & _ & e & PathE & TimeE & _ & _ & _ & _ & Cat).
destruct(EnvS en mid e Ren Ien Fresh PathE TimeE)as(Prot & RS & IR & Cnt).
exact(Cat bo BoLo BoArr(conj Prot(conj RS IR))Cnt ws eq_refl).
Qed.
Theorem guarded_sender_site_closed input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=transaction_request_invariant bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory) in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start beacon_call_site b ->lower<=clock b ->has_word b(strlit "pl")pl ->
mapped first ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->receipt_catalog_seed start first bs pl rows n bo arr ->
encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->w2n(block_key_address bs)+64<=w2n arr+128 ->
(forall init,reached Qz15.entry_call start(Seq tx_loop tx_loop_tail)init ->guarded_transaction_state first bo arr pl rows n bs ws init) ->
(forall u v rv,reached Qz15.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guarded_transaction_state first bo arr pl rows n bs ws u ->guarded_transaction_state first bo arr pl rows n bs ws v) ->
(forall iter,lower<=clock iter ->reached Qz15.entry_call start tx_iteration iter ->iteration_input_bounded iter /\iteration_descriptor_ceiling iter) ->
(forall pre mid e a mv,reached Qz15.entry_call start tx_body pre ->inv pre ->evaluate(Qz9ab.fresh_tx_call,pre)=(None,mid) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->lower<=clock e ->
caller_path mark_msg msg_node a environment_allocation e ->caller_path mark_msg msg_node a(transaction_after_fresh false)mid ->
lower<=clock a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->warming_anchor_inputs a /\environment_recipient_seed e) ->
forall sc,reached Qz15.entry_call start invoke_message sc ->lower<=clock sc ->
sender_at_invocation start sc lower.
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Sponge BsBo Code Init Body Spans Warm.
apply(guarded_sender_site input ctxt s0 k b first lower bs pl rows n bo arr ws D U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Init Body Warm).
intros pre mid e Rpre _ Fresh Path Time.
exact(guarded_environment_seeds input ctxt s0 k first lower bs pl rows n bo arr ws D U P Init
(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia) Gu)Spans Mf Seed Low Sponge BsBo BoArr Code pre mid e Rpre Fresh Path Time).
Qed.
End Qz2def.

Module Qz2df0.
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
Import Qzf Qzd Qz1d0 Qz1e Qz15 Qz2ef Qz1db Qz1e3 Qz4b6 Qzc94 Qz10f8 Qz209 Qz208 Qz351 Qz1d1 Qza1 Qz50a Qza2.
Import alignment.
Import SourceSemantics.
Import Qz19bd Qz114a Qzcf9 Qzcf0 Qz19be Qz19ba Qz1865 Qz1866 Qz1755 Qzd6a Qzd35 Qz17fa Qzd83 Qzd14 Qz9ab Qz1753 Qz150d Qz17f9 Qz2227 Qz30c Qz7ca Qz24e Qza0 Qz1e3 Qz1dd Qz1a0 Qz2c1 Qz822 Qzc7 Qz9c9.
Import SourceSemantics Parameters.
Import Qz19ba Qz3ce Qz19bb Qz1866 Qz1812 Qz150d Qz157b Qz819 Qza12 Qz12c Qz1a0 Qz1d0 Qz1dd Qz1e Qz2ef Qz1e3 Qz7ca Qz1e2 Qzc8f Qz208 Qz9b Qz1754 Qz1755.
Import Qz19bc Qzcf9 Qzd73 Qzcf0 Qz1865 Qza01 Qzc44 Qz1839 Qz1db Qz15ac Qzf Qzd.
Import Qz19bd Qz10f8 Qz19be Qzd83 Qzd14 Qz9ab Qz1753 Qzd35 Qz17fa Qz50a Qz351 Qz114a Qz9c9 Qz1757 Qz15 Qz30c Qzc7 Qz822 Qza16.
Import Qz19bf Qza14 Qze0d Qz45f Qz26.
Import Qza0.
Import Qz24e.
Import Qz1d1.
Import Parameters SourceSemantics.
Import Qz50f Qz19bd Qz2227 Qz188d Qz50a Qzc94 Qz10f8 Qz208 Qz351 Qz30c Qzff3.
Import Qz8a Qzb0 Qza2 Qz2e9 Qz9c Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d.
Import Qz209 Qz7d8 Qz7b0.
Import Qz7b1 Qz7b3.
Import Qz12c Qz950 Qz87a Qzffc Qz8e Qz339 Qz33b Qz25e.
Import Qzb2e Qz505 Qza1 Qz489 Qz78e Qz785 Qz487 Qz256 Qz255.
Import Qz1000 Qz5d8 Qz5d7 Qz432 Qz7da.
Import Qz33f.
Import Qz1003 Qz1c6.
Import Qz10ad Qz1d6.
Import Qz1005 Qz10ae Qz10af Qz1006 Qz2c0 Qzc4 Qz1004.
Import Qz10b0 Qz10b2.
Import Qz10b3 Qz10b4 Qz483.
Import Qz10b9 Qz10b8 Qz10bb Qz10bc Qz10c6 Qz84f.
Import Qz10cf.
Import Qzd Qzf Qz1d0 Qz1dd Qz30f Qz341 Qz9af Qz46a Qz248 Qz310 Qz858 Qzd24 Qzaff Qz9f8 Qz1a0 Qz15 Qz96 Qz1e3 Qz1e Qz34b Qzb Qzd5 Qz3c6 Qz7d6.
Import Qzd25 Qz377 Qzd28 Qz98a Qz7ca Qz7ad Qz98c Qz7d9 Qz85d.
Import Qzff4 Qz10c0 Qz1db Qzaf Qzffd Qz1d1 Qz24e Qz7cd Qz2ef Qz7b4 Qz1001 Qz7d2.
Import Qz990 Qz10d1 Qz10be Qz10bf Qz10d0 Qz10c7 Qz10bd Qzffb Qz7f8 Qz9b Qz993 Qz2e3 Qz34e Qz7cf.
Import Qzff7 Qz10ba Qzffe Qz348 Qzfff Qz8a5 Qz257 ProtectedGlobal Qz5d6 Qz5d5 Qz5d4 Qz7b5 Qz1e2.
Import words alignment.
Import Qzd Qzf Qz1d0 Qz248 Qz310 Qz862 Qzd24 Qz9b Qz85d Qzff5 Qzd23 Qz11 Qz647 Qz422 Qz424 Qz428 Qz45e Qz1a0 Qz15 Qz96 Qz341 Qz1e3 Qz1e Qzb Qz3c6 Qz7d6 Qz34e.
Import Qzff6 Qz10bd Qz45d Qz5d4 Qz5d6 Qz5d5.
Import Qzffe Qz1db Qzb2e Qz1d1 Qz2e3 Qz24e Qz505 Qza1 Qz489 Qz78e Qz785 Qz30f Qz487 Qz256 Qz255.
Import Qzfff Qz348 Qz1e2 Qz7b5 Qz9e8.
Import Qz1001 Qz7cf Qz7ce Qz34b Qz2ef.
Import Qz1006 Qz10c5.
Import Qzff3 Qz9b0 Qz9af Qz9f7 Qz342 Qz84f Qz257 Qz1b8 Qzd5 Qz1dd.
Import alist.
Import option.

Import Qz2c1 Qzd Qzdf2 Qz10b7 Qz3c6 Qz1e Qz2ef Qz1d0 Qza0 Qzc41 Qzf Qz1a0 Qz1e2 Qz9b.
Import Qz10bf Qz10be Qz10d1 Qz10c6 Qz10b8.
Import Qz10d3 Qz10d4 Qzff9 Qzaff Qz9af Qzff3 Qz7ce Qz1006 Qz1e3 Qz257.
Import Qzd6e Qz10d6.
Import Qz3d0 Qz3c4 Qz822 Qz7cd Qzaf Qz5d5 Qz2be Qz96.
Import Qzd17 Qz10d7 Qz10d5 Qzd35.
Import Qz188d Qz2227.
Import Qz19c0 Qz2229.
Import Qzcf9 Qzcfb Qzcfa Qz188e Qz1dd Qza2.
Import Qz2d87.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Local Lemma open_declaration {F} mark target (u s:state 64 F)k sh e q:
mark(Dec k sh e q)=false ->caller_path mark target u (Dec k sh e q)s ->
exists v,eval s e=Some v /\sh=shape_of v /\caller_path mark target u q(set_var k v s).
Proof. intros No Path;inversion Path;subst;try congruence;eauto. Qed.

(* history_tail_effects with a state_frame-invariant predicate (as loop_prefix_frames). *)
Lemma history_tail_effects_sf {F} root(start fin:state 64 F) target p s (P:state 64 F->Prop):
(forall a b,state_frame b=state_frame a ->P a ->P b) ->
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
+ eapply Same;[exact(read_only_observation (fun x:state 64 F=>x) no_reads ltac:(intros f Bad;discriminate Bad) _ Read _ _ _ Code H0)|exact Init].
+ eapply Effect;[exact Allowed|eapply reached_child;[exact Root|apply seq_left_run]|exact H0|exact Time|exact Init].
- cbn [history_tail_check]in Check;rewrite H in Check;discriminate Check.
Qed.

(* The joint invariant across the actual system prefix: only the completed beacon and history calls need premises. *)
Theorem joint_prefix_actual input ctxt s0 k b(first initial:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws(x:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let J:=fun s=>guarded_transaction_state first bo arr pl rows n bs ws s /\block_environment_rows s bs bo /\memory s x=memory first x in
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->88<=w2n bo ->w2n bs<=w2n bo ->w2n x+8<=w2n bo ->w2n bs+72<=w2n x ->
reached Qz15.entry_call start beacon_call_site b ->state_frame first=state_frame b ->J first ->
(forall bret,evaluate(beacon_call,b)=(None,bret) ->lower<=clock bret ->J b ->J bret) ->
(forall h hret,reached first_system_site b history_call_site h ->evaluate(history_call,h)=(None,hret) ->lower<=clock hret ->J h ->J hret) ->
reached Qz15.entry_call start(Seq tx_loop tx_loop_tail)initial ->lower<=clock initial ->J initial.
Proof.
intros D start J M B U P Low Before XBo XBs R Fm Initial BeaconJ HistJ Site Time.
assert(Same:forall u v,state_frame v=state_frame u ->J u ->J v).
{ intros u v E(G & Gap & W);split;[exact(guarded_transaction_frame first bo arr pl rows n bs ws u v E G)|split].
- change(block_environment_rows(state_frame v)bs bo);rewrite E;exact Gap.
- change(memory(state_frame v)x=memory first x);rewrite E;exact W. }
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
pose proof(Same first b(eq_sym Fm)Initial)as Jb.
pose proof(BeaconJ bret Beacon ltac:(lia) Jb)as Jbret.
pose proof(Same _ h SF(Same bret(set_var(strlit "lasth")val bret)eq_refl Jbret))as Jh.
pose proof(HistJ h hret Rh Run ltac:(lia) Jh)as Jhret.
refine(proj2(history_tail_effects_sf _ b initial _ _ _ J Same _ Tail history_tail_checked(path_code _ _ CodeD _ _ Rt)Rt)Jhret).
intros p u v Mark Reach Run0 Time0 Old.
apply andb_true_iff in Mark as[Class No];apply negb_true_iff in No.
pose proof(reached_trans _ _ _ _ _ _ At Reach)as Visit;pose proof(evaluate_clock _ _ _ _ Run0)as Step.
rename Run0 into Run1.
destruct(classify_loop_effect p Class)as[->|[->|Bad]];[| |congruence].
- destruct Old as((Mu & [Out Cat] & Word & Rows) & Gap & W).
destruct(fresh_call_block_frame start u v lower M B Visit U P ltac:(lia) Run1)as(hf & H & _ & _ & Dom & Byte & Older).
destruct(older_receipt_rows u v bs pl rows n bo arr ws hf(Cat ws eq_refl)H Dom Byte Older Rows)as(Eq & Next).
assert(BoU:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo)).
{ destruct Out as(h0 & key & owner & tab & _ & _ & _ & _ & (N & _) & _);exact N. }
split;[split;[exact(mapped_preserved _ _ _ _ Run1 Mu)|split;[split|exact(conj(eq_trans Eq Word)Next)]]|split].
+ exact(fresh_transaction_request_output start u v lower bo arr(n2w 0)M B Visit U P ltac:(lia)Run1 Low Out).
+ intros c C;exact(fresh_call_prior_withdrawal_catalog start u v lower bo arr pl rows n bs c M B U P ltac:(lia)Visit Run1(Cat c C)).
+ exact(proj2(older_block_rows u v bs pl rows n bo arr ws hf _(Cat ws eq_refl)H Dom Byte Older Gap)).
+ rewrite(block_fresh_preserves_older start u v lower bo x M B U P Visit ltac:(lia)BoU XBo Run1);exact W.
- destruct Old as((Mu & [Out Cat] & Word & Rows) & Gap & W).
pose proof(Cat ws eq_refl)as C;pose proof(proj1(proj1 C))as Bs.
assert(Bo:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo)).
{ destruct Out as(h0 & key & owner & tab & _ & _ & _ & _ & (N & _) & _);exact N. }
split;[split;[exact(mapped_preserved _ _ _ _ Run1 Mu)|split;[split|split]]|split].
+ apply(history_ancestor_output u v bo arr(n2w 0));[|exact Mu|exact Run1|exact Out].
intros q Bq;rewrite Bs in Bq;injection Bq as <-;exact Before.
+ intros c Wc;exact(history_ancestor_preserves_catalog u v bo arr pl rows n bs c Mu Run1(Cat c Wc)).
+ exact(eq_trans(history_ancestor_preserves_block input ctxt s0 k u v lower bo 24 D M B U P Visit ltac:(lia)Bo ltac:(lia)Run1)Word).
+ exact(ancestor_receipt_rows u v bo arr pl rows n bs ws Mu Run1 C Rows).
+ exact(ancestor_block_rows u v bo arr pl rows n bs ws _ Mu Run1 C Gap).
+ rewrite(history_ancestor_preserves_older input ctxt s0 k u v lower x D M B U P Visit ltac:(lia)
ltac:(intros bs' Hb;rewrite Bs in Hb;injection Hb as <-;exact XBs)Run1);exact W.
Qed.
End Qz2df0.

Module Qz2df1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz45e Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qz2c1 Qzcad Qz351 Qzcaa.
Import Qzce7 Qzcf0 Qza16.
Import Qzcfa Qza0.
Import Qzcf9 Qzcfb.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Example history_call_is_system:exists args,history_call=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args.
Proof. eexists;reflexivity. Qed.

(* A completed call of the system body: its entry state, body run and caller-side result. *)
End Qz2df1.

Module Qz2df2.
Import Qza01.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Open Scope N_scope.

Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Local Opaque guestAst guest_table.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qzc45 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd.
Import Qza0c Qz80c Qza11 Qz80b Qz819.
Import alignment.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd97.
Import Qza27 Qz1d6 Qze75 Qz9aa Qz9cb Qz9d5 Qz9d3 Qzd1a.
Import Qze76 Qzafb Qzd0e Qz9cc Qz9ca.
Import Qz2a05 Qzd15 Qzd14 Qz29f6 Qzff3 Qzff8 Qz96.
Import Qz2a07 Qz2a06 Qzd0f Qzd22 Qzd2e Qz1df3 Qz988 Qz987 Qz822 Qzc7 Qz7d2.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation record_read:=(function_body guestFn_record_pre_state_read).
Local Abbreviation setter:=(function_body guestFn_htab_set).

Import Qzd10.


Import Qz9cd Qz818 Qz81b.
Import Qzf12 Qzd81 Qzd8d Qz989 Qz9a9.

Import Qz2a0b.

(* A reusable block read whose table is also apart from an extra gap segment gb..gb+gn. *)
Definition reusable_read_record_gap {F}(en:state 64 F) bo owner tab (gb:word 64)(gn:N):=
exists bs hp r,FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) /\leaf_table_slot en bs 72 (table_address r) /\
heap_ptr_at en hp /\w2n hp<=w2n heap_limit /\reusable_instance_ready en hp r /\Qza12.table_stride r=24 /\24<=gn /\
forall base bytes,(base=bo /\bytes=72) \/ (base=owner /\bytes=72) \/ (base=tab /\bytes=88) \/ (base=gb /\bytes=gn) ->
88<=w2n base /\w2n base+bytes<=w2n hp /\let ar:=table_arrays_at r in
table_outside_segment base bytes (table_address r)(array_keys ar)(array_nodes ar)(array_order ar)(array_capacity ar)(Qza12.table_stride r).

Theorem reusable_read_record_gap_base {F}(en:state 64 F) bo owner tab gb gn:
reusable_read_record_gap en bo owner tab gb gn ->reusable_read_record en bo owner tab.
Proof.
intros(bs & hp & r & Bs & Slot & H & Cap & Ready & Stride & _ & Outside).
exists bs,hp,r;repeat (split;[eassumption|]);intros base bytes In;apply Outside;intuition.
Qed.

Theorem reusable_read_preserves_gap_word {F}(en fin:state 64 F)bo owner tab gb gn val (a:word 64):
mapped en ->reusable_read_record_gap en bo owner tab gb gn ->contained_word gb gn a ->
evaluate(record_read,en)=(Some(panSem.Return val),fin) ->memory fin a=memory en a.
Proof.
intros M (bs & hp & r & Bs & Slot & H & Cap & Ready & Stride & Wide24 & Outside) Cell Mark.
destruct(returning_block_mark en fin bs (table_address r) val (proj1 M) Bs Slot Mark)as(u & z & rv & key & Entry & Exit & Addr & T & K & V & Call).
destruct(Outside gb gn ltac:(intuition))as(Lo & Hi & Apart).
change(memory(state_frame fin)a=memory en a);rewrite Exit;change(memory z a=memory en a).
assert(Ru:reusable_instance_ready u hp r).
{ destruct Ready as(Low & Width & Wide & Content);split;[exact Low|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame en u hp hp (table_address r) (table_bytes r) (Qza12.table_stride r) 3 (table_arrays_at r) Content (N.le_refl _) Width Stride).
- exact(f_equal (@memaddrs 64 _) Entry).
- exact(f_equal (@be 64 _) Entry).
- intros b0 n0 cell Seg At;change(memory(state_frame u)cell=memory en cell);now rewrite Entry. }
assert(Hu:heap_ptr_at u hp)by(change(heap_ptr_at(state_frame u)hp);now rewrite Entry).
assert(Mu:mapped u)by(change(mapped(state_frame u));now rewrite Entry).
rewrite(reusable_set_segment u z hp r key (n2w 1) rv Ru Hu Cap Mu T K V Call gb gn a Lo Wide24 Hi Apart Cell).
change(memory(state_frame u)a=memory en a);now rewrite Entry.
Qed.
End Qz2df2.

Module Qz2df3.
Import Qza01.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Open Scope N_scope.

Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Local Opaque guestAst guest_table.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qzc45 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd.
Import Qza0c Qz80c Qza11 Qz80b Qz819.
Import alignment.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd97.
Import Qza27 Qz1d6 Qze75 Qz9aa Qz9cb Qz9d5 Qz9d3 Qzd1a.
Import Qze76 Qzafb Qzd0e Qz9cc Qz9ca.
Import Qz2a05 Qzd15 Qzd14 Qz29f6 Qzff3 Qzff8 Qz96.
Import Qz2a07 Qz2a06 Qzd0f Qzd22 Qzd2e Qz1df3 Qz988 Qz987 Qz822 Qzc7 Qz7d2.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation record_read:=(function_body guestFn_record_pre_state_read).
Local Abbreviation setter:=(function_body guestFn_htab_set).

Import Qz2a0a Qzafd.


Import Qz2a0c.

Import Qz9cd Qz818 Qz81b.
Import Qzf12 Qzd81 Qzd8d Qz989 Qz9a9.
Import Qz2a0b Qzdff Qz81e.
Import Qz2df2 Qz2a0d.

(* System block lookups whose reusable read table is also apart from the gap gb..gb+gn. *)
Definition system_block_lookup_ownership_gap {F}(sys:state 64 F) lower bo (gb:word 64)(gn:N):=forall st last rv target owner tab stop,
reached body sys block_lookup_tail st ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->
lower<=clock last ->has_word st(strlit "addr")target ->code_row_at st owner tab stop ->
w2n bo+88<=w2n owner ->w2n owner+72<=w2n tab ->allocated_through(w2n stop)(globals st) ->
heap_ptr_at sys owner ->block_prefix_frame sys st owner ->
forall en,reached block_lookup_tail st record_read en ->state_frame en=state_frame st ->
has_word en(strlit "addr")target ->reusable_read_record_gap en bo owner tab gb gn.

Lemma ownership_gap_base {F}(sys:state 64 F) lower bo gb gn:
system_block_lookup_ownership_gap sys lower bo gb gn ->system_block_lookup_ownership sys lower bo.
Proof.
intros Own st last rv target owner tab stop At Run Cut Addr Row Old Gap Credit H Prefix en Visit Frame Key.
right;right;exact(reusable_read_record_gap_base _ _ _ _ _ _ (Own st last rv target owner tab stop At Run Cut Addr Row Old Gap Credit H Prefix en Visit Frame Key)).
Qed.

(* The entry read table with the extra gap apartness of its table. *)
Definition entry_system_read_table_gap {F}(s:state 64 F) cap bo (gb:word 64)(gn:N):=exists bs r,
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\leaf_table_slot s bs 72 (table_address r) /\
88<=w2n bs /\w2n bs+80<=w2n cap /\88<=w2n bo /\
reusable_instance_ready s cap r /\Qza12.table_stride r=24 /\
(let ar:=table_arrays_at r in table_outside_segment bo 72 (table_address r)(array_keys ar)(array_nodes ar)(array_order ar)(array_capacity ar)(Qza12.table_stride r)) /\
88<=w2n gb /\24<=gn /\w2n gb+gn<=w2n bo /\
let ar:=table_arrays_at r in table_outside_segment gb gn (table_address r)(array_keys ar)(array_nodes ar)(array_order ar)(array_capacity ar)(Qza12.table_stride r).

Theorem entry_system_read_to_reusable_gap {F}(s en:state 64 F) bo owner tab (stop:word 64) gb gn:
entry_system_read_table_gap s owner bo gb gn ->block_prefix_frame s en owner ->
w2n bo+88<=w2n owner ->w2n owner+72<=w2n tab ->w2n tab+88<=w2n stop ->
allocated_through(w2n stop)(globals en) ->reusable_read_record_gap en bo owner tab gb gn.
Proof.
intros(bs & r & Bs & Slot & BL & BH & BoL & (Low & Width & Wide & Content) & Stride & Outside & GLo & GW & GHi & GOut)
(G & Dom & Byte & Cells) Old Gap Tab (hp & H & Bound & Cap).
pose proof(reusable_table_contents_segments s owner (table_address r) (table_bytes r) (Qza12.table_stride r) (table_arrays_at r) Content Low Wide)as Bounds.
assert(R:reusable_instance_ready en hp r).
{ split;[exact Low|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame s en owner hp (table_address r) (table_bytes r) (Qza12.table_stride r) 3 (table_arrays_at r) Content ltac:(lia) Width Stride Dom Byte).
intros b n a Seg [L Hi];destruct(Bounds b n Seg)as(Lb & _ & End);apply Cells;lia. }
assert(Loaded:leaf_table_slot en bs 72 (table_address r)).
{ destruct Slot as(D & Val);split;[now rewrite Dom|unfold gas_cell;rewrite Cells;[exact Val|rewrite frame_slot_offset by(pose proof(w2n_lt owner);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt owner);lia);lia]]. }
exists bs,hp,r;split;[now rewrite G|split;[exact Loaded|split;[exact H|split;[exact Cap|split;[exact R|split;[exact Stride|split;[exact GW|]]]]]]].
intros base bytes Region;destruct Region as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];repeat first [exact Outside|exact GOut|split;[lia|]].
all:unfold table_outside_segment;repeat split;right;apply N.le_trans with(w2n owner);try lia.
all:apply Bounds;unfold array_segments,table_segment;auto 8.
Qed.

Lemma entry_table_system_ownership_gap {F}(sys:state 64 F) lower bo gb gn:
(forall owner,heap_ptr_at sys owner ->entry_system_read_table_gap sys owner bo gb gn) ->
system_block_lookup_ownership_gap sys lower bo gb gn.
Proof.
intros Entry st last rv target owner tab stop At Run Cut Addr Row Old Gap Credit H Prefix en Visit Frame Key.
apply(entry_system_read_to_reusable_gap sys en bo owner tab stop gb gn (Entry owner H));try assumption.
- change(block_prefix_frame sys(state_frame en)owner);now rewrite Frame.
- exact(proj1(proj2(proj2 Row))).
- change(allocated_through(w2n stop)(globals(state_frame en)));now rewrite Frame.
Qed.
End Qz2df3.

Module Qz2df4.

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

Import Qz15 Qz7ca Qz257 Qz1d0 Qz1dd Qzd Qzf Qz26 Qz45f Qz1e Qz1e3 Qza0.

Import Qz782.

Import Qz1e2 Qz1e Qz2ef.

Import Qzc7.

Import Qz30c.

Import Qzb.

Import Qz1e Qz15 Qz1dd Qz1d0 Qza0 Qzf Qzd Qz1e3.

Import Qz257.

Import Qz7ca Qz1ee8 Qz1e2 Qza0.



Import Qzd Qz7ca Qz1ee8 Qz1dd Qz1d0 Qza0 Qzf Qz15.

Import Qz782 Qz1b41 Qz1e Qz26 Qz2ef.


Import Base.
Import SourceSemantics.

Import Qzd Qzb Qz45e Qz26 Qz1e Qz2ef Qz7ca Qz1dd Qz1d0 Qz1e3 Qzf Qz15 Qza01 Qz1e2.

Import Parameters.
Import extra.

Import Qza0.

Import Qz1ee8 Qz782 Qz1b41.

Import Qz1e3 Qz257 Qz45f.



Import Qz2008.

Import Qz257 Qz1d0 Qz1dd Qz1e3 Qz15 Qza0 Qzf Qzd Qz7ca Qz782.

Import Qza0.


Import Qz15 Qz1dd Qz1d0 Qz1e3 Qzf Qzd Qz1e.


Import Qz15 Qz1d0 Qz1dd Qzf Qzd Qz1e3 Qz257.



Import list.

Import Qz257 Qz15 Qz1d0 Qz1dd Qzf Qzd Qz1e3.



Import Qz1f62.


Import Qz1b41.


Import Qz15 Qzd Qzf Qz1e Qz1d0 Qz1dd Qz1e3 Qza0 Qz2c1 Qzc7 Qz1e2 Qzb.


Import Qz2ef.







Import Qz7ca.

Import Qz1b41 Qz1b7f Qz782 Qz26 Qz45f Qz30c.


Import Qz1b7f Qz1b41 Qz15 Qz7ca Qz26 Qz45f Qz1e Qzd Qzf.

Import Qzd Qzf Qzb Qz1d0 Qza0.

Import Qz1e Qz257 Qz1e3.



Import Qz1e2 Qz2ef Qz1dd.










Import Qz7ca Qz15 Qz1dd Qz45f Qz26.


Import Qz782 Qz1b7f Qz87e.





Import Qz30c.




Import Qz2015 Qz1f62 Qz2016.

Import Qz1b41 Qz7ca.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.

Import Qz1fe7 Qz1fe0 Qz1ee8 Qz782 Qz783 Qz1b7f Qz139 Qz11c Qz11d Qz15 Qz0 Qz1308 Qz12f2 Qzcf0 Qz87e Qz45f Qz26 Qz1e Qzd Qzf Qz1d0.


Import Qz2008 Qz1e3.


Import Qz1b41 Qz15 Qz1e Qzd Qzf Qz1d0 Qz45f Qz26 Qzb Qz1e3 Qza0 Qz7ca Qz1dd Qz257.


Import Qz1f62.

Import Relations.

Import Qz7ca Qz30c Qzb Qz1e3 Qz2ef.
Import Qz2015.

Import Qz782.
Import panSem.

Import Qza0.

Import lemmas.

Import Qzd Qzf Qzb Qz1e.
Import asm.









Import alignment.




Import Qz1d0 Qzc7.

Import Qza0.


Import Qz1e3 Qz1dd Qz2ef.


Import Qz257.

Import Qz2ef.

Import Qz257.






Import Qz7ca.

Import Qzd Qzf.

Import Qzb Qz1e.


Import Qzc7 Qz1d0.

Import Qz1e2.


Import Qz1dd Qz2ef Qz1e3 Qz26 Qz15 Qz1d0.



Import Qz257.





Import Qza0.










Import Qz1b7f.



Import Qz1b7f.
Import finite_map alist.
Import Qzf Qzd Qz1d0 Qz1dd Qzb.






Import Qz15.




Import Qz1e2.


Import Qz1e.





Import Qz1e3.

Import Qz2ef.
Import Challenge SourceSemantics NatE SubmissionModel Observations.

Import Qz0 Qz15 Qzd Qz1e Qz1d0.

Import Qz208 Qzf.





Import Qz1e2.


Import Qz1d0.






Import Qz782.



Import Qzf Qzd Qz1d0 Qz1dd Qzb Qzc7.

Import Qz1e3 Qz30c.

Import Qzf Qzb.

Import Qz1e.
Import Qzd.


Import Qz1d0.

Import Qzc7.

Import alist.
Import panProps.
















Import Qz45e Qz15 Qz26 Qz45f.


Import Qz30c.

Import Qz1e3 Qz257.

Import Qz30c.

Import Qz1dd.

Import Qz7ca.


Import Qzd Qzf Qzb Qzc7.







Import Qz1e.


Import Qzf Qzd Qz1d0 Qz1dd.



Import Qz15 Qzcf9 Qzcf0.




Import Qzd Qzb Qzc7 Qzf Qz1e.





Import Qza0.



Import Qz1d0 Qz1e3.


Import Qz7ca.



Import Qz1b7f.






























Import Qz1d0 Qz1dd Qzf Qzd Qz1e Qz257 Qz12f2 Qz1e3.


Import Qz2ef Qzf Qzd Qza0 Qz1e3 Qz15 Qz1e Qz1d0.

Import Qz2ef Qz1e3 Qz1dd.

Import Qzb Qzf Qzd Qz1d0 Qz1dd Qz2ef Qz1e Qz257 Qza0.


Import Qz257 Qz1d0.

Import Qz1e3.

Import Qzd Qzf Qzb Qz1d0 Qza0.


Import Qz257 Qz1e2 Qz2c1.

Import Qz1e3.

Import Qz257.



Import Qz2ef.







Import Qz1e Qzf Qzd Qz1d0 Qzb.
Import Qz2ef Qz1e3.

Import Qz1e Qzf Qzd Qz1d0 Qzb Qz2ef Qz1e3 Qza0 Qz257 Qzc7.




Import Qzd Qzf Qzb.

Import Qz1d0 Qza0.

Import Qz1e Qz257 Qz1e3.


Import Qz1e2 Qz2ef Qz1dd.








Import Qz2c1.

Import Qz15.



Import Qz45e.

Import Qz26 Qz30c Qz9af.


Import Qz7ca.


Import Qzc7.





Import Qz45f.


Import Qza01.

Import Qzd02.




Import Qz9c9.






Import Qz208 Qzcf0.

Import Qzcf9 Qzcfb Qzcfa.




Import words alignment.




















Import Parameters SourceSemantics.
Import option.




Import Qz9af.












Import ZArith.











Import Classical.


Import Qzf Qz1e Qz1d0 Qzb.


Import Qz45e.

Import Qzc7.


Import Qzf.

Import Qzc7 Qza0.


Import Qz2ef.

Import Qza0.




Import Qz257.

Import Qz9af Qz257 Qz1e Qz2c1.
























Import Qz1e.



Import Qz1dd.



Import Qz257.


Import Qzd Qzf Qzb Qzc7 Qz1e2 Qz1e Qz257.







Import Qz1e2 Qz2c1 Qz257.



Import Qzb Qz1d0 Qz1e Qzd Qzf Qz1e3 Qz2ef Qz257.













Import Qz257.


Import Qz87e Qz26 Qz45f Qz7ca.








Import Qz15 Qz1d0 Qz1dd Qz2ef Qz1e Qzf Qzd Qzb Qza0 Qz26 Qz257 Qz1e3.

Import Qz7ca.



Import Qzc7 Qza0 Qz1d0 Qzf Qz15 Qzd Qz1dd.



Import Qzd Qzf Qz1e3 Qz1d0.



Import Qz1dd.

Import Qz1e.




Import Qz30c Qz7ca.

Import Qz45e Qz1d0.

Import Qz257 Qza0 Qz1d0 Qz1dd Qz15 Qz1e Qzf Qzd Qz1e3 Qz1e2 Qzb Qz2ef.











Import Qz1e Qzf Qzd Qz1d0 Qzb Qz2ef Qz1e3.

Import Qzc7.

Import Qza0.

Import Qz26 Qz87e Qz1b7f Qz15.

Import Qz45f.


Import Qz87e.

Import Qz15 Qz7ca Qz1d0 Qz1dd Qz1e3 Qz26 Qz45f Qza0 Qz1e Qz2ef Qzf Qzd Qz30c Qzb Qz257.


Import Qz1b7f.


Import Qz1e.





Import Qz1e.

Import Qzd Qzf Qzb Qz1e.

Import Qza0.




Import Qzf Qzd Qzb Qza0.

Import Qz1d0 Qz1e.




Import Qz1d0 Qz1e.



Import Qz1e.

Import Qza0.


Import Qzc7 Qz1dd Qz15.
Import Qz26 Qz1e2.

Import Qz257.

Import Qz782.

















Import Qz1e2.






Import Qz45f.


Import Qzd Qzf Qzb Qza0.







Import Qz1e.

Import Qz1d0.


Import Qzc7.


Import Qzb Qzc7 Qzf Qzd Qz1e.


Import Qz1e Qza0.

Import Qz2ef.
Import SourceAllocation.























Import Qz1e Qzc7.

Import Qz2ef Qz1e3.

Import Qza0.




Import Qz2c1.















Import Qz1e2 Qzb Qz1d0 Qzd Qzf Qz1e Qza0 Qz1e3.


Import Qz208a.


Import Qzc7.






Import Qz257.


Import Qza0.



Import Qza0.





Import Qz1b7f.




Import Qz30c.



Import Qzd Qz1e Qzf Qz1d0 Qzb.





Import Qzc7.




Import Qz30c.


Import Qzf Qzd Qz1d0 Qz257 Qz1e3 Qz1e Qz2ef.

Import Qz1e.

Import Qz1b7f.








Import Qz1e.

Import Qz1b7f.








Import Qz2c1.



Import Qz1b7f Qz7ca Qz15 Qz1e3 Qz26 Qz1e.


Import Qz30c.






Import Qz1b7f.







Import Qza01.








Import Qza0.




Import Qza0.



Import Qz257.




















Import Qz2c1.



Import Qzd Qz1e.

Import Qzf Qz1d0.










Import Qzf Qzd Qz1d0 Qz15 Qz1e Qza0 Qzb.



Import Qz2c1.

Import Qz257.



Import Qz1e2 Qz1dd Qz2ef.





Import Qza01.















Import Qz257 Qz45f Qz45e Qz26 Qz30c Qz1e Qz7ca Qz1dd Qz1d0 Qzf Qz15.


Import Qzd Qz257 Qz9af Qz1dd Qz1d0 Qzf Qz15.



Import Qza01.


Import Qz7ca.

Import Qzf Qzd Qz1d0 Qz1dd Qz257 Qzb.

Import Qz9af Qz15 Qzc7 Qz1e2 Qz1e.

Import Qz1e3 Qz9c9 Qz15.

Import Qz2ef Qz26 Qz15.



Import Qz45f Qzb Qz45e.

Import Qz2ef Qz1e2.

Import Qz45e.



Import Qz45e.


Import Qz30c.

Import Qz2c1.

Import Qzc7.

Import Qz257.

Import Qz208.

Import Qzcf0.



Import Qzcf9 Qzcfb Qzcfa Qza0.

Import Qza01.

Import Qzd02.






Import Ast HostMemory.

Import Qz2c1 Qzd Qzb Qz45f Qz45e Qz26 Qz1e Qz2ef Qza0 Qz1d0 Qz1e3 Qzf Qz15 Qz1e2.









Import Qzd Qzb Qz1e Qza0 Qzf.


Import Qz2c1 Qzd Qzb Qz1e Qz2ef Qz1d0 Qza0 Qzf.
















Import Qzd02.




Import Qza01.








Import Qzf Qzd.





Import Qzf Qzd Qzb Qz1e.

Import Qz1d0 Qz1dd Qz7ca Qz15.


Import Qz1e3.

Import Qza0.















Import Qz2c1 Qz257.




Import Qz2ef.

Import Qz9af Qz45e Qz2ef.















Import Qzf Qzd Qz1e Qzb Qz1e2.

Import Qz2c1.

Import Qz257.


Import Qz1dd Qz15 Qz45f Qz1d0 Qz1e Qza0.

Import Qz1d0 Qza0 Qzb.

Import Qzf Qzd.


Import Qzd Qz1e Qzf.


Import Qzf Qz1d0 Qz1dd.

Import Qz257.

Import Qz30c.


Import Qz1e3.

Import Qz45e.

Import Qz1e2.








Import Qz2ef Qz1e3.


Import Qz257.






Import Qz45f Qz26.
















Import Qzf Qzd Qzb Qz1e.



Import Qz1d0 Qz1dd Qz2ef.


Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.

Import Qz1e Qz15 Qzd Qzf Qz1d0 Qz26 Qz11c Qz11d Qz139 Qz87e Qz0.

Import Qz1308 Qz12f2 Qzcf0.






Import Qz26 Qz45f Qz1e.








Import Qzd Qzf Qz1d0 Qzb Qz1e.







Import Qza01.












Import Qzf Qzd Qzb.

Import Qzc7 Qz1e.




Import Qzd Qzb Qz1e Qz2ef Qza0 Qz1d0 Qzf.










Import Qzb Qzf Qzd.

Import Qz1e Qz1d0.

Import Qz1e Qz257.





Import Qzd Qzb Qzf Qz1e.

Import Qzc7 Qzf Qzd.









Import Qza0.


























Import Qz26 Qz45f Qz257.





Import Qz1e Qz15 Qzf Qzd Qz26 Qz45f Qz1d0.

Import Qz2ef Qz1e3 Qza0 Qz1e2 Qzb Qz257 Qz1dd.







Import Qz2ef.



Import Qz1e3 Qz7ca Qz45f Qz87e.




Import Qz1b41.


Import Qz1b7f Qz782.




Import Qz7ca Qzf Qzd.

Import Qz1d0 Qz1dd Qz257.

Import Qzb Qz9af.

Import Qz15 Qzc7 Qz1e Qz1e2 Qz1e3.

Import Qz9c9.

Import Qz2ef Qz26.

Import Qz45f Qz45e.



Import Qz30c.

Import Qz2c1.

Import Qz208 Qzcf0.


Import Qzcf9 Qzcfb Qzcfa Qza0 Qza01 Qzd02.









































Import Qz1dd Qz1e3.






Import Qz45f.

Import Qz1b7f.











Import Qza0.




Import Qz26 Qz15.

Import Qz45e Qz7ca.









Import Qz2c1.





Import Qza01.







Import Qz257.






Import Qzf.

Import Qz1d0.

Import Qz1d0 Qzf.



Import Qz1e3.







Import Qzf Qzd Qz1e.


Import Qz7ca Qz45f.

Import Qzf Qz1d0 Qz1dd.


Import Qzf Qzd Qz1d0.

Import Qza0.


Import Qzb.


Import Qz2ef.







Import Qz1d0.


Import Qz1e.



Import Qzf Qzd Qz1d0 Qz1dd.

Import Qzb.


Import Qzf Qz1e Qz1d0 Qz15 Qz1e3 Qz1dd.

Import Qzd Qzb.

Import Qzc7 Qz1e2.



Import Qz1d0.







Import Qza0.


Import Qzf Qz1e.













Import Qz45f Qz26.


Import Qza0 Qzf Qzd Qz1d0 Qz1dd Qz15 Qz1e2.


Import Qz30c Qz1dd Qz1d0 Qzf Qz15.

Import Qz209e Qz209a Qz2099 Qz2098.


Import Qzf Qzd Qz1d0 Qzb.

Import Qz15 Qz1e.

Import Qz2ef Qz26.

Import Qz45e.












Import Qz87e.



Import Qz257 Qz30c Qz1dd.





Import Qz15 Qz26 Qz1e Qz2ef Qzd Qzf Qzc7 Qza0 Qz87e Qz1d0 Qz45f Qz2c1.

Import Qz2008 Qz1b41.



Import Qza01.

Import Qzf Qzd Qz1d0 Qz1dd Qz257 Qzb.

Import Qz9af Qz15 Qzc7 Qz1e2 Qz1e.

Import Qz1e3 Qz9c9.

Import Qz2ef Qz26.

Import Qz45f Qz45e.






Import Qz208.















Import Qz150d.












Import Qzd02.




Import Qz2ef.











































































Import Qz782.





































Import Qz15 Qz1e.

Import Qzf Qzd Qz1d0 Qz15.

Import Qzb.

Import Qz26 Qz1e Qz2ef Qz87e.


Import Qzf Qz1d0 Qz15.


Import Qz1dd.


















Import Qz1e3.


Import Qzf Qzd Qz1d0 Qz1dd Qz257 Qzb.

Import Qz15 Qz1e.

Import Qz1e3.

Import Qz2ef Qz26.


Import Qz45f Qz45e.
Import Qz30c.

Import Qzcf0.
Import Qzcf9 Qzcfb Qza0.

Import Qzd02.


























Import Qzcfb Qz30c.










Import Qzf Qzd Qz1d0 Qz1dd Qz257 Qzb.

Import Qz9af Qz15 Qz1e.
Import Qz2ef.

Import Qz45e.
Import Qzcf9 Qzcfb Qzcfa.


Import Qz150d.




Import Qzf Qzd Qz1d0 Qz1dd Qz15 Qz1e2.

Import Qz1dd Qzb.



Import Qz30c.

Import Qz15.


Import Qz30c.


Import Qz209e.

Import Qz257 Qz7ca Qz1d0 Qz1dd Qz15 Qz1e Qzf Qzd Qz2ef Qz26 Qzb.

Import Qz45f.

Import Qz1e3 Qz30c.




Import Qz30c.



Import Qz1e3 Qz2008.

Import Qz45f.





Import Qz2c8e.

Import Qza0 Qz1e3 Qzb Qz257 Qz1d0 Qz1dd Qz2ef Qz1e Qz15 Qzf Qzd Qz1e2.




Import Qzb Qz257 Qz1d0 Qz1dd Qz2ef Qz1e Qz15 Qzf Qzd Qz1e2.

Import Qz26 Qz45f Qz1e3 Qz30c Qz7ca.

Import Qz1b41 Qz1d0 Qz45f.





Import Qz1e3.

Import Qz26 Qz45f.







Import Qz7ca.


Import Qz30c Qz2c1 Qz1e3.





Import Qz257 Qzf Qz1e Qz15 Qz1e3 Qz1d0 Qzb.



Import Qz1e Qzb Qza0 Qz1d0 Qzf Qzd Qzc7.


Import Qz1e.


Import Qza0.





Import Qzc7.

Import Qzf Qzd Qz257.




Import Qz45f Qz1e3 Qza0 Qz1d0 Qz1dd Qz15 Qz1e Qzf Qzd Qz2ef Qzb Qz26 Qz7ca Qz257.



Import Qz45e Qza01 Qz1e2.



Import Qz2ef Qz1e Qz15 Qz1dd Qz1d0 Qz1e3.

Import Qzf Qzd Qz1e2.



Import Qz1e Qz15 Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qzd Qzf Qz257.




Import Qz257 Qza0.




Import Qz2c1.








Import Qz1e.


Import Qz257.

Import Qz2ef.

Import Qz15 Qz1d0 Qz1dd Qz1e Qz2ef Qzd Qzf Qzc7 Qz9c9.

Import Qz1e3 Qzb Qz1e2 Qz257.


Import Qz257.


Import Qz257.






Import Qzb Qz2c1 Qz1e Qz1d0 Qzf Qzd.

Import Qzf Qzd Qz1e Qza0 Qz1d0 Qz2c1 Qzb.







Import Qz17f3 Qzd Qz257 Qzb Qz150d Qz45e Qz30c Qz1e Qz2ef Qz1d0 Qz1e3 Qzf Qz1e2 Qz1755 Qzc7.

Import Qzc7 Qza0.








Import Qz257 Qz1e Qz15 Qzf Qzd Qz1d0 Qz1dd Qzb Qz2ef Qz1e3.




Import Qz1d0 Qz1e3 Qza0 Qz1e Qz15 Qzf Qzd Qzb.











Import pan_commonProps.

Import Qza01 Qz150d Qz45e.



Import Qzb Qz1e3 Qz1e Qzf Qzd Qz1dd Qz1d0.










Import Qzb.





Import Qz15 Qz257 Qz1e2 Qz1d0.












Import Qz1e3 Qz2ef Qz1e2 Qz257.



Import Qz2c98.

Import Qz257.







Import Qz1d0.

Import Qz2ef.

Import Qz257 Qz15 Qzb Qza0 Qz1e Qz26 Qz1dd.

Import Qzf Qzd Qz1e2 Qz2c1 Qz1e3 Qz1d0.


Import Qz1e Qzc7.

Import Qz2c1.






Import Qz1d0 Qza0.






Import Qz1e3 Qz257.










Import Qz257.












Import Qz45e.











Import Qz15 Qz1e3 Qz1dd Qz1d0 Qzb Qz1e Qzf Qzd Qz2ef Qz45f Qz26.

Import Qzc7.


Import Qza0.

Import Qz257.



Import Qz45e.


Import Qz15 Qz1d0 Qz1dd Qzf Qzd Qzc7 Qzb Qz2ef Qz1e2.

Import Qz1e Qz15.

Import Qz1e3.







Import Qzf Qzd Qz1d0 Qz1dd Qz1e3 Qz2ef Qz1e Qz15 Qz1e2 Qzb.

Import Qz1e.


Import Qz15 Qz45e Qz26.





Import Qzb Qz2c1 Qz1e Qz1d0 Qzf Qzd.

Import Qza0 Qzf Qz1d0 Qz1dd.


Import Qz30c Qz2ef Qz1e3 Qz1d0.

Import Qzf Qzd Qz1d0 Qz1e.

Import Qzf Qzd Qz257 Qz9af Qz1e Qz1dd Qz1d0 Qz1e3 Qz15.

Import Qz45f Qz26 Qza01 Qzd02 Qz1e.

Import Qzb.

Import Qz2c1.


Import Qzb Qz1d0 Qz1dd.

Import Qz1e2.

Import Qzd Qz1e Qz2ef Qzf Qza0.


Import Qz1e3 Qz15.






Import Qzd Qzb Qz1d0 Qz1e Qz15 Qz1dd Qz2ef.


Import Qzf Qzd Qz1d0 Qz1dd Qz1e Qz1e2 Qz2ef Qz1e3 Qza0 Qz257 Qzb Qz26.




Import Qz15 Qz2c1.








Import Qz1d0 Qz1e Qzb Qz2ef Qz26 Qzf Qzd.

Import Qza0 Qz257 Qz30c Qz1e2.



Import Qz782 Qz1d0 Qz1dd Qzf Qz257.

Import Qzf Qzb.

Import Qzd.





Import Qz30c Qz15 Qz1e3.

Import HostMemory.

Import Qz1dd.


Import Qzd Qzf Qzb.

Import Qz2c1 Qz1e.

Import Qzc7.




Import Qzf.

Import Qz1e2.


Import Qz45e.


Import Qzc7.


Import Qzc7.
Import Qz1e2.


Import Qz2ef Qz1e3.



















Import Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qza01 Qza0 Qzb Qz2ef.




Import Qzd.
























Import Qzd Qzf Qz1d0 Qz1dd Qz9af Qz15 Qz1e3 Qz1e Qzb.

Import Qz257 Qz1e2.

Import Qzc7.

Import Qz45e.

Import Qzd Qzf Qz1d0 Qz1dd Qz15 Qz1e Qz1e3 Qzb.


Import Qz45e.

Import Qz257.












Import Qz1e2.

Import Qz7ca.

Import Qz26 Qz45f.

Import Qz257 Qz1e3 Qz2ef.


Import Qzd Qzf Qz1d0 Qz1dd Qz15 Qz1e Qz1e3 Qzb.


Import Qz1d0.



Import Qzf Qz1d0 Qz1dd Qz1e3 Qz30c.







Import Qz1dd Qz257.




Import Qz1e2 Qz9af Qz2ef.

Import Qz257.

Import Qz30c Qz7ca Qz257 Qz1e Qz15 Qz1d0 Qz1dd Qzf Qzd Qz2ef Qz1e3 Qz26 Qz45f Qz45e.




Import Qz257 Qz45f Qz26 Qz1e Qz7ca Qz1dd Qz1d0 Qz1e3 Qzf Qz15 Qz1e2.







Import Qz2ef Qz1e Qz1d0 Qz1dd Qz1e3 Qzb Qzf Qzd Qz1e2.


Import Qzf Qzb Qz1d0 Qzd.



Import Qza0 Qz1e3 Qz1d0 Qz1e Qz15 Qz1dd Qz2ef Qzb Qzf Qzd Qz1e2 Qz257.






Import Qz1d0 Qz1e3 Qz257 Qz1e2.


Import Classical_Prop FunctionalExtensionality PropExtensionality.


Import Qz1e2.



Import Qz1d0 Qz1e3.














Import Qzc7 Qz1d0.



Import Qza0.


Import Qz15 Qzd Qzf Qz1d0 Qz1dd Qz1e3 Qz1e Qzb Qzc7.


Import Qza0 Qzb Qz2ef.
Import Parameters.




Import Qz1d0.



Import Qz2ef Qza0.








Import Qz15 Qza0 Qz2ef.

Import Qz257.






Import Qzb Qz1e Qz1d0 Qza0 Qzf.


Import Qz1e Qz1dd Qzd Qzf Qzb.

Import Qz1d0 Qz15 Qz1e3 Qza0 Qzc7.

Import Qz9c9 Qz1e2 Qz2c1.







Import Qz9c9.





Import Qz257 Qz1e2 Qz2c1.




Import list rich_list.

Import Qz1d0 Qzf Qzd Qzb.







Import Qz45e.

Import Qzd.

Import Qz1e3 Qz1e2.


Import Qzb.

Import Qzd Qzf Qz1d0 Qz45e Qz15 Qz1e3 Qz1e.

Import Qz45f.

Import Qz7ca.


Import Qz2c1 Qzd Qzb Qz1e Qz2ef Qza0 Qz1dd Qz1d0 Qz1e3 Qz1e2 Qzc7.
Import Qzf.








Import FunctionalExtensionality PropExtensionality.


Import Qz45f.


Import Qz15 Qzd Qzf Qz1d0 Qz1dd Qz2ef Qz1e Qz26 Qz45f Qz7ca Qzb.





Import Qzcf9 Qzcf0.
Import Qzcfa Qzcfb Qza0.

Import Qzd02 Qza01.



Import Qzf Qzd Qz1e3.

Import Qzf Qzd Qzb Qz2c1 Qz1e.


Import Qzc7 Qz2c1 Qz1d0 Qzb.

Import Qz1e2 Qz15 Qz1d0 Qz1dd Qzc7 Qz9c9 Qz2ef.


Import Qza01 Qzd02.






Import Qzd02 Qz9af Qz257 Qz15 Qz1dd Qz1d0 Qz1e Qzd Qzf Qz1e3 Qza01 Qz45f Qz26.

Import Qza01.

Import Qzd Qz257 Qz9af Qz1e Qz1dd Qz1d0 Qz1e3 Qzf Qz15 Qz9c9 Qz1e2 Qzc7.





Import Qz2c98.

Import Qz2c98.


Import Qzb Qza0.


Import Qz2c98.




Import Qz2d03 Qz2d02.


Import Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qza01 Qza0 Qzb Qz2ef.

Import Qz45f Qzd.

Import Qz30c.

Import Qz1e2.

Import Qz17f3.

Import Qz1755 Qz1864.



Import Qz12f2 Qz2c1.



Import Qz1862 Qz150d.

Import Qz257 Qz9af Qz1755.

Import Qzd02.

Import Qzcfb Qzcf0.









Import Qzd02.


Import Qz15 Qz1d0 Qzf Qzd Qzb Qz1e Qz2ef Qz1e3 Qz45f Qz26 Qz1dd Qz7ca Qz30c Qz1e2 Qzcfb Qz208 Qz150d.

Import Qza0.

Import Qz1755 Qz2c1.

Import Qz150d Qz1e2 Qz15 Qzf Qzd Qz1d0 Qz1dd Qz1e Qz2ef Qz1e3 Qz7ca Qz2c1.







Import Qz150d Qz45e Qz15 Qz1d0 Qz1e3 Qz30c Qz7ca Qzb Qzf Qzd Qz1e Qz26 Qz1dd Qz2ef.









Import Qz1755 Qz150d.

Import Qzd Qzf Qz1d0 Qz208 Qz2ef Qz1e Qz7ca Qz1e2 Qz1e3 Qz15.

Import Qz30c Qz257.



Import Qz1e2.


Import Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz1e2 Qzc7.

Import Qz208.

Import Qz1e3 Qza0 Qz30c.

Import Qz7ca Qz1755 Qz150d.

Import Qz2791 Qz19ba.



Import Qz19ba Qz208 Qz19a3 Qzc7.





Import Qz19ba Qz19a3 Qz208 Qz150d.

Import Qz257 Qz9af.



Import Qz1e2 Qz150d Qz2c1 Qzc7 Qz9c9 Qz7ca.





Import Qz19ba Qz19a3 Qz208.

Import Qz19bf Qz1862.



Import Qz2d7a.

Import Qz19c0.




Import Qz150d Qz15 Qzcf9 Qzcf0 Qzcfb Qzd02 Qz9af Qz257 Qz1e Qz26 Qz1dd Qz1d0 Qzf Qzd Qz2ef Qza0 Qz1e3 Qzb Qz45f Qz7ca Qz45e Qza01.

Import Qz114a.



Import Qz257 Qz10f8 Qz208 Qz15 Qz1e Qzf Qzd Qz1d0 Qz30c Qz7ca Qz2ef Qz1e3.

Import Qzcf9 Qzcfb Qzcfa Qz1dd.

Import Qz2c1.

Import Qzcf0.

Import Qz114a Qz10f8.

Import Qz2791.

Import Qzcf9 Qz2791.
Import Qz2d88 Qz2d89 Qz19bf.


Import Qz114a Qz30c Qz17fa.


Import Qz150d Qz1862.


Import Qzcf9 Qzcfa Qza0.

Import Qzcfb Qz30c Qz7ca.


Import Qz150d.
Import Qz1862 Qz1864 Qz19bc Qz2d8a Qz17fa.





Import Qz19c3.


Import Qz19bc Qz2d8a Qz17fa.


Import Qzd02 Qza01.


Import Qz2d7a.

Import Qz19c3.

Import Qz19c0 Qz19bc Qz19ba.

Import Qz19ba Qz19c3 Qz19c0 Qz1864 Qz1d0 Qz1dd Qz15 Qzb Qzf Qzd Qz1e Qz2ef Qz1e3 Qz26 Qz45f Qz17f3 Qza01 Qz1e2 Qz7ca Qz45e Qz208 Qzd02.

Import Qz30c Qz19a3.

Import List.

Import Qz19ba Qz150d Qz1d0 Qz1dd Qz15 Qz1e Qz2ef Qz1e3 Qz7ca Qz1e2 Qz208 Qza0 Qz1755.

Import Qz19bc Qzcf9 Qzcf0 Qza01 Qz17fa Qzf Qzd.

Import Qz10f8 Qz17fa Qz114a Qz9c9 Qz15 Qz30c Qzc7.

Import Qza01 Qzb Qza0 Qzf Qzd Qz1d0 Qz1dd Qz1e Qz15.

Import Qz2c1.

Import Qzd Qzb Qz1d0 Qz1e Qz26 Qz2ef.

Import Qza01.


Import Qz19c0.



Import Qz15 Qz1d0 Qz1e3 Qzb Qz1e2 Qz17f3 Qz45e Qz30c Qz7ca Qz1e Qzf Qzd Qz45f Qz26 Qz2ef.


Import Qz30c Qz19a3 Qz208.

Import Qz1dd.



Import Qz2de8 Qzd02.

Import Qz19bf Qz45f Qz26.


Import Qz257 Qz30c.



Import Qz9af Qz257 Qz1e3 Qzd02.

Import Qz19c0 Qz19c3.

Import Qz2c1 Qz2208 Qz257 Qz45f Qz222d Qz19c3 Qz45e Qz26 Qz30c Qz9af Qz1e Qz2ef Qz7ca Qz1d0 Qz10f8 Qz1e3 Qz15 Qz1e2.

Import Qz19bf.

Import Qz208.

Import Qz2de9.

Import Qzf Qzd Qz1d0 Qz1e Qz15 Qz2ef Qz1e3 Qz10f8 Qz208.

Import Qz114a Qzcf9 Qzcf0 Qz19ba Qz1755 Qz17fa Qz150d Qz30c Qz7ca Qza0 Qz1e3 Qz1dd Qz2c1 Qzc7 Qz9c9.




Import Qz2ef Qz1e2.









Import Qz2ef.


Import Qzd Qzf Qz1d0 Qz1dd Qz45e Qz15 Qz1e3 Qz1e Qzb.

Import Qz257.


Import Qz1e2.

Import Qz2ef.


Import Qz9af Qz257 Qz1dd.

Import Qz2c1 Qzd Qz1e Qz2ef Qz1dd Qz1d0 Qza0 Qzf Qz1e2.


Import Qz9af Qz1e3 Qz257.





Import Qz19c0.

Import Qz87e Qz1e2.

Import Qz208 Qz2ef Qzb.


Import Qzc7.

Import Qz10f8 Qz257.


Import Qz208.

Import Qz2c1.

Import Qz208 Qz30c.


Import Qz87e.


Import Qzf Qzd Qz1dd Qz1d0 Qz15 Qz9af.



Import Qz7ca Qz1e Qz2ef Qz30c Qzb.

Import Qz257.

Import Qz1e3 Qz2c1.

Import Qzc7.

Import Qz10f8.

Import Qzf Qzd Qz1d0 Qz1dd Qz15 Qz1e Qz1e2 Qzc7 Qz87e.

Import Qz2c1 Qz208 Qz1e3 Qzb Qz26 Qz45f Qz45e Qzd Qzf.

Import Qz2c1.


Import Qzd Qzf Qz2c1 Qz1e.


Import Qz1d0 Qz257 Qz1e2 Qzc7.

Import Qz15 Qz1e2.

Import Qz1dd.

Import Qz9af Qz1e3 Qz1d0 Qz1dd Qz15 Qzd Qzf Qzb.


Import Qz45e Qz26.

Import Qzd02 Qz257 Qz9af.

Import Qz2dea Qz2de9 Qz2208 Qz222d.

Import Qz2df0.

Import Qzcf9 Qzcfb Qzcfa Qz87e Qz7ca.












Import Qzc7.












Import Qz1e2 Qz17fa Qz9c9 Qza0.

Import Qzcfb Qzcf9 Qzcf0 Qzb Qz2c1 Qza0 Qz7ca Qz26 Qz2ef Qz1e3 Qz15 Qz1e Qzf Qzd Qz1dd Qz1d0.

Import Qz150d Qz45f.

Import Qzc7.






Import Qz19c0.

Import Qz1d0.

Import Qzc7.

Import Qz19ba.


Import Qz2df1.
Import Qzcfb Qzc7.
Import Qzcf9 Qz30c Qzcf0.
Import Qz1f70.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

(* open_system_call also exporting the canonical call entry. *)
Lemma open_system_call2 {F}(u v:state 64 F)args:
panSem.code u=guest_table ->
evaluate(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args,u)=(None,v) ->
exists ls rv z,evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return rv),z) /\
v=set_locals(locals u)z /\
reached(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)u body(set_locals ls(dec_clock u)) /\
system_call_entry args u(set_locals ls(dec_clock u)).
Proof.
intros Code Run.
assert(Fn:FLOOKUP guest_table(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(body,One)))by(vm_compute;reflexivity).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Code Fn Look)as Eq;subst pc.
exists ls,rv,mid;split;[exact Body|split;[reflexivity|split]].
- eapply reached_child;[apply reached_root|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Run)]].
- exists vs,body,ls,rt;split;[exact Args|split;[exact Look|reflexivity]].
Qed.

(* Writers requested only for the actual call entry, with its reach, guard, gap and word. *)



(* A completed system call preserves the joint invariant, given the writers of its body run. *)



(* bb59: writers scoped to the actual call entries. *)
End Qz2df4.

Module Qz2df5.
Import Qza01.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Open Scope N_scope.

Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Local Opaque guestAst guest_table.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qzc45 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd.
Import Qza0c Qz80c Qza11 Qz80b Qz819.
Import alignment.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd97.
Import Qza27 Qz1d6 Qze75 Qz9aa Qz9cb Qz9d5 Qz9d3 Qzd1a.
Import Qze76 Qzafb Qzd0e Qz9cc Qz9ca.
Import Qz2a05 Qzd15 Qzd14 Qz29f6 Qzff3 Qzff8 Qz96.
Import Qz2a07 Qz2a06 Qzd0f Qzd22 Qzd2e Qz1df3 Qz988 Qz987 Qz822 Qzc7 Qz7d2.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation record_read:=(function_body guestFn_record_pre_state_read).
Local Abbreviation setter:=(function_body guestFn_htab_set).

Import Qzafd.





Import Qzf12 Qzd81 Qzd8d Qz989.
Import Qzdff Qz81e.
Import Qz2df2 Qz2a0d.

Import Qz2df3 Qz2a0c.
Import Qz2a07 Qzd2e Qzd22 Qz2a0a.
Import Qz9f8.
Import Qzd10.
Import Qz9cd Qz818 Qz81b Qz9a9 Qz2a0b.

(* The beneficiary word x in the environment gap survives one system body run, on the same decomposition as bo+off. *)
Theorem matched_code_row_continuation_x input ctxt s0 k sys result fin lower bo off target ret owner tab stop (x:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start body sys ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return ret),fin) ->FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) ->
off+8<=72 ->w2n bo+88<=w2n owner ->w2n owner+72<=w2n tab ->allocated_through(w2n stop)(globals result) ->
code_row_at result owner tab stop ->system_code_continuation sys result fin target ret ->
(forall q u buf,reached body sys q u ->FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n x) ->w2n x+8<=w2n bo ->
exists ready last,reached body sys system_ext_tail ready /\evaluate(system_ext_tail,ready)=(Some(panSem.Return ret),last) /\
state_frame fin=state_frame last /\clock fin=clock last /\memory ready(bo+n2w off)%w=memory result(bo+n2w off)%w /\memory ready x=memory result x.
Proof.
intros D start Sys U P Time Run Name Small Old Gap (hp & H & Bound & Cap) Row
(lookup & codefin & cv & At & Code & Key & Done & Keep) XBuf XBo.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ Sys)as C.
assert(G:FLOOKUP(globals lookup)(strlit "bo")=Some(ValWord bo))
by(rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ C (eq_refl:keeps_key(strlit "bo")outside_block_callers body=true) At));exact Name).
pose proof(reached_return_time _ _ _ _ At)as End;rewrite Run,Code in End;cbn[snd]in End.
destruct(system_lookup_workspaces _ start sys lookup lower bo (proj2(proj2 lookup_workspace_sites)) M (declaration_base _ _ _ D) U P Sys At ltac:(pose proof(evaluate_clock _ _ _ _ Code);lia) G)
as(_ & Front & buf & nib & Klo & Nlo & Live).
destruct(Keep hp H Cap)as(next & New & Sizes & Ts & Dom & _ & Cells).
pose proof(proj1(proj2(proj2 Row)))as Fit.
assert(Look:code_row_at lookup owner tab stop).
{ apply(code_row_frame_cells result lookup owner tab stop Row Ts Dom);unfold gas_cell.
- apply Cells;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros n Sm;apply Cells;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
set(a:=(bo+n2w off)%w);assert(Pos:w2n a=w2n bo+off)by(unfold a;apply frame_slot_offset;pose proof(w2n_lt hp);lia).
pose proof(code_lookup_prior_word lookup codefin next owner tab stop buf cv a (path_mapped _ _ _ _ (path_mapped _ _ _ _ M Sys) At)
New (proj2 Sizes) Look ltac:(lia) Gap ltac:(lia) (proj1(Live _ _ (reached_root _ _))) ltac:(lia) ltac:(lia) ltac:(lia) Code)as W.
pose proof(XBuf _ _ _ At (proj1(Live _ _ (reached_root _ _))))as XB.
pose proof(code_lookup_prior_word lookup codefin next owner tab stop buf cv x (path_mapped _ _ _ _ (path_mapped _ _ _ _ M Sys) At)
New (proj2 Sizes) Look ltac:(lia) Gap ltac:(lia) (proj1(Live _ _ (reached_root _ _))) ltac:(lia) ltac:(lia) ltac:(lia) Code)as WX.
destruct Done as(ready & finish & Visit & Eq & Tail & Frame & Clock);exists ready,finish;split;[exact Visit|split;[exact Tail|split;[exact Frame|split;[exact Clock|split]]]].
- change(memory(state_frame ready)a=memory result a);rewrite Eq;change(memory codefin a=memory result a);rewrite W;apply Cells;lia.
- change(memory(state_frame ready)x=memory result x);rewrite Eq;change(memory codefin x=memory result x);rewrite WX;apply Cells;lia.
Qed.

Theorem block_lookup_x_word input ctxt s0 k sys st last lower bo target owner tab stop rv gb gn (x:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start body sys ->reached body sys block_lookup_tail st ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(body,sys))) ->FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) ->
w2n bo+88<=w2n owner ->w2n owner+72<=w2n tab ->allocated_through(w2n stop)(globals st) ->
code_row_at st owner tab stop ->has_word st(strlit "addr")target ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->
(forall en,reached block_lookup_tail st record_read en ->state_frame en=state_frame st ->
has_word en(strlit "addr")target ->reusable_read_record_gap en bo owner tab gb gn) ->
contained_word gb gn x ->w2n x+8<=w2n bo ->w2n sponge_frontier<=w2n x ->
(forall q u nib,reached body sys q u ->FLOOKUP(globals u)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n x) ->
memory last x=memory st x.
Proof.
intros D start Sys At U P Time Name Old Gap Credit Row Addr Run Own XGap XBo XSp XNib.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Sys) At)as Ms.
destruct(block_lookup_frame_reached_read _ st st last target rv (reached_root _ _) (proj1 Ms) Addr Run)
as[Eq|(en & fin & before & done_ & val & MarkAt & Entry & Key & Mark & Next & _ & ReadAt & Read & Exit)].
- change(memory(state_frame last)x=memory st x);now rewrite Eq.
- pose proof(path_mapped _ _ _ _ Ms MarkAt)as Me.
pose proof(proj1(proj2(proj2 Row)))as Fit.
pose proof(reusable_read_preserves_gap_word en fin bo owner tab gb gn val x Me (Own en MarkAt Entry Key) XGap Mark)as W.
assert(Ce:allocated_through(w2n stop)(globals en))by(change(allocated_through(w2n stop)(globals(state_frame en)));now rewrite Entry).
pose proof(mark_heap_credit (w2n stop) _ (proj2 mark_heap_checks) en fin _ Me Ce Mark Logic.I)as Cf.
assert(Cb:allocated_through(w2n stop)(globals before))by(change(allocated_through(w2n stop)(globals(state_frame before)));now rewrite Next).
destruct Cb as(hp & H & Bound & Cap).
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ At ReadAt)as Here.
pose proof(reached_return_time _ _ _ _ Here)as End;rewrite Read in End;cbn[snd]in End.
assert(G:FLOOKUP(globals before)(strlit "bo")=Some(ValWord bo))
by(rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ (proj1(path_mapped _ _ _ _ M Sys)) (eq_refl:keeps_key(strlit "bo")outside_block_callers body=true) Here));exact Name).
destruct(system_lookup_workspaces after_block_read start sys before lower bo (proj1(proj2 lookup_workspace_sites)) M (declaration_base _ _ _ D) U P Sys Here ltac:(pose proof(evaluate_clock _ _ _ _ Read);lia) G)
as(_ & Front & buf & nib & Klo & Nlo & Live).
pose proof(XNib _ _ _ Here (proj1(proj2(Live _ _ (reached_root _ _)))))as XN.
pose proof(initialized_witness_word input ctxt s0 k before done_ hp nib x lower rv D (Qz1e3.reached_trans _ _ _ _ _ _ Sys Here) H Cap ltac:(lia)
(proj1(proj2(Live _ _ (reached_root _ _)))) ltac:(lia) ltac:(lia) U P Read ltac:(lia))as Witness.
change(memory(state_frame last)x=memory st x);rewrite Exit;change(memory done_ x=memory st x).
rewrite(witness_word_kept before done_ x rv (path_code _ _ (proj1 Ms) _ _ ReadAt) Witness Read).
change(memory(state_frame before)x=memory st x);rewrite Next;change(memory fin x=memory st x);rewrite W.
change(memory(state_frame en)x=memory st x);now rewrite Entry.
Qed.

Theorem system_code_from_block_read_x input ctxt s0 k sys fin lower bo off ret gb gn (x:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start body sys ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return ret),fin) ->FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) ->
off+8<=72 ->system_block_lookup_ownership_gap sys lower bo gb gn ->
contained_word gb gn x ->88<=w2n x ->w2n x+8<=w2n bo ->w2n sponge_frontier<=w2n x ->
(forall q u nib,reached body sys q u ->FLOOKUP(globals u)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n x) ->
(forall q u buf,reached body sys q u ->FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n x) ->
exists ready last,reached body sys system_ext_tail ready /\evaluate(system_ext_tail,ready)=(Some(panSem.Return ret),last) /\
state_frame fin=state_frame last /\clock fin=clock last /\memory ready(bo+n2w off)%w=memory sys(bo+n2w off)%w /\memory ready x=memory sys x.
Proof.
intros D start Sys U P Time Run Name Small OwnG XGap X88 XBo XSp XNib XBuf.
pose proof(ownership_gap_base sys lower bo gb gn OwnG)as Own.
destruct(system_two_marks_with_code_row input ctxt s0 k sys fin lower bo off ret D Sys U P Time Run Name Small)
as(st & last & rv & target & At & Read & Cut & Addr & Fresh & (owner & tab & stop & Row & Old & Gap & Credit & Base & Prefix) & result & Exit & Carry).
destruct(matched_block_lookup_code_row input ctxt s0 k sys st last lower bo off target owner tab stop rv D Sys At U P ltac:(rewrite Run;exact Time) Name Small Old Gap Credit Row Addr Read
(Own st last rv target owner tab stop At Read Cut Addr Row Old Gap Credit Base Prefix))as(Rlast & Word).
pose proof(block_lookup_x_word input ctxt s0 k sys st last lower bo target owner tab stop rv gb gn x D Sys At U P ltac:(rewrite Run;exact Time) Name Old Gap Credit Row Addr Read
(OwnG st last rv target owner tab stop At Read Cut Addr Row Old Gap Credit Base Prefix) XGap XBo XSp XNib)as WordX.
assert(PreX:memory st x=memory sys x)by(apply(proj2(proj2(proj2 Prefix)));lia).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(returning_marked_heap_floor block_lookup_tail st last (w2n stop) rv (path_code _ _ (path_code _ _ (proj1 M) _ _ Sys) _ _ At) eq_refl eq_refl eq_refl Credit Read)as Limit.
assert(R:code_row_at result owner tab stop)by(change(code_row_at(state_frame result)owner tab stop);now rewrite Exit).
assert(Cr:allocated_through(w2n stop)(globals result))by(change(allocated_through(w2n stop)(globals(state_frame result)));now rewrite Exit).
destruct(matched_code_row_continuation_x input ctxt s0 k sys result fin lower bo off target ret owner tab stop x D Sys U P Time Run Name Small Old Gap Cr R Carry XBuf XBo)
as(ready & finish & Visit & Tail & Frame & Clock & End & EndX).
exists ready,finish;split;[exact Visit|split;[exact Tail|split;[exact Frame|split;[exact Clock|split]]]].
- rewrite End;change(memory(state_frame result)(bo+n2w off)%w=memory sys(bo+n2w off)%w);rewrite Exit;exact(eq_trans Word Fresh).
- rewrite EndX;change(memory(state_frame result)x=memory sys x);rewrite Exit;exact(eq_trans WordX PreX).
Qed.
End Qz2df5.

Module Qz2df6.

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

Import Qz15 Qz7ca Qz257 Qz1d0 Qz1dd Qzd Qzf Qz26 Qz45f Qz1e Qz2c4 Qzd9f Qz1e3 Qza0.

Import Qz782.

Import Qz1e2 Qz1e Qz2ef.


Import Qz30c.

Import Qzb.

Import Qzd9f Qz1e Qz15 Qz1dd Qz1d0 Qza0 Qzf Qzd Qz1e3.

Import Qz257.

Import Qz7ca Qz1ee8 Qz1e2 Qza0.



Import Qzd Qz7ca Qz1ee8 Qz1dd Qz1d0 Qza0 Qzf Qz15.

Import Qz782 Qz1b41 Qz1e Qz26 Qz2ef.


Import Base.
Import SourceSemantics.

Import Qzd Qzb Qz45e Qz26 Qz1e Qz2ef Qz7ca Qz1dd Qz1d0 Qz1e3 Qzf Qz15 Qza01 Qz84f Qz1e2.

Import Qzd9f.
Import Parameters.
Import extra.

Import Qza0.

Import Qz1ee8 Qz782 Qz1b41.

Import Qz1e3 Qz257 Qzd9f Qz45f.



Import Qz2008.

Import Qz257 Qz1d0 Qz1dd Qz1e3 Qz15 Qza0 Qzf Qzd Qz7ca Qz782.

Import Qza0.


Import Qz15 Qz1dd Qz1d0 Qz1e3 Qzd9f Qzf Qzd Qz1e.


Import Qz15 Qz1d0 Qz1dd Qzf Qzd Qz1e3 Qz257.



Import list.

Import Qz257 Qz15 Qz1d0 Qz1dd Qzf Qzd Qz1e3.



Import Qz1f62.


Import Qz1b41.


Import Qz15 Qzd Qzf Qz1e Qzd9f Qz2c4 Qz1d0 Qz1dd Qz1e3 Qza0 Qz2c1 Qz1e2 Qzb.


Import Qz2ef.

Import Qzd81.






Import Qz7ca.

Import Qz1b41 Qz1b7f Qz782 Qz26 Qz45f Qz30c.


Import Qz1b7f Qz1b41 Qz15 Qz7ca Qz26 Qz45f Qz1e Qzd Qzf.

Import Qzd Qzf Qzb Qzd9f Qz2c4 Qz1d0 Qza0.

Import Qz1e Qz257 Qz1a0 Qz1e3.



Import Qz1e2 Qz2ef Qz1dd.










Import Qz7ca Qz15 Qz1dd Qz45f Qz26.


Import Qz782 Qz1b7f Qz87e.





Import Qz30c.




Import Qz2015 Qz1f62 Qz2016.

Import Qz1b41 Qz7ca.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.

Import Qz1fe7 Qz1fe0 Qz1ee8 Qz782 Qz783 Qz1b7f Qz139 Qz11c Qz11d Qz15 Qz0 Qz1308 Qz12f2 Qzcf0 Qz87e Qz45f Qz26 Qz1e Qzd Qzf Qz1d0.


Import Qz2008 Qz1e3.


Import Qz1b41 Qz15 Qz1e Qzd Qzf Qz1d0 Qz45f Qz26 Qzb Qz1e3 Qza0 Qz7ca Qz2c4 Qz1dd Qz257.

Import Qzd9f Qz2c4.

Import Qz1f62.

Import Relations.

Import Qz7ca Qz30c Qzb Qzd9f Qz1e3 Qz2ef Qz2c4.
Import Qz2015.

Import Qz782.
Import panSem.

Import Qza0.

Import lemmas.

Import Qzd Qzf Qzb Qz1e.
Import asm.









Import alignment.




Import Qz1d0.

Import Qza0.

Import Qzd9f.

Import Qz1e3 Qz1dd Qz2ef.


Import Qz257.

Import Qz2ef.

Import Qz257.






Import Qz7ca.

Import Qzd Qzf.

Import Qzb Qz1e.


Import Qz1d0.

Import Qz1e2.


Import Qz1dd Qz2ef Qz1e3 Qz26 Qz15 Qz1d0.


Import Qz1a0.

Import Qz257 Qza12.





Import Qza0.










Import Qz1b7f.



Import Qz1b7f.
Import finite_map alist.
Import Qzf Qzd Qz1d0 Qz1dd Qzb.






Import Qz15.




Import Qz1e2.


Import Qz1e.





Import Qz1e3.

Import Qz2ef.
Import Challenge SourceSemantics NatE SubmissionModel Observations.

Import Qz0 Qz15 Qzd Qz1e Qz1d0.

Import Qz208 Qzf.





Import Qz1e2.


Import Qz1d0.






Import Qz782.



Import Qzf Qzd Qz1d0 Qz1dd Qzb.

Import Qz1e3 Qz30c.

Import Qzf Qzb.

Import Qz1e.
Import Qzd.


Import Qz1d0.


Import alist.
Import panProps.
















Import Qz45e Qz15 Qz26 Qz45f.


Import Qz30c.

Import Qz1e3 Qz257.

Import Qz30c.

Import Qz1dd.

Import Qz7ca.


Import Qzd Qzf Qzb.







Import Qz1e.


Import Qzf Qzd Qz1d0 Qz1dd.



Import Qz15 Qzcf9 Qzcf0.


Import Qz2c4.


Import Qzd Qzb Qzf Qz1e.





Import Qza0.



Import Qz1d0 Qz1e3.


Import Qz7ca.



Import Qz1b7f.









Import Qz1a0.





















Import Qzd9f Qz1d0 Qz1dd Qzf Qzd Qz1e Qz257 Qz12f2 Qz1e3.


Import Qz2ef Qzf Qzd Qza0 Qz1e3 Qz15 Qz1e Qz1d0.

Import Qz2ef Qz1e3 Qz1dd.

Import Qzd9f Qzb Qzf Qzd Qz1d0 Qz1dd Qz2ef Qz1e Qz257 Qz1a0 Qza0.


Import Qz257 Qz1d0.

Import Qz1e3.

Import Qzd Qzf Qzb Qzd9f Qz2c4 Qz1d0 Qza0.


Import Qz257 Qz1e2 Qz2c1.

Import Qz1e3.

Import Qz257.


Import Qz1a0.

Import Qz2ef.







Import Qzd9f Qz1e Qz1a0 Qzf Qzd Qz1d0 Qzb.
Import Qz2ef Qz1e3.

Import Qzd9f Qz1e Qz1a0 Qzf Qzd Qz1d0 Qzb Qz2ef Qz1e3 Qza0 Qz257.




Import Qzd Qzf Qzb.

Import Qzd9f Qz2c4 Qz1d0 Qza0.

Import Qz1e Qz257 Qz1a0 Qz1e3.


Import Qz1e2 Qz2ef Qz1dd.








Import Qz2c1.

Import Qz15.



Import Qz45e.

Import Qz26 Qz30c Qz9af.

Import Qz9f8.

Import Qz7ca.

Import Qzd81.






Import Qz45f.


Import Qzd78 Qza01.

Import Qzd02 Qz84f.


Import Qzd7b Qz819.

Import Qz84d Qza12.







Import Qz208 Qzcf0.

Import Qzd71 Qzcf9 Qzcfb Qzcfa Qzd69.




Import words alignment.




















Import Parameters SourceSemantics.
Import option.




Import Qz9af.

Import Qz8a5.











Import ZArith.










Import Qz1a0.

Import Classical.


Import Qzf Qz1e Qz1d0 Qzb Qzd81.

Import Qz84d.

Import Qz84f Qz45e.


Import Qz84d Qz84f.

Import Qzf Qz84f.

Import Qza12 Qz819 Qza0.


Import Qz2ef.

Import Qza0.

Import Qza12 Qzd78 Qzd81.



Import Qz257 Qzd81.

Import Qz9af Qz257 Qz1e Qz2c1.

Import Qzd7b.

Import Qz819.








Import Qzd7b.














Import Qz1e.

Import Qz1a0.


Import Qz1dd.



Import Qz257.


Import Qzd Qzf Qzb Qzd9f Qz1e2 Qz1e Qz257.







Import Qz1e2 Qz2c1 Qz257.



Import Qzb Qzd9f Qz1d0 Qz1e Qzd Qzf Qz1e3 Qz2ef Qz257.













Import Qz257.


Import Qz87e Qz26 Qz45f Qz7ca.





Import Qz1a0.



Import Qz15 Qz1d0 Qz1dd Qz2ef Qz1e Qzf Qzd Qzb Qza0 Qzd9f Qz26 Qz257 Qz1e3 Qz2c4.

Import Qzd9f.
Import Qz7ca.



Import Qza0 Qz1d0 Qzf Qz15 Qzd Qz1dd.



Import Qzd Qzf Qz1e3 Qz1d0.



Import Qz1dd.

Import Qz1e.




Import Qz30c Qz7ca.

Import Qz45e Qz1d0.

Import Qz257 Qza0 Qz1d0 Qz1dd Qz15 Qz1e Qzf Qzd Qz1e3 Qz1e2 Qzb Qz2ef.



Import Qzd9f.








Import Qzd9f Qz1e Qz1a0 Qzf Qzd Qz1d0 Qzb Qz2ef Qz1e3.

Import Qza12.

Import Qza0.

Import Qz2c4 Qz26 Qz87e Qz1b7f Qz15.

Import Qz1a0 Qz45f.


Import Qz87e.

Import Qz15 Qz7ca Qz1d0 Qz1dd Qz1e3 Qz26 Qz45f Qza0 Qz1e Qz2ef Qzf Qzd Qz2c4 Qz30c Qzb Qzd9f Qz257.


Import Qz1b7f.


Import Qz1e.





Import Qz1e.

Import Qzd Qzf Qzb Qz1e.

Import Qza0.




Import Qzf Qzd Qzb Qza0.

Import Qz1d0 Qz1e.




Import Qz1d0 Qz1e.



Import Qz1e.

Import Qza0.


Import Qz2c4 Qz1dd Qz15.
Import Qz26 Qz1e2.

Import Qz257.

Import Qz782.






Import Qz1a0.











Import Qz1e2.






Import Qz45f.


Import Qzd Qzf Qzb Qza0.







Import Qz1e.

Import Qz1d0.




Import Qz1a0 Qzb Qz819 Qzf Qzd Qz1e.


Import Qz1e Qza0.

Import Qz2ef.
Import SourceAllocation.




Import Qz819.









Import Qz819 Qz1a0.

Import Qzd9f.




Import Qz84d Qzd81.





Import Qz1e.

Import Qz2ef Qz1e3.

Import Qza0.




Import Qz2c1.





Import Qzd9f.










Import Qz1e2 Qzb Qz1d0 Qzd Qzf Qz1e Qza0 Qz1e3.


Import Qz208a.








Import Qz257.


Import Qza0.



Import Qza0.



Import Qz1a0.


Import Qz1b7f.




Import Qz30c.



Import Qzd Qz1e Qzf Qzd9f Qz1d0 Qzb.









Import Qz30c.


Import Qzf Qzd Qz1d0 Qz257 Qzd9f Qz1e3 Qz1e Qz2ef.

Import Qz1e.

Import Qz1b7f Qzd9f.



Import Qz1a0.





Import Qz1e Qz819 Qz1a0.

Import Qz1b7f.

Import Qz819.







Import Qz2c1.



Import Qz1b7f Qz7ca Qz15 Qz1e3 Qz26 Qz1e.


Import Qz30c.






Import Qz1b7f.







Import Qza01.








Import Qza0.




Import Qza0.



Import Qz257.




















Import Qz2c1.



Import Qzd Qz1e.

Import Qzf Qz1d0.










Import Qzf Qzd Qz1d0 Qz15 Qz1e Qz1a0 Qza0 Qzb Qz819.



Import Qz2c1.

Import Qz257.


Import Qz819.

Import Qz1e2 Qz1dd Qz2ef.





Import Qza01.

Import Qzd78.


Import Qzd81.

Import Qza12 Qzd7b.






Import Qz84d.




Import Qz84d Qzd78 Qzd81 Qz819 Qza12 Qz1a0 Qzd7b.

Import Qz257 Qz45f Qz45e Qz26 Qz30c Qz1e Qz9f8 Qz7ca Qz1dd Qz1d0 Qzd81 Qzf Qz15 Qz1a0.
Import Qz819.

Import Qzd Qz257 Qz9af Qz9f8 Qz1dd Qz1d0 Qz8a5 Qzf Qz15.


Import Qz84d.

Import Qzd78 Qza01.


Import Qz7ca.

Import Qzf Qzd Qz1d0 Qz1dd Qz257 Qzb Qz84f.

Import Qz9af Qz15 Qz1e2 Qz1e.

Import Qz1e3 Qz15 Qz1a0.

Import Qz2ef Qz26 Qz84d Qz15.



Import Qz45f Qzb Qz45e.

Import Qz2ef Qz1e2.

Import Qz45e.



Import Qz45e.


Import Qz30c.

Import Qz2c1.


Import Qz257.

Import Qz208.

Import Qzcf0.



Import Qzd71 Qzcf9 Qzcfb Qzcfa Qza0.

Import Qza01.

Import Qza12 Qzd02 Qzd69.


Import Qzd7b.



Import Qz819 Qzd81.

Import Ast HostMemory.

Import Qz2c1 Qzd Qzb Qz45f Qz45e Qz26 Qz1e Qz2ef Qza0 Qz1d0 Qz1e3 Qzd81 Qzf Qz15 Qz1a0 Qz1e2.


Import Qza12 Qz819 Qzd9f.

Import Qz84d Qzd7b Qzd81.





Import Qz84d.

Import Qz84d Qzd Qzb Qz1e Qza0 Qzd81 Qzf Qz819 Qza12 Qz1a0 Qzd7b.


Import Qz2c1 Qzd Qzb Qz1e Qz2ef Qz1d0 Qza0 Qzd81 Qzf.


Import Qz819.

Import Qzd78.

Import Qzd7b.


Import Qzd7b.



Import Qzd81.




Import Qz9f8.



Import Qzd02.




Import Qzd81 Qza01.








Import Qzf Qzd Qz84d Qzd81 Qza12 Qz819 Qz1a0.





Import Qzf Qzd Qzb Qz1e Qz1a0.

Import Qz1d0 Qz1dd Qz7ca Qz15.


Import Qz1e3 Qz1a0.

Import Qza0.








Import Qz819.







Import Qz2c1 Qz257.


Import Qz84d.


Import Qz2ef.

Import Qz9af Qz45e Qz2ef.




Import Qz8a5 Qz9f8.






Import Qz819.

Import Qzd81.




Import Qzf Qzd Qz1a0 Qz1e Qzb Qz1e2.

Import Qz2c1.

Import Qz257.


Import Qz1dd Qz15 Qz45f Qz1d0 Qz1e Qza0.

Import Qz1d0 Qza0 Qzb.

Import Qzf Qzd.

Import Qz2c4.

Import Qzd Qz1e Qzf.


Import Qzf Qz1d0 Qz1dd.

Import Qz257.

Import Qz30c.


Import Qz1e3 Qz1a0.

Import Qz45e.

Import Qz1e2.








Import Qz2ef Qz1e3.


Import Qz257.






Import Qz45f Qz26.
















Import Qzf Qzd Qzb Qz1e Qzd9f.



Import Qz1d0 Qz1dd Qz2ef.


Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.

Import Qz1e Qz15 Qzd Qzf Qz1d0 Qz26 Qz11c Qz11d Qz139 Qz87e Qz0.

Import Qz1308 Qz12f2 Qzcf0.






Import Qz26 Qz45f Qz1e.








Import Qzd Qzf Qz1d0 Qzb Qzd9f Qz1e.






Import Qz819.

Import Qz819 Qzd7b Qzd81 Qza01.


Import Qz819.







Import Qz1a0.



Import Qzf Qzd Qzb.

Import Qz1e.

Import Qz1a0 Qzd81 Qza12.


Import Qz819.

Import Qzd Qzb Qzd71 Qz1e Qz2ef Qzd78 Qza0 Qz1d0 Qzd81 Qzf Qz819 Qz1a0.

Import Qz84d Qzd7b.


Import Qz819 Qzd81.


Import Qz1a0.




Import Qz1a0.

Import Qzb Qzf Qzd.

Import Qz1e Qz1d0.

Import Qz1e Qz257.




Import Qz1a0.

Import Qzd Qzb Qzf Qz1e.

Import Qz1a0 Qzf Qzd.









Import Qza0.




Import Qz819.






Import Qza12 Qzd81.







Import Qz819.









Import Qz26 Qz45f Qz257.





Import Qz1e Qz15 Qzf Qzd Qz26 Qz45f Qz1d0 Qz1a0.

Import Qz2ef Qz1e3 Qza0 Qz1e2 Qzb Qz257 Qzd9f Qz1dd Qza12.


Import Qz819.





Import Qz2ef.



Import Qz1e3 Qz7ca Qz45f Qz87e.




Import Qz1b41.


Import Qz1b7f Qz782.



Import Qzd78 Qzd71 Qzd69.

Import Qz7ca Qzf Qzd.

Import Qz1d0 Qz1dd Qz257.

Import Qzb Qz84f Qz9af.

Import Qz15 Qz1e Qz1e2 Qz1e3.

Import Qz1a0.

Import Qz2ef Qz26 Qz84d.

Import Qz45f Qz45e.



Import Qz30c.

Import Qz2c1.

Import Qz208 Qzcf0.

Import Qzd71.

Import Qzcf9 Qzcfb Qzcfa Qza0 Qza01 Qza12 Qzd02.

Import Qzd69 Qz819.

Import Qzd78 Qzd7b.

Import Qz9f8.



Import Qzd81.
































Import Qz2c4.



Import Qz1dd Qz1e3.






Import Qz45f.

Import Qz1b7f.



Import Qzd9f.








Import Qz84d Qza0 Qzd81 Qz819 Qza12 Qz1a0 Qzd7b.




Import Qz26 Qz15.

Import Qz45e Qz7ca.








Import Qza12 Qz819 Qzd9f.

Import Qz2c1.





Import Qza01.







Import Qzd81 Qz257.






Import Qzf.

Import Qz1d0.

Import Qz1d0 Qzf.



Import Qz1e3.







Import Qzf Qzd Qz1e.


Import Qz7ca Qz45f.

Import Qzf Qz1d0 Qz1dd.


Import Qzf Qzd Qz1d0.

Import Qza0.


Import Qzb.


Import Qz2ef.

Import Qzd81.

Import Qz819 Qzd81.



Import Qzd9f.


Import Qz1d0.


Import Qz1e.



Import Qzf Qzd Qz1d0 Qz1dd.

Import Qzb.


Import Qzf Qz1e Qz1d0 Qz15 Qz1e3 Qz1a0 Qz1dd.

Import Qzd Qzb.

Import Qz1e2.



Import Qz1d0.







Import Qza0.


Import Qzf Qz1e.

Import Qzd78.


Import Qzd81 Qz1a0.

Import Qz819.




Import Qzd9f.




Import Qz45f Qz26.


Import Qza0 Qzf Qzd Qz1d0 Qz1dd Qz2c4 Qz15 Qz1e2.


Import Qz30c Qz2c4 Qz1dd Qz1d0 Qzf Qz15.

Import Qz209e Qz209a Qz2099 Qz2098.

Import Qz2c4.
Import Qzf Qzd Qz1d0 Qzb.

Import Qz15 Qz1e.

Import Qz2ef Qz26.

Import Qz45e.












Import Qz87e.



Import Qz257 Qz30c Qz1dd.

Import Qz1a0.


Import Qzd9f.


Import Qz15 Qz26 Qz1e Qz2ef Qz2c4 Qzd Qzf Qza0 Qz87e Qz1d0 Qz45f Qz2c1.

Import Qz2008 Qz1b41.



Import Qz2c4.
Import Qza01.

Import Qzf Qzd Qz1d0 Qz1dd Qz257 Qzb Qz84f.

Import Qz9af Qz15 Qz1e2 Qz1e.

Import Qz1e3 Qz1a0.

Import Qz2ef Qz26 Qz84d.

Import Qz45f Qz45e.






Import Qz208.


Import Qz819.










Import Qzd9f.



Import Qz150d.












Import Qzd02.




Import Qz2ef Qzd9f.








Import Qzd78.


Import Qzd78.


Import Qza12 Qz1a0.



Import Qzd81.



Import Qzd9f.


Import Qzd78.

Import Qzd78 Qz819.



Import Qz9f8.

















Import Qza12 Qzd7b.






Import Qz2c4.



Import Qzd9f.

























Import Qz782.





































Import Qz15 Qz1e.

Import Qzf Qzd Qz1d0 Qz2c4 Qz15.

Import Qzb.

Import Qz26 Qz1e Qz2ef Qz87e.


Import Qzf Qz1d0 Qz2c4 Qz15.


Import Qz1dd.


















Import Qz1e3.


Import Qzf Qzd Qz1d0 Qz1dd Qz257 Qzb.

Import Qz15 Qz1e.

Import Qz1e3 Qz1a0.

Import Qz2ef Qz26 Qz84d.


Import Qz45f Qz45e.
Import Qz30c.

Import Qzcf0.
Import Qzcf9 Qzcfb Qza0.

Import Qza12 Qzd02.


Import Qzd78.
























Import Qzcfb Qz30c.





Import Qzd78.



Import Qzd78.


Import Qzf Qzd Qz1d0 Qz1dd Qz257 Qzb.

Import Qz9af Qz15 Qz1e.
Import Qz2ef.

Import Qz45e.
Import Qzcf9 Qzcfb Qzcfa.


Import Qz150d.




Import Qzf Qzd Qz1d0 Qz1dd Qz2c4 Qz15 Qz1e2.

Import Qz1dd Qzb.



Import Qz30c.

Import Qz15.


Import Qz30c.


Import Qz209e.

Import Qz2c4 Qz257 Qz7ca Qz1d0 Qz1dd Qz15 Qz1e Qzf Qzd Qz2ef Qz1a0 Qz26 Qzb.

Import Qz45f.

Import Qz1e3 Qz30c.



Import Qza12 Qzd81.

Import Qz30c Qzd9f.



Import Qz1e3 Qz2008.

Import Qz45f.


Import Qzd81.



Import Qz2c8e.

Import Qzd9f Qza0 Qz1e3 Qzb Qz257 Qz1d0 Qz1dd Qz2ef Qz1e Qz15 Qzf Qzd Qz1e2.

Import Qz1a0 Qz15af Qz819.

Import Qzd9f.


Import Qzb Qz257 Qz1d0 Qz1dd Qz2ef Qz1e Qz15 Qzf Qzd Qz1e2.

Import Qzd9f Qz26 Qz45f Qz1e3 Qz30c Qz7ca.

Import Qz2c4 Qz1b41 Qz1d0 Qz45f.





Import Qz1e3.

Import Qz84f Qz26 Qz45f.


Import Qzd9f.





Import Qz7ca.


Import Qz30c Qz2c1 Qz1e3.

Import Qz1a0 Qzd9f.




Import Qz257 Qzf Qz1e Qz15 Qz1e3 Qz1d0 Qzb.



Import Qzd81 Qz1e Qza12 Qz1a0 Qzb Qza0 Qz1d0 Qzf Qzd Qzd9f.


Import Qz1e.


Import Qza0.






Import Qzf Qzd Qz257.




Import Qz45f Qzd81 Qz15af Qz819 Qz1a0 Qzd9f Qz1e3 Qza0 Qz1d0 Qz1dd Qz15 Qz1e Qzf Qzd Qz2ef Qz2c4 Qzb Qz26 Qz7ca Qz257.



Import Qz45e Qza01 Qzd9f Qz1e2.



Import Qz2ef Qz1e Qz15 Qz1dd Qz1d0 Qz1e3.

Import Qzf Qzd Qz1e2.



Import Qza12 Qz819 Qz1a0 Qzd78 Qzd7b Qz84d Qz1e Qz15 Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qzd Qzf Qz257.


Import Qzd81.

Import Qz15af.

Import Qz257 Qza0.




Import Qz2c1.








Import Qz1e.


Import Qz257.

Import Qz2ef.

Import Qz15 Qz1d0 Qz1dd Qz1e Qz2ef Qzd Qzf.

Import Qz1e3 Qzb Qz1e2 Qz257.

Import Qzd9f.

Import Qz257.


Import Qz257.

Import Qza12 Qz819.

Import Qz1a0.




Import Qza12 Qz819 Qzb Qz2c1 Qz1a0 Qz1e Qz1d0 Qzf Qzd.

Import Qzf Qzd Qz1a0 Qz1e Qza0 Qz1d0 Qza12 Qz819 Qz2c1 Qzb.



Import Qzd81.

Import Qz819 Qza12 Qz1a0.

Import Qzd7b.


Import Qz17f3 Qzd Qz257 Qzb Qz150d Qz45e Qz30c Qz1e Qz2ef Qz1d0 Qz1e3 Qzf Qz819 Qza12 Qz1a0 Qz1e2 Qz1755.

Import Qzd81 Qza12 Qza0 Qz819.



Import Qzd81.





Import Qza12 Qz819 Qz257 Qz1e Qz15 Qzf Qzd Qz1d0 Qz1dd Qzb Qz1a0 Qz2ef Qz1e3.

Import Qzd81.



Import Qza12 Qzd81 Qz819 Qz1a0 Qz1d0 Qz1e3 Qza0 Qz1e Qz15 Qzf Qzd Qzb.











Import pan_commonProps.

Import Qza01 Qz150d Qzd71 Qz45e.

Import Qza12 Qzd78 Qz1448 Qz819 Qz1a0.

Import Qzd81.

Import Qzd7b Qzb Qz1e3 Qz1e Qzf Qzd Qz1dd Qz1d0.

Import Qz84d Qzd7b.









Import Qzd81 Qzd7b Qz1a0 Qz819 Qza12 Qzb.

Import Qzd78.

Import Qz84d.



Import Qz15 Qz257 Qz1e2 Qz1d0 Qza12.


Import Qz84d.


Import Qza12.

Import Qzd81.





Import Qzd81.


Import Qz1e3 Qz2ef Qz1e2 Qz257.



Import Qz2c98.

Import Qz257.



Import Qz15af Qz819 Qz1a0.




Import Qz1d0.

Import Qz2ef.

Import Qz257 Qz15 Qzb Qza0 Qz1e Qz26 Qz1dd.

Import Qzf Qzd Qz1e2 Qz2c1 Qz1a0 Qz1e3 Qz1d0.


Import Qz1e Qz1a0.

Import Qz2c1.






Import Qz1d0 Qza0.






Import Qz1e3 Qz257.

Import Qz819.









Import Qz257.








Import Qz84d Qz819 Qza12 Qzd81 Qz1a0 Qzd7b.




Import Qz45e.








Import Qza12.

Import Qza12.


Import Qz1a0 Qz15 Qz1e3 Qz1dd Qz1d0 Qzb Qz1e Qzf Qzd Qz2ef Qz45f Qz26.


Import Qza12 Qz819.

Import Qza0.

Import Qz257.



Import Qz45e.


Import Qz15 Qz1d0 Qz1dd Qzf Qzd Qzb Qz2ef Qz1e2.

Import Qz1e Qz15.

Import Qz1e3.







Import Qzf Qzd Qz1d0 Qz1dd Qz1e3 Qz2ef Qz1e Qz15 Qz1e2 Qz1a0 Qzb.

Import Qz1e.


Import Qz15 Qz45e Qz26.





Import Qza12 Qz819 Qzb Qz2c1 Qz1a0 Qz1e Qz1d0 Qzf Qzd.

Import Qzd81 Qza0 Qzf Qz1d0 Qz1dd.

Import Qzd7b.

Import Qz30c Qz2ef Qz1e3 Qz1d0.

Import Qzf Qzd Qz1d0 Qz1e.

Import Qzf Qzd Qz257 Qz9af Qz1e Qz1dd Qz1d0 Qz1e3 Qz15 Qz84f Qz1a0.

Import Qz45f Qz26 Qza01 Qzd02 Qz1e Qz819 Qza12.

Import Qzb.

Import Qz2c1.


Import Qzb Qz1d0 Qz1dd.

Import Qz1e2.

Import Qzd Qz1e Qz2ef Qzf Qza0 Qz819.


Import Qz1e3 Qz15 Qz1a0.


Import Qzd81 Qz819 Qza12 Qzd78.



Import Qza12 Qz819 Qz1a0.

Import Qzd Qzb Qz1d0 Qz1e Qz15 Qz1dd Qz2ef.


Import Qzf Qzd Qz1d0 Qz1dd Qz1e Qz1e2 Qz2ef Qz1e3 Qza0 Qz1a0 Qz257 Qzb Qz26.




Import Qz15 Qz2c1 Qz819.








Import Qz1d0 Qz1e Qz15af Qz819 Qz1a0 Qzb Qz2ef Qz26 Qzf Qzd.

Import Qza0 Qz257 Qz30c Qz1e2.



Import Qz782 Qz1d0 Qz1dd Qzf Qz257.

Import Qzf Qzb.

Import Qzd.





Import Qz30c Qz15 Qz1e3 Qz1a0.

Import HostMemory.

Import Qz1a0 Qz1dd.


Import Qzd Qzf Qzb.

Import Qz2c1 Qz1e.





Import Qzf.

Import Qz1e2.


Import Qz45e.




Import Qz1e2.


Import Qz2ef Qz1e3.

Import Qzd81.








Import Qz819 Qza12.

Import Qz15af.

Import Qzd7b.




Import Qzd81 Qza12.




Import Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzd7b Qzd78 Qz84d Qza12 Qz819 Qza01 Qza0 Qzb Qz2ef.




Import Qzd.
























Import Qzd Qzf Qz1d0 Qz1dd Qz9af Qz9f8 Qz1a0 Qz15 Qz1e3 Qz1e Qzb.

Import Qz8a5 Qz257 Qz1e2.


Import Qz45e.

Import Qzd Qzf Qz1d0 Qz1dd Qz15 Qz1e Qz1e3 Qz1a0 Qzb.


Import Qz45e.

Import Qz257.






Import Qz9f8 Qz8a5.

Import Qz9f8.

Import Qz9f8.




Import Qz1e2.

Import Qz7ca.

Import Qz2c4 Qz26 Qz1a0 Qz45f.

Import Qz257 Qz1e3 Qz2ef.


Import Qzd Qzf Qz1d0 Qz1dd Qz15 Qz1e Qz1e3 Qz1a0 Qzb.


Import Qz1d0.



Import Qzf Qz1d0 Qz1dd Qz1e3 Qz30c.







Import Qz1dd Qz257.

Import Qz84d.



Import Qz1e2 Qz84f Qz2c4 Qz9af Qz9f8 Qz2ef.

Import Qz257.

Import Qz9f8 Qz30c Qz7ca Qz257 Qz1e Qz15 Qz1d0 Qz1dd Qzf Qzd Qz2ef Qz1e3 Qz26 Qz45f Qz1a0 Qz45e.

Import Qz9f8.



Import Qz257 Qz45f Qz26 Qz1e Qz9f8 Qz7ca Qz1dd Qz1d0 Qz1e3 Qzf Qz1a0 Qz15 Qz1e2.







Import Qz2ef Qz1e Qz84d Qz1d0 Qz1dd Qz1e3 Qzb Qzf Qzd Qz1a0 Qz819 Qz1e2.


Import Qzf Qzb Qz1d0 Qzd.



Import Qza0 Qz1e3 Qz1d0 Qz1e Qz15 Qz1dd Qz2ef Qz1a0 Qzb Qzf Qzd Qz1e2 Qz257.






Import Qz1d0 Qz1e3 Qz257 Qz1e2.


Import Classical_Prop FunctionalExtensionality PropExtensionality.


Import Qz1e2.



Import Qz1a0 Qz1d0 Qz1e3.














Import Qz1a0 Qz1d0.

Import Qza12.


Import Qza0.


Import Qz15 Qzd Qzf Qz1d0 Qz1dd Qz1e3 Qz1e Qzb.


Import Qza0 Qzb Qz2ef Qz1a0.
Import Parameters.




Import Qz1d0.



Import Qz2ef Qza0.







Import Qzd81.

Import Qzd7b Qz15 Qza0 Qz2ef.

Import Qz257.






Import Qzb Qz1e Qz1d0 Qza0 Qzf Qz1a0.


Import Qz1e Qz1dd Qzd Qzf Qzb.

Import Qz1d0 Qz15 Qz1e3 Qza0.

Import Qz1e2 Qz2c1.




Import Qz1a0.








Import Qz257 Qz1e2 Qz2c1.




Import list rich_list.

Import Qz1d0 Qzf Qzd Qzb.







Import Qz45e.

Import Qzd.

Import Qz1e3 Qz1e2.


Import Qzb.

Import Qzd Qzf Qz1d0 Qz45e Qz15 Qz1e3 Qz1e.

Import Qz45f.

Import Qz7ca.


Import Qz2c1 Qzd Qzb Qz1e Qz2ef Qza0 Qz1dd Qz1d0 Qz1e3 Qz1a0 Qz1e2.
Import Qzf.








Import FunctionalExtensionality PropExtensionality.


Import Qz45f.


Import Qz15 Qzd Qzf Qz1d0 Qz1dd Qz2ef Qz1e Qz26 Qz45f Qz7ca Qzb Qz2c4.





Import Qzcf9 Qzcf0.
Import Qzcfa Qzcfb Qza0.

Import Qzd02 Qza01.

Import Qzd69.


Import Qzf Qzd Qz1e3.

Import Qzf Qzd Qzb Qz2c1 Qz1e.

Import Qz1a0.

Import Qz2c1 Qz1d0 Qzb.

Import Qz1e2 Qz15 Qz1d0 Qz1dd Qz2ef.


Import Qza01 Qzd02.



Import Qzd71 Qzd69 Qzd78.



Import Qzd02 Qz9af Qz257 Qz15 Qz1dd Qz1d0 Qz1e Qzd Qzf Qz1e3 Qza01 Qz84f Qz45f Qz26 Qzd81.

Import Qz84d Qza01.

Import Qzd Qz257 Qz9af Qz1e Qz1dd Qz1d0 Qz1e3 Qzf Qz15 Qz84f Qz1a0 Qz1e2.

Import Qzd81.




Import Qz2c98.

Import Qz2c98.


Import Qzd7b Qza12 Qz1a0 Qzb Qza0.


Import Qz2c98.




Import Qz2d03 Qz2d02.


Import Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzd7b Qzd78 Qz84d Qza12 Qz819 Qza01 Qza0 Qzb Qz2ef.

Import Qz45f Qzd.

Import Qz30c.

Import Qz1e2.

Import Qz17f3.

Import Qz1755 Qz1864.



Import Qz12f2 Qz2c1.



Import Qz1862 Qz150d.

Import Qz257 Qz9af Qz1755.

Import Qzd02.

Import Qzcfb Qzcf0 Qz1865.









Import Qzd02.


Import Qz15 Qz1d0 Qzf Qzd Qzb Qz1e Qz2ef Qz1e3 Qz45f Qz26 Qz1dd Qz7ca Qz30c Qz1e2 Qzcfb Qz208 Qz150d Qz1a0.

Import Qza0.

Import Qz1755 Qz2c1.

Import Qz150d Qz1e2 Qz15 Qzf Qzd Qz1d0 Qz1dd Qz1e Qz2ef Qz1e3 Qz7ca Qz1a0 Qz2c1.







Import Qz150d Qz45e Qz1a0 Qz15 Qz1d0 Qz1e3 Qz30c Qz7ca Qzb Qzf Qzd Qz1e Qz26 Qz1dd Qz2ef.








Import Qz1755 Qz150d Qzd71.

Import Qzd Qzf Qz1d0 Qz208 Qz2ef Qz1e Qz7ca Qz1e2 Qz1e3 Qz15.

Import Qz30c Qz257.



Import Qz1e2.


Import Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz1e2.

Import Qz208.

Import Qz1e3 Qza0 Qz30c.

Import Qz7ca Qz1865 Qz1755 Qz150d.

Import Qz2791 Qz19ba.



Import Qz19ba Qz208 Qz19a3.




Import Qz1865.

Import Qz19ba Qz1865 Qz19a3 Qz208 Qz150d.

Import Qz257 Qz9af.



Import Qz1e2 Qz150d Qz2c1 Qz7ca.





Import Qz19ba Qz19a3 Qz208.

Import Qz19bf Qz1862.



Import Qz2d7a.

Import Qz19c0.




Import Qz150d Qzd71 Qz15 Qzcf9 Qzcf0 Qzcfb Qzd02 Qz9af Qz257 Qz1e Qz26 Qz1dd Qz1d0 Qzf Qzd Qz2ef Qza0 Qz1e3 Qzb Qz45f Qz7ca Qz45e Qza01.

Import Qz114a.



Import Qz257 Qz10f8 Qz208 Qz15 Qz1e Qzf Qzd Qz1d0 Qz30c Qz7ca Qz2ef Qz1e3.

Import Qzcf9 Qzcfb Qzcfa Qz1dd.

Import Qz2c1.

Import Qzcf0.

Import Qz114a Qz10f8.

Import Qz2791.

Import Qzcf9 Qz2791.
Import Qz2d88 Qz2d89 Qz19bf.


Import Qz114a Qz30c Qz17fa.


Import Qz150d Qz1862.


Import Qz1865 Qza12 Qz84d.
Import Qzcf9 Qzcfa Qza0.

Import Qzcfb Qz30c Qz7ca.


Import Qz150d Qzd71.
Import Qz1862 Qz1864 Qz19bc Qz2d8a Qz17fa.





Import Qz19c3.


Import Qz19bc Qz2d8a Qz17fa.


Import Qzd02 Qza01.


Import Qz2d7a.

Import Qz19c3.

Import Qz19c0 Qz19bc Qz19ba.

Import Qz19ba Qz19c3 Qz19c0 Qz1864 Qz1d0 Qz1dd Qz15 Qzb Qzf Qzd Qz1e Qz2ef Qz1e3 Qz26 Qz45f Qz17f3 Qza01 Qz819 Qz1a0 Qz1e2 Qz7ca Qz45e Qzd9f Qz208 Qzd02.

Import Qz30c Qz19a3.

Import Qza12.
Import List.

Import Qz19ba Qz150d Qz819 Qza12 Qz1a0 Qz1d0 Qz1dd Qz15 Qz1e Qz2ef Qz1e3 Qz7ca Qz1e2 Qz208 Qza0 Qz1755.

Import Qz19bc Qzcf9 Qzcf0 Qz1865 Qza01 Qz17fa Qzf Qzd.

Import Qz10f8 Qz17fa Qz114a Qz15 Qz30c.

Import Qza12 Qzd7b Qzd78 Qz84d Qza01 Qzb Qza0 Qzf Qzd Qz1d0 Qz1dd Qz1e Qz15 Qz1a0 Qz819.

Import Qz2c1.

Import Qzd78 Qzd7b Qza12 Qzd81 Qz84d Qz1a0 Qz819 Qzd69 Qzd71 Qzd Qzb Qz1d0 Qz1e Qz26 Qz2ef.

Import Qzd78 Qza12 Qza01 Qzd81 Qz819.

Import Qzd81.

Import Qz19c0 Qz1865.



Import Qz15 Qz1d0 Qz1e3 Qzb Qz1e2 Qz17f3 Qz45e Qz30c Qz7ca Qz1e Qzf Qzd Qz45f Qz26 Qz2ef Qz1a0.


Import Qz30c Qz19a3 Qz208.

Import Qz1dd.



Import Qz2de8 Qzd02.

Import Qz19bf Qz45f Qz26.


Import Qz257 Qz30c.



Import Qz9af Qz257 Qz1e3 Qzd02.

Import Qz19c0 Qz19c3.

Import Qz2c1 Qz2208 Qz257 Qz45f Qz222d Qz19c3 Qz45e Qz26 Qz30c Qz9af Qz1e Qz2ef Qz7ca Qz1d0 Qz10f8 Qz1e3 Qz15 Qz84f Qz1a0 Qz1e2.

Import Qz19bf.

Import Qz208.

Import Qz2de9.

Import Qzf Qzd Qz1d0 Qz1e Qz15 Qz2ef Qz1e3 Qz10f8 Qz208.

Import Qz114a Qzcf9 Qzcf0 Qz19ba Qz1865 Qz1755 Qz17fa Qz150d Qz30c Qz7ca Qza0 Qz1e3 Qz1dd Qz1a0 Qz2c1.




Import Qz2ef Qz1e2.







Import Qz84f.


Import Qz2ef.


Import Qzd Qzf Qz1d0 Qz1dd Qz45e Qz1a0 Qz15 Qz1e3 Qz1e Qzb.

Import Qz257.


Import Qz1e2.

Import Qz2ef.


Import Qz9af Qz84f Qz257 Qz1dd.

Import Qz2c1 Qzd Qz1e Qz2ef Qz1dd Qz1d0 Qza0 Qzf Qz1a0 Qz1e2.


Import Qz9af Qz1e3 Qz257.





Import Qz19c0.

Import Qz87e Qz1e2.

Import Qz1a0 Qz208 Qz2ef Qzb.



Import Qz10f8 Qz257.


Import Qz208.

Import Qz2c1.

Import Qz208 Qz30c.


Import Qz87e.


Import Qzf Qzd Qz1dd Qz1d0 Qz15 Qz9af.



Import Qz7ca Qz1e Qz2ef Qz30c Qzb Qz1a0.

Import Qz257.

Import Qz1e3 Qz2c1.


Import Qz10f8.

Import Qzf Qzd Qz1d0 Qz1dd Qz15 Qz1e Qz1e2 Qz87e.

Import Qz2c1 Qz208 Qz1e3 Qzb Qz26 Qz45f Qz45e Qzd Qzf.

Import Qz2c1.


Import Qzd Qzf Qz1a0 Qz2c1 Qz1e.


Import Qz1d0 Qz257 Qz1e2.

Import Qz8a5 Qz15 Qz1e2.

Import Qz9f8 Qz1dd.

Import Qz9af Qz1e3 Qz1d0 Qz1dd Qz15 Qzd Qzf Qzb.


Import Qz45e Qz1a0 Qz26.

Import Qzd02 Qz257 Qz84f Qz9f8 Qz8a5 Qz9af.

Import Qz2dea Qz2de9 Qz2208 Qz222d.

Import Qz2df0.

Import Qzd78 Qzd71 Qzd81 Qzcf9 Qzcfb Qzcfa Qz87e Qz7ca Qz819.















Import Qzd81.


Import Qzd81.

Import Qzd81.






Import Qz1e2 Qz17fa Qza0.

Import Qzcfb Qzcf9 Qzcf0 Qz2c4 Qzb Qz2c1 Qza0 Qz7ca Qz26 Qz2ef Qz1e3 Qz15 Qz1e Qzf Qzd Qz1dd Qz1d0.

Import Qz150d Qz45f.

Import Qz15af.




Import Qzd9f.


Import Qz19c0 Qz1865 Qza12.

Import Qz1d0.


Import Qz19ba.

Import Qzcf9 Qzcfb.
Import Qz2df1.

Import Qzcfb.
Import Qzcf9 Qz30c Qzcf0.
Import Qz1f70.


Import Qz2df3.

Import Qz9f8.


Import Qz1448.

Import Qzd78.

Import Qz819.
Import Qz2df4 Qz2df5 Qz2df3.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

(* The gap entry read table at a guarded state: the account index table of the guard catalog, apart from the environment gap. *)
Lemma guard_entry_read_table_gap(first:state 64 HostMemory.HostMemory)bo arr pl rows n bs ws(s:state 64 HostMemory.HostMemory):
guarded_transaction_state first bo arr pl rows n bs ws s ->block_environment_rows s bs bo ->
88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+24<=w2n bo ->
forall owner,heap_ptr_at s owner ->entry_system_read_table_gap s owner bo(block_key_address bs)(w2n bo-w2n(block_key_address bs)).
Proof.
intros(Ms & [O C] & Ptr & RowsR) Env K88 KBo owner H.
destruct(C ws eq_refl)as((BsG & _) & _ & Ix & _).
destruct Ix as(h & log & buf & items & r & Hh & _ & _ & _ & _ & _ & Bl & Gr & ND & Bounds & _).
unfold heap_ptr_at in H,Hh;rewrite H in Hh;injection Hh as <-.
pose proof(Env owner items Bl(fun q In=>proj1(proj1 Gr q In)))as Apart.
destruct(row_binding_member s bs _ _ account_index_table Bl ltac:(apply List.in_or_app;right;left;reflexivity))as(pre & r0 & post & -> & Slot & Width & Stride).
assert(In0:List.In r0(pre++r0::post))by(apply List.in_or_app;right;left;reflexivity).
destruct(proj1(seed_runtime_group _ _ _ _ Gr)r0 In0)as(Ready & Sep).
assert(OwnBs:buffer_block_regions bs pl rows n log bo arr buf bs 80)by(unfold buffer_block_regions,withdrawal_block_regions;tauto).
assert(OwnBo:buffer_block_regions bs pl rows n log bo arr buf bo 72)
by(unfold buffer_block_regions,withdrawal_block_regions,journal_output_regions,request_output_regions;tauto).
destruct(Bounds _ _ OwnBs)as(Lo & _ & Hi);destruct(Bounds _ _ OwnBo)as(BLo & _ & _).
exists bs,r0;split;[exact BsG|split;[exact Slot|split;[exact Lo|split;[exact Hi|split;[exact BLo|split;[exact Ready|split;[exact Stride|split]]]]]]].
- exact(proj1(apart_as_segments _ _)Sep bo 72 OwnBo).
- split;[exact K88|split;[lia|split;[lia|]]].
exact(proj1(apart_as_segments _ r0)(Apart r0 In0)_ _(conj eq_refl eq_refl)).
Qed.

(* The x floors on every state reached in a system body entered below exec_call. *)
Lemma located_floors(before sys:state 64 HostMemory.HostMemory)(x:word 64):
panSem.code before=guest_table ->reached exec_call before body sys ->environment_located before x ->
w2n sponge_frontier<=w2n x /\
(forall q u nib,reached body sys q u ->FLOOKUP(globals u)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n x) /\
(forall q u buf,reached body sys q u ->FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n x).
Proof.
intros CodeB Rs(Sp & _ & Nib & Sk & _).
pose proof location_keys_checked as(CSk & CJ & CBs & CNib & CWs).
split;[exact Sp|split].
- intros q u nib Ru Hn;pose proof(reached_trans _ _ _ _ _ _ Rs Ru)as Rq.
rewrite(proj2(reached_keeps_key _ _ CNib _ _ _ _ CodeB(eq_refl:keeps_key nibble_key after_mpt_calls exec_call=true)Rq))in Hn.
exact(Nib nib Hn).
- intros q u buf Ru Hb;pose proof(reached_trans _ _ _ _ _ _ Rs Ru)as Rq.
change(FLOOKUP(globals u)sk_key=Some(ValWord buf))in Hb.
rewrite(proj2(reached_keeps_key _ _ CSk _ _ _ _ CodeB(eq_refl:keeps_key sk_key after_init_name exec_call=true)Rq))in Hb.
pose proof(Sk buf Hb);lia.
Qed.

(* The writer facts of one system body run, without the prefix decomposition (now proved). *)





(* A completed system call preserves the joint invariant, given the writers of its body run. *)



(* bb60: the x prefix decomposition proved inside the call step. *)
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
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import extra.
Import asm.
Import SourceSemantics Parameters.
Import Qz7ca Qz96 Qzf Qzd Qz1d0 Qz1dd Qz257 Qzb Qz15 Qz1e Qz26 Qz12c Qzcf0 Qza0 Qza01 Qzff3 Qz9cb Qz19ba Qz17fa Qz2c4 Qz15af Qzd9f Qz19c0 Qz19c5 Qz2a32 Qz2a15.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2ac3.
Theorem joined_body_adapter input ctxt s0 k b sys fin rv(first:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws(x:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start beacon_call_site b ->has_word b(strlit "pl")pl ->
reached Qz15.entry_call start body sys ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
88<=w2n bo ->w2n(block_key_address bs)<=w2n bo ->w2n bo<=w2n arr+128 ->w2n x+8<=w2n bo ->w2n ws+8<=w2n bs ->
guarded_transaction_state first bo arr pl rows n bs ws sys ->block_environment_rows sys bs bo ->memory sys x=memory first x ->
(* catalog writers *)
w2n(block_key_address bs)+52<=w2n x ->
(forall s t child,reached body sys prepared s ->active_child s child ->
evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->
forall a,system_early_catalog_cells pl bo a ->memory t a=memory s a) ->
joined_incorporation sys fin rv bs pl rows n bo arr ws ->
(* the external tail callbacks for bo+24 and x, and the x prefix keep *)
pm_callbacks start sys lower(bo+n2w 24)%w ->pm_callbacks start sys lower x ->
(exists ready last,reached body sys system_ext_tail ready /\evaluate(system_ext_tail,ready)=(Some(panSem.Return rv),last) /\
state_frame fin=state_frame last /\clock fin=clock last /\
memory ready(bo+n2w 24)%w=memory sys(bo+n2w 24)%w /\memory ready x=memory sys x) ->
guarded_transaction_state first bo arr pl rows n bs ws fin /\block_environment_rows fin bs bo /\memory fin x=memory first x.
Proof.
intros D start Pr Sv Rb Pl Sys Run Tfin BoLo KeyBo BoTop XBo WsBs G Gap W XKey Keep Inc CB24 CBx(ready & last & R & Tail & Frame & Clock & Prefix & PreX).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz26.declaration_domain guestAst _ s0 D)).
pose proof G as(Ms & [O C] & Ptr & Rows).
destruct(joined_system_return input ctxt s0 k b sys fin rv lower bs pl rows n bo arr ws D Rb Pl Sys Run Tfin Pr Sv WsBs Keep Inc(C ws eq_refl))
as(Cz & Count & RowsF0 & IKeep).
pose proof(local_callbacks_of start sys lower _ (path_code _ _ (proj1 M) _ _ Sys) CB24(fun u v Ru Ev=>proj1(IKeep u v Ru Ev) 24 ltac:(lia)))as L24.
pose proof(local_callbacks_of start sys lower _ (path_code _ _ (proj1 M) _ _ Sys) CBx(fun u v Ru Ev=>proj2(IKeep u v Ru Ev)x XKey XBo))as Lx.
assert(Bo:FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo)).
{ destruct O as(h0 & key0 & owner0 & tab0 & _ & _ & _ & _ & (N & _) & _);exact N. }
assert(BoArr88:w2n bo+88<=w2n arr)by(destruct O as(h1 & buf1 & bs1 & tab1 & _ & _ & _ & BA & _);exact BA).
pose proof(path_code _ _(proj1 M)_ _ Sys)as Code.
assert(Name:FLOOKUP(globals ready)(strlit "bo")=Some(ValWord bo))
by(rewrite(proj2(reached_keeps_key _ _(proj1 block_output_name_checked)_ _ _ _ Code(eq_refl:keeps_key(strlit "bo")outside_block_callers body=true)R));exact Bo).
assert(Tl:lower<=clock last)by lia.
pose proof(ext_tail_word_local input ctxt s0 k sys ready last lower bo(bo+n2w 24)%w rv D Pr Sv Sys R Tail Tl Name
ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt arr);change(dimword 64)with 18446744073709551616 in *;lia);lia)L24)as K24.
pose proof(ext_tail_word_local input ctxt s0 k sys ready last lower bo x rv D Pr Sv Sys R Tail Tl Name ltac:(lia)Lx)as Kx.
assert(F24:memory fin(bo+n2w 24)%w=memory sys(bo+n2w 24)%w).
{ change(memory(state_frame fin)(bo+n2w 24)%w=memory sys(bo+n2w 24)%w);rewrite Frame;change(memory last(bo+n2w 24)%w=memory sys(bo+n2w 24)%w).
rewrite K24;exact Prefix. }
assert(Fx:memory fin x=memory sys x).
{ change(memory(state_frame fin)x=memory sys x);rewrite Frame;change(memory last x=memory sys x).
rewrite Kx;exact PreX. }
destruct(system_rows_from_base_frame sys fin bs bo arr KeyBo BoTop (fun _=>RowsF0) Gap Rows)as(GapF & RowsF).
split;[|split;[exact GapF|rewrite Fx;exact W]].
split;[exact(mapped_preserved _ _ _ _ Run Ms)|split;[split|split]].
- exact(catalog_request_output_value fin bo arr pl rows n bs ws _ Cz(eq_trans Count(request_output_count_value sys bo arr _ O))).
- intros c ->;exact Cz.
- unfold gas_cell;rewrite F24;exact Ptr.
- exact RowsF.
Qed.
End Qz2df7.

Module Qz2df8.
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
Import Qzd Qz257 Qzb Qz150d Qz45e Qz30c Qz1e Qz2ef Qz1d0 Qz1e3 Qzf Qz819 Qz1e2 Qz1755.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.

Import Qz15 Qz7ca Qz257 Qz1d0 Qz1dd Qzd Qzf Qz26 Qz45f Qz1e Qz2c4 Qzd9f Qz1e3 Qza0 Qz782 Qz1e2 Qz2ef Qz30c Qzb Qz1ee8 Qz1b41 Qz45e Qza01 Qz84f Qz2008 Qz1f62 Qz2c1 Qz1b7f Qz87e Qz2015 Qz2016 Qz1fe7 Qz1fe0 Qz783 Qz139 Qz11c Qz11d Qz0 Qz1308 Qz12f2 Qzcf0 Qz208 Qzcf9 Qz9af Qzd02 Qz819 Qzcfb Qzcfa Qz208a Qz209e Qz209a Qz2099 Qz2098 Qz150d Qz2c8e Qz15af Qz2c98 Qz2d03 Qz2d02 Qz1755 Qz1864 Qz1862 Qz2791 Qz19ba Qz19a3 Qz19bf Qz2d7a Qz19c0 Qz114a Qz10f8 Qz188e Qz2d88 Qz2d89 Qz17fa Qz19bc Qz2d8a Qz19c3 Qz2de8 Qz2de9 Qz2dea Qz2208 Qz222d Qz2df0 Qz2df1 Qz1f70 Qz2df3 Qz2df4 Qz2df5 Qz2df6 Qz2a32.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2ac3 Qz2df7.
Definition body_writers62(start:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws(x:word 64)(sys fin:state 64 HostMemory.HostMemory)(rv:panSem.v 64):Prop:=
(forall s t child,reached body sys prepared s ->active_child s child ->
evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->
forall a,system_early_catalog_cells pl bo a ->memory t a=memory s a) /\
joined_incorporation sys fin rv bs pl rows n bo arr ws /\
pm_callbacks start sys lower(bo+n2w 24)%w /\
pm_callbacks start sys lower x.
Definition call_writers5(start:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws(x:word 64)(first u:state 64 HostMemory.HostMemory)args:Prop:=
forall ls rv z,let sys:=set_locals ls(dec_clock u) in
system_call_entry args u sys ->reached Qz15.entry_call start body sys ->
guarded_transaction_state first bo arr pl rows n bs ws sys ->block_environment_rows sys bs bo ->memory sys x=memory first x ->
evaluate(body,sys)=(Some(panSem.Return rv),z) ->lower<=clock z ->
body_writers62 start lower bo arr pl rows n bs ws x sys z rv.

(* A completed system call preserves the joint invariant, given the writers of its body run. *)
Theorem system_call_step5 input ctxt s0 k b(u v first:state 64 HostMemory.HostMemory)args lower bo arr pl rows n bs ws(x:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start beacon_call_site b ->has_word b(strlit "pl")pl ->
88<=w2n bo ->w2n(block_key_address bs)<=w2n bo ->w2n bo<=w2n arr+128 ->w2n x+8<=w2n bo ->w2n ws+8<=w2n bs ->
reached Qz15.entry_call start(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)u ->panSem.code u=guest_table ->
evaluate(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args,u)=(None,v) ->lower<=clock v ->
call_writers5 start lower bo arr pl rows n bs ws x first u args ->
forall before:state 64 HostMemory.HostMemory,panSem.code before=guest_table ->
reached exec_call before(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)u ->environment_located before x ->
88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+24<=w2n bo ->w2n(block_key_address bs)+52<=w2n x ->
guarded_transaction_state first bo arr pl rows n bs ws u /\block_environment_rows u bs bo /\memory u x=memory first x ->
guarded_transaction_state first bo arr pl rows n bs ws v /\block_environment_rows v bs bo /\memory v x=memory first x.
Proof.
intros D start U P Rb Pl BoLo KeyBo BoTop XBo WsBs Ru Code Run Tv CW before CodeB RuB Loc K88 KBo KX(G & Gap & Wx).
destruct(open_system_call2 u v args Code Run)as(ls & rv & z & Body & -> & Rs & Ent).
assert(Tz:lower<=clock z)by exact Tv.
assert(E1:state_frame(set_locals ls(dec_clock u))=state_frame u)by reflexivity.
pose proof(guarded_transaction_frame first bo arr pl rows n bs ws u _ E1 G)as Gs.
assert(Gaps:block_environment_rows(set_locals ls(dec_clock u))bs bo)by(change(block_environment_rows(state_frame(set_locals ls(dec_clock u)))bs bo);rewrite E1;exact Gap).
assert(Ws:memory(set_locals ls(dec_clock u))x=memory first x)by(change(memory(state_frame(set_locals ls(dec_clock u)))x=memory first x);rewrite E1;exact Wx).
destruct(CW ls rv z Ent(reached_trans _ _ _ _ _ _ Ru Rs)Gs Gaps Ws Body Tz)as(Keep & Inc & CB24 & CBx).
destruct(located_floors before _ x CodeB(reached_trans _ _ _ _ _ _ RuB Rs)Loc)as(XSp & XNib & XBuf).
assert(Bo:FLOOKUP(globals(set_locals ls(dec_clock u)))(strlit "bo")=Some(ValWord bo)).
{ pose proof Gs as(_ & [O _] & _);destruct O as(h0 & key0 & owner0 & tab0 & _ & _ & _ & _ & (N & _) & _);exact N. }
pose proof(entry_table_system_ownership_gap _ lower bo _ _(guard_entry_read_table_gap first bo arr pl rows n bs ws _ Gs Gaps K88 ltac:(lia)))as Own.
assert(XGap:contained_word(block_key_address bs)(w2n bo-w2n(block_key_address bs))x)by(unfold contained_word;lia).
pose proof(system_code_from_block_read_x input ctxt s0 k _ z lower bo 24 rv _ _ x D(reached_trans _ _ _ _ _ _ Ru Rs)U P Tz Body Bo ltac:(lia)
Own XGap ltac:(lia) XBo XSp XNib XBuf)as Dec.
destruct(joined_body_adapter input ctxt s0 k b(set_locals ls(dec_clock u))z rv first lower bo arr pl rows n bs ws x D U P Rb Pl
(reached_trans _ _ _ _ _ _ Ru Rs)Body Tz BoLo KeyBo BoTop XBo WsBs Gs Gaps Ws KX Keep Inc CB24 CBx Dec)as(Gz & Gapz & Wz).
assert(E2:state_frame(set_locals(locals u)z)=state_frame z)by reflexivity.
split;[exact(guarded_transaction_frame first bo arr pl rows n bs ws z _ E2 Gz)|split].
- change(block_environment_rows(state_frame(set_locals(locals u)z))bs bo);rewrite E2;exact Gapz.
- change(memory(state_frame(set_locals(locals u)z))x=memory first x);rewrite E2;exact Wz.
Qed.

(* bb62: one concrete incorporation recovers the catalog, both words and both row invariants. *)
Definition timed_package_for62(eligible:word 64->Prop)(start:state 64 HostMemory.HostMemory)(lower:N):=
forall b bo arr pl rows n bs ws,reached Qz15.entry_call start beacon_call_site b ->lower<=clock b ->has_word b(strlit "pl")pl ->
prior_withdrawal_catalog b bo arr pl rows n bs ws ->w2n ws+8<=w2n bs ->eligible ws ->
let guard:=guarded_transaction_state b bo arr pl rows n bs ws in
let inv:=transaction_request_invariant bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory) in
(forall be,FLOOKUP(globals b)(strlit "be")=Some(ValWord be) ->
call_writers5 start lower bo arr pl rows n bs ws(be+n2w 32)%w b b beacon_args /\
forall h hargs,reached first_system_site b history_call_site h ->
history_call=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")hargs ->
call_writers5 start lower bo arr pl rows n bs ws(be+n2w 32)%w b h hargs) /\
(forall u v rv,reached Qz15.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->guard u ->
block_environment_rows u bs bo ->(guard v /\block_environment_rows v bs bo) /\
forall be,FLOOKUP(globals u)(strlit "be")=Some(ValWord be) ->memory v(be+n2w 32)%w=memory u(be+n2w 32)%w) /\
(forall iter,lower<=clock iter ->reached Qz15.entry_call start tx_iteration iter ->iteration_input_bounded iter /\iteration_descriptor_ceiling iter).



Theorem package_for62 input ctxt s0 k lower (eligible:word 64->Prop):
(forall cell,w2n sponge_frontier<=w2n cell ->eligible cell) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
timed_package_for62 eligible start(lower+1) ->invocation_warming_package start(lower+1).
Proof.
intros Eligible D start U P Res sc Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
destruct(timed_beacon_system_at_invoke2 input ctxt s0 k sc(lower+1)D U P Site Time)
as(b & sys & bo & arr & pl & rows & n & bs & ws & Rb & Tb & Rsys & Tsys & Gsys & Msys & Ws & Pl & Sw & Low & Cat).
pose proof(reached_trans _ _ _ _ _ _ Rb Rsys)as Root.
pose proof(initialized_receipt_catalog_seed input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Receipt.
pose proof(first_encoded_descriptor_seed input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Seed.
destruct(beacon_initial_block_rows input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as(BsBase & Tables & KeyBo).
pose proof(first_receipt_vector_geometry input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Vectors.
destruct Vectors as(rcs0 & count0 & logs & logdata & stable & data & (_ & _ & _ & Fields) & _).
destruct(Fields 64(n2w 0)ltac:(right;right;right;right;right;left;reflexivity))as(_ & _ & Zero).
pose proof(beacon_block_receipt_rows input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Rows.
pose proof Receipt as(pub & rcs & count & _ & _ & _ & BsBo & BoR & RA & _).
pose proof Cat as(_ & _ & _ & hp & dir & parts & records & zones & keybuf & floor & _ & _ & _ & _ & _ & KeyEnd & _).
assert(BoLo:88<=w2n bo)by(change sourceBase with 2701131776 in BsBase;lia).
assert(BoArr:w2n bo<=w2n arr)by lia.
assert(Sponge:w2n sponge_frontier<=w2n bs)by lia.
assert(Gb:guarded_transaction_state b bo arr pl rows n bs ws b).
{ split;[exact(path_mapped _ _ _ _ M Rb)|split;[split|split]].
- exact(catalog_request_output_value b bo arr pl rows n bs ws _ Cat Zero).
- intros c ->;exact Cat.
- reflexivity.
- exact Rows. }
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low (Eligible ws Sw))as(SysJ & BodyGap & Spans).
destruct(invoke_site_origin start sc M Site)as(en & mid & Ren & Fresh & Path).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Te.
destruct(block_entry_word start b(lower+1)M B U P Rb Tb)as(before & Rbefore & ToB & BeB & Entry).
pose proof(path_clock_bound _ _ _ _ ToB)as Tbb.
destruct(environment_locations_cut input ctxt s0 k(lower+1)D U P before Rbefore ltac:(lia))as(be & hpE & Be & Hp & Room & Digit & Loc).
assert(BeAtB:FLOOKUP(globals b)(strlit "be")=Some(ValWord be))by(rewrite BeB;exact Be).
destruct(Entry(be+n2w 32)%w hpE Hp Room)as(Mfirst & BoB).
assert(Ehp:hpE=bo).
{ pose proof(proj1(proj1(proj2 Gb)))as(h0 & key0 & owner0 & tab0 & _ & _ & _ & _ & (N & _) & _).
rewrite BoB in N;injection N as E;exact E. }
subst hpE.
pose proof location_keys_checked as(CSk & CJ & CBs & CNib & CWs).
pose proof(proj2(reached_keeps_key _ _ CBs _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key(strlit "bs")after_init_name exec_call=true)ToB))as KBs.
pose proof Cat as((BsG0 & _) & _).
assert(XBs:w2n bs+72<=w2n(be+n2w 32)%w).
{ apply(proj2(proj2(proj2(proj2(proj2 Loc)))));rewrite<-KBs;exact BsG0. }
assert(Bs88:88<=w2n bs)by(change sourceBase with 2701131776 in BsBase;lia).
pose proof(proj1(proj2 Tables))as BeforeKey.
assert(KeyBound:w2n(block_key_address bs)+52<=w2n bo).
{ destruct(initialized_system_key_address input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0 & Bs0 & Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG & _) & (index & h & key & log & owner & tab & _ & Key & _ & _ & _ & KeyEnd2 & LogEnd & _) & _).
rewrite BsG in Bs0;injection Bs0 as <-;rewrite Sk in Key;injection Key as <-;lia. }
assert(KeyX:w2n(block_key_address bs)+52<=w2n(be+n2w 32)%w).
{ destruct(initialized_system_key_address input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0 & Bs0 & Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG & _) & _).
rewrite BsG in Bs0;injection Bs0 as <-.
rewrite(proj2(reached_keeps_key _ _ CSk _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key sk_key after_init_name exec_call=true)ToB))in Sk.
pose proof(proj1(proj2(proj2(proj2 Loc)))_ Sk);lia. }
assert(K88:88<=w2n(block_key_address bs))by lia.
assert(KBo24:w2n(block_key_address bs)+24<=w2n bo)by lia.
destruct beacon_call_shape as(Sb & Ab).
destruct history_call_is_system as(hargs & Ah).
assert(BeaconJ:forall bret,evaluate(beacon_call,b)=(None,bret) ->lower+1<=clock bret ->
(guarded_transaction_state b bo arr pl rows n bs ws b /\block_environment_rows b bs bo /\memory b(be+n2w 32)%w=memory b(be+n2w 32)%w) ->
guarded_transaction_state b bo arr pl rows n bs ws bret /\block_environment_rows bret bs bo /\memory bret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros bret Run0 T0 J0.
assert(CallAt:reached beacon_call_site b beacon_call b)by(rewrite Sb;eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite Ab in Run0,CallAt.
exact(system_call_step5 input ctxt s0 k b b bret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low
(reached_trans _ _ _ _ _ _ Rb CallAt)(path_code _ _(proj1 M)_ _ Rb)Run0 T0(proj1(SysJ be BeAtB))before(path_code _ _(proj1 M)_ _ Rbefore)(reached_trans _ _ _ _ _ _ ToB CallAt)Loc K88 KBo24 KeyX J0). }
assert(HistJ:forall h hret,reached first_system_site b history_call_site h ->evaluate(history_call,h)=(None,hret) ->lower+1<=clock hret ->
(guarded_transaction_state b bo arr pl rows n bs ws h /\block_environment_rows h bs bo /\memory h(be+n2w 32)%w=memory b(be+n2w 32)%w) ->
guarded_transaction_state b bo arr pl rows n bs ws hret /\block_environment_rows hret bs bo /\memory hret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros h hret Rh Run0 T0 J0.
assert(CallAt:reached history_call_site h history_call h).
{ change(reached(Seq history_call after_history)h history_call h);eapply reached_child;[apply reached_root|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rb Rh)CallAt)as Rs.
rewrite Ah in Run0,Rs.
exact(system_call_step5 input ctxt s0 k b h hret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low
Rs(path_code _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Rb Rh))Run0 T0(proj2(SysJ be BeAtB)h hargs Rh Ah)before(path_code _ _(proj1 M)_ _ Rbefore)ltac:(rewrite<-Ah;exact(reached_trans _ _ _ _ _ _ ToB(reached_trans _ _ _ _ _ _ Rh CallAt)))Loc K88 KBo24 KeyX J0). }
assert(JointAt:forall init,reached Qz15.entry_call start(Seq tx_loop tx_loop_tail)init ->lower+1<=clock init ->
guarded_transaction_state b bo arr pl rows n bs ws init /\block_environment_rows init bs bo /\memory init(be+n2w 32)%w=memory b(be+n2w 32)%w)
by(intros init R Ti;exact(joint_prefix_actual input ctxt s0 k b b init(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D M B U P BoLo ltac:(lia)Room XBs Rb eq_refl
(conj Gb(conj(initial_environment_rows b bs bo BsBase Tables)eq_refl))BeaconJ HistJ R Ti)).
assert(Init:forall init,reached Qz15.entry_call start(Seq tx_loop tx_loop_tail)init ->guarded_transaction_state b bo arr pl rows n bs ws init)
by(intros init R;exact(proj1(JointAt init R(transaction_loop_entry_cut start en init(lower+1)M Ren ltac:(lia) R)))).
assert(InitC:forall init,reached Qz15.entry_call start(Seq tx_loop tx_loop_tail)init ->
guarded_transaction_state b bo arr pl rows n bs ws init /\block_environment_rows init bs bo)
by(intros init R;pose proof(JointAt init R(transaction_loop_entry_cut start en init(lower+1)M Ren ltac:(lia) R))as(G0 & H0 & _);exact(conj G0 H0)).
assert(KW:kloop_word start(lower+1+1)).
{ intros b' init be' Rb' R Ti Beb.
pose proof(unique_beacon_call_state start b' b(proj1 M)Rb' Rb)as ->.
rewrite BeAtB in Beb;injection Beb as <-.
exact(proj2(proj2(JointAt init R ltac:(lia)))). }
assert(StateAt:forall x,reached Qz15.entry_call start tx_body x ->lower+1<=clock x ->
guarded_transaction_state b bo arr pl rows n bs ws x /\block_environment_rows x bs bo).
{ intros x Rx Tx.
exact(guarded_transaction_environment_rows start b x(lower+1)bo arr pl rows n bs ws M B U P InitC
(fun u v rv Ru Ev Tv C=>proj1(BodyGap u v rv Ru Ev Tv(proj1 C)(proj2 C)))Rx Tx). }
assert(Body:forall u v rv,reached Qz15.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower+1<=clock v ->guarded_transaction_state b bo arr pl rows n bs ws u ->guarded_transaction_state b bo arr pl rows n bs ws v).
{ intros u v rv Ru Ev Tv _;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu & Hu);exact(proj1(proj1(BodyGap u v rv Ru Ev Tv Gu Hu))). }
assert(RetAt:returning_environment_word start(lower+1+1)).
{ intros u v rv be2 Ru Ev Tv Hbe;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu & Hu);exact(proj2(BodyGap u v rv Ru Ev ltac:(lia) Gu Hu)be2 Hbe). }
assert(EnvRows:forall pre,reached Qz15.entry_call start tx_body pre ->lower+1+1<=clock pre ->
transaction_request_invariant bo arr pl rows n bs(fun c=>c=ws)pre ->block_environment_rows pre bs bo)
by(intros pre Rp Tp _;exact(proj2(StateAt pre Rp ltac:(lia)))).
pose proof(guarded_warm_k input ctxt s0 k b(lower+1)bs pl rows n bo arr ws D U P RetAt KW Init
(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia) Gu)(fun iter T0 R0=>proj1(Spans iter T0 R0))(path_mapped _ _ _ _ M Rb)
Seed Low Sponge Bs88 BeforeKey KeyBound BsBo BoArr KeyEnd EnvRows)as Warm.
destruct(guarded_invocation_site_closed input ctxt s0 k b b(lower+1)bs pl rows n bo arr ws D U P Rb Tb Pl(path_mapped _ _ _ _ M Rb)Cat Receipt Seed Low
BoLo BoArr Sponge BsBo KeyEnd Init Body Spans Warm sc Site Time)as(Wc & JB & Lk).
split;[|exact Lk].
exists bo,arr,pl,rows,n,bs,ws,bo;split;[exact Wc|split;[lia|exact JB]].
Qed.
End Qz2df8.

Module Qz2df9.
Import Qz2a33.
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
Import Qzd Qz257 Qzb Qz150d Qz45e Qz30c Qz1e Qz2ef Qz1d0 Qz1e3 Qzf Qz819 Qz1e2 Qz1755.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.

Import Qz15 Qz7ca Qz257 Qz1d0 Qz1dd Qzd Qzf Qz26 Qz45f Qz1e Qz2c4 Qzd9f Qz1e3 Qza0 Qz782 Qz1e2 Qz2ef Qz30c Qzb Qz1ee8 Qz1b41 Qz45e Qza01 Qz84f Qz2008 Qz1f62 Qz2c1 Qz1b7f Qz87e Qz2015 Qz2016 Qz1fe7 Qz1fe0 Qz783 Qz139 Qz11c Qz11d Qz0 Qz1308 Qz12f2 Qzcf0 Qz208 Qzcf9 Qz9af Qzd02 Qz819 Qzcfb Qzcfa Qz208a Qz209e Qz209a Qz2099 Qz2098 Qz150d Qz2c8e Qz15af Qz2c98 Qz2d03 Qz2d02 Qz1755 Qz1864 Qz1862 Qz2791 Qz19ba Qz19a3 Qz19bf Qz2d7a Qz19c0 Qz114a Qz10f8 Qz188e Qz2d88 Qz2d89 Qz17fa Qz19bc Qz2d8a Qz19c3 Qz2de8 Qz2de9 Qz2dea Qz2208 Qz222d Qz2df0 Qz2df1 Qz1f70 Qz2df3 Qz2df4 Qz2df5 Qz2df6 Qz2a32.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2ac3 Qz2df7.
Import Qz2df8 Qz2c85.
Definition timed_package_residuals64(start:state 64 HostMemory.HostMemory)(lower:N):=
forall b bo arr pl rows n bs ws,reached Qz15.entry_call start beacon_call_site b ->lower<=clock b ->has_word b(strlit "pl")pl ->
prior_withdrawal_catalog b bo arr pl rows n bs ws ->w2n ws+8<=w2n bs ->w2n sponge_frontier<=w2n ws ->
let guard:=guarded_transaction_state b bo arr pl rows n bs ws in
let inv:=transaction_request_invariant bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory) in
(forall be,FLOOKUP(globals b)(strlit "be")=Some(ValWord be) ->
forall h hargs,reached first_system_site b history_call_site h ->
history_call=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")hargs ->
call_writers5 start lower bo arr pl rows n bs ws(be+n2w 32)%w b h hargs) /\
(forall u v rv,reached Qz15.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->guard u ->
block_environment_rows u bs bo ->(guard v /\block_environment_rows v bs bo) /\
forall be,FLOOKUP(globals u)(strlit "be")=Some(ValWord be) ->memory v(be+n2w 32)%w=memory u(be+n2w 32)%w) /\
(forall iter,lower<=clock iter ->reached Qz15.entry_call start tx_iteration iter ->iteration_input_bounded iter /\iteration_descriptor_ceiling iter).

Import Qz222e Qz2c78.
Theorem package_of_residuals64 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
timed_package_residuals64 start(lower+1) ->invocation_warming_package start(lower+1).
Proof.
intros D start U P Res.
refine(package_for62 input ctxt s0 k lower (fun ws=>w2n sponge_frontier<=w2n ws)
(fun _ H=>H) D U P _).
intros b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw.
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(SysJ & Rest).
split;[|exact Rest].
intros be E;split;[|exact(SysJ be E)].
intros ls rv z sys Entry Root Guard Rows Word Run Cut.
pose proof(beacon_env_room input ctxt s0 k b (lower+1) bo arr pl rows n bs ws be D U P Rb Tb Cat E)as Room.
pose proof(beacon_env_band beacon_args sys input ctxt s0 k b (lower+1) bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)as Band.
exact(beacon_join_from_storage input ctxt s0 k b sys z (lower+1) bs pl rows n bo arr ws (be+n2w 32)%w rv
D Rb Pl Entry Root U P Cut Run Cat Sw Low Band Room
(fun j=>beacon_journal_band beacon_args sys j input ctxt s0 k b (lower+1) bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)).
Qed.
End Qz2df9.

Module Qz2dfa.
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
Import Qz2c1 Qz222e Qz2c85 Qz2c78 Qz2a33 Qzcf9 Qz2dea Qzcf0 Qz2208 Qz208 Qzd Qz257 Qzcfb Qz45f Qz2de9 Qz222d Qz19c3 Qz19bc Qz1864 Qz2d8a Qz45e Qz19bf Qz2dee Qz2def Qz26 Qz30c Qz17fa Qzcfa Qz9af Qzd02 Qz2791 Qz2df0 Qz1e Qz2df1 Qz19ba Qz2ef Qz7ca Qz1dd Qz1d0 Qz10f8 Qz1862 Qz1db Qz1e3 Qzf Qz15 Qza01 Qz84f Qz2de8 Qz2df8 Qz2df9 Qz19c0 Qz1e2 Qz188e Qz1755 Qz114a.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Definition invocation_sender_alignment(start:state 64 HostMemory.HostMemory)lower:=
forall sc,reached Qz15.entry_call start invoke_message sc ->lower<=clock sc ->sender_at_invocation start sc lower.
Theorem sender_for62 input ctxt s0 k lower (eligible:word 64->Prop):
(forall cell,w2n sponge_frontier<=w2n cell ->eligible cell) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
timed_package_for62 eligible start(lower+1) ->invocation_sender_alignment start(lower+1).
Proof.
intros Eligible D start U P Res sc Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
destruct(timed_beacon_system_at_invoke2 input ctxt s0 k sc(lower+1)D U P Site Time)
as(b & sys & bo & arr & pl & rows & n & bs & ws & Rb & Tb & Rsys & Tsys & Gsys & Msys & Ws & Pl & Sw & Low & Cat).
pose proof(reached_trans _ _ _ _ _ _ Rb Rsys)as Root.
pose proof(initialized_receipt_catalog_seed input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Receipt.
pose proof(first_encoded_descriptor_seed input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Seed.
destruct(beacon_initial_block_rows input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as(BsBase & Tables & KeyBo).
pose proof(first_receipt_vector_geometry input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Vectors.
destruct Vectors as(rcs0 & count0 & logs & logdata & stable & data & (_ & _ & _ & Fields) & _).
destruct(Fields 64(n2w 0)ltac:(right;right;right;right;right;left;reflexivity))as(_ & _ & Zero).
pose proof(beacon_block_receipt_rows input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Rows.
pose proof Receipt as(pub & rcs & count & _ & _ & _ & BsBo & BoR & RA & _).
pose proof Cat as(_ & _ & _ & hp & dir & parts & records & zones & keybuf & floor & _ & _ & _ & _ & _ & KeyEnd & _).
assert(BoLo:88<=w2n bo)by(change sourceBase with 2701131776 in BsBase;lia).
assert(BoArr:w2n bo<=w2n arr)by lia.
assert(Sponge:w2n sponge_frontier<=w2n bs)by lia.
assert(Gb:guarded_transaction_state b bo arr pl rows n bs ws b).
{ split;[exact(path_mapped _ _ _ _ M Rb)|split;[split|split]].
- exact(catalog_request_output_value b bo arr pl rows n bs ws _ Cat Zero).
- intros c ->;exact Cat.
- reflexivity.
- exact Rows. }
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low (Eligible ws Sw))as(SysJ & BodyGap & Spans).
destruct(invoke_site_origin start sc M Site)as(en & mid & Ren & Fresh & Path).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Te.
destruct(block_entry_word start b(lower+1)M B U P Rb Tb)as(before & Rbefore & ToB & BeB & Entry).
pose proof(path_clock_bound _ _ _ _ ToB)as Tbb.
destruct(environment_locations_cut input ctxt s0 k(lower+1)D U P before Rbefore ltac:(lia))as(be & hpE & Be & Hp & Room & Digit & Loc).
assert(BeAtB:FLOOKUP(globals b)(strlit "be")=Some(ValWord be))by(rewrite BeB;exact Be).
destruct(Entry(be+n2w 32)%w hpE Hp Room)as(Mfirst & BoB).
assert(Ehp:hpE=bo).
{ pose proof(proj1(proj1(proj2 Gb)))as(h0 & key0 & owner0 & tab0 & _ & _ & _ & _ & (N & _) & _).
rewrite BoB in N;injection N as E;exact E. }
subst hpE.
pose proof location_keys_checked as(CSk & CJ & CBs & CNib & CWs).
pose proof(proj2(reached_keeps_key _ _ CBs _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key(strlit "bs")after_init_name exec_call=true)ToB))as KBs.
pose proof Cat as((BsG0 & _) & _).
assert(XBs:w2n bs+72<=w2n(be+n2w 32)%w).
{ apply(proj2(proj2(proj2(proj2(proj2 Loc)))));rewrite<-KBs;exact BsG0. }
assert(Bs88:88<=w2n bs)by(change sourceBase with 2701131776 in BsBase;lia).
pose proof(proj1(proj2 Tables))as BeforeKey.
assert(KeyBound:w2n(block_key_address bs)+52<=w2n bo).
{ destruct(initialized_system_key_address input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0 & Bs0 & Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG & _) & (index & h & key & log & owner & tab & _ & Key & _ & _ & _ & KeyEnd2 & LogEnd & _) & _).
rewrite BsG in Bs0;injection Bs0 as <-;rewrite Sk in Key;injection Key as <-;lia. }
assert(KeyX:w2n(block_key_address bs)+52<=w2n(be+n2w 32)%w).
{ destruct(initialized_system_key_address input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0 & Bs0 & Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG & _) & _).
rewrite BsG in Bs0;injection Bs0 as <-.
rewrite(proj2(reached_keeps_key _ _ CSk _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key sk_key after_init_name exec_call=true)ToB))in Sk.
pose proof(proj1(proj2(proj2(proj2 Loc)))_ Sk);lia. }
assert(K88:88<=w2n(block_key_address bs))by lia.
assert(KBo24:w2n(block_key_address bs)+24<=w2n bo)by lia.
destruct beacon_call_shape as(Sb & Ab).
destruct history_call_is_system as(hargs & Ah).
assert(BeaconJ:forall bret,evaluate(beacon_call,b)=(None,bret) ->lower+1<=clock bret ->
(guarded_transaction_state b bo arr pl rows n bs ws b /\block_environment_rows b bs bo /\memory b(be+n2w 32)%w=memory b(be+n2w 32)%w) ->
guarded_transaction_state b bo arr pl rows n bs ws bret /\block_environment_rows bret bs bo /\memory bret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros bret Run0 T0 J0.
assert(CallAt:reached beacon_call_site b beacon_call b)by(rewrite Sb;eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite Ab in Run0,CallAt.
exact(system_call_step5 input ctxt s0 k b b bret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low
(reached_trans _ _ _ _ _ _ Rb CallAt)(path_code _ _(proj1 M)_ _ Rb)Run0 T0(proj1(SysJ be BeAtB))before(path_code _ _(proj1 M)_ _ Rbefore)(reached_trans _ _ _ _ _ _ ToB CallAt)Loc K88 KBo24 KeyX J0). }
assert(HistJ:forall h hret,reached first_system_site b history_call_site h ->evaluate(history_call,h)=(None,hret) ->lower+1<=clock hret ->
(guarded_transaction_state b bo arr pl rows n bs ws h /\block_environment_rows h bs bo /\memory h(be+n2w 32)%w=memory b(be+n2w 32)%w) ->
guarded_transaction_state b bo arr pl rows n bs ws hret /\block_environment_rows hret bs bo /\memory hret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros h hret Rh Run0 T0 J0.
assert(CallAt:reached history_call_site h history_call h).
{ change(reached(Seq history_call after_history)h history_call h);eapply reached_child;[apply reached_root|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rb Rh)CallAt)as Rs.
rewrite Ah in Run0,Rs.
exact(system_call_step5 input ctxt s0 k b h hret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low
Rs(path_code _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Rb Rh))Run0 T0(proj2(SysJ be BeAtB)h hargs Rh Ah)before(path_code _ _(proj1 M)_ _ Rbefore)ltac:(rewrite<-Ah;exact(reached_trans _ _ _ _ _ _ ToB(reached_trans _ _ _ _ _ _ Rh CallAt)))Loc K88 KBo24 KeyX J0). }
assert(JointAt:forall init,reached Qz15.entry_call start(Seq tx_loop tx_loop_tail)init ->lower+1<=clock init ->
guarded_transaction_state b bo arr pl rows n bs ws init /\block_environment_rows init bs bo /\memory init(be+n2w 32)%w=memory b(be+n2w 32)%w)
by(intros init R Ti;exact(joint_prefix_actual input ctxt s0 k b b init(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D M B U P BoLo ltac:(lia)Room XBs Rb eq_refl
(conj Gb(conj(initial_environment_rows b bs bo BsBase Tables)eq_refl))BeaconJ HistJ R Ti)).
assert(Init:forall init,reached Qz15.entry_call start(Seq tx_loop tx_loop_tail)init ->guarded_transaction_state b bo arr pl rows n bs ws init)
by(intros init R;exact(proj1(JointAt init R(transaction_loop_entry_cut start en init(lower+1)M Ren ltac:(lia) R)))).
assert(InitC:forall init,reached Qz15.entry_call start(Seq tx_loop tx_loop_tail)init ->
guarded_transaction_state b bo arr pl rows n bs ws init /\block_environment_rows init bs bo)
by(intros init R;pose proof(JointAt init R(transaction_loop_entry_cut start en init(lower+1)M Ren ltac:(lia) R))as(G0 & H0 & _);exact(conj G0 H0)).
assert(KW:kloop_word start(lower+1+1)).
{ intros b' init be' Rb' R Ti Beb.
pose proof(unique_beacon_call_state start b' b(proj1 M)Rb' Rb)as ->.
rewrite BeAtB in Beb;injection Beb as <-.
exact(proj2(proj2(JointAt init R ltac:(lia)))). }
assert(StateAt:forall x,reached Qz15.entry_call start tx_body x ->lower+1<=clock x ->
guarded_transaction_state b bo arr pl rows n bs ws x /\block_environment_rows x bs bo).
{ intros x Rx Tx.
exact(guarded_transaction_environment_rows start b x(lower+1)bo arr pl rows n bs ws M B U P InitC
(fun u v rv Ru Ev Tv C=>proj1(BodyGap u v rv Ru Ev Tv(proj1 C)(proj2 C)))Rx Tx). }
assert(Body:forall u v rv,reached Qz15.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower+1<=clock v ->guarded_transaction_state b bo arr pl rows n bs ws u ->guarded_transaction_state b bo arr pl rows n bs ws v).
{ intros u v rv Ru Ev Tv _;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu & Hu);exact(proj1(proj1(BodyGap u v rv Ru Ev Tv Gu Hu))). }
assert(RetAt:returning_environment_word start(lower+1+1)).
{ intros u v rv be2 Ru Ev Tv Hbe;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu & Hu);exact(proj2(BodyGap u v rv Ru Ev ltac:(lia) Gu Hu)be2 Hbe). }
assert(EnvRows:forall pre,reached Qz15.entry_call start tx_body pre ->lower+1+1<=clock pre ->
transaction_request_invariant bo arr pl rows n bs(fun c=>c=ws)pre ->block_environment_rows pre bs bo)
by(intros pre Rp Tp _;exact(proj2(StateAt pre Rp ltac:(lia)))).
pose proof(guarded_warm_k input ctxt s0 k b(lower+1)bs pl rows n bo arr ws D U P RetAt KW Init
(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia) Gu)(fun iter T0 R0=>proj1(Spans iter T0 R0))(path_mapped _ _ _ _ M Rb)
Seed Low Sponge Bs88 BeforeKey KeyBound BsBo BoArr KeyEnd EnvRows)as Warm.
exact(guarded_sender_site_closed input ctxt s0 k b b(lower+1)bs pl rows n bo arr ws D U P Rb Tb Pl(path_mapped _ _ _ _ M Rb)Cat Receipt Seed Low
BoLo BoArr Sponge BsBo KeyEnd Init Body Spans Warm sc Site Time).
Qed.
Theorem sender_of_residuals64 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
timed_package_residuals64 start(lower+1) ->invocation_sender_alignment start(lower+1).
Proof.
intros D start U P Res.
refine(sender_for62 input ctxt s0 k lower (fun ws=>w2n sponge_frontier<=w2n ws)
(fun _ H=>H) D U P _).
intros b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw.
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(SysJ & Rest).
split;[|exact Rest].
intros be E;split;[|exact(SysJ be E)].
intros ls rv z sys Entry Root Guard Rows Word Run Cut.
pose proof(beacon_env_room input ctxt s0 k b (lower+1) bo arr pl rows n bs ws be D U P Rb Tb Cat E)as Room.
pose proof(beacon_env_band beacon_args sys input ctxt s0 k b (lower+1) bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)as Band.
exact(beacon_join_from_storage input ctxt s0 k b sys z (lower+1) bs pl rows n bo arr ws (be+n2w 32)%w rv
D Rb Pl Entry Root U P Cut Run Cat Sw Low Band Room
(fun j=>beacon_journal_band beacon_args sys j input ctxt s0 k b (lower+1) bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)).
Qed.
End Qz2dfa.

Module Qz2dfb.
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
Import Qz12c Qzd Qz2e8 Qzf0d Qz96 Qz2d0 Qz136 Qz952 Qzd9f Qzf33 Qzf39 Qzf38 Qz1e Qz375 Qzf0e Qz1d0 Qza14 Qza0 Qza1 Qz37b Qzf Qz374.
Open Scope N_scope.
Local Opaque guestAst guest_table evaluate.
Import Parameters.

Theorem linked_start_exit {F}(s t:state 64 F) ev rec ret bs pl rows n bo arr tx log builder msg fence first a b:
let Live:=fun u=>linked_frame_state u ev rec bs pl rows n bo arr tx log builder msg fence first a b in
mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Live s ->
(forall en z r,reached(function_body guestFn_frame_start)s prologue en ->
state_frame en=state_frame s ->evaluate(prologue,en)=(r,z) ->prologue_exit r ->clock t<=clock z ->Live z) ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Live t.
Proof.
intros Live M Fr Low Gap Init Pro Run.
destruct(reached_frame_start_path _ _ _ (proj1 M) Run)as(en & z & before & last & Entry & C & Visit & Path & Tail & End).
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run in Time.
destruct(evaluate_invariants _ _ _ _ Run)as(Dt & _ & Bt & _).
assert(Pre:exists u,Live u /\memory_globals before=memory_globals u /\memaddrs t=memaddrs u /\be t=be u).
{ destruct Path as[(v & Body & Eq)|(v & handler & Body & Err & Eq & Hcode & Catch)];
rewrite Body in Time;destruct(evaluate_invariants _ _ _ _ Body)as(Dz & _ & Bz & _).
- exists z;refine(conj(Pro en z _ Visit Entry Body Logic.I Time)(conj Eq _)).
rewrite Dt,Bt,Dz,Bz;split;[symmetry;exact(f_equal (@memaddrs _ _) Entry)|symmetry;exact(f_equal (@be _ _) Entry)].
- destruct(caught_handler_body handler before v Hcode Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:state_frame st=state_frame z)by exact Eq.
assert(Mst:mapped st)by(change(mapped(state_frame st));rewrite Hst;exact(mapped_preserved _ _ _ _ Body Men)).
pose proof(linked_frame_transfer z st _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hst
(Pro en z _ Visit Entry Body eq_refl Time))as((V & R & B & P) & L).
exists u;split.
+ exact(conj(exception_stack_placement st u ev rec err rv Mst B V Fr R Gap P Loc Hand)
(exception_linked_memory st u ev rec err rv _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mst L B V Fr R Low Gap Loc Hand)).
+ split;[exact(f_equal (@memory_globals F) Res)|].
destruct(evaluate_invariants _ _ _ _ Hand)as(Du & _ & Bu & _).
assert(Ds:memaddrs st=memaddrs z)by exact(f_equal (@memaddrs _ _) Hst).
assert(Bs:be st=be z)by exact(f_equal (@be _ _) Hst).
rewrite Dt,Bt,Du,Bu,Ds,Bs,Dz,Bz.
split;[symmetry;exact(f_equal (@memaddrs _ _) Entry)|symmetry;exact(f_equal (@be _ _) Entry)]. }
destruct Pre as(u & (Stack & L) & Data & Dom & Byte).
pose proof(startup_stack_data u before ev rec Data Stack)as(V & R & B & base & sp & cap & fp & top & Ptr & Sp & Cap & Rest).
destruct(startup_tail_writes _ _ _ _ R Tail)as(Gl & Keep).
assert(W:forall i,i<=232 ->gas_cell last ev i=gas_cell before ev i).
{ intros i Small;unfold gas_cell;destruct Keep as[Eq|(_ & Safe)];[now rewrite Eq|apply Safe].
intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_ & Fit & _);change(w2n ev+280<=2965299200)in Fit.
rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- apply(startup_stack_data last t ev rec End).
split;[unfold active_child in *;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in *;now rewrite Gl|]]].
exists base,sp,cap,fp,top;rewrite !W by lia;rewrite Gl;auto 8.
- injection End as Mt Gt;injection Data as Mu Gu.
apply(linked_driver_heap_words u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L);try assumption.
+ intros;now rewrite Gt,Gl,Gu.
+ intros addr H;rewrite Mt,<-Mu;destruct Keep as[Eq|(_ & Safe)];[now rewrite Eq|apply Safe].
intro Eq;subst addr;destruct Fr as(_ & Fit & _);change(w2n ev+280<=2965299200)in Fit.
rewrite frame_slot_offset in H by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intros i I;unfold gas_cell;rewrite Mt,<-Mu;apply W;lia.
Qed.
End Qz2dfb.

Module Qz2dfc.
Import Qz12c.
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
Import Qz15 Qzede Qz95c Qz7ca Qz257 Qz37d Qz312 Qz2df Qz1d0 Qz1dd Qzd Qzf Qz26 Qz377 Qz45f Qz1e Qz136 Qz33e Qz2c4 Qzd9f Qz1e3 Qza0 Qz207 Qz206.

Import Qza1 Qzb Qz2ef Qz34c Qz340 Qz86f Qz353 Qz350 Qz1db Qz2e4 Qz351 Qzd77 Qzf7b Qzc4 Qz27d Qzc7 Qz1ae5 Qzf38 Qzf33 Qzf0e Qz2dfb Qz375 Qz37b Qz9c9.
Import List.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qza12 Qz30f Qz483 Qz1b84 Qz1ba5 Qz63c.
Section Step.
Context {F:Type} (p:state 64 F) (lower:N) (ev rec bs pl rows n bo arr tx log:word 64)
(builder:builder_region)(msg fence first:word 64) (a b:table_instance).
Local Abbreviation Live:=(fun u:state 64 F=>linked_frame_state u ev rec bs pl rows n bo arr tx log builder msg fence first a b).

Definition linked_prologue_writer f:=forall site args x body ls rt r y,
calls_here site f args ->reached prologue p site x ->Qz1d0.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,y) ->finish_or_error r ->lower<=clock y ->
Live x ->Live y.

Theorem linked_prologue_writers z outcome:
mapped p ->Live p ->evaluate(prologue,p)=(outcome,z) ->prologue_exit outcome ->lower<=clock z ->
linked_prologue_writer(strlit "move_ether") ->
linked_prologue_writer(strlit "emit_transfer_log") ->
linked_prologue_writer(strlit "run_precompile") ->Live z.
Proof.
intros M Init Run Exit Time Move Emit Pre.
set(Inv:=fun u:state 64 F=>exists w,Live w /\memory_globals u=memory_globals w /\memaddrs w=memaddrs p /\be w=be p).
assert(Get:forall u,memaddrs u=memaddrs p ->be u=be p ->Inv u ->Live u).
{ intros u Dom Byte (w & L & E & D & B).
exact(linked_frame_same_data w u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E (eq_trans Dom(eq_sym D))(eq_trans Byte(eq_sym B)) L). }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(Get z D B).
apply(prologue_writer_inv p z Inv lower outcome(proj1 M) Run Exit Time).
- intros u t E (w & L & A & Rest);exists w;exact(conj L(conj(eq_trans E A)Rest)).
- exists p;auto.
- intros site f args x body ls rt r y Wr Here At En Call Good Low Old.
assert(Dx:memaddrs x=memaddrs p)by exact(eq_trans(proj2(path_mapped _ _ _ _ M At))(eq_sym(proj2 M))).
pose proof(reached_byte_order _ _ _ _ At)as Bx.
destruct(evaluate_invariants _ _ _ _ Call)as(Dy & _ & By & _).
exists y;refine(conj _(conj eq_refl(conj(eq_trans Dy Dx)(eq_trans By Bx)))).
pose proof(Get x Dx Bx Old)as L.
destruct(mutates_names f Wr)as[->|[->| ->]].
+ exact(Move site args x body ls rt r y Here At En Call Good Low L).
+ exact(Pre site args x body ls rt r y Here At En Call Good Low L).
+ exact(Emit site args x body ls rt r y Here At En Call Good Low L).
Qed.
End Step.
End Qz2dfc.

Module Qz2dfd.
Import Qz12c.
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
Import Qz15 Qzede Qz95c Qz7ca Qz257 Qz37d Qz312 Qz2df Qz1d0 Qz1dd Qzd Qzf Qz26 Qz377 Qz45f Qz1e Qz136 Qz33e Qz2c4 Qzd9f Qz1e3 Qza0 Qz207 Qz206.

Import Qza1 Qzb Qz2ef Qz34c Qz340 Qz86f Qz353 Qz350 Qz1db Qz2e4 Qz351 Qzd77 Qzf7b Qzc4 Qz27d Qzc7 Qz1ae5 Qzf38 Qzf33 Qzf0e Qz2dfb Qz375 Qz37b Qz9c9.
Import List.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
End Qz2dfd.

Module Qz2dfe.
Import Qz12c.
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
Import Qz15 Qzede Qz95c Qz7ca Qz257 Qz37d Qz312 Qz2df Qz1d0 Qz1dd Qzd Qzf Qz26 Qz377 Qz45f Qz1e Qz136 Qz33e Qz2c4 Qzd9f Qz1e3 Qza0 Qz207 Qz206.

Import Qza1 Qzb Qz2ef Qz34c Qz340 Qz86f Qz353 Qz350 Qz1db Qz2e4 Qz351 Qzd77 Qz2dfc Qz2dfd Qzf7b Qzc4 Qz27d Qzc7 Qz1ae5 Qzf38 Qzf33 Qzf0e Qz2dfb Qz375 Qz37b Qz9c9.
Import List.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
End Qz2dfe.

Module Qz2dff.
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
Import Qz23ba Qz21d9 Qz21d7 Qzd6e Qz12c Qzd Qz257 Qz118c Qz9af Qz1eda Qz1e Qz1d0 Qza1 Qz196e Qz1a68 Qzf Qz1197 Qz982 Qz1a0 Qz89e.
Import Qz2ef Qz26 Qzd77 Qz23fb Qz23fc Qz1a70 Qz136 Qz483 Qz7ca Qz375 Qza0 Qz30f Qz1e3 Qz15 Qze0d Qzd9f.
Import Qz23fd Qz2200 Qz2202 Qz13c3 Qz258 Qz1ac2 Qz1af3 Qzdfe Qz96.
Import Qzf33 Qzf38 Qzf0e Qzdff Qzf30 Qz2242 Qz2d0 Qzef0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem linked_start_emitter input ctxt s0 k (x y:S) child floor rv rec bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz15.entry_call start (function_body guestFn_emit_transfer_log)x ->
frame_record child ->scratchStart<=w2n floor ->fresh_logs_above x child floor ->
linked_frame_state x child rec bs pl rows n bo arr tx log builder msg fence first a b ->
evaluate(function_body guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->
linked_frame_state y child rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros D start M Reach Fr Lo Fresh ((Ev & Cur & (w & Empty) & base & sp & cap & fp & top0 & Base & Sp & Cap & Size & Bound & Low & High & Top & Fp & Rest) &
R & (oldhp & Access) & Link) Run.
pose proof R as(hp & old & fresh & warm & Ptr & Al & Lim & _).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(transfer_log_frontier x y _ hp rv (or_introl eq_refl) Mx Ptr Al Lim Run)as(top & Stop & Align & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(proj1 Fr)as Bottom.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(child+n2w i)%w=w2n child+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Keep:forall addr,w2n addr+8<=w2n hp \/w2n child<=w2n addr ->memory y addr=memory x addr).
{ intros addr Zone.
refine(emitter_band_word input ctxt s0 k x y child hp rv addr D M Reach Fr Ev Ptr Lim ltac:(lia) _ Run).
destruct Fresh as(l & data & L & Fit & Hi & Slot & Data & Count & Capacity).
exists l,data,0,4;refine(conj Slot(conj(conj Data(conj Count Capacity)) _)).
change(w2n hp<=scratchStart)in Lim.
specialize(Off 88 ltac:(lia)).
split;[lia|split;[lia|split;[lia|split;[lia|split;[lia|]]]]].
intros q Q V.
assert(Range:w2n data<=w2n q<w2n child).
{ destruct V as[(i & I & ->)|Band];[rewrite frame_slot_offset by(pose proof(w2n_lt child);cbn in I;lia);cbn in I;lia|lia]. }
destruct Q as[->| ->];lia. }
assert(Fields:forall i,i<=232 ->gas_cell y child i=gas_cell x child i).
{ intros i H;unfold gas_cell;apply Keep;rewrite Off by lia;lia. }
split.
- unfold active_child in Ev;unfold startup_stack,active_child,empty_word,placed_stack.
split;[|split;[|split;[exists w|exists base,sp,cap,fp,top0;rewrite !Fields by lia;refine(conj Base(conj Sp(conj Cap(conj Size(conj Bound(conj Low(conj High(conj _(conj _ Rest)))))))))]]].
all: lazymatch goal with |- FLOOKUP _ ?key=_ =>
rewrite(full_globals_sound _ _ (preserves_key_sound key 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x y _ (proj1 Mx) Run);assumption end.
- destruct(dispatch_output_child_rows x y _ _ _ _ _ _ _ _ _ _ _ _ child oldhp a b hp R Ptr Access Link Dom Byte
(fun addr Bound0 _=>Keep addr(or_introl Bound0)) (fun i I=>Fields i ltac:(lia)))as(A & L).
split;[|split;[exists hp;exact A|exact L]].
refine(runtime_message_frame x y _ _ _ _ _ _ _ _ _ _ _ _ hp top R Ptr Stop Align Span _ _ Dom Byte(fun addr H=>Keep addr(or_introl H))).
+ exact(full_globals_sound _ _ (preserves_key_sound (strlit "bs") 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x y _ (proj1 Mx) Run).
+ exact(full_globals_sound _ _ (preserves_key_sound (strlit "ts") 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x y _ (proj1 Mx) Run).
Qed.
End Qz2dff.
