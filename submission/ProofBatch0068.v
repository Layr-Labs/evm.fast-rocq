From Candidate Require Import ProofBatch0054 ProofBatch0055 ProofBatch0043 ProofBatch0047 ProofBatch0042 ProofBatch0049 ProofBatch0004 ProofBatch0000 ProofBatch0014 ProofBatch0018 ProofBatch0038 ProofBatch0026 ProofBatch0034 ProofBatch0046 ProofBatch0006 ProofBatch0015 ProofBatch0005 ProofBatch0037 ProofBatch0036 ProofBatch0013 ProofBatch0024 ProofBatch0023 ProofBatch0001 ProofBatch0035 ProofBatch0009 ProofBatch0039 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0052 ProofBatch0022 ProofBatch0016 ProofBatch0053 ProofBatch0051 ProofBatch0044 ProofBatch0067 ProofBatch0066 ProofBatch0058 ProofBatch0012 ProofBatch0057 ProofBatch0011 ProofBatch0003 ProofBatch0045 ProofBatch0030 ProofBatch0060 ProofBatch0059 ProofBatch0007 ProofBatch0008 ProofBatch0021 ProofBatch0031 ProofBatch0028 ProofBatch0063 ProofBatch0056 ProofBatch0010 ProofBatch0017 ProofBatch0025 ProofBatch0032 ProofBatch0033.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.

Module QajB.
Import Qbd Q1z Qaw Qam.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD Qap.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qgn Qgl Qgm Qfr QaA.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qek Qax Qah.
Import Qgs Qb3 QdW.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import Qaz QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbG Qam.
Import alignment.
Import QbT Qbd QeL Qdp.
Import Qbe QbJ Qfk Qb8.
Import Qhj.
Import Qil Qe9 Qan Qcx QcB QcX Qcg Qe3 Qff Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Import Qcm.
Import Qbi QaH.
Import Q1R Qb0 Qh3 Qaxt.
Import QaDe QaeH Qal9 QRI Qhw QawJ Qph.
Import QFZ Qbyl QaGc Qrn Qby.
Import QaAi Qd4.
Import Qbmo.
Import Qh2 QdK QbY Qdg QaY QfE QkD.
Import QaUw QajX Qcr Qe8 Qd1 Qko Qch QjC Qdx Qdc.
Local Abbreviation body:=(function_body guestFn_get_code).





Definition builder_vector_changes := List.tl builder_change_names.
End QajB.

Module Qa0v.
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
Import QbX Qay QN QJ QbY QT Qaf QU.
Import alignment.
Import list.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition balance_change_entry(p:prog 64):=match p with
|DecCall _ _ first _ (DecCall _ _ second [_;Const width;_] _)=>
bool_decide(first=strlit "bal_ensure_account") &&bool_decide(second=strlit "lst_upsert_idx") &&(w2n width=?40)
|_=>false end.
Definition calls_balance_change(f:funname):=bool_decide(f=strlit "add_balance_change").
Example balance_change_entry_checked:
forallb(declaration_origin balance_change_entry calls_balance_change)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent balance_change_entry(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem reached_balance_change_values {F}(s en:state 64 F):
code s=guest_table ->reached builder_incorporation_call s (function_body guestFn_add_balance_change)en ->
exists val,FLOOKUP(locals en)(strlit "post_balance")=Some val /\shape_of val=Comb[One;One;One;One].
Proof.
intros C At;destruct balance_change_entry_checked as(Decl & Parents).
destruct(reached_incoming balance_change_entry (fun _=>false) calls_balance_change Decl Parents builder_incorporation_call s en _ C eq_refl eq_refl At eq_refl)
as(site & caller & Visit & Edge & [Bad|(fn & args & ls & rt & Name & Here & (vals & A & Look & Tick) & ->)]);[discriminate|].
unfold calls_balance_change in Name;apply bool_decide_spec in Name;subst fn.
assert(Fn:FLOOKUP guest_table(strlit "add_balance_change")=Some([(strlit "addr",One);(strlit "idx",One);(strlit "post_balance",Comb[One;One;One;One])],(function_body guestFn_add_balance_change,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _ C _ _ Visit),Fn in Look;destruct(_ && _)%bool eqn:Shape in Look;[injection Look as <- _|discriminate Look].
apply Bool.andb_true_iff in Shape as(_ & Sh);apply bool_decide_spec in Sh;
repeat match goal with H:list.LIST_REL _ (_::_) _ |- _=>inversion H;subst;clear H end.
match goal with H:list.LIST_REL _ [] _ |- _=>inversion H;subst;clear H end.
repeat match goal with H:One=shape_of ?v |- _=>destruct v as[[?]| |];try discriminate H;clear H end.
cbn in *;repeat match goal with H:One=shape_of ?v |- _=>destruct v as[[?]| |];try discriminate H;clear H end.
eexists;split;[reflexivity|symmetry;assumption].
Qed.
End Qa0v.

Module Qa0w.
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
Import QbX Qay QN QJ QbY QT Qaf QU.
Import alignment.
Import list.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition nonce_change_entry(p:prog 64):=match p with
|DecCall _ _ first _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq (While _ _) (DecCall _ _ second [_;Const width] _))))))=>
bool_decide(first=strlit "bal_ensure_account") &&bool_decide(second=strlit "lst_push") &&(w2n width=?16)
|_=>false end.
Definition calls_nonce_change(f:funname):=bool_decide(f=strlit "add_nonce_change").
Example nonce_change_entry_checked:
forallb(declaration_origin nonce_change_entry calls_nonce_change)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent nonce_change_entry(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem reached_nonce_change_values {F}(s en:state 64 F):
code s=guest_table ->reached builder_incorporation_call s (function_body guestFn_add_nonce_change)en ->
exists idx val,has_word en(strlit "idx")idx /\ has_word en(strlit "new_nonce")val.
Proof.
intros C At;destruct nonce_change_entry_checked as(Decl & Parents).
destruct(reached_incoming nonce_change_entry (fun _=>false) calls_nonce_change Decl Parents builder_incorporation_call s en _ C eq_refl eq_refl At eq_refl)
as(site & caller & Visit & Edge & [Bad|(fn & args & ls & rt & Name & Here & (vals & A & Look & Tick) & ->)]);[discriminate|].
unfold calls_nonce_change in Name;apply bool_decide_spec in Name;subst fn.
assert(Fn:FLOOKUP guest_table(strlit "add_nonce_change")=Some([(strlit "addr",One);(strlit "idx",One);(strlit "new_nonce",One)],(function_body guestFn_add_nonce_change,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _ C _ _ Visit),Fn in Look;destruct(_ && _)%bool eqn:Shape in Look;[injection Look as <- _|discriminate Look].
apply Bool.andb_true_iff in Shape as(_ & Sh);apply bool_decide_spec in Sh;
repeat match goal with H:list.LIST_REL _ (_::_) _ |- _=>inversion H;subst;clear H end.
match goal with H:list.LIST_REL _ [] _ |- _=>inversion H;subst;clear H end.
repeat match goal with H:One=shape_of ?v |- _=>destruct v as[[?]| |];try discriminate H;clear H end.
cbn in *;repeat match goal with H:One=shape_of ?v |- _=>destruct v as[[?]| |];try discriminate H;clear H end.
do 2 eexists;split;reflexivity.
Qed.
End Qa0w.

Module Qa1H.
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
Import QbX Qay QN QJ QbY QT QU Qaf.
Import alignment.
Import list.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition code_change_entry(p:prog 64):=match p with
|DecCall _ _ first _ (DecCall _ _ second [_;Const width;_] _)=>
bool_decide(first=strlit "bal_ensure_account") &&bool_decide(second=strlit "lst_upsert_idx") &&(w2n width=?24)
|_=>false end.
Definition calls_code_change(f:funname):=bool_decide(f=strlit "add_code_change").
Example code_change_entry_checked:
forallb(declaration_origin code_change_entry calls_code_change)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent code_change_entry(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem reached_code_change_values {F}(s en:state 64 F):
code s=guest_table ->reached builder_incorporation_call s (function_body guestFn_add_code_change)en ->
exists c n,has_word en(strlit "code")c /\has_word en(strlit "code_len")n.
Proof.
intros C At;destruct code_change_entry_checked as(Decl & Parents).
destruct(reached_incoming code_change_entry (fun _=>false) calls_code_change Decl Parents builder_incorporation_call s en _ C eq_refl eq_refl At eq_refl)
as(site & caller & Visit & Edge & [Bad|(fn & args & ls & rt & Name & Here & (vals & A & Look & Tick) & ->)]);[discriminate|].
unfold calls_code_change in Name;apply bool_decide_spec in Name;subst fn.
assert(Fn:FLOOKUP guest_table(strlit "add_code_change")=Some([(strlit "addr",One);(strlit "idx",One);(strlit "code",One);(strlit "code_len",One)],(function_body guestFn_add_code_change,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _ C _ _ Visit),Fn in Look;destruct(_ && _)%bool eqn:Shape in Look;[injection Look as <- _|discriminate Look].
apply Bool.andb_true_iff in Shape as(_ & Sh);apply bool_decide_spec in Sh;
repeat match goal with H:list.LIST_REL _ (_::_) _ |- _=>inversion H;subst;clear H end.
match goal with H:list.LIST_REL _ [] _ |- _=>inversion H;subst;clear H end.
repeat match goal with H:One=shape_of ?v |- _=>destruct v as[[?]| |];try discriminate H;clear H end.
cbn in *;repeat match goal with H:One=shape_of ?v |- _=>destruct v as[[?]| |];try discriminate H;clear H end.
do 2 eexists;split;reflexivity.
Qed.
End Qa1H.

Module QaUx.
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
Import QbX Qay QN QJ QbY QT Qaf QU.
Import alignment.
Import list.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition storage_write_entry(p:prog 64):=match p with
|DecCall _ _ first _ (Dec _ _ _ (DecCall _ _ second _ (Dec _ _ _ (Seq _ (DecCall _ _ third [_;Const width;_] _)))))=>
bool_decide(first=strlit "bal_ensure_account") &&bool_decide(second=strlit "htab_get") &&bool_decide(third=strlit "lst_upsert_idx") &&(w2n width=?40)
|_=>false end.
End QaUx.

Module Qbym.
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
Import QN QT QU Qcy Qfj QZ QaI QaT QaA Qau QaC QmB Qa8 QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QZd Qcs QfG Qa0.
Import QXn QaM Qac QkD Qd0.
Import Qo2 Q4W Qaj QY Qi4 Qor QaG Qfu QQ Qae Qbx Qaa Qad QaC Qat.
Import QVC Qeu Qao QJ Qaf.
Import list.
Import QaGb Qej Q0z.
Import QaHi Qba.
Definition storage_value_fields:prog 64:=Seq(Store(increment(strlit "e")(n2w 8))(loc "new_value"))(panLang.Return(Const(n2w 0))).
Definition storage_upsert:=DecCall(strlit "e")One(strlit "lst_upsert_idx")[loc "l";Const(n2w 40);loc "idx"]storage_value_fields.
End Qbym.

Module QaZb.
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
Import QN QT QU Qcy Qfj QZ QaI QaT QaA Qau QaC QmB Qa8 QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QZd Qcs QfG Qa0.
Import QXn QaM Qac QkD Qd0.
Import Qo2 Q4W Qaj QY Qi4 Qor QaG Qfu QQ Qae Qbx Qaa Qad QaC Qat.
Import QVC Qeu Qao QJ Qaf.
Import list.
Import QaGb Qej Q0z.
Import QaHi.
Import Qbym Qdg Qbx QGK QUX Qmx Qbo.
Section Storage.
Context {F:Type}(root:prog 64)(start:state 64 F)(frame:heap_assertion)(payload:panSem.v 64).
Hypothesis Code:code start=guest_table.
Hypothesis Shape:shape_of payload=Comb[One;One;One;One].
Definition storage_prefix_function f:=List.In f [strlit "bal_ensure_account";strlit "htab_get";strlit "lst_new";strlit "htab_set"].
Hypothesis Writers:forall f (vs:list(panSem.v 64)) b ls rt en u val,storage_prefix_function f ->lookup_code guest_table f vs=Some(b,(ls,rt)) ->
reached root start b en ->evaluate(b,en)=(Some(panSem.Return val),u) ->forall a,cells frame a ->memory u a=memory en a.
Hypothesis Push:forall u v rv l idx,reached root start(function_body guestFn_lst_upsert_idx)u ->has_word u(strlit "l")l ->has_word u(strlit "idx")idx ->has_word u(strlit "esz")(n2w 40) ->
evaluate(function_body guestFn_lst_upsert_idx,u)=(Some(panSem.Return rv),v) ->upsert_cell_result u v 40 frame rv.
Definition storage_returns p:=forall(s t:state 64 F)ret,reached root start p s ->
FLOOKUP(locals s)(strlit "new_value")=Some payload ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
forall a,cells frame a ->memory t a=memory s a.




Definition storage_normal p:=forall(s t:state 64 F),reached root start p s ->evaluate(p,s)=(None,t) ->
forall a,cells frame a ->memory t a=memory s a.
Lemma storage_call dst f args:storage_prefix_function f ->storage_normal(Call(Some(local_destination dst,None))f args).
Proof.
intros Member s t At Run a O;destruct(returning_local_call s t dst f args Run)as(b & ls & rt & val & u & Entry & E & End & Loc).
assert(Enter:reached root start b(set_locals ls(dec_clock s)))by(eapply reached_child;[exact At|eapply called_run;exact Entry]).
destruct Entry as(vs & Args & Look & Tick);rewrite(path_code _ _ Code _ _ At)in Look.
exact(eq_trans(f_equal(fun x=>memory x a)End)(Writers _ _ _ _ _ _ _ _ Member Look Enter E a O)).
Qed.
Lemma storage_seq p q:storage_normal p ->storage_normal q ->storage_normal(Seq p q).
Proof.
intros P Q s t At Run a O;destruct(seq_done _ _ _ _ Run)as(u & L & R).
rewrite(Q u t (reached_child _ _ _ _ _ _ At (seq_right_run _ _ _ _ L)) R a O).
exact(P s u (reached_child _ _ _ _ _ _ At (seq_left_run _ _ _)) L a O).
Qed.


Lemma storage_before p q:falls_through p=true ->framed(strlit "new_value")p=true ->storage_normal p ->storage_returns q ->storage_returns(Seq p q).
Proof.
intros Fall Fr P Q s t ret At V Run a O;destruct(returning_sequence _ _ _ _ _ Fall Run)as(u & One & Two).
rewrite(Q u t ret (reached_child _ _ _ _ _ _ At (seq_right_run _ _ _ _ One)) (eq_trans(framed_sound _ _ Fr _ _ _ One Logic.I)V) Two a O).
exact(P s u (reached_child _ _ _ _ _ _ At (seq_left_run _ _ _)) One a O).
Qed.


End Storage.
End QaZb.

Module Qaki.
Import Qbd Q1z Qaw Qam.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD Qap.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qgn Qgl Qgm Qfr QaA.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qek Qax Qah.
Import Qgs Qb3 QdW.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import Qaz QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbG Qam.
Import alignment.
Import QbT Qbd QeL Qdp.
Import Qbe QbJ Qfk Qb8.
Import Qhj.
Import Qil Qe9 Qan Qcx QcB QcX Qcg Qe3 Qff Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Import Qcm.
Import Qbi QaH.
Import Q1R Qb0 Qh3 Qaxt.
Import QaDe QaeH Qal9 QRI Qhw QawJ Qph.
Import QFZ Qbyl QaGc Qrn Qby.
Import QaAi Qd4.
Import Qbmo.
Import Qh2 QdK QbY Qdg QaY QfE QkD.
Import QaUw QajX Qcr Qe8 Qd1 Qko Qch QjC Qdx Qdc.
Import QajB Qgg QgU QbR.
Import QaGb QaHi Q1p Qa0v Qa0w Qa1H QaUx QaZb QTk Qqs QaG.
Local Abbreviation root:=builder_incorporation_call.





Definition builder_retained_snapshot (bs:word 64)(r:table_instance) (old:word_heap):heap_assertion.
Proof.
set(read:=fun a=>exists base n,retained_read_regions bs r base n /\contained_word base n a).
refine {|cells:=read;holds:=fun m=>forall a,read a ->m a=old a|}.
intros m m' Same H a R;exact(eq_trans(Same a R)(H a R)).
Defined.
End Qaki.

Module QaHQ.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import Qhm QU QdQ Qd0 Qyi QaYM Qa0d QcG QQ QdG QaO QaF Qq1.
Open Scope N_scope.

Import QJ QyE.
Import finite_map.
Definition table_guard i upper:exp 64:=Cmp Less (Var Local i) (Var Local upper).
Lemma table_guard_order {F} (s:state 64 F) i upper x limit v :
has_word s i x -> has_word s upper limit -> eval s (table_guard i upper)=Some(ValWord v) -> v<>n2w 0 ->
signed_index x<signed_index limit.
Proof.
intros X U;unfold table_guard;cbn [eval];unfold has_word in X,U;rewrite X,U;cbn [ValWord word_cmp].
rewrite word_lt_Zs;destruct(Z.ltb_spec (Zs x) (Zs limit));intros [= <-] NZ;[|congruence].
pose proof(signed_index_Z x);pose proof(signed_index_Z limit);lia.
Qed.
Lemma signed_scan_distance_zero limit :
signed_index limit-signed_index (n2w 0)<=w2n limit.
Proof.
pose proof(signed_index_Z limit) as L;change (signed_index (n2w 0)) with (INT_MIN 64).
unfold Zs in L;destruct (N.leb_spec (INT_MIN 64) (w2n limit));lia.
Qed.
Section Scan.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variable i upper:panLang.varname.
Variable body:prog 64.
Let g:=table_guard i upper.
Let loop:=While g body.
Variable price:N.
Variable ready:state 64 F->Prop.
Hypothesis tick_ready:forall st,ready st -> ready(dec_clock st).
Hypothesis repeat_ready:forall st u,mapped st -> ready st -> evaluate(body,dec_clock st)=(None,u) -> ready u.
Hypothesis advance:nested_stride i body=Some 1.
Hypothesis preserve:nested_stride upper body=Some 0.
Lemma scan_from_header (s t:state 64 F) x bound r k :
reached root start loop s -> mapped s -> ready s -> has_word s i x -> has_word s upper bound ->
(forall st v, reached root start body st -> mapped st -> ready st -> has_word st i v -> has_word st upper bound ->
signed_index v<signed_index bound -> forall result finish j,evaluate(body,st)=(result,finish) ->
result<>Some TimeOut -> source_work statement_steps body st=Some j -> j<=price) ->
evaluate(loop,s)=(r,t) -> r<>Some TimeOut -> source_work statement_steps loop s=Some k ->
k<=statement_steps loop+(statement_steps loop+price)*(signed_index bound-signed_index x).
Proof.
intros Reach M Initial Index Upper Pay E Good W.
set (inv:=fun st:state 64 F=>fun n:N=>exists v,has_word st i v /\ has_word st upper bound /\
reached root start loop st /\ mapped st /\ ready st /\ n=signed_index bound-signed_index v).
eapply (ranked_fine_work statement_steps g body inv price);[|exists x;exact (conj Index (conj Upper (conj Reach (conj M (conj Initial eq_refl)))))|exact E|exact Good|exact W].
intros st n v res u (idx & Idx & Up & Here & Map & Ready & ->) Test NZ Fuel Run OK.
pose proof(table_guard_order _ _ _ _ _ _ Idx Up Test NZ) as Lt.
pose proof (nested_stride_sound _ _ _ advance (dec_clock st) idx Idx) as Next.
pose proof (nested_stride_sound _ _ _ preserve (dec_clock st) bound Up) as Held.
rewrite Run in Next,Held;rewrite (proj1 WORD_ADD_0) in Held.
assert (Step:signed_index (idx+n2w 1)%w=signed_index idx+1).
{ apply (signed_index_step _ 1 (signed_index bound));[exact Lt|].
assert (signed_index bound<dimword 64) by (apply N.mod_lt;discriminate);lia. }
split.
- intros j J;exact (Pay (dec_clock st) idx (reached_child _ _ _ _ _ _ Here (while_body_run _ _ _ _ Test NZ ltac:(lia))) Map (tick_ready _ Ready) Idx Up Lt res u j Run OK J).
- destruct res as [res|];[destruct res|];try solve [lia|contradiction].
all:exists (signed_index bound-signed_index(idx+n2w 1)%w);split;[rewrite Step;lia|].
all:exists (idx+n2w 1)%w;split;[exact Next|];split;[exact Held|];split;
[eapply reached_child;[exact Here|eapply while_next_run;[exact Test|exact NZ|lia|exact Run|auto]]|
split;[exact(mapped_preserved _ _ _ _ Run Map)|split;[exact(repeat_ready _ _ Map Ready Run)|reflexivity]]].
Qed.
End Scan.
End QaHQ.

Module QwR.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaO QgT QaF Qhm QT QN QQ QcG Qq1.
Open Scope N_scope.

Import Qax Qf4 QdG.
Import Q1m.
Import Ast.
Import QL4 QbV QrO QgF.
Import QU7 Qaih QtU.
Local Opaque guest_table.
Import Qa2D Qy9.
Import Qa1q.
Import QDm.
Import QzD QakD QaHQ Qasg Qbq2 QaM3 QyE Qd0 QaL QU Qcy QcE QaD QaC QaT QY.
Fixpoint declarations_for key (p:prog 64) : list (prog 64) :=
match p with Dec k _ _ b=>if decide(k=key) then p::declarations_for key b else declarations_for key b
| DecCall _ _ _ _ b|While _ b|Call (Some(_,Some(_,(_,b)))) _ _=>declarations_for key b
| Seq a b|If _ a b=>declarations_for key a++declarations_for key b
| _=>[] end.
Definition builder_storage_scan:=List.hd Skip (declarations_for (strlit "icap") (function_body guestFn_update_builder_from_tx)).
Definition storage_scan_body:=match builder_storage_scan with Dec _ _ _ (Dec _ _ _ (While _ b))=>b|_=>Skip end.
Definition storage_scan_guard:=table_guard (strlit "j") (strlit "icap").
Definition storage_scan_loop:=While storage_scan_guard storage_scan_body.
Example storage_scan_shape:builder_storage_scan=
Dec (strlit "icap") One (panLang.Load One (increment (strlit "inner") (n2w 24)))
(Dec (strlit "j") One (panLang.Const(n2w 0)) storage_scan_loop).
Proof. reflexivity. Qed.
Definition storage_row_quote:=counted_quote builder_calls 0 storage_scan_body.
Import QaK6 QJ.
Example storage_scan_checks:
(nested_stride (strlit "j") storage_scan_body,nested_stride (strlit "icap") storage_scan_body,
arena_check incorporation_effects storage_scan_body)=(Some 1,Some 0,true).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table normal_lookup builder_table incorporation_effects storage_scan_body.




Definition storage_scan_cost n count:=
statement_steps builder_storage_scan+2+(statement_steps storage_scan_loop+(statement_steps storage_scan_loop+n)*count).
Lemma read_table_count {F} (s:state 64 F) name tab pos v:
has_word s name tab -> leaf_table_slot s tab 24 pos ->
eval s (panLang.Load One (increment name (n2w 24)))=Some v -> v=ValWord pos.
Proof.
intros Tab [_ Cell] E;cbn [eval] in E;rewrite (increment_eval _ _ _ (n2w 24) Tab) in E.
cbn [ValWord mem_load mem_load_f] in E;destruct(is_wf_shape _ _) in E;try discriminate E.
destruct(classical_dec _) in E;try discriminate E;unfold gas_cell in Cell;rewrite Cell in E;injection E;auto.
Qed.
Definition bounded_count_at {F} (s:state 64 F) key limit :=
exists tab pos,has_word s key tab /\ leaf_table_slot s tab 24 pos /\ w2n pos<=limit.
End QwR.

Module Qid.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaO QgT QaF Qhm QT QN QQ QcG Qq1.
Open Scope N_scope.

Import Qax Qf4 QdG.
Import Q1m.
Import Ast.
Import QL4 QbV QrO QgF.
Import QU7 Qaih QtU.
Local Opaque guest_table.
Import Qa2D Qy9.
Import Qa1q.
Import QDm.
Import QzD QakD QaHQ Qasg Qbq2 QaM3 QyE Qd0 QaL QU Qcy QcE QaD QaC QaT.
Import QwR QW0 QJ QaK6 Qbc1.
Definition inner_storage_row:=39574808182400116173612634423837770635795690903279918597762178438791.
Definition inner_storage_work := storage_scan_cost inner_storage_row (layout_capacity 32).
Definition inner_region (p:prog 64) := match p with
| Dec key _ _ _=>if decide(key=strlit "icap") then Some inner_storage_work else None
| _=>None end.
Definition account_scan_region:=List.hd Skip (declarations_for (strlit "cap") (function_body guestFn_update_builder_from_tx)).
Definition account_scan_body:=match account_scan_region with Dec _ _ _ (Dec _ _ _ (Seq (While _ b) _))=>b|_=>Skip end.
Definition storage_outer_tail:=match account_scan_region with Dec _ _ _ (Dec _ _ _ (Seq _ q))=>q|_=>Skip end.
Definition prep_storage_scan:=match storage_outer_tail with Dec _ _ _ p=>p|_=>Skip end.
Definition storage_outer_body:=match prep_storage_scan with Seq _ (Seq _ (Seq (While _ b) _))=>b|_=>Skip end.
Definition outer_guard:=table_guard (strlit "i") (strlit "cap").
Definition layout_row_quote:=region_quote inner_region (fun _ _=>None) builder_calls.
Definition scan_control b:= (nested_stride (strlit "i") b,nested_stride (strlit "cap") b,arena_check incorporation_effects b).
Example builder_outer_controls : (scan_control account_scan_body,scan_control storage_outer_body) =
((Some 1,Some 0,true),(Some 1,Some 0,true)).
Proof. vm_compute;reflexivity. Qed.
Definition table_layout_at {F} (s:state 64 F) key size stride :=
exists tab keys nodes order pos cap,has_word s key tab /\ insertion_table_layout s tab keys nodes order pos size stride cap.
Definition layout_at_site {F} root (start:state 64 F) p key size stride :=
forall st,reached root start p st -> mapped st -> guest_arenas st -> table_layout_at st key size stride.
Record builder_tables {F} root (start:state 64 F) : Prop := {
account_rows_layout:layout_at_site root start account_scan_region (strlit "aw") 20 24;
outer_rows_layout:layout_at_site root start prep_storage_scan (strlit "outer") 20 24;
inner_rows_layout:layout_at_site root start builder_storage_scan (strlit "inner") 32 32 }.

Definition count_at_site {F} root (start:state 64 F) p key limit :=
forall st,reached root start p st -> mapped st -> guest_arenas st -> bounded_count_at st key limit.
Record builder_counts {F} root (start:state 64 F) : Prop := {
account_count_bound:count_at_site root start account_scan_region (strlit "aw") (layout_capacity 24);
outer_count_bound:count_at_site root start prep_storage_scan (strlit "outer") (layout_capacity 24);
inner_count_bound:count_at_site root start builder_storage_scan (strlit "inner") (layout_capacity 32) }.









Local Opaque account_scan_body storage_outer_body region_quote inner_region inner_storage_work.







Definition account_row_work:=4971464577897956904444706464591755261817862782776706785066877.
Definition outer_row_work:=138323887874342188455935734082553391652535524425380038758746851950376662625.
End Qid.

Module QHh.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaO QgT QaF Qhm QT QN QQ QcG Qq1.
Open Scope N_scope.

Import Qax Qf4 QdG.
Import Q1m.
Import Ast.
Import QL4 QbV QrO QgF.
Import QU7 Qaih QtU.
Local Opaque guest_table.
Import Qa2D Qy9.
Import Qa1q.
Import QDm.
Import QzD QakD QaHQ Qasg Qbq2 QaM3 QyE Qd0 QaL QU Qcy QcE QaD QaC QaT.
Import QwR QW0 QJ QaK6 Qbc1.
Import Qid Q4G.
Definition outer_scan_cost row limit b :=statement_steps (While outer_guard b)+(statement_steps (While outer_guard b)+row)*limit.
Lemma scan_then_tail {F} root (start s:state 64 F) b q pos row last limit :
scan_control b=(Some 1,Some 0,true) ->
contextual_budget (reached_ordered root start) b row -> contextual_budget (reached_ordered root start) q last ->
reached root start (Seq (While outer_guard b) q) s -> mapped s -> guest_arenas s ->
has_word s (strlit "i") (n2w 0) -> has_word s (strlit "cap") pos -> w2n pos<=limit ->
work_at s (Seq (While outer_guard b) q) (1+(outer_scan_cost row limit b+last)).
Proof.
intros Check Body Tail R M A Zero Upper Fit.
set (loop:=While outer_guard b).
assert (S:arena_check incorporation_effects b=true) by exact (f_equal snd Check).
pose proof (arena_check_sound _ (@incorporation_effects_sound F) b S) as Effect.
apply seq_work_after.
- intros r t k Run Good W;unfold outer_scan_cost.
eapply N.le_trans;[|apply N.add_le_mono_l,N.mul_le_mono_l;exact (N.le_trans _ _ _ (signed_scan_distance_zero pos) Fit)].
eapply (@scan_from_header F root start (strlit "i") (strlit "cap") b row (@guest_arenas F)).
+ intros;assumption.
+ intros st u Map Ordered B;exact (Effect (dec_clock st) u None Map Ordered B I).
+ exact (f_equal (fun x=>fst(fst x)) Check).
+ exact (f_equal (fun x=>snd(fst x)) Check).
+ exact (reached_child _ _ _ _ _ _ R (seq_left_run _ _ _)).
+ exact M.
+ exact A.
+ exact Zero.
+ exact Upper.
+ intros st v Rc Map Ordered _ _ _ r' t' j;exact (Body st r' t' j (conj Rc Ordered) Map).
+ exact Run.
+ exact Good.
+ exact W.
- intros u Run r t k;apply (Tail u r t k);[split|exact(mapped_preserved _ _ _ _ Run M)].
+ exact(reached_child _ _ _ _ _ _ R (seq_right_run _ _ _ _ Run)).
+ exact(while_arenas _ _ Effect s u None M A Run I).
Qed.
Definition builder_exit:prog 64:=panLang.Return (panLang.Const(n2w 0)).
Definition table_length_arg key:exp 64:=panLang.Load One (increment key (n2w 24)).
Definition set_outer_count:prog 64:=Assign Local (strlit "cap") (table_length_arg (strlit "outer")).
Definition reset_outer_index:prog 64:=Assign Local (strlit "i") (panLang.Const(n2w 0)).
Definition outer_scan_end:=Seq (While outer_guard storage_outer_body) builder_exit.
Example prep_shape:prep_storage_scan=Seq set_outer_count (Seq reset_outer_index outer_scan_end).
Proof. reflexivity. Qed.
Definition storage_prep_work:=1+(statement_steps set_outer_count+
(1+(statement_steps reset_outer_index+(1+(outer_scan_cost outer_row_work (layout_capacity 24) storage_outer_body+statement_steps builder_exit))))).
Local Opaque guest_table incorporation_effects storage_outer_body account_scan_body.
Local Opaque storage_row_quote layout_row_quote inner_storage_row outer_row_work account_row_work.
Lemma builder_exit_bound {F} root (start:state 64 F):
contextual_budget (reached_ordered root start) builder_exit (statement_steps builder_exit).
Proof. intros s r t k _ _ _ _ W;rewrite source_work_unfold in W;cbn [builder_exit work_layer] in W;injection W as <-;reflexivity. Qed.
End QHh.

Module QagY.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaO QgT QaF Qhm QT QN QQ QcG Qq1.
Open Scope N_scope.

Import Qax Qf4 QdG.
Import Q1m.
Import Ast.
Import QL4 QbV QrO QgF.
Import QU7 Qaih QtU.
Local Opaque guest_table.
Import Qa2D Qy9.
Import Qa1q.
Import QDm.
Import QzD QakD QaHQ Qasg Qbq2 QaM3 QyE Qd0 QaL QU Qcy QcE QaD QaC QaT.
Import QwR QW0 QJ QaK6 Qbc1.
Import Qid Q4G.
Import QHh QRY.
Definition outer_table_arg:exp 64:=panLang.Load One (Op asm.Add [Var Global(strlit "ts");panLang.Const(n2w 32)]).
Example storage_tail_shape: storage_outer_tail=Dec (strlit "outer") One outer_table_arg prep_storage_scan.
Proof. reflexivity. Qed.
Definition storage_tail_cost:=statement_steps storage_outer_tail+storage_prep_work.


Definition after_account_count := Dec (strlit "i") One (panLang.Const(n2w 0)) (Seq (While outer_guard account_scan_body) storage_outer_tail).
Example account_scan_shape:account_scan_region=Dec (strlit "cap") One (table_length_arg (strlit "aw")) after_account_count.
Proof. reflexivity. Qed.


Local Opaque layout_row_quote account_scan_body account_row_work region_quote storage_tail_cost.


Definition account_table_arg:exp 64:=panLang.Load One (Op asm.Add [Var Global(strlit "ts");panLang.Const(n2w 16)]).
Definition builder_after_index:=Dec (strlit "aw") One account_table_arg account_scan_region.
Definition builder_program:=function_body guestFn_update_builder_from_tx.
Example builder_entry_shape:builder_program=Dec (strlit "idx") One (Var Global(strlit "bal_index")) builder_after_index.
Proof. reflexivity. Qed.
End QagY.

Module QVD.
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
Import Qib Qh8 Qcy QN QT QJ Qaf Qay QAh QU Qaa QY Qbc.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_merge_tx_into_block).
Import asm.
Import QbbU QN4 QaD Qys Qaj Qbq.
Import QbjE QGt QeT Qdg Qau Qbp Qcz.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import QSq QaRI QaJ QaR Qys Qam QZ QaA Qau Qah.
Import Qid QHh QagY QaT QaL Qgu QwR Qh2 QAh.
Import Qac.
Lemma empty_builder_storage_frame {F}(s t:state 64 F)tx tab rv:
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->leaf_table_slot s tx 32 tab ->
gas_cell s tab 24=Word(n2w 0) ->evaluate(storage_outer_tail,s)=(Some(panSem.Return rv),t) ->
state_frame t=state_frame s.
Proof.
intros Ts Slot Count Run;rewrite storage_tail_shape in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & u & Read & Prep & ->).
change(eval s(field_load "ts" 32)=Some v)in Read;rewrite(field_load_value s "ts" tx 32 tab Ts Slot)in Read;injection Read as <-.
rewrite prep_shape in Prep.
destruct(returning_sequence set_outer_count _ _ _ _ eq_refl Prep)as(mid & AssignCap & Tail).
rewrite evaluate_eqn in AssignCap;cbn [set_outer_count evaluate_body]in AssignCap.
lazymatch type of AssignCap with context[eval ?st ?exp]=>destruct(eval st exp)as[c|]eqn:LoadedValue;[|discriminate AssignCap];
assert(O:has_word st(strlit "outer")tab)by(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)end.
unfold table_length_arg in LoadedValue;cbn[eval]in LoadedValue;rewrite(increment_eval _ _ _ (n2w 24) O)in LoadedValue.
change(mem_load One (tab+n2w 24)%w (memaddrs s)(memory s)(structs s)=Some c)in LoadedValue.
cbn[mem_load mem_load_f]in LoadedValue;destruct(classical_dec _)in LoadedValue;[|discriminate LoadedValue].
unfold gas_cell in Count;cbn[set_var set_locals memory]in LoadedValue;rewrite Count in LoadedValue;injection LoadedValue as <-.
destruct(is_valid_value _ _ _ _)in AssignCap;[injection AssignCap as <-|discriminate AssignCap].
destruct(returning_sequence reset_outer_index _ _ _ _ eq_refl Tail)as(last & Reset & Finish).
rewrite evaluate_eqn in Reset;cbn[reset_outer_index evaluate_body eval]in Reset;destruct(is_valid_value _ _ _ _)in Reset;[injection Reset as <-|discriminate Reset].
unfold outer_scan_end in Finish;rewrite evaluate_eqn in Finish;cbn[evaluate_body]in Finish;rewrite fix_clock_evaluate in Finish.
rewrite(evaluate_eqn(While _ _))in Finish;cbn[evaluate_body outer_guard QaHQ.table_guard eval set_var set_locals locals]in Finish;rewrite !FLOOKUP_UPDATE in Finish;cbn[negb]in Finish.
rewrite evaluate_eqn in Finish;injection Finish as _ <-;reflexivity.
Qed.
End QVD.

Module Qbfn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdp Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfq Qe4 Qgh QhF Qt2 QcO.
Import QcS Qcf Qe8 Qcr QaC QmU QmF Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp5 Qi2.
Import panLang.
Import QjZ Qei QbG Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe QaZ Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam.
Import QdA QjZ Qe4 Qjq.
Import Qap QcN.
Import QU8 QWn QAn Qey.
Import QVB Qi9.
Import QRS QWA.
Import Q6M QSQ QHm QWM Qi6 QcC QaP Qai Qbb Qbv Qaf QG Qav.
Import Qpt QmD Qak6 Qdr QfQ QZ.
Import Qb2 QfL QaE QayV QaxO Qdh QaJ Qbw QaR QaG.
Import QayF Qbj Qawg QaX Qar.
Import Qys Qcq Qe0 Qn2 Qah.
Import Qfk QbG.
Import Qfw.
Import Qatt Qaxr Qhq Qab.
Import QaHM QarG Qau Qaj QY.
Import Qtv Qbx Qa1.
Import QLQ QMR QaFx Qbp Qag QbQ Qfx.
Import Qv0 Qhw Qb6 QaY Qaa Ql6.
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Local Abbreviation keyexp:=(Var Local(strlit "addr"):exp 64).
Local Abbreviation one:=(Const(n2w 1):exp 64).
Lemma withdraw_record_read {F}(s t:state 64 F)bo arr idx w addr rv:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M W Lo Hi A Run;destruct(returning_sequence(withdrawal_write_call BlockRead keyexp one)_ s t rv eq_refl Run)as(u & SetIt & End).
apply(tables_at_frame u t _ _ _ _ (direct_return_frame _ _ _ _ End));exact(withdraw_write_return s u bo arr idx w BlockRead keyexp one addr(n2w 1) M W Lo Hi A eq_refl SetIt).
Qed.
Theorem withdraw_optional_tables {F}(s t:state 64 F)bo arr idx w addr rv:
mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->withdrawal_tables en bo arr idx w ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->withdrawal_tables last bo arr idx w) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M W Lo Hi A Witness Run.
destruct(returning_sequence(mark_read_call 8 "addr") _ s t rv eq_refl Run)as(u & Mark & Tail).
pose proof(withdraw_write_return s u bo arr idx w TransactionRead keyexp one addr(n2w 1) M W Lo Hi A eq_refl Mark)as U.
assert(Au:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Mark);exact A).
assert(Here:reached opt s (after_account_mark opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(mapped_preserved _ _ _ _ Mark M)as Mu.
destruct(optional_tail_reached_or_mark _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m & z & fin & v & Frame & Key & Again & Block & Rest & Final)].
- exact(tables_at_frame u t _ _ _ _ Frame U).
- assert(Mm:mapped m)by(change(mapped(state_frame m));rewrite Frame;exact Mu).
pose proof(withdraw_write_return m z bo arr idx w TransactionRead keyexp one addr(n2w 1) Mm (tables_at_frame u m _ _ _ _ Frame U)Lo Hi Key eq_refl Again)as Zt.
assert(Az:has_word z(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Again);exact Key).
pose proof(mapped_preserved _ _ _ _ Again Mm)as Mz.
destruct(block_lookup_frame_reached_read _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en & f & before & last & r & Site & Entry & Ae & Record & Exit & Ab & Visit & End & Last)].
+ exact(tables_at_frame z t _ _ _ _(eq_trans Final Same)Zt).
+ assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mz).
pose proof(withdraw_record_read en f bo arr idx w addr r Me (tables_at_frame z en _ _ _ _ Entry Zt) Lo Hi Ae Record)as Ft.
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,End in Time.
exact(tables_at_frame last t _ _ _ _(eq_trans Final Last)(Witness before last v Visit(tables_at_frame f before _ _ _ _ Exit Ft)End Time)).
Qed.
End Qbfn.

Module Qpx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ Qap Qdc.
Import QcN QsP QhN QcT QdZ QaV QdU Qbm QaA.
Import QrZ Qrv QmX Qns Qnq Qew Qbr QkS.
Local Opaque functions keeps_key Qah.entry_ok after_fork_routine forallb.
Import QJa Qcb QhY Qhe.
Import Qia QtI QfQ QbF.
Theorem output_nibble_order input ctxt s0 k out p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out p u ->allocated_before_block u nibble_key 64.
Proof.
intros D start At Later;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct output_init_after_tail as(Closed & Good & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Good Bad At)as(q & st & K & Reach & Sub).
pose proof(reached_selected tail_marker _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_block_nibble input ctxt s0 k st D Reach)as(bs & ptr & B & P & Fit).
pose proof(reached_trans _ _ _ _ _ _ Sub Later)as Full;pose proof(path_code _ _ C _ _ Reach)as Cs.
assert(Stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true)by(vm_compute;reflexivity).
exists bs,ptr;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) Full));exact B|split;[rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ Cs Stable Full));exact P|exact Fit]].
Qed.
End Qpx.

Module Qbmp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdp Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfq Qe4 Qgh QhF Qt2 QcO.
Import QcS Qcf Qe8 Qcr QaC QmU QmF Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp5 Qi2.
Import panLang.
Import QjZ Qei QbG Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe QaZ Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam.
Import QdA QjZ Qe4 Qjq.
Import Qap QcN.
Import QU8 QWn QAn Qey.
Import QVB Qi9.
Import QRS QWA.
Import Q6M QSQ QHm QWM Qi6 QcC QaP Qai Qbb Qbv Qaf QG Qav.
Import Qpt QmD Qak6 Qdr QfQ QZ.
Import Qb2 QfL QaE QayV QaxO Qdh QaJ Qbw QaR QaG.
Import QayF Qbj Qawg QaX Qar.
Import Qys Qcq Qe0 Qn2 Qah.
Import Qfk QbG.
Import Qfw.
Import Qatt Qaxr Qhq Qab.
Import QaHM QarG Qau Qaj QY.
Import Qtv Qbx Qa1.
Import QLQ QMR QaFx Qbp Qag QbQ Qfx.
Import Qv0 Qhw Qb6 QaY Qaa Ql6.
Import Qe9 Qan Qcx QcB QcX Qcg Qe3 Qff QaOT.
Import SourceSemantics.
Import Qcb.
Import Qil Qbfn Qpx QbF Qak.
Local Opaque guestAst guest_table.
Theorem output_withdrawal_optional input ctxt s0 k out s t bo arr idx w addr lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out (function_body guestFn_get_account_optional)s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->withdrawal_tables t bo arr idx w.
Proof.
intros D start Out Site St Order Lo Hi A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
apply(withdraw_optional_tables s t bo arr idx w addr rv (path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site)) St Lo Hi A);[|exact Run].
intros en last v Here W End Ct;pose proof(reached_trans _ _ _ _ _ _ Site Here)as Visit.
destruct(output_nibble_order input ctxt s0 k out _ en D Out Visit)as(bs & nib & B & Nib & Above).
pose proof W as(hp & a & d & e & H & Al & Top & Sk & J & Cap & Bs & _);rewrite Bs in B;injection B as <-.
exact(withdrawal_witness_tables input ctxt s0 k en last bo arr idx w nib lower v D (reached_trans _ _ _ _ _ _ Out Visit)W Order Nib Above U P End ltac:(lia)).
Qed.
End Qbmp.

Module QwG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdp Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfq Qe4 Qgh QhF Qt2 QcO.
Import QcS Qcf Qe8 Qcr QaC QmU QmF Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp5 Qi2.
Import panLang.
Import QjZ Qei QbG Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe QaZ Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam.
Import QdA QjZ Qe4 Qjq.
Import Qap QcN.
Import QU8 QWn QAn Qey.
Import QVB Qi9.
Import QRS QWA.
Import Q6M QSQ QHm QWM Qi6 QcC QaP Qai Qbb Qbv Qaf QG Qav.
Import Qpt QmD Qak6 Qdr QfQ QZ.
Import Qb2 QfL QaE QayV QaxO Qdh QaJ Qbw QaR QaG.
Import QayF Qbj Qawg QaX Qar.
Import Qys Qcq Qe0 Qn2 Qah.
Import Qfk QbG.
Import Qfw.
Import Qatt Qaxr Qhq Qab.
Import QaHM QarG Qau Qaj QY.
Import Qtv Qbx Qa1.
Import QLQ QMR QaFx Qbp Qag QbQ Qfx.
Import Qv0 Qhw Qb6 QaY Qaa Ql6.
Import Qe9 Qan Qcx QcB QcX Qcg Qe3 Qff QaOT.
Import SourceSemantics.
Import Qcb.
Import Qmw Qw0.
Definition empty_account_family (f:mlstring):=existsb(fun g=>bool_decide(f=strlit g))["acct_empty";"acct_new";"alloc";"trap_with"].
Example empty_withdrawal_globals:forallb(fun k=>forallb(Qah.entry_ok k empty_account_family)(functions guestAst)&&keeps_key k empty_account_family empty_sender_call)withdrawal_globals=true.
Proof. vm_compute;reflexivity. Qed.
Theorem withdrawal_empty_account {F}(start s t:state 64 F)bo arr idx w:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start empty_sender_call s ->
withdrawal_tables s bo arr idx w ->evaluate(empty_sender_call,s)=(None,t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M Base Site St Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof St as(hp & a & d & e & Hp & Al & Hi & Sk & J & Cap & Bs & Ts & Low & Key & Past & Gap & Fit & Floor & Bgap & Btend & Lr & Lw & Ls & End & _).
assert(Range:heap_in_range s).
{ exists hp;split;[exact Hp|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(heap_run_post QG.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(empty_sender_call,s)Site eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(next & Pt & _ & Top & Align).
destruct(returning_local_call s t (Some(strlit "a"))(strlit "acct_empty")[]Run)as(pc & ls & rt & rv & z & (vs & Args & Look & Nz) & Body & Frame & L).
rewrite(proj1 Ms)in Look;destruct(tx_heap_env_sound(w2n hp)(strlit "acct_empty") eq_refl vs pc ls rt Look (dec_clock s) z _ Ms ltac:(exists hp;split;[exact Hp|lia]) Body)as(other & Pn & Size & Bound).
assert(Pt':heap_ptr_at t other)by(change(heap_ptr_at(state_frame t)other);rewrite Frame;exact Pn).
unfold heap_ptr_at in Pt';rewrite Pt in Pt';injection Pt' as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(tables_across_journal_frame s t bo arr idx w hp next St Hp Pt Align (conj Size Bound));try assumption.
- intros key In;pose proof empty_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All key In);apply andb_true_iff in All as(OK & Check);exact(run_keeps_key _ _ OK (_,s)(proj1 Ms) Check _ _ Run).
- intros x Old _;apply(empty_sender_call_frame s t hp Ms Hp Hi Run);lia.
Qed.
End QwG.

Module QG3.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQt Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import QDe Qa0l QaY0 Qae Qad QaB Qa0.
Import Qa37 QazP QaA QZ Qpt QRS QHm QU.
Import Qao QaNg QaD Qa38 QaSG QapE Qao6 QaXG Qi9 QSQ Q6M QG QJ Qaf Qau Qcz Qab Qa2Y.
Import Qe0 QmD Qdr Q2Y.
Lemma request_output_same {F}(s t:state 64 F) bo arr idx:
memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
request_output_state s bo arr idx ->request_output_state t bo arr idx.
Proof.
intros W G D B (hp & buf & bs & tab & H & Sk & Lo & Gap & Fields & Rows).
exists hp,buf,bs,tab;split;[unfold heap_ptr_at;rewrite G;exact H|split;[rewrite G;exact Sk|split;[exact Lo|split;[exact Gap|split]]]].
- exact(output_fields_same s t bo _ _ G W D Fields).
- apply(block_middle_frame s t hp bs tab _ Rows);try assumption;intros;now rewrite ?G,?W.
Qed.


Lemma request_output_append {F}(s t:state 64 F)bo arr idx rv:
mapped s ->request_output_state s bo arr idx ->w2n idx<8 ->
evaluate(function_body guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->
request_output_state t bo arr (idx+n2w 1)%w.
Proof.
intros M (hp & buf & bs & tab & H & Sk & Lo & Gap & (B & BoEnd & (old & Ptr & Fit & Hi) & Fields) & Rows) Count Run.
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
destruct(Fields 56 arr (or_introl eq_refl))as(_ & A).
destruct(Fields 64 idx (or_intror(or_introl eq_refl)))as(_ & I).
destruct(append_returns_scalar_length s t rv Run)as(len & Len).
destruct(returning_append_owned s t hp bo arr idx bs tab (request_output_regions buf bo arr) len rv M H Hi Len B A I ltac:(lia) Fit Count
(or_intror(or_introl(conj eq_refl eq_refl))) (or_intror(or_intror(conj eq_refl eq_refl))) Rows Run)as(next & Hp & Size & G & Inc & Addr & Kept).
exists next,buf,bs,tab;split;[exact Hp|split;[rewrite G,FLOOKUP_UPDATE;exact Sk|split;[exact Lo|split;[exact Gap|split;[|exact Kept]]]]].
split;[rewrite G,FLOOKUP_UPDATE;exact B|split;[exact BoEnd|split;[exists next;split;[exact Hp|lia]|]]].
intros j v [E|[E|[]]];inversion E;subst;split;first [lia|assumption].
Qed.
End QG3.

Module Qcv0.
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
Import QT QU QaI QaT QN QbQ Qa8 QoE Qng QdQ Qa0 QZ Qau.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QlC Qa8 QaF QaO QtQ Qf4 QIj Qkl Qft Qdt Qaj QY.
Import Qfj Qbx QaL QaA QQ Qag Qah.
Definition deposit_offset k (off:N):exp 64:=if off=?0 then Var Local(strlit k) else Op Add[Var Local(strlit k);Const(n2w off)].
Definition deposit_chunks:list(N*N*N):=[(0,192,48);(48,288,32);(80,352,8);(88,416,96);(184,544,8)].
Definition copy_deposit_chunk (chunk:N*N*N):prog 64:=let '(dst,src,len):=chunk in
copy_call (deposit_offset "out" dst)(deposit_offset "data" src)(Const(n2w len)).
Definition deposit_copies chunks:prog 64:=List.fold_right (fun c q=>Seq(copy_deposit_chunk c)q)(panLang.Return(Const(n2w 0)))chunks.
Lemma eval_deposit_offset {F}(s:state 64 F)k off base:
has_word s(strlit k)base ->eval s(deposit_offset k off)=Some(ValWord(base+n2w off)%w).
Proof.
intros V;unfold deposit_offset;destruct(off=?0)eqn:E.
- apply N.eqb_eq in E;subst;rewrite(proj1 WORD_ADD_0);exact V.
- cbn[eval extra.OPT_MMAP];unfold has_word in V;rewrite V;change(Some(ValWord(base+(n2w off+n2w 0))%w)=Some(ValWord(base+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Theorem deposit_copies_frame {F} chunks (s t:state 64 F)out rv:
Forall(fun c:N*N*N=>fst(fst c)<192 /\fst(fst c)+snd c<=192)chunks ->
code s=guest_table ->has_word s(strlit "out")out ->w2n out+192<=dimword 64 ->
evaluate(deposit_copies chunks,s)=(Some(panSem.Return rv),t) ->unchanged_around_bytes s t (w2n out)192.
Proof.
intros Valid;revert s;induction Valid as[|[[dst src] len] more Fits All IH];intros s C Out Room Run.
- change(evaluate(panLang.Return(Const(n2w 0)),s)=(Some(panSem.Return rv),t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;injection Run as _ <-;unfold unchanged_around_bytes;intros;reflexivity.
- cbn[fst snd]in Fits.
destruct(returning_sequence (copy_deposit_chunk(dst,src,len))(deposit_copies more) s t rv eq_refl Run)as(u & Copy & Tail).
assert(Off:w2n(out+n2w dst)%w=w2n out+dst).
{ apply frame_slot_offset;lia. }
destruct(Qfj.copy_call_range s u (deposit_offset "out" dst)(deposit_offset "data" src)(Const(n2w len)) _ len C (eval_deposit_offset s "out" dst out Out) eq_refl
ltac:(change(dimword 64)with 18446744073709551616;lia) ltac:(rewrite Off;lia) Copy)as(L & Write).
pose proof(IH u (eq_trans(evaluate_code_invariant _ _ _ _ Copy)C) ltac:(unfold has_word;rewrite L;exact Out) Room Tail)as Rest.
intros a Away;rewrite Rest by exact Away;apply Write;rewrite Off;destruct Away;[left|right];lia.
Qed.
End Qcv0.

Module QbVe.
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
Import QT QU QaI QaT QN QbQ Qa8 QoE Qng QdQ Qa0 QZ Qau.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QlC Qa8 QaF QaO QtQ Qf4 QIj Qkl Qft Qdt QY.
Import Qcv0 QcP Qha Qbp Qag QaM Qaj QER QJ Qaf Qfx Qat Qba Qad Qae QaA Qac.
Definition deposit_effect {F}(s t:state 64 F)(out:word 64):=globals t=globals s /\unchanged_around_bytes s t(w2n out)192.
Definition deposit_phase (p:prog 64):=forall F(s t:state 64 F)hp out rv,code s=guest_table ->heap_ptr_at s hp ->
has_word s(strlit "mark")hp ->has_word s(strlit "out")out ->w2n out+192<=dimword 64 ->
evaluate(p,s)=(Some(panSem.Return rv),t) ->deposit_effect s t out.
Lemma deposit_effect_transport {F}(s t u z:state 64 F)out:
memory_globals u=memory_globals s ->memory_globals t=memory_globals z ->deposit_effect u z out ->deposit_effect s t out.
Proof. intros A B(G & W);injection A as Mu Gu;injection B as Mt Gt;split;[congruence|intros a L;rewrite Mt,<-Mu;exact(W a L)]. Qed.
Lemma deposit_phase_seq p q:arithmetic_read_only(arithmetic_reader 8)p=true ->
framed(strlit "mark")p=true ->framed(strlit "out")p=true ->deposit_phase q ->deposit_phase(Seq p q).
Proof.
intros Read Mark Output Tail F s t hp out rv C H K O Room Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,s))as[[r|]u]eqn:Left;pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 8)p Read s u _ C Left)as Data.
- injection Run as -> <-;injection Data as Mu Gu;split;[exact Gu|intros a _;rewrite Mu;reflexivity].
- apply(deposit_effect_transport s t u t out Data eq_refl);apply(Tail F u t hp out rv (eq_trans(evaluate_code_invariant _ _ _ _ Left)C)).
+ unfold heap_ptr_at;rewrite(f_equal snd Data:globals u=globals s);exact H.
+ unfold has_word;rewrite(framed_sound _ _ Mark _ _ _ Left Logic.I);exact K.
+ unfold has_word;rewrite(framed_sound _ _ Output _ _ _ Left Logic.I);exact O.
+ exact Room.
+ exact Run.
Qed.
Lemma deposit_phase_dec key sh e q:key<>strlit "mark" ->key<>strlit "out" ->deposit_phase q ->deposit_phase(Dec key sh e q).
Proof.
intros X Y Tail F s t hp out rv C H K O Room Run.
destruct(returning_declaration_frame _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(v & last & At & Body & Close).
apply(deposit_effect_transport s t (set_var key v s) last out eq_refl (f_equal (@memory_globals F) Close)).
apply(Tail F (set_var key v s) last hp out rv C H);try assumption;unfold has_word,set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma deposit_phase_bind key sh f args q:key<>strlit "mark" ->key<>strlit "out" ->arithmetic_reader 8 f=true ->
deposit_phase q ->deposit_phase(DecCall key sh f args q).
Proof.
intros X Y Allowed Tail F s t hp out rv C H K O Room Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & v & z & last & Args & Look & Call & Body & ->).
rewrite C in Look;pose proof(arithmetic_reader_sound 8 f Allowed vs pc ls rt Look (set_locals ls(dec_clock s)) z _ C Call)as Data.
set(mid:=set_var key v(set_locals(locals s)z))in *.
assert(M:memory_globals mid=memory_globals s)by exact Data.
apply(deposit_effect_transport s _ mid last out M eq_refl).
apply(Tail F mid last hp out rv (eq_trans(evaluate_code_invariant _ _ _ _ Call)C)).
- unfold heap_ptr_at;rewrite(f_equal snd M:globals mid=globals s);exact H.
- unfold mid,has_word,set_var;cbn[ set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- unfold mid,has_word,set_var;cbn[ set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- exact Room.
- exact Body.
Qed.
End QbVe.

Module QbrD.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQt Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qa0l QaY0 Qae Qad Qa0.
Import Qa37 QazP Qpt QRS QU.
Import Qao QaNg QaD Qa38 QaSG QapE Qao6 QaXG Qi9 QSQ Q6M QG QJ Qaf Qau Qcz Qab Qa2Y.
Import Qe0 QmD Q2Y.
Import QaKv QZ QY Qdr QHm.
Import QaoC QDe Qfj Qba QaB QaA Qha QlC Qbx.

Import QbVe.
Import QsB QaM Qfx QDe QaB QaoC Qba Qaf Qaa.
Import Qac QG QcR Qau QaY Qbt Qbp Qag QG3 QmD.
Section ReturningOutput.
Context {F}(start:state 64 F) (lower:N)(bo arr idx:word 64).
Local Abbreviation root:=QG.entry_call.
Local Abbreviation output s:=(request_output_state s bo arr idx).














End ReturningOutput.
End QbrD.

Module Qbu6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdp Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfq Qe4 Qgh QhF Qt2 QcO.
Import QcS Qcf Qe8 Qcr QaC QmU QmF Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp5 Qi2.
Import panLang.
Import QjZ Qei QbG Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe QaZ Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam.
Import QdA QjZ Qe4 Qjq.
Import Qap QcN.
Import QU8 QWn QAn Qey.
Import QVB Qi9.
Import QRS QWA.
Import Q6M QSQ QHm QWM Qi6 QcC QaP Qai Qbb Qbv Qaf QG Qav.
Import Qpt QmD Qak6 Qdr QfQ QZ.
Import Qb2 QfL QaE QayV QaxO Qdh QaJ Qbw QaR QaG.
Import QayF Qbj Qawg QaX Qar.
Import Qys Qcq Qe0 Qn2 Qah.
Import Qfk QbG.
Import Qfw.
Import Qatt Qaxr Qhq Qab.
Import QaHM QarG Qau Qaj QY.
Import Qtv Qbx Qa1.
Import QLQ QMR QaFx Qbp Qag QbQ Qfx.
Import Qv0 Qhw Qb6 QaY Qaa Ql6.
Import Qe9 Qan Qcx QcB QcX Qcg Qe3 Qff QaOT.
Import SourceSemantics.
Import Qcb.
Import Qil Qbfn Qpx QbF Qak.
Local Opaque guestAst guest_table.
Import Qbmp QwG Qmw Qeu.
Theorem output_withdrawal_account input ctxt s0 k out s t bo arr idx w addr lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out (function_body guestFn_get_account)s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->withdrawal_tables t bo arr idx w.
Proof.
intros D start Out Site W Order Lo Hi A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
rewrite get_account_shape in Run,Site.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in A;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Z:withdrawal_tables z bo arr idx w).
{ apply(output_withdrawal_optional input ctxt s0 k out en z bo arr idx w addr lower v D Out Here (tables_at_frame s en _ _ _ _ eq_refl W) Order Lo Hi eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
pose proof(tables_at_frame z b _ _ _ _ eq_refl Z)as B.
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
apply(tables_at_frame mid t _ _ _ _(eq_trans Exit(direct_return_frame _ _ _ _ End))).
destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact B].
assert(E:reached output_init out empty_sender_call b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ empty_sender_call Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
exact(withdrawal_empty_account start b mid bo arr idx w M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Out E)B Call).
Qed.
End Qbu6.

Module QbrE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdp Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfq Qe4 Qgh QhF Qt2 QcO.
Import QcS Qcf Qe8 Qcr QaC QmU QmF Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp5 Qi2.
Import panLang.
Import QjZ Qei QbG Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe QaZ Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam.
Import QdA QjZ Qe4 Qjq.
Import Qap QcN.
Import QU8 QWn QAn Qey.
Import QVB Qi9.
Import QRS QWA.
Import Q6M QSQ QHm QWM Qi6 QcC QaP Qai Qbb Qbv Qaf QG Qav.
Import Qpt QmD Qak6 Qdr QfQ QZ.
Import Qb2 QfL QaE QayV QaxO Qdh QaJ Qbw QaR QaG.
Import QayF Qbj Qawg QaX Qar.
Import Qys Qcq Qe0 Qn2 Qah.
Import Qfk QbG.
Import Qfw.
Import Qatt Qaxr Qhq Qab.
Import QaHM QarG Qau Qaj QY.
Import Qtv Qbx Qa1.
Import QLQ QMR QaFx Qbp Qag QbQ Qfx.
Lemma withdraw_empty_destroy {F}(s t:state 64 F)bo arr idx w ret:mapped s ->withdrawal_tables s bo arr idx w ->
evaluate(function_body guestFn_destroy_storage,s)=(Some(panSem.Return ret),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M S Run;pose proof(destroy_storage_empty_frame s t ret M(withdrawal_tables_empty _ _ _ _ _ S)Run)as Data;injection Data as Mem Gl.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);exact(withdrawal_tables_same bo arr idx w s t Mem Gl D B S).
Qed.
Lemma withdrawal_destroy_account {F}(s t:state 64 F)bo arr idx w addr ret:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_destroy_account,s)=(Some(panSem.Return ret),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M S Lo Hi A Run.
destruct(returning_sequence(withdraw_call(strlit "destroy_storage")[Var Local(strlit "addr")]) _ s t ret eq_refl Run)as(u & Clear & Rest).
destruct(withdraw_unary s u (strlit "destroy_storage") (Var Local(strlit "addr")) (strlit "addr")(function_body guestFn_destroy_storage) addr (proj1 M)ltac:(vm_compute;reflexivity) A Clear)as(en & fin & v & E & Key & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
pose proof(tables_at_frame fin u _ _ _ _ Exit(withdraw_empty_destroy en fin bo arr idx w v Me(tables_at_frame s en _ _ _ _ Entry S)E))as U.
assert(Ku:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Clear);exact A).
destruct(returning_sequence(withdraw_call(strlit "set_account")[Var Local(strlit "addr");Const(n2w 1)]) _ u t ret eq_refl Rest)as(z & SetIt & End).
apply(tables_at_frame z t _ _ _ _(direct_return_frame _ _ _ _ End));exact(set_account_call_tables u z bo arr idx w addr(n2w 1)(Var Local(strlit "addr"))(Const(n2w 1)) (mapped_preserved _ _ _ _ Clear M)U Lo Hi Ku eq_refl SetIt).
Qed.
Theorem withdrawal_commit_tables {F}(s t:state 64 F)bo arr idx w addr val ret:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->has_word s(strlit "a")val ->
evaluate(function_body guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M S Lo Hi A V Run;destruct(returning_sequence(withdraw_call(strlit "set_account")[Var Local(strlit "addr");Var Local(strlit "a")]) _ s t ret eq_refl Run)as(u & Write & Rest).
pose proof(set_account_call_tables s u bo arr idx w addr val (Var Local(strlit "addr"))(Var Local(strlit "a")) M S Lo Hi A V Write)as U.
pose proof(mapped_preserved _ _ _ _ Write M)as Mu.
assert(Au:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Write);exact A).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Rest)as(vs & pc & ls & sh & v & mid & last & Args & L & Call & Tail & ->).
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 Mu)Call)as Data end.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & B & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Up:withdrawal_tables b bo arr idx w)by(exact(withdrawal_tables_same bo arr idx w u b Mem G D B U)).
assert(Ab:has_word b(strlit "addr")addr)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Au).
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Call Mu)).
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q b last ret eq_refl Tail)as(z & Test & End)end.
change(withdrawal_tables last bo arr idx w);apply(tables_at_frame z last _ _ _ _(direct_return_frame _ _ _ _ End)).
destruct(if_or_skip _ _ _ _ Test)as[(bit & _ & _ & Destroy)| ->];[|exact Up].
destruct(withdraw_unary b z (strlit "destroy_account") (Var Local(strlit "addr")) (strlit "addr")(function_body guestFn_destroy_account)addr (proj1 Mb)ltac:(vm_compute;reflexivity) Ab Destroy)as(en & fin & v0 & E & Addr & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mb).
exact(tables_at_frame fin z _ _ _ _ Exit(withdrawal_destroy_account en fin bo arr idx w addr v0 Me(tables_at_frame b en _ _ _ _ Entry Up)Lo Hi Addr E)).
Qed.
End QbrE.

Module Qbu7.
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
Import Qaj QN QT QU QaA QQ Qat QZ Qad Qae QaB Qab QaoC Qbx QasH Qeu Qac Qbp Q0z QmD QG3 QbrD QJ Qaf QG Qao.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import QaAJ.
Lemma copied_account_call {F}(s t:state 64 F)hp:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->evaluate(account_copy_call,s)=(None,t) ->
has_word t(strlit "a")hp /\w2n hp+56<=w2n(heap_next hp(n2w 56))<=w2n heap_limit /\deposit_heap_frame s t hp(heap_next hp(n2w 56)).
Proof. exact(fresh_account_copy_call s t hp). Qed.
End Qbu7.

Module QbKN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdp Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfq Qe4 Qgh QhF Qt2 QcO.
Import QcS Qcf Qe8 Qcr QaC QmU QmF Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp5 Qi2.
Import panLang.
Import QjZ Qei QbG Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe QaZ Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam.
Import QdA QjZ Qe4 Qjq.
Import Qap QcN.
Import QU8 QWn QAn Qey.
Import QVB Qi9.
Import QRS QWA.
Import Q6M QSQ QHm QWM Qi6 QcC QaP Qai Qbb Qbv Qaf QG Qav.
Import Qpt QmD Qak6 Qdr QfQ QZ.
Import Qb2 QfL QaE QayV QaxO Qdh QaJ Qbw QaR QaG.
Import QayF Qbj Qawg QaX Qar.
Import Qys Qcq Qe0 Qn2 Qah.
Import Qfk QbG.
Import Qfw.
Import Qatt Qaxr Qhq Qab.
Import QaHM QarG Qau Qaj QY.
Import Qtv Qbx Qa1.
Import QLQ QMR QaFx Qbp Qag QbQ Qfx.
Import Qv0 Qhw Qb6 QaY Qaa Ql6.
Import Qe9 Qan Qcx QcB QcX Qcg Qe3 Qff QaOT.
Import SourceSemantics.
Import Qcb.
Import Qil Qbfn Qpx QbF Qak.
Local Opaque guestAst guest_table.
Import Qbmp QwG Qmw Qeu.
Import QaoC QDe Qfj Qba QaB QaA QcP Qha QlC Qbx.

Import QaA Qfj Qae.
Import QasH Qfx Qeu Qac Qbp Q0z QmD QG3 QbrD Qat QJ QaZ Qdr.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import Qbu6 QbrE Qbu7 QaI.
Theorem output_withdrawal_credit input ctxt s0 k out s t bo arr idx w addr lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out credit_body s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->withdrawal_tables t bo arr idx w.
Proof.
intros D start Out Site Input Order Lo HiKey Akey U P Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo;pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & ret & z & fin & A & L & Enter & Look & Next & Rest & End & Cfin).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in A;cbn[extra.OPT_MMAP eval]in A;unfold has_word in Akey;rewrite Akey in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
change(evaluate(after_account_lookup,b)=(Some(panSem.Return rv),fin))in Rest.
change(reached output_init out after_account_lookup b)in Next.

assert(Zs:withdrawal_tables z bo arr idx w).
{ apply(output_withdrawal_account input ctxt s0 k out _ z bo arr idx w addr lower ret D Out Enter (tables_at_frame s _ _ _ _ _ eq_refl Input) Order Lo HiKey eq_refl U P Look).
pose proof(evaluate_clock _ _ _ _ Rest)as Cl;change(clock fin<=clock z)in Cl;lia. }
pose proof(tables_at_frame z b _ _ _ _ eq_refl Zs)as State.
pose proof State as(hp & block_arrays & read_arrays & write_arrays & H & Al & Hi & _).
destruct(returning_sequence account_copy_call after_account_copy b fin rv eq_refl Rest)as(u & Copy & Add).
pose proof(path_mapped _ _ _ _ Mo Next)as Mb.
destruct(copied_account_call b u hp Mb H Hi Copy)as(Ac & Range & Fr).
assert(AtU:reached output_init out after_account_copy u)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ AtU Add)as(args & add & l & sh & nb & sum & post & Args & Lk & SumAt & Plus & St & Rem & Finish & Cpost).
pose proof(return_bind_width _ _ _ _ _ u fin rv args add l sh nb sum Add Args Lk Plus)as Shape.
pose proof(path_mapped _ _ _ _ Mo AtU)as Mu;rewrite(proj1 Mu)in Lk.
lazymatch type of Plus with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "u256_add") ltac:(vm_compute;reflexivity) args add l sh Lk en sum _ (proj1 Mu) Plus)as Data end.
lazymatch type of Rem with evaluate(_,?en)=_=>set(st:=en)in * end.
assert(Word:has_word st(strlit "a")hp)by(unfold st,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ac).
assert(Nb:FLOOKUP(locals st)(strlit "nb")=Some nb)by(unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returning_sequence (Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))commit_balance st post rv eq_refl Rem)as(mid & StoreRun & After).
assert(AtMid:reached output_init out commit_balance mid)by(eapply reached_child;[exact St|apply seq_right_run;exact StoreRun]).
destruct(copied_balance_store st mid hp nb Word Nb Shape ltac:(pose proof(w2n_lt(heap_next hp(n2w 56)));lia) StoreRun)as(Gm & Keep).
assert(Fm:deposit_heap_frame b mid hp(heap_next hp(n2w 56))).
{ destruct Fr as(G & W);injection Data as Md Gd;split;[rewrite Gm;change(globals sum=globals b |+(strlit "heap_ptr",ValWord(heap_next hp(n2w 56))));rewrite Gd;exact G|intros a Old;rewrite Keep by exact Old;change(memory sum a=memory b a);rewrite Md;exact(W a Old)]. }
destruct(evaluate_invariants _ _ _ _ Copy)as(Du & _ & Bu & _);destruct(evaluate_invariants _ _ _ _ Plus)as(Ds & _ & Bs & _);destruct(evaluate_invariants _ _ _ _ StoreRun)as(Dm & _ & Bm & _).
assert(Sm:withdrawal_tables mid bo arr idx w).
{ destruct Fm as(G & Old);apply(tables_across_journal_frame b mid bo arr idx w hp(heap_next hp(n2w 56)) State H).
- unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity.
- unfold heap_next;apply aligned_align.
- lia.
- intros key In;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst key;cbv[withdrawal_globals List.map List.In]in In;intuition discriminate|reflexivity].
- rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du.
- rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu.
- intros x Before _;exact(Old x Before). }
assert(Kb:has_word b(strlit "addr")addr)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Akey).
destruct(returning_local_call b u (Some(strlit "a"))(strlit "acct_copy")_ Copy)as(pc0 & ls0 & rt0 & val0 & f0 & _ & _ & _ & Loc).
assert(Ku:has_word u(strlit "addr")addr)by(unfold has_word;rewrite Loc;cbn[restored_bindings];rewrite FLOOKUP_UPDATE;exact Kb).
assert(Ks:has_word st(strlit "addr")addr)by(unfold st,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ku).
pose proof(proj1(store_keeps_bindings _ _ _ _ StoreRun))as Lmid.
destruct(returning_sequence(withdraw_call(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")]) _ mid post rv eq_refl After)as(n & Commit & R).
pose proof(path_mapped _ _ _ _ Mo AtMid)as Mm.
destruct(withdraw_binary mid n (strlit "modify_state_commit")(Var Local(strlit "addr"))(Var Local(strlit "a")) commit_body addr hp (proj1 Mm)ltac:(vm_compute;reflexivity) ltac:(cbn[eval];rewrite Lmid;exact Ks)ltac:(cbn[eval];rewrite Lmid;exact Word)Commit)as(en & f & v & Ev & K & Val & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mm).
exact(tables_at_frame f t _ _ _ _(eq_trans End(eq_trans Finish(eq_trans(direct_return_frame _ _ _ _ R)Exit)))(withdrawal_commit_tables en f bo arr idx w addr hp v Me(tables_at_frame mid en _ _ _ _ Entry Sm)Lo HiKey K Val Ev)).
Qed.
End QbKN.

Module Qa8k.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdp Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfq Qe4 Qgh QhF Qt2 QcO.
Import QcS Qcf Qe8 Qcr QaC QmU QmF Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp5 Qi2.
Import panLang.
Import QjZ Qei QbG Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe QaZ Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam.
Import QdA QjZ Qe4 Qjq.
Import Qap QcN.
Import QU8 QWn QAn Qey.
Import QVB Qi9.
Import QRS QWA.
Import Q6M QSQ QHm QWM Qi6 QcC QaP Qai Qbb Qbv Qaf QG Qav.
Import Qpt QmD Qak6 Qdr QfQ QZ.
Import Qb2 QfL QaE QayV QaxO Qdh QaJ Qbw QaR QaG.
Import QayF Qbj Qawg QaX Qar.
Import Qys Qcq Qe0 Qn2 Qah.
Import Qfk QbG.
Import Qfw.
Import Qatt Qaxr Qhq Qab.
Import QaHM QarG Qau Qaj QY.
Import Qtv Qbx Qa1.
Import QLQ QMR QaFx Qbp Qag QbQ Qfx.
Import Q7w Qhc Qa0.
Lemma withdraw_reset_count {F}(s t:state 64 F)bo arr idx w:
withdrawal_tables s bo arr idx w ->evaluate(Assign Global(strlit "journal_n")(Const(n2w 0)),s)=(None,t) ->withdrawal_tables t bo arr idx w.
Proof.
intros S Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as <-|discriminate Run].
pose proof S as(hp & a & d & e & H & Al & Hi & _).
apply(tables_across_journal_frame s _ bo arr idx w hp hp S H);try solve[exact Al|lia|reflexivity|intros;reflexivity].
- unfold heap_ptr_at;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;exact H.
- intros k In;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst k;cbv[withdrawal_globals List.map List.In]in In;intuition discriminate|reflexivity].
- intros x Old Away;reflexivity.
Qed.
Lemma normal_arithmetic_bind {F} root(start s t:state 64 F)key sh f args q:
code s=guest_table ->arithmetic_reader 8 f=true ->reached root start (DecCall key sh f args q)s ->
evaluate(DecCall key sh f args q,s)=(None,t) ->exists v en last,reached root start q en /\locals en=locals(set_var key v s) /\
evaluate(q,en)=(None,last) /\memory en=memory s /\globals en=globals s /\memaddrs en=memaddrs s /\be en=be s /\state_frame t=state_frame last /\clock t=clock last.
Proof.
intros C Read Site Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate Run];destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate Run].
destruct(clock s=?0)eqn:Nz;[discriminate Run|apply N.eqb_neq in Nz];rewrite fix_clock_evaluate in Run.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]mid]eqn:Get;[destruct r|];try discriminate Run.
destruct(_ && _)%bool eqn:Sh;[apply andb_true_iff in Sh as[Sh Rt];apply bool_decide_spec in Sh,Rt|discriminate Run].
set(en:=set_var key v(set_locals(locals s)mid))in *;destruct(evaluate(q,en))as[r last]eqn:Tail;injection Run as -> <-.
exists v,en,last;split;[eapply reached_child;[exact Site|eapply continuation_run;[exists vs;exact(conj A(conj L Nz))|exact Get|exact Sh|exact Rt]]|].
split;[reflexivity|split;[exact Tail|]].
rewrite C in L;pose proof(arithmetic_reader_sound 8 f Read vs pc ls rt L (set_locals ls(dec_clock s))mid _ C Get)as Data.
destruct(evaluate_invariants _ _ _ _ Get)as(D & _ & B & _).
injection Data as Mem G;exact(conj Mem(conj G(conj D(conj B(conj eq_refl eq_refl))))).
Qed.
End Qa8k.

Module QbKO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdp Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfq Qe4 Qgh QhF Qt2 QcO.
Import QcS Qcf Qe8 Qcr QaC QmU QmF Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp5 Qi2.
Import panLang.
Import QjZ Qei QbG Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe QaZ Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam.
Import QdA QjZ Qe4 Qjq.
Import Qap QcN.
Import QU8 QWn QAn Qey.
Import QVB Qi9.
Import QRS QWA.
Import Q6M QSQ QHm QWM Qi6 QcC QaP Qai Qbb Qbv Qaf QG Qav.
Import Qpt QmD Qak6 Qdr QfQ QZ.
Import Qb2 QfL QaE QayV QaxO Qdh QaJ Qbw QaR QaG.
Import QayF Qbj Qawg QaX Qar.
Import Qys Qcq Qe0 Qn2 Qah.
Import Qfk QbG.
Import Qfw.
Import Qatt Qaxr Qhq Qab.
Import QaHM QarG Qau Qaj QY.
Import Qtv Qbx Qa1.
Import QLQ QMR QaFx Qbp Qag QbQ Qfx.
Import Qv0 Qhw Qb6 QaY Qaa Ql6.
Import Qe9 Qan Qcx QcB QcX Qcg Qe3 Qff QaOT.
Import SourceSemantics.
Import Qcb.
Import Qil Qbfn Qpx QbF Qak.
Local Opaque guestAst guest_table.
Import Qbmp QwG Qmw Qeu.
Import QaoC QDe Qfj Qba QaB QaA QcP Qha QlC Qbx.

Import QaA Qfj Qae.
Import QasH Qfx Qeu Qac Qbp Q0z QmD QG3 QbrD Qat QJ QaZ Qdr.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import Qbu6 QbrE Qbu7 QaI.
Import Qcz QbKN Qgu Q5J Qaj QaL.
Import alist.
Definition withdrawal_row_address rows j:=(indexed_word rows(n2w j)44+n2w 16)%w.
Lemma withdrawal_row_in_input (rows bs:word 64) j count:
sourceBase<=w2n rows ->w2n rows+44*count<=w2n bs ->j<count ->
sourceBase<=w2n(withdrawal_row_address rows j) /\w2n(withdrawal_row_address rows j)+27<=w2n bs.
Proof.
intros Start Span Active;pose proof(w2n_lt bs)as Max.
assert(J:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w,N.mod_small;lia).
assert(Product:w2n(n2w j*n2w 44:word 64)%w=j*44)by(unfold word_mul;rewrite w2n_n2w,J;change(w2n(n2w 44:word 64))with 44;rewrite N.mod_small;lia).
unfold withdrawal_row_address,indexed_word;rewrite frame_slot_offset by(unfold word_add;rewrite w2n_n2w,Product,N.mod_small;lia).
unfold word_add;rewrite w2n_n2w,Product,N.mod_small;lia.
Qed.
Definition withdraw_credit_call:=withdraw_call(strlit "create_ether")[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")].
Theorem actual_row_credit input ctxt s0 k out s t bo arr idx w rows j count lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out withdraw_credit_call s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->
has_word s(strlit "w")(indexed_word rows(n2w j)44) ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(withdraw_credit_call,s)=(None,t) ->lower<=clock t ->withdrawal_tables t bo arr idx w.
Proof.
intros D start Out Site State Order Lo Size Active Row U P Run Time.
assert(Code:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=guest_table)by(exact(path_code _ _ Code _ _(reached_trans _ _ _ _ _ _ Out Site))).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & v & z & Args & L & Body & _ & ->).
set(addr:=withdrawal_row_address rows j).
assert(K:eval s(Op asm.Add[Var Local(strlit "w");Const(n2w 16)])=Some(ValWord addr))by(exact(increment_eval s _ _ _ Row)).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite K in Args;destruct(eval s(Var Local(strlit "wei")))as[amount|]eqn:Amount;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Path:reached output_init out credit_body en).
{ eapply reached_child;[exact Site|unfold withdraw_credit_call,withdraw_call;apply called_run with(rt:=One);exists [ValWord addr;amount];split;[cbn[extra.OPT_MMAP];rewrite K,Amount;reflexivity|split;[exact Lookup|exact(returned_discard_has_clock _ _ _ _ Run)]]]. }
destruct(withdrawal_row_in_input rows(w_bs w)j count Lo Size Active)as(Begin & End).
change(withdrawal_tables z bo arr idx w);exact(output_withdrawal_credit input ctxt s0 k out en z bo arr idx w addr lower v D Out Path(tables_at_frame s en _ _ _ _ eq_refl State)Order Begin End eq_refl U P Body Time).
Qed.
End QbKO.

Module QVs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdp Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfq Qe4 Qgh QhF Qt2 QcO.
Import QcS Qcf Qe8 Qcr QaC QmU QmF Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp5 Qi2.
Import panLang.
Import QjZ Qei QbG Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe QaZ Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam.
Import QdA QjZ Qe4 Qjq.
Import Qap QcN.
Import QU8 QWn QAn Qey.
Import QVB Qi9.
Import QRS QWA.
Import Q6M QSQ QHm QWM Qi6 QcC QaP Qai Qbb Qbv Qaf QG Qav.
Import Qpt QmD Qak6 Qdr QfQ QZ.
Import Qb2 QfL QaE QayV QaxO Qdh QaJ Qbw QaR QaG.
Import QayF Qbj Qawg QaX Qar.
Import Qys Qcq Qe0 Qn2 Qah.
Import Qfk QbG.
Import Qfw.
Import Qatt Qaxr Qhq Qab.
Import QaHM QarG Qau Qaj QY.
Import Qtv Qbx Qa1.
Import QLQ QMR QaFx Qbp Qag QbQ Qfx.
Import Qv0 Qhw Qb6 QaY Qaa Ql6.
Import Qe9 Qan Qcx QcB QcX Qcg Qe3 Qff QaOT.
Import SourceSemantics.
Import Qcb.
Import Qil Qbfn Qpx QbF Qak.
Local Opaque guestAst guest_table.
Import Qbmp QwG Qmw Qeu.
Import QaoC QDe Qfj Qba QaB QaA QcP Qha QlC Qbx.

Import QaA Qfj Qae.
Import QasH Qfx Qeu Qac Qbp Q0z QmD QG3 QbrD Qat QJ QaZ Qdr.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import Qbu6 QbrE Qbu7 QaI.
Import Qcz QbKN Qgu Q5J Qaj QaL.
Import alist.
Import Qa8k QbKO Qhc Qa0 Qd0.
Definition withdrawal_iteration:=match function_body guestFn_process_withdrawals with Seq _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(While _ p)_))))=>p|_=>Skip end.
Definition withdrawal_guard:=Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "nwd")):exp 64.
Theorem withdrawal_iteration_tables input ctxt s0 k out s t bo arr idx w rows j n lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out withdrawal_iteration s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->
has_word s(strlit "wd")rows ->has_word s(strlit "i")(n2w j) ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(withdrawal_iteration,s)=(None,t) ->lower<=clock t ->withdrawal_tables t bo arr idx w.
Proof.
intros D start Out Site W Order Lo Span Live Rows Iw U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(normal_reached_decl _ _ _ _ _ _ _ _ Site Run)as(raw & u & V & A1 & B1 & ->).
change(eval s(indexed_address(strlit "wd")(strlit "i")44)=Some raw)in V;rewrite(indexed_eval s _ _ _ _ 44 Rows Iw)in V;injection V as <-.
destruct(normal_reached_decl _ _ _ _ _ _ _ _ A1 B1)as(amt & z & _ & A2 & B2 & ->).
lazymatch type of B2 with evaluate(_,?entry_state)=_=>set(b:=entry_state)in * end.
assert(Mb:mapped b)by(exact(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out A2))).
destruct(normal_arithmetic_bind _ _ _ _ _ _ (strlit "u256_mul") _ _ (proj1 Mb) ltac:(vm_compute;reflexivity) A2 B2)
as(v & en & last & A3 & L & B3 & Mem & G & Dom & Byte & Exit & Clock).
destruct(seq_done _ _ _ _ B3)as(mid & Credit & Rest).
assert(R:has_word en(strlit "w")(indexed_word rows(n2w j)44)).
{ unfold has_word;rewrite L;unfold b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(We:withdrawal_tables en bo arr idx w)by(exact(withdrawal_tables_same bo arr idx w b en Mem G Dom Byte (tables_at_frame s b _ _ _ _ eq_refl W))).
assert(Cut:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Rest);change(lower<=clock z)in Time;lia).
assert(At:reached output_init out withdraw_credit_call en)by(eapply reached_child;[exact A3|apply seq_left_run]).
pose proof(actual_row_credit input ctxt s0 k out en mid bo arr idx w rows j n lower D Out At We Order Lo Span Live R U P Credit Cut)as Mid.
destruct(seq_done _ _ _ _ Rest)as(after & Clear & Inc).
pose proof(withdraw_reset_count mid after bo arr idx w Mid Clear)as Cl.
assert(F:state_frame last=state_frame after).
{ rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc;destruct(eval after _)as[val|]in Inc;[|discriminate Inc];destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as <-;reflexivity|discriminate Inc]. }
apply(tables_at_frame last _ _ _ _ _ Exit);exact(tables_at_frame after last _ _ _ _ F Cl).
Qed.
End QVs.

Module Qn5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ Qap Qdc.
Import QcN QsP QhN QcT QdZ QaV QdU Qbm QaA.
Import QrZ Qrv QmX Qns Qnq Qew Qbr QkS.
Local Opaque functions keeps_key Qah.entry_ok after_fork_routine forallb.
Import QJa Qcb QhY Qhe.
Import Qia QtI QfQ QbF.
Import QLs Qys QaE Qb2.
Theorem initialized_output_storage_order input ctxt s0 k out p s bs buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out p s ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals s)sk_key=Some(ValWord buf) ->w2n bs+168<=w2n buf.
Proof.
intros D start At Later B K;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct output_init_after_tail as(Closed & Good & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Good Bad At)as(q & st & Mark & Reach & Sub).
pose proof(reached_selected tail_marker _ _ _ _ C Reach Mark)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_storage_key_table input ctxt s0 k st D Reach)as(key & Sk & owner & tab & Bs & Slot & Low & Gap & Fit & Empty).
pose proof(reached_trans _ _ _ _ _ _ Sub Later)as Full;pose proof(path_code _ _ C _ _ Reach)as Cs.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & All & _).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) Full)),Bs in B;injection B as <-.
rewrite(proj2(reached_keeps_key _ _ All _ _ _ _ Cs Stable Full)),Sk in K;injection K as <-;lia.
Qed.
Corollary withdrawal_block_before_output input ctxt s0 k out p s bo arr idx w:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out p s ->withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo.
Proof.
intros D start At Later(hp & a & d & e & H & Al & Hi & Sk & J & Cap & Bs & Ts & Low & Key & Past & _).
pose proof(initialized_output_storage_order input ctxt s0 k out p s _ _ D At Later Bs Sk);lia.
Qed.
End Qn5.

Module Qb9m.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdp Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfq Qe4 Qgh QhF Qt2 QcO.
Import QcS Qcf Qe8 Qcr QaC QmU QmF Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp5 Qi2.
Import panLang.
Import QjZ Qei QbG Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe QaZ Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam.
Import QdA QjZ Qe4 Qjq.
Import Qap QcN.
Import QU8 QWn QAn Qey.
Import QVB Qi9.
Import QRS QWA.
Import Q6M QSQ QHm QWM Qi6 QcC QaP Qai Qbb Qbv Qaf QG Qav Qbx.
Import Qpt QmD Qak6 Qdr QfQ QY QZ.
Import Qb2 QfL QaE QayV QaxO Qdh QaJ Qbw QaR QaG.
Import QayF Qbj Qawg QaX Qar.
Import Qys Qcq Qe0 Qn2 Qah.
Import Qfk QbG.
Import Qaxr.
Theorem withdrawal_set_owned_word {F}(s t:state 64 F)bo arr idx w dest key val ret b n cell:
mapped s ->withdrawal_tables s bo arr idx w ->
(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
withdrawal_owned w bo arr b n ->contained_word b n cell ->memory t cell=memory s cell.
Proof.
intros M State Select Low High T K V Run Owned Inside.
pose proof State as(hp & a & d & e & Hp & Al & Fit & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gr).
assert(Sel:exists arrays,List.In (address_table dest arrays)(withdrawal_table_list w a d e)).
{ destruct Select as[->|[->| ->]];[exists a|exists d|exists e];cbn[withdrawal_table_list List.In];auto. }
destruct Sel as(arrays & In);set(tab:=address_table dest arrays)in *.
assert(G:instance_group s hp(withdrawal_owned w bo arr)[tab])by(eapply same_table_members;[intros q [<-|[]];exact In|exact Gr]).
pose proof(withdrawal_set_bounds s bo arr idx w hp State Hp)as Bounds.
destruct(insert_in_table_group s t hp (withdrawal_owned w bo arr) tab [] key val ret G ltac:(intros q []) Bounds
ltac:(intros x Read;destruct(withdrawal_key_segment w bo arr key Low High x Read)as(ptr & len & O & C);exists ptr,len;split;[left;exact O|exact C])
ltac:(change(w2n key+20<=dimword 64);pose proof(w2n_lt(w_bs w));lia) Hp Al Fit M T K V Run)
as(stop & new & H & A & Range & Group & Frame).
exact(Frame b n cell (or_introl Owned) Inside).
Qed.
Corollary withdrawal_set_before_block {F}(s t:state 64 F)bo arr idx w dest key val ret cell:
mapped s ->withdrawal_tables s bo arr idx w ->(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
sourceBase<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->memory t cell=memory s cell.
Proof.
intros M W Dest Low High T K V Run Base End.
apply(withdrawal_set_owned_word s t bo arr idx w dest key val ret (n2w sourceBase)(w2n(w_bs w)-sourceBase)cell M W Dest Low High T K V Run).
- unfold withdrawal_owned,withdrawal_regions;auto 8.
- unfold contained_word;change(w2n(n2w sourceBase:word 64))with 2701131776;change sourceBase with 2701131776 in *;lia.
Qed.
Import Qtv Qau.
Lemma withdrawal_read_mark_older_word {F}(s t:state 64 F)bo arr idx w f key v addr val cell:
mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(withdrawal_write_call f key v,s)=(None,t) ->
f<>TransactionWrite ->sourceBase<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->memory t cell=memory s cell.
Proof.
intros M W Lo End K V Run IsRead Base Before;pose proof W as(hp & a & d & e & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bslot & Rd & Wr & _).
assert(Dst:eval s(writer_field f)=Some(ValWord(writer_table w f)))by(destruct f;first[eapply withdrawal_field_value;[exact Bs|exact Bslot]|eapply withdrawal_field_value;[exact Ts|exact Rd]|eapply withdrawal_field_value;[exact Ts|exact Wr]]).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[writer_field f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(withdrawal_tables_same bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:writer_table w f=w_bt w \/writer_table w f=w_rd w \/writer_table w f=w_wr w)by(destruct f;cbn;auto).
change(memory z cell=memory en cell);destruct f;[| |contradiction];
exact(withdrawal_set_before_block en z bo arr idx w _ addr val rv cell M S D Lo End eq_refl eq_refl eq_refl Body Base Before).
Qed.
End Qb9m.

Module QddH.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QbG QQ QN QT QU Qad Qbj Qae Qar Qam QaX QaG.
Open Scope N_scope.
Theorem set_before_instance {F}(s t:state 64 F)hp r key value ret:
instance_ready s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
112<=w2n key ->w2n key+table_bytes r+7<=w2n(table_address r) ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall cell,88<=w2n cell ->w2n cell+8<=w2n(table_address r) ->memory t cell=memory s cell.
Proof.
intros Ready H Al Lim Low High M T K V Run.
set(tab:=table_address r)in *.
set(prefix:=fun(b:word 64)(n:N)=>b=n2w 88 /\n=w2n tab-88).
assert(Base:w2n(n2w 88:word 64)=88)by reflexivity.
assert(End:w2n tab+88<=w2n hp)by(exact(proj2(instance_span s hp r tab 88 Ready (or_introl(conj eq_refl eq_refl))))).
assert(G:instance_group s hp prefix[r]).
{ split;[intros q[<-|[]];split;[exact Ready|]|intros p q[<-|[]][<-|[]] Ne;contradiction].
intros b n c k(-> & ->) Seg;left;destruct(instance_span s hp r c k Ready Seg);unfold tab in *;lia. }
destruct(insert_in_table_group s t hp prefix r [] key value ret G ltac:(intros q [])
ltac:(intros b n (-> & ->);lia)
ltac:(intros cell(j & Bound & ->);exists(n2w 88),(w2n tab-88);split;[left;split;reflexivity|];
unfold contained_word;rewrite(query_cell_address key (table_bytes r) j)by(pose proof(w2n_lt tab);lia);lia)
ltac:(pose proof(w2n_lt tab);lia) H Al Lim M T K V Run)as(stop & updated & _ & _ & _ & _ & Keep).
intros cell L R;apply(Keep (n2w 88)(w2n tab-88) cell);[left;split;reflexivity|unfold contained_word;lia].
Qed.
End QddH.

Module QcNF.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qb1z Qatt Qfk Qys Qbj Qawg Qb2 QaE Qab Qhq QJ Qac QQ QG Qad Qae Qcq Qar Qam QU QN QT.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QddH Qbj Qfw Qaxr.
Theorem withdrawal_set_before_target {F}(s t:state 64 F)bo arr idx w dest key val ret cell:
mapped s ->withdrawal_tables s bo arr idx w ->(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
88<=w2n cell ->w2n cell+8<=w2n dest ->memory t cell=memory s cell.
Proof.
intros M State Dest Low High T K V Run Floor End.
destruct State as(hp & a & d & e & H & Al & Cap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & First & Second & Rd & Wr & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gr).
assert(Sel:exists arrays,List.In (address_table dest arrays)(withdrawal_table_list w a d e)).
{ destruct Dest as[->|[->| ->]];[exists a|exists d|exists e];cbn[withdrawal_table_list List.In];auto. }
destruct Sel as(arrays & In).
pose proof(proj1(proj1 Gr _ In))as Ready.
apply(set_before_instance s t hp (address_table dest arrays) key val ret Ready H Al Cap);try assumption.
- unfold sourceBase in Low;lia.
- change(w2n key+20+7<=w2n dest);destruct Dest as[->|[->| ->]];lia.
Qed.
Theorem withdrawal_tx_jset_word {F}(s t:state 64 F)bo arr idx w dest key val ret cell:
mapped s ->withdrawal_tables s bo arr idx w ->(dest=w_rd w \/dest=w_wr w) ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
w2n(w_log w)+journal_bytes<=w2n cell ->w2n cell+8<=w2n bo ->memory t cell=memory s cell.
Proof.
intros M State Dest Low High T K V Run Start End.
pose proof State as(hp & a & d & e & H & _ & Hi & _ & J & Cap & _ & _ & Blo & Log & Past & Gap & Fit & _ & _ & _ & Rd & Wr & Sg & Top & _).
destruct(returning_jset_writer (function_body guestFn_jset)s s t hp(w_log w)dest key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)
J Cap T K V(reached_root _ _)Run)as(en & fin & rv & next & n & Site & Call & Frame & Clock & Te & Ke & Ve & Al & Span & _ & G & D & B & Write).
assert(Gl:withdrawal_global_frame s en).
{ intros k Mem;rewrite G;cbn[withdrawal_globals List.map List.In]in Mem;repeat destruct Mem as[<-|Mem];try contradiction;rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(tables_across_journal_frame s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as W.
change(memory(state_frame t)cell=memory s cell);rewrite Frame;change(memory fin cell=memory s cell).
rewrite(withdrawal_set_before_target en fin bo arr idx w dest key val rv cell (path_mapped _ _ _ _ M Site)
W (or_intror Dest) Low High Te Ke Ve Call ltac:(lia) ltac:(destruct Dest as[->| ->];lia)).
apply Write;lia.
Qed.
Import extra.
Import panLang.
Import QaA QLQ Qtv Qau Qaj QY Qfx QaFx Qbx.
Lemma withdraw_write_descriptor_word {F}(s t:state 64 F)bo arr idx w key v addr val cell:
let f:=TransactionWrite in
mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(withdrawal_write_call f key v,s)=(None,t) ->w2n(w_log w)+journal_bytes<=w2n cell ->w2n cell+8<=w2n bo ->memory t cell=memory s cell.
Proof.
intros f M W Lo End K V Run After Before;pose proof W as(hp & a & d & e & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bslot & Rd & Wr & _).
assert(Dst:eval s(writer_field f)=Some(ValWord(writer_table w f)))by(destruct f;first[eapply withdrawal_field_value;[exact Bs|exact Bslot]|eapply withdrawal_field_value;[exact Ts|exact Rd]|eapply withdrawal_field_value;[exact Ts|exact Wr]]).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[writer_field f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(withdrawal_tables_same bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
change(memory z cell=memory en cell);exact(withdrawal_tx_jset_word en z bo arr idx w _ addr val rv cell M S (or_intror eq_refl) Lo End eq_refl eq_refl eq_refl Body After Before).
Qed.
Lemma set_account_descriptor_word {F}(s t:state 64 F)bo arr idx w addr val ret cell:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->has_word s(strlit "a")val ->
evaluate(function_body guestFn_set_account,s)=(Some(panSem.Return ret),t) ->w2n(w_log w)+journal_bytes<=w2n cell ->w2n cell+8<=w2n bo ->memory t cell=memory s cell.
Proof.
intros M W Lo Hi A V Run After Before;destruct(returning_sequence(withdrawal_write_call TransactionWrite (Var Local(strlit "addr"))(Var Local(strlit "a"))) _ s t ret eq_refl Run)as(u & Call & End).
change(memory(state_frame t)cell=memory s cell);rewrite(direct_return_frame _ _ _ _ End);exact(withdraw_write_descriptor_word s u bo arr idx w (Var Local(strlit "addr"))(Var Local(strlit "a")) addr val cell M W Lo Hi A V Call After Before).
Qed.
Lemma set_account_call_descriptor_word {F}(s t:state 64 F)bo arr idx w addr val e1 e2 cell:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->
evaluate(withdraw_call(strlit "set_account")[e1;e2],s)=(None,t) ->w2n(w_log w)+journal_bytes<=w2n cell ->w2n cell+8<=w2n bo ->memory t cell=memory s cell.
Proof.
intros M W Lo Hi A V Run After Before;destruct(withdraw_binary s t (strlit "set_account") e1 e2 (function_body guestFn_set_account) addr val (proj1 M)ltac:(vm_compute;reflexivity)A V Run)
as(en & fin & rv & E & K & Va & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
change(memory(state_frame t)cell=memory(state_frame s)cell);rewrite Exit,<-Entry;exact(set_account_descriptor_word en fin bo arr idx w addr val rv cell Me(tables_at_frame s en _ _ _ _ Entry W)Lo Hi K Va E After Before).
Qed.
End QcNF.

Module QcNG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdp Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfq Qe4 Qgh QhF Qt2 QcO.
Import QcS Qcf Qe8 Qcr QaC QmU QmF Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp5 Qi2.
Import panLang.
Import QjZ Qei QbG Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe QaZ Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam.
Import QdA QjZ Qe4 Qjq.
Import Qap QcN.
Import QU8 QWn QAn Qey.
Import QVB Qi9.
Import QRS QWA.
Import Q6M QSQ QHm QWM Qi6 QcC QaP Qai Qbb Qbv Qaf QG Qav Qbx.
Import Qpt QmD Qak6 Qdr QfQ QY QZ.
Import Qb2 QfL QaE QayV QaxO Qdh QaJ Qbw QaR QaG.
Import QayF Qbj Qawg QaX Qar.
Import Qys Qcq Qe0 Qn2 Qah.
Import Qfk QbG.
Import Qaxr.
Import QcNF Qtv Qau.
Lemma withdrawal_read_mark_before_target {F}(s t:state 64 F)bo arr idx w f key v addr val cell:
mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(withdrawal_write_call f key v,s)=(None,t) ->
f<>TransactionWrite ->88<=w2n cell ->w2n cell+8<=w2n(writer_table w f) ->memory t cell=memory s cell.
Proof.
intros M W Lo End K V Run IsRead Base Before;pose proof W as(hp & a & d & e & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bslot & Rd & Wr & _).
assert(Dst:eval s(writer_field f)=Some(ValWord(writer_table w f)))by(destruct f;first[eapply withdrawal_field_value;[exact Bs|exact Bslot]|eapply withdrawal_field_value;[exact Ts|exact Rd]|eapply withdrawal_field_value;[exact Ts|exact Wr]]).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[writer_field f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(withdrawal_tables_same bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:writer_table w f=w_bt w \/writer_table w f=w_rd w \/writer_table w f=w_wr w)by(destruct f;cbn;auto).
change(memory z cell=memory en cell);destruct f;[| |contradiction];
exact(withdrawal_set_before_target en z bo arr idx w _ addr val rv cell M S D Lo End eq_refl eq_refl eq_refl Body Base Before).
Qed.
End QcNG.

Module Qcjr.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import QcNG Qb1z Qb9m Qaxr Qfk Qys Qbj Qawg Qb2 QaE QQ QG Qad Qae Qcq Qar Qam QU QN QT QaX QaG QbG.
Open Scope N_scope.
Definition withdrawal_block_gap {F}(s:state 64 F)w (bo:word 64):=forall hp arrays,
heap_ptr_at s hp ->instance_ready s hp(address_table(w_bt w)arrays) ->
forall b len,instance_segments(address_table(w_bt w)arrays)b len ->
w2n b+len<=w2n(w_log w) \/w2n bo<=w2n b.
Theorem withdrawal_block_set_word {F}(s t:state 64 F)bo arr idx w key val ret cell:
mapped s ->withdrawal_tables s bo arr idx w ->withdrawal_block_gap s w bo ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
has_word s(strlit "t")(w_bt w) ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
w2n(w_log w)<=w2n cell ->w2n cell+8<=w2n bo ->memory t cell=memory s cell.
Proof.
intros M State Gap Low Bound T K V Run Before After.
pose proof State as(hp & a & d & e & Hp & Al & Fit & _ & _ & _ & _ & _ & Buf & Log & Past & Out & Tx & _ & _ & _ & Rd & Wr & Stor & Top & _ & _ & _ & _ & _ & _ & _ & Gr).
set(r:=address_table(w_bt w)a).
assert(Member:List.In r(withdrawal_table_list w a d e))by(left;reflexivity).
pose proof(proj1 Gr r Member)as(Ready & Old).
set(region:=fun(b:word 64)(n:N)=>withdrawal_owned w bo arr b n \/(b=w_log w /\n=w2n bo-w2n(w_log w))).
assert(G:instance_group s hp region[r]).
{ split;[intros q[<-|[]];split;[exact Ready|]|intros p q[<-|[]][<-|[]] Ne;contradiction].
intros b n c k [O|(-> & ->)] S;[exact(Old b n c k O S)|].
destruct(Gap hp a Hp Ready c k S);unfold segment_apart;lia. }
pose proof(withdrawal_set_bounds s bo arr idx w hp State Hp)as Bounds.
destruct(insert_in_table_group s t hp region r [] key val ret G ltac:(intros q [])
ltac:(intros b n [O|(-> & ->)];[exact(Bounds b n O)|change journal_bytes with 16777216 in Past;lia])
ltac:(intros x Read;destruct(withdrawal_key_segment w bo arr key Low Bound x Read)as(b & n & O & C);
exists b,n;split;[left;left;exact O|exact C])
ltac:(change(w2n key+20<=dimword 64);pose proof(w2n_lt(w_bs w));lia) Hp Al Fit M T K V Run)
as(stop & new & H & A & Range & Group & Frame).
apply(Frame (w_log w)(w2n bo-w2n(w_log w)) cell);[left;right;auto|unfold contained_word;lia].
Qed.
Import extra.
Import panLang.
Import Qtv Qau QaFx Qfx QY Qbx Qaj QaA.
Lemma withdrawal_block_mark_word {F}(s t:state 64 F)bo arr idx w key v addr val cell:
let f:=BlockRead in
mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(withdrawal_write_call f key v,s)=(None,t) ->
withdrawal_block_gap s w bo ->w2n(w_log w)<=w2n cell ->w2n cell+8<=w2n bo ->memory t cell=memory s cell.
Proof.
intros f M W Lo End K V Run Gap Base Before;pose proof W as(hp & a & d & e & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bslot & Rd & Wr & _).
assert(Dst:eval s(writer_field f)=Some(ValWord(writer_table w f)))by(destruct f;first[eapply withdrawal_field_value;[exact Bs|exact Bslot]|eapply withdrawal_field_value;[exact Ts|exact Rd]|eapply withdrawal_field_value;[exact Ts|exact Wr]]).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[writer_field f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(withdrawal_tables_same bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
change(memory z cell=memory en cell);exact(withdrawal_block_set_word en z bo arr idx w addr val rv cell M S Gap Lo End eq_refl eq_refl eq_refl Body Base Before).
Qed.
End Qcjr.

Module QcNH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdp Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfq Qe4 Qgh QhF Qt2 QcO.
Import QcS Qcf Qe8 Qcr QaC QmU QmF Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp5 Qi2.
Import panLang.
Import QjZ Qei QbG Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe QaZ Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam.
Import QdA QjZ Qe4 Qjq.
Import Qap QcN.
Import QU8 QWn QAn Qey.
Import QVB Qi9.
Import QRS QWA.
Import Q6M QSQ QHm QWM Qi6 QcC QaP Qai Qbb Qbv Qaf QG Qav.
Import Qpt QmD Qak6 Qdr QfQ QZ.
Import Qb2 QfL QaE QayV QaxO Qdh QaJ Qbw QaR QaG.
Import QayF Qbj Qawg QaX Qar.
Import Qys Qcq Qe0 Qn2 Qah.
Import Qfk QbG.
Import Qfw.
Import Qatt Qaxr Qhq Qab.
Import QaHM QarG Qau Qaj QY.
Import Qtv Qbx Qa1.
Import QLQ QMR QaFx Qbp Qag QbQ Qfx.
Import Qv0 Qhw Qb6 QaY Qaa Ql6.
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Local Abbreviation keyexp:=(Var Local(strlit "addr"):exp 64).
Local Abbreviation one:=(Const(n2w 1):exp 64).
Import Qb9m Qbfn.
Import QcNG Qcjr.
Theorem withdrawal_optional_from_block_mark {F}(s t:state 64 F)bo arr idx w addr cell rv:
mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
88<=w2n cell ->w2n cell+8<=w2n(w_rd w) ->
(forall en f r,reached opt s (function_body guestFn_record_pre_state_read)en ->withdrawal_tables en bo arr idx w ->
has_word en(strlit "addr")addr ->evaluate(function_body guestFn_record_pre_state_read,en)=(Some(panSem.Return r),f) ->
memory f cell=memory en cell) ->

(forall en last v,reached opt s after_block_read en ->withdrawal_tables en bo arr idx w ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->memory last cell=memory en cell) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->memory t cell=memory s cell.
Proof.
intros M W Lo Hi A Base Before BlockMark Witness Run.
destruct(returning_sequence(mark_read_call 8 "addr") _ s t rv eq_refl Run)as(u & Mark & Tail).
pose proof(withdrawal_read_mark_before_target s u bo arr idx w TransactionRead keyexp one addr(n2w 1)cell M W Lo Hi A eq_refl Mark ltac:(discriminate) Base Before)as Keep.
rewrite <-Keep;pose proof(withdraw_write_return s u bo arr idx w TransactionRead keyexp one addr(n2w 1) M W Lo Hi A eq_refl Mark)as U.
assert(Au:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Mark);exact A).
assert(Here:reached opt s (after_account_mark opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(mapped_preserved _ _ _ _ Mark M)as Mu.
destruct(optional_tail_reached_or_mark _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m & z & fin & v & Frame & Key & Again & Block & Rest & Final)].
- change(memory(state_frame t)cell=memory(state_frame u)cell);rewrite Frame;reflexivity.
- assert(Mm:mapped m)by(change(mapped(state_frame m));rewrite Frame;exact Mu).
pose proof(tables_at_frame u m _ _ _ _ Frame U)as Wm.
pose proof(withdrawal_read_mark_before_target m z bo arr idx w TransactionRead keyexp one addr(n2w 1)cell Mm Wm Lo Hi Key eq_refl Again ltac:(discriminate) Base Before)as KeepZ.
pose proof(withdraw_write_return m z bo arr idx w TransactionRead keyexp one addr(n2w 1) Mm Wm Lo Hi Key eq_refl Again)as Zt.
assert(Az:has_word z(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Again);exact Key).
pose proof(mapped_preserved _ _ _ _ Again Mm)as Mz.
change(memory(state_frame t)cell=memory(state_frame u)cell);rewrite Final,<-Frame;change(memory fin cell=memory m cell);rewrite <-KeepZ.
destruct(block_lookup_frame_reached_read _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en & f & before & last & r & Site & Entry & Ae & Record & Exit & Ab & Visit & End & Last)].
+ change(memory(state_frame fin)cell=memory(state_frame z)cell);rewrite Same;reflexivity.
+ assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mz).
pose proof(tables_at_frame z en _ _ _ _ Entry Zt)as We.
pose proof(withdraw_record_read en f bo arr idx w addr r Me We Lo Hi Ae Record)as Ft.
pose proof(BlockMark en f r Site We Ae Record)as Marked.
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,End in Time.
pose proof(Witness before last v Visit(tables_at_frame f before _ _ _ _ Exit Ft)End Time)as WLast.
change(memory(state_frame fin)cell=memory(state_frame z)cell);rewrite Last,<-Entry;change(memory last cell=memory en cell);rewrite WLast.
change(memory(state_frame before)cell=memory en cell);rewrite Exit;exact Marked.
Qed.

Import SourceSemantics.
Import Qav Qff Qe3 Qhe Qak Qcb.
Local Opaque guestAst guest_table.
Theorem initialized_withdrawal_optional_window input ctxt s0 k s t bo arr idx w addr cell nib rv lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start opt s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n bo ->w2n(w_log w)<=w2n cell ->
(forall en,reached opt s (function_body guestFn_record_pre_state_read)en ->withdrawal_tables en bo arr idx w ->
withdrawal_block_gap en w bo) ->

FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n cell ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->memory t cell=memory s cell.
Proof.
intros D start At W Lo Hi Key Front Before Log Gaps Nib Below U P Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof W as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & OutputTop & ArrayTop & _ & _ & _ & ReadTop & _).
apply(withdrawal_optional_from_block_mark s t bo arr idx w addr cell rv Ms W Lo Hi Key);
[change(w2n sponge_frontier)with 2701132496 in Front;lia|lia| | |exact Run].
{ intros en f r Site Tables Addr Record.
destruct(returning_sequence(withdrawal_write_call BlockRead keyexp one)_ en f r eq_refl Record)as(marked & SetIt & Done).
change(memory(state_frame f)cell=memory en cell);rewrite(direct_return_frame _ _ _ _ Done).
exact(withdrawal_block_mark_word en marked bo arr idx w keyexp one addr(n2w 1)cell
(path_mapped _ _ _ _ Ms Site) Tables Lo Hi Addr eq_refl SetIt (Gaps en Site Tables) Log Before). }
intros en last v Visit State End Time.
destruct State as(hp & a & d & e & H & Al & Limit & Sk & J & Cap & Bs & Ts & Low & Gap & Lg & Bo & Arr & Floor & Bt & Lr & Lw & Ls & Lst & Top & _).
assert(Ne:FLOOKUP(globals en)nibble_key=Some(ValWord nib))by(rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) opt s after_block_read en (proj1 Ms) ltac:(vm_compute;reflexivity) Visit));exact Nib).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Site.
exact(witness_word_kept en last cell v (path_code _ _ (proj1 M) _ _ Site)
(initialized_witness_word input ctxt s0 k en last hp nib cell lower v D Site H Limit ltac:(lia) Ne Below Front U P End ltac:(lia)) End).
Qed.
End QcNH.

Module QcNI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdp Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfq Qe4 Qgh QhF Qt2 QcO.
Import QcS Qcf Qe8 Qcr QaC QmU QmF Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp5 Qi2.
Import panLang.
Import QjZ Qei QbG Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe QaZ Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam.
Import QdA QjZ Qe4 Qjq.
Import Qap QcN.
Import QU8 QWn QAn Qey.
Import QVB Qi9.
Import QRS QWA.
Import Q6M QSQ QHm QWM Qi6 QcC QaP Qai Qbb Qbv Qaf QG Qav.
Import Qpt QmD Qak6 Qdr QfQ QZ.
Import Qb2 QfL QaE QayV QaxO Qdh QaJ Qbw QaR QaG.
Import QayF Qbj Qawg QaX Qar.
Import Qys Qcq Qe0 Qn2 Qah.
Import Qfk QbG.
Import Qfw.
Import Qatt Qaxr Qhq Qab.
Import QaHM QarG Qau Qaj QY.
Import Qtv Qbx Qa1.
Import QLQ QMR QaFx Qbp Qag QbQ Qfx.
Import Qv0 Qhw Qb6 QaY Qaa Ql6.
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Local Abbreviation keyexp:=(Var Local(strlit "addr"):exp 64).
Local Abbreviation one:=(Const(n2w 1):exp 64).
Import Qb9m Qbfn.
Import QcNH.
Theorem withdrawal_optional_earlier_word {F}(s t:state 64 F)bo arr idx w addr cell rv:
mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
sourceBase<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->
(forall en last v,reached opt s after_block_read en ->withdrawal_tables en bo arr idx w ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->memory last cell=memory en cell) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->memory t cell=memory s cell.
Proof.
intros M W Lo Hi A Base Before Witness Run.
pose proof W as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bt & Top & Rd & _).
apply(withdrawal_optional_from_block_mark s t bo arr idx w addr cell rv M W Lo Hi A);
[change sourceBase with 2701131776 in Base;lia|lia| |exact Witness|exact Run].
intros en f r Site Tables Addr Record.
destruct(returning_sequence(withdrawal_write_call BlockRead keyexp one)_ en f r eq_refl Record)as(marked & SetIt & Done).
change(memory(state_frame f)cell=memory en cell);rewrite(direct_return_frame _ _ _ _ Done).
exact(withdrawal_read_mark_older_word en marked bo arr idx w BlockRead keyexp one addr(n2w 1)cell
(path_mapped _ _ _ _ M Site) Tables Lo Hi Addr eq_refl SetIt ltac:(discriminate) Base Before).
Qed.
Import SourceSemantics.
Import Qav Qff Qe3 Qhe Qak Qcb.
Local Opaque guestAst guest_table.
Theorem initialized_withdrawal_optional_word input ctxt s0 k s t bo arr idx w addr cell nib rv lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start opt s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n cell ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->memory t cell=memory s cell.
Proof.
intros D start At W Lo Hi Key Front Before Nib Below U P Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
apply(withdrawal_optional_earlier_word s t bo arr idx w addr cell rv Ms W Lo Hi Key);[change sourceBase with 2701131776;change(w2n sponge_frontier)with 2701132496 in Front;lia|exact Before| |exact Run].
intros en last v Visit State End Time.
destruct State as(hp & a & d & e & H & Al & Limit & Sk & J & Cap & Bs & Ts & Low & Gap & Lg & Bo & Arr & Floor & Bt & Lr & Lw & Ls & Lst & Top & _).
assert(Ne:FLOOKUP(globals en)nibble_key=Some(ValWord nib))by(rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) opt s after_block_read en (proj1 Ms) ltac:(vm_compute;reflexivity) Visit));exact Nib).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Site.
exact(witness_word_kept en last cell v (path_code _ _ (proj1 M) _ _ Site)
(initialized_witness_word input ctxt s0 k en last hp nib cell lower v D Site H Limit ltac:(lia) Ne Below Front U P End ltac:(lia)) End).
Qed.
End QcNI.

Module QcNJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdp Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfq Qe4 Qgh QhF Qt2 QcO.
Import QcS Qcf Qe8 Qcr QaC QmU QmF Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp5 Qi2.
Import panLang.
Import QjZ Qei QbG Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe QaZ Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam.
Import QdA QjZ Qe4 Qjq.
Import Qap QcN.
Import QU8 QWn QAn Qey.
Import QVB Qi9.
Import QRS QWA.
Import Q6M QSQ QHm QWM Qi6 QcC QaP Qai Qbb Qbv Qaf QG Qav.
Import Qpt QmD Qak6 Qdr QfQ QZ.
Import Qb2 QfL QaE QayV QaxO Qdh QaJ Qbw QaR QaG.
Import QayF Qbj Qawg QaX Qar.
Import Qys Qcq Qe0 Qn2 Qah.
Import Qfk QbG.
Import Qfw.
Import Qatt Qaxr Qhq Qab.
Import QaHM QarG Qau Qaj QY.
Import Qtv Qbx Qa1.
Import QLQ QMR QaFx Qbp Qag QbQ Qfx.
Import Qv0 Qhw Qb6 QaY Qaa Ql6.
Import Qe9 Qan Qcx QcB QcX Qcg Qe3 Qff QaOT.
Import SourceSemantics.
Import Qcb.
Import Qil Qbfn Qpx QbF Qak.
Local Opaque guestAst guest_table.
Import Qbmp QwG Qmw Qeu.
Import QcNI.
Theorem output_withdrawal_account_at_window input ctxt s0 k out s t bo arr idx w addr cell lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out (function_body guestFn_get_account)s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->(w2n cell+8<=w2n bo \/w2n cell+8<=w2n(w_bs w)) ->
(forall en z val,reached output_init out (function_body guestFn_get_account_optional)en ->
globals en=globals s ->withdrawal_tables en bo arr idx w ->has_word en(strlit "addr")addr ->
evaluate(function_body guestFn_get_account_optional,en)=(Some(panSem.Return val),z) ->lower<=clock z ->
memory z cell=memory en cell) ->memory t cell=memory s cell.
Proof.
intros D start Out Site W Order Lo Hi A U P Run Time Upper Optional.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
rewrite get_account_shape in Run,Site.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in A;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Z:withdrawal_tables z bo arr idx w).
{ apply(output_withdrawal_optional input ctxt s0 k out en z bo arr idx w addr lower v D Out Here (tables_at_frame s en _ _ _ _ eq_refl W) Order Lo Hi eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
assert(Word:memory z cell=memory en cell).
{ apply(Optional en z v Here eq_refl (tables_at_frame s en _ _ _ _ eq_refl W) eq_refl Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
pose proof(tables_at_frame z b _ _ _ _ eq_refl Z)as B.
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
change(memory(state_frame t)cell=memory s cell);rewrite Exit,(direct_return_frame _ _ _ _ End);change(memory mid cell=memory en cell);rewrite <-Word;change(memory mid cell=memory b cell).
destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|reflexivity].
pose proof B as(hp & a & d & e & H & Al & Limit & Sk & J & Cap & Bs & Ts & Low & Gap & Lg & Bo & Arr & Floor & Bt & Lr & Lw & Ls & Lst & Top & _).
apply(empty_sender_call_frame b mid hp (path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Next)) H Limit Call);destruct Upper;lia.
Qed.
End QcNJ.

Module Qcv1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdp Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfq Qe4 Qgh QhF Qt2 QcO.
Import QcS Qcf Qe8 Qcr QaC QmU QmF Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp5 Qi2.
Import panLang.
Import QjZ Qei QbG Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe QaZ Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam.
Import QdA QjZ Qe4 Qjq.
Import Qap QcN.
Import QU8 QWn QAn Qey.
Import QVB Qi9.
Import QRS QWA.
Import Q6M QSQ QHm QWM Qi6 QcC QaP Qai Qbb Qbv Qaf QG Qav.
Import Qpt QmD Qak6 Qdr QfQ QZ.
Import Qb2 QfL QaE QayV QaxO Qdh QaJ Qbw QaR QaG.
Import QayF Qbj Qawg QaX Qar.
Import Qys Qcq Qe0 Qn2 Qah.
Import Qfk QbG.
Import Qfw.
Import Qatt Qaxr Qhq Qab.
Import QaHM QarG Qau Qaj QY.
Import Qtv Qbx Qa1.
Import QLQ QMR QaFx Qbp Qag QbQ Qfx.
Import Qv0 Qhw Qb6 QaY Qaa Ql6.
Import Qe9 Qan Qcx QcB QcX Qcg Qe3 Qff QaOT.
Import SourceSemantics.
Import Qcb.
Import Qil Qbfn Qpx QbF Qak.
Local Opaque guestAst guest_table.
Import Qbmp QwG Qmw Qeu.
Import QcNI.
Import QcNJ.
Theorem output_withdrawal_account_word input ctxt s0 k out s t bo arr idx w addr cell nib lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out (function_body guestFn_get_account)s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n cell ->memory t cell=memory s cell.
Proof.
intros D start Out Site W Order Lo Hi Addr U P Run Time Front Before Nib Below.
apply(output_withdrawal_account_at_window input ctxt s0 k out s t bo arr idx w addr cell lower rv D Out Site W Order Lo Hi Addr U P Run Time (or_intror Before)).
intros en z val Here Same Tables Key Get Cut.
apply(initialized_withdrawal_optional_word input ctxt s0 k en z bo arr idx w addr cell nib val lower D
(reached_trans _ _ _ _ _ _ Out Here) Tables Lo Hi Key Front Before);try assumption.
now rewrite Same.
Qed.
End Qcv1.

Module QddI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdp Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfq Qe4 Qgh QhF Qt2 QcO.
Import QcS Qcf Qe8 Qcr QaC QmU QmF Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp5 Qi2.
Import panLang.
Import QjZ Qei QbG Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe QaZ Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam.
Import QdA QjZ Qe4 Qjq.
Import Qap QcN.
Import QU8 QWn QAn Qey.
Import QVB Qi9.
Import QRS QWA.
Import Q6M QSQ QHm QWM Qi6 QcC QaP Qai Qbb Qbv Qaf QG Qav Qbx.
Import Qpt QmD Qak6 Qdr QfQ QY QZ.
Import Qb2 QfL QaE QayV QaxO Qdh QaJ Qbw QaR QaG.
Import QayF Qbj Qawg QaX Qar.
Import Qys Qcq Qe0 Qn2 Qah.
Import Qfk QbG.
Import Qfw.
Import Qatt Qaxr Qhq Qab.
Import Qb9m.
Theorem withdrawal_jset_older_word {F}(s t:state 64 F)bo arr idx w dest key val ret cell:
mapped s ->withdrawal_tables s bo arr idx w ->(dest=w_bt w \/ dest=w_rd w \/dest=w_wr w) ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->sourceBase<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->w2n cell+8<=w2n(w_log w) ->memory t cell=memory s cell.
Proof.
intros M State Dest Lo Bound T K V Run Base Before Journal.
pose proof State as(hp & a & d & e & H & _ & Hi & _ & J & Cap & _ & _ & _ & _ & Past & _).
destruct(returning_jset_writer (function_body guestFn_jset)s s t hp(w_log w)dest key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)
J Cap T K V(reached_root _ _)Run)as(en & fin & rv & next & n & Site & Call & Frame & Clock & Te & Ke & Ve & Al & Span & _ & G & D & B & Write).
assert(Gl:withdrawal_global_frame s en).
{ intros k Mem;rewrite G;cbn[withdrawal_globals List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(tables_across_journal_frame s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(withdrawal_set_before_block en fin bo arr idx w dest key val rv cell (path_mapped _ _ _ _ M Site)In Dest Lo Bound Te Ke Ve Call Base Before)as Out.
change(memory(state_frame t)cell=memory s cell);rewrite Frame;change(memory fin cell=memory s cell);rewrite Out.
pose proof State as(hp0 & a0 & d0 & e0 & H0 & Al0 & Lim0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Btop & Lr & Lw & Ls & Lst & Top & _).
unfold heap_ptr_at in H,H0;rewrite H in H0;injection H0 as <-;apply Write;lia.
Qed.
Import Qfx QLQ Qtv Qau Qaj QY.
Lemma withdraw_write_word {F}(s t:state 64 F)bo arr idx w key v addr val cell:
let f:=TransactionWrite in
mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(withdrawal_write_call f key v,s)=(None,t) ->sourceBase<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->w2n cell+8<=w2n(w_log w) ->memory t cell=memory s cell.
Proof.
intros f M W Lo End K V Run Base Before Journal;pose proof W as(hp & a & d & e & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bslot & Rd & Wr & _).
assert(Dst:eval s(writer_field f)=Some(ValWord(writer_table w f)))by(destruct f;first[eapply withdrawal_field_value;[exact Bs|exact Bslot]|eapply withdrawal_field_value;[exact Ts|exact Rd]|eapply withdrawal_field_value;[exact Ts|exact Wr]]).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[writer_field f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(withdrawal_tables_same bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:writer_table w f=w_bt w \/writer_table w f=w_rd w \/writer_table w f=w_wr w)by(destruct f;cbn;auto).
change(memory z cell=memory en cell);exact(withdrawal_jset_older_word en z bo arr idx w _ addr val rv cell M S D Lo End eq_refl eq_refl eq_refl Body Base Before Journal).
Qed.
Lemma set_account_earlier_word {F}(s t:state 64 F)bo arr idx w addr val ret cell:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->has_word s(strlit "a")val ->
evaluate(function_body guestFn_set_account,s)=(Some(panSem.Return ret),t) ->sourceBase<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->w2n cell+8<=w2n(w_log w) ->memory t cell=memory s cell.
Proof.
intros M W Lo Hi A V Run Base Before Journal;destruct(returning_sequence(withdrawal_write_call TransactionWrite (Var Local(strlit "addr"))(Var Local(strlit "a"))) _ s t ret eq_refl Run)as(u & Call & End).
change(memory(state_frame t)cell=memory s cell);rewrite(direct_return_frame _ _ _ _ End);exact(withdraw_write_word s u bo arr idx w (Var Local(strlit "addr"))(Var Local(strlit "a")) addr val cell M W Lo Hi A V Call Base Before Journal).
Qed.
Lemma set_account_call_word {F}(s t:state 64 F)bo arr idx w addr val e1 e2 cell:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->
evaluate(withdraw_call(strlit "set_account")[e1;e2],s)=(None,t) ->sourceBase<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->w2n cell+8<=w2n(w_log w) ->memory t cell=memory s cell.
Proof.
intros M W Lo Hi A V Run Base Before Journal;destruct(withdraw_binary s t (strlit "set_account") e1 e2 (function_body guestFn_set_account) addr val (proj1 M)ltac:(vm_compute;reflexivity)A V Run)
as(en & fin & rv & E & K & Va & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
change(memory(state_frame t)cell=memory(state_frame s)cell);rewrite Exit,<-Entry;exact(set_account_earlier_word en fin bo arr idx w addr val rv cell Me(tables_at_frame s en _ _ _ _ Entry W)Lo Hi K Va E Base Before Journal).
Qed.
End QddI.

Module Qcv2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdp Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfq Qe4 Qgh QhF Qt2 QcO.
Import QcS Qcf Qe8 Qcr QaC QmU QmF Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp5 Qi2.
Import panLang.
Import QjZ Qei QbG Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe QaZ Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam.
Import QdA QjZ Qe4 Qjq.
Import Qap QcN.
Import QU8 QWn QAn Qey.
Import QVB Qi9.
Import QRS QWA.
Import Q6M QSQ QHm QWM Qi6 QcC QaP Qai Qbb Qbv Qaf QG Qav.
Import Qpt QmD Qak6 Qdr QfQ QZ.
Import Qb2 QfL QaE QayV QaxO Qdh QaJ Qbw QaR QaG.
Import QayF Qbj Qawg QaX Qar.
Import Qys Qcq Qe0 Qn2 Qah.
Import Qfk QbG.
Import Qfw.
Import Qatt Qaxr Qhq Qab.
Import QaHM QarG Qau Qaj QY.
Import Qtv Qbx Qa1.
Import QLQ QMR QaFx Qbp Qag QbQ Qfx.
Import QbrE QddI.
Import QcNF.
Definition withdrawal_write_window w (bo cell:word 64):=
(sourceBase<=w2n cell /\w2n cell+8<=w2n(w_bs w) /\w2n cell+8<=w2n(w_log w)) \/
(w2n(w_log w)+journal_bytes<=w2n cell /\w2n cell+8<=w2n bo).
Lemma set_account_window {F}(s t:state 64 F)bo arr idx w addr val e1 e2 cell:
mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->
evaluate(withdraw_call(strlit "set_account")[e1;e2],s)=(None,t) ->
withdrawal_write_window w bo cell ->memory t cell=memory s cell.
Proof.
intros M W Low Bound Arg Value Run [(L & B & J)|(L & B)].
- exact(set_account_call_word s t bo arr idx w addr val e1 e2 cell M W Low Bound Arg Value Run L B J).
- exact(set_account_call_descriptor_word s t bo arr idx w addr val e1 e2 cell M W Low Bound Arg Value Run L B).
Qed.
Lemma withdrawal_destroy_window {F}(s t:state 64 F)bo arr idx w addr ret cell:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_destroy_account,s)=(Some(panSem.Return ret),t) ->withdrawal_write_window w bo cell ->memory t cell=memory s cell.
Proof.
intros M S Lo Hi A Run Window.
destruct(returning_sequence(withdraw_call(strlit "destroy_storage")[Var Local(strlit "addr")]) _ s t ret eq_refl Run)as(u & Clear & Rest).
destruct(withdraw_unary s u (strlit "destroy_storage") (Var Local(strlit "addr")) (strlit "addr")(function_body guestFn_destroy_storage) addr (proj1 M)ltac:(vm_compute;reflexivity) A Clear)as(en & fin & v & E & Key & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
pose proof(tables_at_frame fin u _ _ _ _ Exit(withdraw_empty_destroy en fin bo arr idx w v Me(tables_at_frame s en _ _ _ _ Entry S)E))as U.
pose proof(destroy_storage_empty_frame en fin v Me(withdrawal_tables_empty _ _ _ _ _ (tables_at_frame s en _ _ _ _ Entry S))E)as Data;injection Data as Mem _.
assert(C:memory u cell=memory s cell)by(change(memory(state_frame u)cell=memory(state_frame s)cell);rewrite Exit,<-Entry;exact(f_equal(fun m=>m cell)Mem)).
assert(Ku:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Clear);exact A).
destruct(returning_sequence(withdraw_call(strlit "set_account")[Var Local(strlit "addr");Const(n2w 1)]) _ u t ret eq_refl Rest)as(z & SetIt & End).
rewrite <-C;change(memory(state_frame t)cell=memory u cell);rewrite(direct_return_frame _ _ _ _ End);exact(set_account_window u z bo arr idx w addr(n2w 1)(Var Local(strlit "addr"))(Const(n2w 1)) cell (mapped_preserved _ _ _ _ Clear M)U Lo Hi Ku eq_refl SetIt Window).
Qed.
Theorem withdrawal_commit_window {F}(s t:state 64 F)bo arr idx w addr val ret cell:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->has_word s(strlit "a")val ->
evaluate(function_body guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->withdrawal_write_window w bo cell ->memory t cell=memory s cell.
Proof.
intros M S Lo Hi A V Run Window;destruct(returning_sequence(withdraw_call(strlit "set_account")[Var Local(strlit "addr");Var Local(strlit "a")]) _ s t ret eq_refl Run)as(u & Write & Rest).
pose proof(set_account_call_tables s u bo arr idx w addr val (Var Local(strlit "addr"))(Var Local(strlit "a")) M S Lo Hi A V Write)as U.
pose proof(set_account_window s u bo arr idx w addr val (Var Local(strlit "addr"))(Var Local(strlit "a"))cell M S Lo Hi A V Write Window)as Word.
pose proof(mapped_preserved _ _ _ _ Write M)as Mu.
assert(Au:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Write);exact A).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Rest)as(vs & pc & ls & sh & v & mid & last & Args & L & Call & Tail & ->).
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 Mu)Call)as Data end.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & B & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Up:withdrawal_tables b bo arr idx w)by(exact(withdrawal_tables_same bo arr idx w u b Mem G D B U)).
assert(Ab:has_word b(strlit "addr")addr)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Au).
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Call Mu)).
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q b last ret eq_refl Tail)as(z & Test & End)end.
change(memory(state_frame last)cell=memory s cell);rewrite(direct_return_frame _ _ _ _ End),<-Word.
assert(Bword:memory b cell=memory u cell)by(change(memory mid cell=memory u cell);exact(f_equal(fun m=>m cell)Mem)).
rewrite <-Bword;change(memory z cell=memory b cell).
destruct(if_or_skip _ _ _ _ Test)as[(bit & _ & _ & Destroy)| ->];[|reflexivity].
destruct(withdraw_unary b z (strlit "destroy_account") (Var Local(strlit "addr")) (strlit "addr")(function_body guestFn_destroy_account)addr (proj1 Mb)ltac:(vm_compute;reflexivity) Ab Destroy)as(en & fin & v0 & E & Addr & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mb).
change(memory(state_frame z)cell=memory(state_frame b)cell);rewrite Exit,<-Entry;exact(withdrawal_destroy_window en fin bo arr idx w addr v0 cell Me(tables_at_frame b en _ _ _ _ Entry Up)Lo Hi Addr E Window).
Qed.
End Qcv2.

Module QcNK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdp Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfq Qe4 Qgh QhF Qt2 QcO.
Import QcS Qcf Qe8 Qcr QaC QmU QmF Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp5 Qi2.
Import panLang.
Import QjZ Qei QbG Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe QaZ Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam.
Import QdA QjZ Qe4 Qjq.
Import Qap QcN.
Import QU8 QWn QAn Qey.
Import QVB Qi9.
Import QRS QWA.
Import Q6M QSQ QHm QWM Qi6 QcC QaP Qai Qbb Qbv Qaf QG Qav.
Import Qpt QmD Qak6 Qdr QfQ QZ.
Import Qb2 QfL QaE QayV QaxO Qdh QaJ Qbw QaR QaG.
Import QayF Qbj Qawg QaX Qar.
Import Qys Qcq Qe0 Qn2 Qah.
Import Qfk QbG.
Import Qfw.
Import Qatt Qaxr Qhq Qab.
Import QaHM QarG Qau Qaj QY.
Import Qtv Qbx Qa1.
Import QLQ QMR QaFx Qbp Qag QbQ Qfx.
Import Qv0 Qhw Qb6 QaY Qaa Ql6.
Import Qe9 Qan Qcx QcB QcX Qcg Qe3 Qff QaOT.
Import SourceSemantics.
Import Qcb.
Import Qil Qbfn Qpx QbF Qak.
Local Opaque guestAst guest_table.
Import Qbmp QwG Qmw Qeu.
Import QaoC QDe Qfj Qba QaB QaA QcP Qha QlC Qbx.

Import QaA Qfj Qae.
Import QasH Qfx Qeu Qac Qbp Q0z QmD QG3 QbrD Qat QJ QaZ Qdr.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import Qbu6 QbrE Qbu7 QaI.
Import Qcv1 Qcv2.
Theorem output_withdrawal_credit_window input ctxt s0 k out s t bo arr idx w addr cell lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out credit_body s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n cell+8<=w2n bo ->withdrawal_write_window w bo cell ->
(forall en z ret,reached output_init out (function_body guestFn_get_account)en ->
globals en=globals s ->withdrawal_tables en bo arr idx w ->has_word en(strlit "addr")addr ->
evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
memory z cell=memory en cell) ->memory t cell=memory s cell.
Proof.
intros D start Out Site Input Order Lo HiKey Akey U P Run Cut Before Window Getter.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo;pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & ret & z & fin & A & L & Enter & Look & Next & Rest & End & Cfin).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in A;cbn[extra.OPT_MMAP eval]in A;unfold has_word in Akey;rewrite Akey in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
change(evaluate(after_account_lookup,b)=(Some(panSem.Return rv),fin))in Rest.
change(reached output_init out after_account_lookup b)in Next.

assert(Zs:withdrawal_tables z bo arr idx w).
{ apply(output_withdrawal_account input ctxt s0 k out _ z bo arr idx w addr lower ret D Out Enter (tables_at_frame s _ _ _ _ _ eq_refl Input) Order Lo HiKey eq_refl U P Look).
pose proof(evaluate_clock _ _ _ _ Rest)as Cl;change(clock fin<=clock z)in Cl;lia. }
assert(Wz:memory z cell=memory s cell).
{ apply(Getter _ z ret Enter eq_refl (tables_at_frame s _ _ _ _ _ eq_refl Input) eq_refl Look).
pose proof(evaluate_clock _ _ _ _ Rest)as Cl;change(clock fin<=clock z)in Cl;lia. }
pose proof(tables_at_frame z b _ _ _ _ eq_refl Zs)as State.
pose proof State as(hp & block_arrays & read_arrays & write_arrays & H & Al & Hi & _).
destruct(returning_sequence account_copy_call after_account_copy b fin rv eq_refl Rest)as(u & Copy & Add).
pose proof(path_mapped _ _ _ _ Mo Next)as Mb.
destruct(copied_account_call b u hp Mb H Hi Copy)as(Ac & Range & Fr).
assert(AtU:reached output_init out after_account_copy u)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ AtU Add)as(args & add & l & sh & nb & sum & post & Args & Lk & SumAt & Plus & St & Rem & Finish & Cpost).
pose proof(return_bind_width _ _ _ _ _ u fin rv args add l sh nb sum Add Args Lk Plus)as Shape.
pose proof(path_mapped _ _ _ _ Mo AtU)as Mu;rewrite(proj1 Mu)in Lk.
lazymatch type of Plus with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "u256_add") ltac:(vm_compute;reflexivity) args add l sh Lk en sum _ (proj1 Mu) Plus)as Data end.
lazymatch type of Rem with evaluate(_,?en)=_=>set(st:=en)in * end.
assert(Word:has_word st(strlit "a")hp)by(unfold st,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ac).
assert(Nb:FLOOKUP(locals st)(strlit "nb")=Some nb)by(unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returning_sequence (Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))commit_balance st post rv eq_refl Rem)as(mid & StoreRun & After).
assert(AtMid:reached output_init out commit_balance mid)by(eapply reached_child;[exact St|apply seq_right_run;exact StoreRun]).
destruct(copied_balance_store st mid hp nb Word Nb Shape ltac:(pose proof(w2n_lt(heap_next hp(n2w 56)));lia) StoreRun)as(Gm & Keep).
assert(Fm:deposit_heap_frame b mid hp(heap_next hp(n2w 56))).
{ destruct Fr as(G & W);injection Data as Md Gd;split;[rewrite Gm;change(globals sum=globals b |+(strlit "heap_ptr",ValWord(heap_next hp(n2w 56))));rewrite Gd;exact G|intros a Old;rewrite Keep by exact Old;change(memory sum a=memory b a);rewrite Md;exact(W a Old)]. }
destruct(evaluate_invariants _ _ _ _ Copy)as(Du & _ & Bu & _);destruct(evaluate_invariants _ _ _ _ Plus)as(Ds & _ & Bs & _);destruct(evaluate_invariants _ _ _ _ StoreRun)as(Dm & _ & Bm & _).
assert(Sm:withdrawal_tables mid bo arr idx w).
{ destruct Fm as(G & Old);apply(tables_across_journal_frame b mid bo arr idx w hp(heap_next hp(n2w 56)) State H).
- unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity.
- unfold heap_next;apply aligned_align.
- lia.
- intros key In;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst key;cbv[withdrawal_globals List.map List.In]in In;intuition discriminate|reflexivity].
- rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du.
- rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu.
- intros x OldBound _;exact(Old x OldBound). }
assert(Kb:has_word b(strlit "addr")addr)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Akey).
destruct(returning_local_call b u (Some(strlit "a"))(strlit "acct_copy")_ Copy)as(pc0 & ls0 & rt0 & val0 & f0 & _ & _ & _ & Loc).
assert(Ku:has_word u(strlit "addr")addr)by(unfold has_word;rewrite Loc;cbn[restored_bindings];rewrite FLOOKUP_UPDATE;exact Kb).
assert(Ks:has_word st(strlit "addr")addr)by(unfold st,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ku).
pose proof(proj1(store_keeps_bindings _ _ _ _ StoreRun))as Lmid.
destruct(returning_sequence(withdraw_call(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")]) _ mid post rv eq_refl After)as(n & Commit & R).
pose proof(path_mapped _ _ _ _ Mo AtMid)as Mm.
destruct(withdraw_binary mid n (strlit "modify_state_commit")(Var Local(strlit "addr"))(Var Local(strlit "a")) commit_body addr hp (proj1 Mm)ltac:(vm_compute;reflexivity) ltac:(cbn[eval];rewrite Lmid;exact Ks)ltac:(cbn[eval];rewrite Lmid;exact Word)Commit)as(en & f & v & Ev & K & Val & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mm).
assert(Bhp:w2n cell+8<=w2n hp).
{ pose proof State as(hp0 & a0 & d0 & e0 & H0 & Al0 & Lim0 & _ & _ & _ & _ & _ & _ & _ & _ & Gap0 & Fit0 & _ & _ & Btop & Lr & Lw & Ls & Lst & Top & _).
unfold heap_ptr_at in H,H0;rewrite H in H0;injection H0 as <-;lia. }
pose proof(proj2 Fm cell Bhp)as Wmid.
change(memory(state_frame t)cell=memory s cell);rewrite End,Finish,(direct_return_frame _ _ _ _ R),Exit.
change(memory f cell=memory s cell);rewrite <-Wz.
change(memory f cell=memory b cell);rewrite <-Wmid.
change(memory f cell=memory(state_frame mid)cell);rewrite <-Entry.
exact(withdrawal_commit_window en f bo arr idx w addr hp v cell Me(tables_at_frame mid en _ _ _ _ Entry Sm)Lo HiKey K Val Ev Window).
Qed.
End QcNK.

Module QddJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdp Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfq Qe4 Qgh QhF Qt2 QcO.
Import QcS Qcf Qe8 Qcr QaC QmU QmF Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp5 Qi2.
Import panLang.
Import QjZ Qei QbG Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe QaZ Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam.
Import QdA QjZ Qe4 Qjq.
Import Qap QcN.
Import QU8 QWn QAn Qey.
Import QVB Qi9.
Import QRS QWA.
Import Q6M QSQ QHm QWM Qi6 QcC QaP Qai Qbb Qbv Qaf QG Qav.
Import Qpt QmD Qak6 Qdr QfQ QZ.
Import Qb2 QfL QaE QayV QaxO Qdh QaJ Qbw QaR QaG.
Import QayF Qbj Qawg QaX Qar.
Import Qys Qcq Qe0 Qn2 Qah.
Import Qfk QbG.
Import Qfw.
Import Qatt Qaxr Qhq Qab.
Import QaHM QarG Qau Qaj QY.
Import Qtv Qbx Qa1.
Import QLQ QMR QaFx Qbp Qag QbQ Qfx.
Import Qv0 Qhw Qb6 QaY Qaa Ql6.
Import Qe9 Qan Qcx QcB QcX Qcg Qe3 Qff QaOT.
Import SourceSemantics.
Import Qcb.
Import Qil Qbfn Qpx QbF Qak.
Local Opaque guestAst guest_table.
Import Qbmp QwG Qmw Qeu.
Import QaoC QDe Qfj Qba QaB QaA QcP Qha QlC Qbx.

Import QaA Qfj Qae.
Import QasH Qfx Qeu Qac Qbp Q0z QmD QG3 QbrD Qat QJ QaZ Qdr.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import Qbu6 QbrE Qbu7 QaI.
Import Qcv1.
Import QcNK Qcv2.
Theorem output_withdrawal_credit_word input ctxt s0 k out s t bo arr idx w addr cell nib lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out credit_body s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->w2n cell+8<=w2n(w_log w) ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n cell ->memory t cell=memory s cell.
Proof.
intros D start Out Site Input Order Lo HiKey Akey U P Run Cut Front Before Journal Nib Below.
apply(output_withdrawal_credit_window input ctxt s0 k out s t bo arr idx w addr cell lower rv D Out Site Input Order Lo HiKey Akey U P Run Cut ltac:(lia)).
- left;split;[|exact(conj Before Journal)].
change(w2n sponge_frontier)with 2701132496 in Front;change sourceBase with 2701131776;lia.
- intros en z ret Enter Name Tables Addr Look Time.
apply(output_withdrawal_account_word input ctxt s0 k out en z bo arr idx w addr cell nib lower ret D Out Enter Tables Order Lo HiKey Addr U P Look Time);try assumption.
now rewrite Name.
Qed.
End QddJ.

Module QddK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdp Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfq Qe4 Qgh QhF Qt2 QcO.
Import QcS Qcf Qe8 Qcr QaC QmU QmF Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp5 Qi2.
Import panLang.
Import QjZ Qei QbG Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe QaZ Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam.
Import QdA QjZ Qe4 Qjq.
Import Qap QcN.
Import QU8 QWn QAn Qey.
Import QVB Qi9.
Import QRS QWA.
Import Q6M QSQ QHm QWM Qi6 QcC QaP Qai Qbb Qbv Qaf QG Qav.
Import Qpt QmD Qak6 Qdr QfQ QZ.
Import Qb2 QfL QaE QayV QaxO Qdh QaJ Qbw QaR QaG.
Import QayF Qbj Qawg QaX Qar.
Import Qys Qcq Qe0 Qn2 Qah.
Import Qfk QbG.
Import Qfw.
Import Qatt Qaxr Qhq Qab.
Import QaHM QarG Qau Qaj QY.
Import Qtv Qbx Qa1.
Import QLQ QMR QaFx Qbp Qag QbQ Qfx.
Import Qv0 Qhw Qb6 QaY Qaa Ql6.
Import Qe9 Qan Qcx QcB QcX Qcg Qe3 Qff QaOT.
Import SourceSemantics.
Import Qcb.
Import Qil Qbfn Qpx QbF Qak.
Local Opaque guestAst guest_table.
Import Qbmp QwG Qmw Qeu.
Import QaoC QDe Qfj Qba QaB QaA QcP Qha QlC Qbx.

Import QaA Qfj Qae.
Import QasH Qfx Qeu Qac Qbp Q0z QmD QG3 QbrD Qat QJ QaZ Qdr.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import Qbu6 QbrE Qbu7 QaI.
Import Qcv1 Qcv2.
Import QcNK QcNJ QcNH Qcjr.
Theorem withdrawal_credit_from_block_mark input ctxt s0 k out s t bo arr idx w addr cell nib lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out credit_body s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n cell+8<=w2n bo ->
w2n(w_log w)+journal_bytes<=w2n cell ->w2n sponge_frontier<=w2n cell ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n cell ->
(forall en,reached output_init out (function_body guestFn_record_pre_state_read)en ->withdrawal_tables en bo arr idx w ->
withdrawal_block_gap en w bo) ->memory t cell=memory s cell.
Proof.
intros D start Out Site W Order Lo Hi Addr U P Run Cut End Log Front Nib Below Gaps.
apply(output_withdrawal_credit_window input ctxt s0 k out s t bo arr idx w addr cell lower rv D Out Site W Order Lo Hi Addr U P Run Cut End (or_intror(conj Log End))).
intros getter z ret Here Same Tables Key Get Time.
apply(output_withdrawal_account_at_window input ctxt s0 k out getter z bo arr idx w addr cell lower ret D Out Here Tables Order Lo Hi Key U P Get Time (or_introl End)).
intros en fin value At Ge Te Ae Read Tfin.
apply(initialized_withdrawal_optional_window input ctxt s0 k en fin bo arr idx w addr cell nib value lower D
(reached_trans _ _ _ _ _ _ Out At) Te Lo Hi Ae Front End ltac:(lia));try assumption.
- intros x Visit Wx;exact(Gaps x (reached_trans _ _ _ _ _ _ At Visit) Wx).
- now rewrite Ge,Same.
Qed.
End QddK.

Module QcNL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdp Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfq Qe4 Qgh QhF Qt2 QcO.
Import QcS Qcf Qe8 Qcr QaC QmU QmF Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp5 Qi2.
Import panLang.
Import QjZ Qei QbG Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe QaZ Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam.
Import QdA QjZ Qe4 Qjq.
Import Qap QcN.
Import QU8 QWn QAn Qey.
Import QVB Qi9.
Import QRS QWA.
Import Q6M QSQ QHm QWM Qi6 QcC QaP Qai Qbb Qbv Qaf QG Qav.
Import Qpt QmD Qak6 Qdr QfQ QZ.
Import Qb2 QfL QaE QayV QaxO Qdh QaJ Qbw QaR QaG.
Import QayF Qbj Qawg QaX Qar.
Import Qys Qcq Qe0 Qn2 Qah.
Import Qfk QbG.
Import Qfw.
Import Qatt Qaxr Qhq Qab.
Import QaHM QarG Qau Qaj QY.
Import Qtv Qbx Qa1.
Import QLQ QMR QaFx Qbp Qag QbQ Qfx.
Import Qv0 Qhw Qb6 QaY Qaa Ql6.
Import Qe9 Qan Qcx QcB QcX Qcg Qe3 Qff QaOT.
Import SourceSemantics.
Import Qcb.
Import Qil Qbfn Qpx QbF Qak.
Local Opaque guestAst guest_table.
Import Qbmp QwG Qmw Qeu.
Import QaoC QDe Qfj Qba QaB QaA QcP Qha QlC Qbx.

Import QaA Qfj Qae.
Import QasH Qfx Qeu Qac Qbp Q0z QmD QG3 QbrD Qat QJ QaZ Qdr.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import Qbu6 QbrE Qbu7 QaI.
Import Qcz QbKN Qgu Q5J Qaj QaL.
Import alist.
Import QddJ QbKO.
Import QddK Qcjr.
Definition withdrawal_observed_cell {F}(out:state 64 F)bo arr idx w (cell:word 64):=
(w2n cell+8<=w2n(w_bs w) /\w2n cell+8<=w2n(w_log w)) \/
(w2n cell+8<=w2n bo /\w2n(w_log w)+journal_bytes<=w2n cell /\
forall en,reached output_init out (function_body guestFn_record_pre_state_read)en ->withdrawal_tables en bo arr idx w ->
withdrawal_block_gap en w bo).
Theorem actual_row_credit_word_observed input ctxt s0 k out s t bo arr idx w rows j count lower cell nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out withdraw_credit_call s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->
has_word s(strlit "w")(indexed_word rows(n2w j)44) ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(withdraw_credit_call,s)=(None,t) ->lower<=clock t ->w2n sponge_frontier<=w2n cell ->withdrawal_observed_cell out bo arr idx w cell ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n cell ->memory t cell=memory s cell.
Proof.
intros D start Out Site State Order Lo Size Active Row U P Run Time Front Window Nib Below.
assert(Code:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=guest_table)by(exact(path_code _ _ Code _ _(reached_trans _ _ _ _ _ _ Out Site))).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & v & z & Args & L & Body & _ & ->).
set(addr:=withdrawal_row_address rows j).
assert(K:eval s(Op asm.Add[Var Local(strlit "w");Const(n2w 16)])=Some(ValWord addr))by(exact(increment_eval s _ _ _ Row)).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite K in Args;destruct(eval s(Var Local(strlit "wei")))as[amount|]eqn:Amount;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Path:reached output_init out credit_body en).
{ eapply reached_child;[exact Site|unfold withdraw_credit_call,withdraw_call;apply called_run with(rt:=One);exists [ValWord addr;amount];split;[cbn[extra.OPT_MMAP];rewrite K,Amount;reflexivity|split;[exact Lookup|exact(returned_discard_has_clock _ _ _ _ Run)]]]. }
destruct(withdrawal_row_in_input rows(w_bs w)j count Lo Size Active)as(Begin & End).
change(memory z cell=memory en cell);destruct Window as[(Before & Journal)|(EndCell & Log & Gaps)].
- exact(output_withdrawal_credit_word input ctxt s0 k out en z bo arr idx w addr cell nib lower v D Out Path
(tables_at_frame s en _ _ _ _ eq_refl State)Order Begin End eq_refl U P Body Time Front Before Journal Nib Below).
- exact(withdrawal_credit_from_block_mark input ctxt s0 k out en z bo arr idx w addr cell nib lower v D Out Path
(tables_at_frame s en _ _ _ _ eq_refl State)Order Begin End eq_refl U P Body Time EndCell Log Front Nib Below Gaps).
Qed.

Import Qa8k QbKO Qhc Qa0 Qd0.
Import QVs.
Theorem withdrawal_iteration_word_observed input ctxt s0 k out s t bo arr idx w rows j n lower cell nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out withdrawal_iteration s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->
has_word s(strlit "wd")rows ->has_word s(strlit "i")(n2w j) ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(withdrawal_iteration,s)=(None,t) ->lower<=clock t ->w2n sponge_frontier<=w2n cell ->withdrawal_observed_cell out bo arr idx w cell ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n cell ->memory t cell=memory s cell.
Proof.
intros D start Out Site W Order Lo Span Live Rows Iw U P Run Time Front Window Nib Below.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(normal_reached_decl _ _ _ _ _ _ _ _ Site Run)as(raw & u & V & A1 & B1 & ->).
change(eval s(indexed_address(strlit "wd")(strlit "i")44)=Some raw)in V;rewrite(indexed_eval s _ _ _ _ 44 Rows Iw)in V;injection V as <-.
destruct(normal_reached_decl _ _ _ _ _ _ _ _ A1 B1)as(amt & z & _ & A2 & B2 & ->).
lazymatch type of B2 with evaluate(_,?entry_state)=_=>set(b:=entry_state)in * end.
assert(Mb:mapped b)by(exact(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out A2))).
destruct(normal_arithmetic_bind _ _ _ _ _ _ (strlit "u256_mul") _ _ (proj1 Mb) ltac:(vm_compute;reflexivity) A2 B2)
as(v & en & last & A3 & L & B3 & Mem & G & Dom & Byte & Exit & Clock).
destruct(seq_done _ _ _ _ B3)as(mid & Credit & Rest).
assert(R:has_word en(strlit "w")(indexed_word rows(n2w j)44)).
{ unfold has_word;rewrite L;unfold b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(We:withdrawal_tables en bo arr idx w)by(exact(withdrawal_tables_same bo arr idx w b en Mem G Dom Byte (tables_at_frame s b _ _ _ _ eq_refl W))).
assert(Cut:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Rest);change(lower<=clock z)in Time;lia).
assert(At:reached output_init out withdraw_credit_call en)by(eapply reached_child;[exact A3|apply seq_left_run]).
assert(Ne:FLOOKUP(globals en)nibble_key=Some(ValWord nib))by(rewrite G;exact Nib).
pose proof(actual_row_credit_word_observed input ctxt s0 k out en mid bo arr idx w rows j n lower cell nib D Out At We Order Lo Span Live R U P Credit Cut Front Window Ne Below)as Mid.
destruct(seq_done _ _ _ _ Rest)as(after & Clear & Inc).
assert(Cm:memory after=memory mid).
{ rewrite evaluate_eqn in Clear;cbn[evaluate_body eval]in Clear;destruct(is_valid_value _ _ _ _)in Clear;[injection Clear as <-;reflexivity|discriminate Clear]. }
assert(F:state_frame last=state_frame after).
{ rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc;destruct(eval after _)as[val|]in Inc;[|discriminate Inc];destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as <-;reflexivity|discriminate Inc]. }
lazymatch type of Exit with state_frame ?x=_=>change(memory(state_frame x)cell=memory s cell)end;rewrite Exit,F;change(memory after cell=memory b cell);rewrite Cm,Mid,Mem;reflexivity.
Qed.

Import QVs QcR.
Import Qhe.
Theorem withdrawal_loop_earlier_word_observed input ctxt s0 k out bo arr idx w rows n lower cell nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->
n<=2^32 ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n cell ->withdrawal_observed_cell out bo arr idx w cell ->w2n nib+64<=w2n cell ->
forall s t j,reached output_init out (While withdrawal_guard withdrawal_iteration)s ->
withdrawal_tables s bo arr idx w ->has_word s(strlit "wd")rows ->has_word s(strlit "i")(n2w j) ->has_word s(strlit "nwd")(n2w n) ->j<=n ->
evaluate(While withdrawal_guard withdrawal_iteration,s)=(None,t) ->lower<=clock t ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->memory t cell=memory s cell.
Proof.
intros D start Out Order Lo Size Cap U P Front Window Below s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t j Site W Rows Iw Nw Bound Run Time Nib;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s withdrawal_guard)as[[[flag]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On in Run;[|injection Run as <-;reflexivity].
assert(Nz:flag<>n2w 0)by(intro Eq;subst;discriminate On).
pose proof(payload_guard_bound s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
destruct(evaluate(withdrawal_iteration,dec_clock s))as[[r|]mid]eqn:Body in Run.
- pose proof(byte_flow_sound withdrawal_iteration eq_refl _ _ _ Body)as Ordinary;destruct r;try discriminate;contradiction.
- pose proof(evaluate_clock _ _ _ _ Run)as Past.
pose proof(withdrawal_iteration_tables input ctxt s0 k out (dec_clock s) mid bo arr idx w rows j n lower D Out Here (tables_at_frame s _ _ _ _ _ eq_refl W) Order Lo Size Live Rows Iw U P Body ltac:(lia))as Mid.
assert(L:clock mid<clock s)by(pose proof(evaluate_clock _ _ _ _ Body)as Cl;change(clock mid<=clock s-1)in Cl;lia).
pose proof(nested_stride_sound(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock s)(n2w j)Iw)as Inc.
pose proof(nested_stride_sound(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock s)(n2w n)Nw)as Count.
pose proof(nested_stride_sound(strlit "wd")withdrawal_iteration 0 eq_refl(dec_clock s)rows Rows)as Array.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count,Array.
pose proof(withdrawal_iteration_word_observed input ctxt s0 k out (dec_clock s) mid bo arr idx w rows j n lower cell nib D Out Here (tables_at_frame s _ _ _ _ _ eq_refl W) Order Lo Size Live Rows Iw U P Body ltac:(lia) Front Window Nib Below)as Keep.
assert(C0:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code(dec_clock s)=guest_table)by(exact(path_code _ _ C0 _ _ (reached_trans _ _ _ _ _ _ Out Here))).
assert(Nm:FLOOKUP(globals mid)nibble_key=Some(ValWord nib))by(rewrite(run_keeps_key _ _ (proj1 nibble_key_checked)(withdrawal_iteration,dec_clock s) C eq_refl _ _ Body);exact Nib).
change(memory mid cell=memory s cell)in Keep;rewrite <-Keep;exact(IH (clock mid)L mid eq_refl t (j+1)(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz Tick Body(or_introl eq_refl)))Mid Array Inc Count ltac:(lia) Run Time Nm).
Qed.
End QcNL.

Module QatN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdp Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfq Qe4 Qgh QhF Qt2 QcO.
Import QcS Qcf Qe8 Qcr QaC QmU QmF Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp5 Qi2.
Import panLang.
Import QjZ Qei QbG Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe QaZ Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam.
Import QdA QjZ Qe4 Qjq.
Import Qap QcN.
Import QU8 QWn QAn Qey.
Import QVB Qi9.
Import QRS QWA.
Import Q6M QSQ QHm QWM Qi6 QcC QaP Qai Qbb Qbv Qaf QG Qav.
Import Qpt QmD Qak6 Qdr QfQ QZ.
Import Qb2 QfL QaE QayV QaxO Qdh QaJ Qbw QaR QaG.
Import QayF Qbj Qawg QaX Qar.
Import Qys Qcq Qe0 Qn2 Qah.
Import Qfk QbG.
Import Qfw.
Import Qatt Qaxr Qhq Qab.
Import QaHM QarG Qau Qaj QY.
Import Qtv Qbx Qa1.
Import QLQ QMR QaFx Qbp Qag QbQ Qfx.
Import Qv0 Qhw Qb6 QaY Qaa Ql6.
Import Qe9 Qan Qcx QcB QcX Qcg Qe3 Qff QaOT.
Import SourceSemantics.
Import Qcb.
Import Qil Qbfn Qpx QbF Qak.
Local Opaque guestAst guest_table.
Import Qbmp QwG Qmw Qeu.
Import QaoC QDe Qfj Qba QaB QaA QcP Qha QlC Qbx.

Import QaA Qfj Qae.
Import QasH Qfx Qeu Qac Qbp Q0z QmD QG3 QbrD Qat QJ QaZ Qdr.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import Qbu6 QbrE Qbu7 QaI.
Import Qcz QbKN Qgu Q5J Qaj QaL.
Import alist.
Import Qa8k QbKO Qhc Qa0 Qd0.
Import QVs.
Import QcR QaT Qn5 QER Qi6 QdA.
Import QdY.
Definition withdrawal_inputs {F} := @QdY.withdrawal_inputs F.
Definition withdrawal_merge:=withdraw_call(strlit "incorporate_tx_into_block")[].
Lemma returning_input_decl {F} root(start s t:state 64 F)key sh e q ret:
reached root start (Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some(panSem.Return ret),t) ->
exists v z,eval s e=Some v /\reached root start q(set_var key v s) /\evaluate(q,set_var key v s)=(Some(panSem.Return ret),z) /\t=leave_local s z key.
Proof.
intros Site Run;destruct(returning_declaration _ _ _ _ _ _ _ _ _ Site Run)as(v & z & V & _ & A & E).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(x & y & X & Y & ->);rewrite V in X;injection X as <-;rewrite E in Y;injection Y as <-;exists v,z;auto.
Qed.
Lemma withdrawal_field_read {F}(s:state 64 F)pl off value v:has_word s(strlit "pl")pl ->gas_cell s pl off=panSem.Word value ->
eval s(panLang.Load One(Op asm.Add[Var Local(strlit "pl");Const(n2w off)]))=Some v ->v=ValWord value.
Proof.
intros P W;cbn[eval extra.OPT_MMAP];rewrite P;change(mem_load One(pl+(n2w off+n2w 0))%w(memaddrs s)(memory s)(structs s)=Some v ->v=ValWord value).
rewrite(proj1 WORD_ADD_0);cbn[mem_load mem_load_f];destruct(classical_dec _);[unfold gas_cell in W;rewrite W;intros [= <-];reflexivity|discriminate].
Qed.
Import QcNL Qhe.
End QatN.

Module QPm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdp Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfq Qe4 Qgh QhF Qt2 QcO.
Import QcS Qcf Qe8 Qcr QaC QmU QmF Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp5 Qi2.
Import panLang.
Import QjZ Qei QbG Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe QaZ Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam.
Import QdA QjZ Qe4 Qjq.
Import Qap QcN.
Import QU8 QWn QAn Qey.
Import QVB Qi9.
Import QRS QWA.
Import Q6M QSQ QHm QWM Qi6 QcC QaP Qai Qbb Qbv Qaf QG Qav.
Import Qpt QmD Qak6 Qdr QfQ QZ.
Import Qb2 QfL QaE QayV QaxO Qdh QaJ Qbw QaR QaG.
Import QayF Qbj Qawg QaX Qar.
Import Qys Qcq Qe0 Qn2 Qah.
Import Qfk QbG.
Import Qfw.
Import Qatt Qaxr Qhq Qab.
Import QaHM QarG Qau Qaj QY.
Import Qtv Qbx Qa1.
Import QLQ QMR QaFx Qbp Qag QbQ Qfx.
Import Qv0 Qhw Qb6 QaY Qaa Ql6.
Import Qe9 Qan Qcx QcB QcX Qcg Qe3 Qff QaOT.
Import SourceSemantics.
Import Qcb.
Import Qil Qbfn Qpx QbF Qak.
Local Opaque guestAst guest_table.
Import Qbmp QwG Qmw Qeu.
Import QaoC QDe Qfj Qba QaB QaA QcP Qha QlC Qbx.

Import QaA Qfj Qae.
Import QasH Qfx Qeu Qac Qbp Q0z QmD QG3 QbrD Qat QJ QaZ Qdr.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import Qbu6 QbrE Qbu7 QaI.
Import Qcz QbKN Qgu Q5J Qaj QaL.
Import alist.
Import Qa8k QbKO Qhc Qa0 Qd0.
Import QVs.
Import QcR QaT Qn5 QER Qi6 QdA.
Import QdY.
Import QatN.
Definition withdrawal_inputs {F} := @QatN.withdrawal_inputs F.
Definition withdrawal_merge:=QatN.withdrawal_merge.
Definition returning_input_decl {F} := @QatN.returning_input_decl F.
Definition withdrawal_field_read {F} := @QatN.withdrawal_field_read F.
End QPm.

Module QyJ.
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
Import QN QT Qaf QJ Qbo QbH QaG QaV Qmx QbY Qbz Qau Qaq Qaa.

Import Qdg QeT.
Local Opaque evaluate guest_table.
Local Abbreviation merge_body := (function_body guestFn_merge_tx_into_block).

Import Qay.
Local Abbreviation builder_body := (function_body guestFn_update_builder_from_tx).
Import Qh2 QVD QP0 QaRI Qys QagY QHh Qid QaT QaA QGt Qaa QG QaD Qah Qqg.
Definition withdrawal_account_changes:=map strlit ["idx_start_account";"get_code";"add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"].
Definition account_scan_writer f:=listed_builder_call builder_readers f ||listed_builder_call withdrawal_account_changes f.






Import QPm QcR QaJ QaR Qdc Qab.
End QyJ.

Module Qabd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import extra.
Import QcM Qay Qg4 QbX Qan QJ Qaf QT QN Qib QU Qdg QyJ QaUw QajB Qdx Qce.
Definition vector_names:=map strlit ["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"].
Definition vector_bodies:=map function_body [guestFn_add_balance_change;guestFn_add_nonce_change;guestFn_add_code_change;guestFn_bal_remove_change].
Definition vector_family:=Eval vm_compute in call_closure 5000 [] vector_names.
Definition vector_member(f:funname):=existsb(fun g=>bool_decide(g=f))vector_family.
Definition not_accounts_set(p:prog 64):=match p with
|Call _ f args|DecCall _ _ f args _=>named_setter f &&negb(match args with Var Global k::_=>bool_decide(k=strlit "bal_accounts")|_=>false end)
|_=>false end.
Definition delete_start(p:prog 64):=match p with
|Dec k _ _(Dec t _ _(DecCall l _ f _ (Seq(If _ _ _) _)))=>
bool_decide(k=strlit "klen") && bool_decide(t=strlit "stride") && bool_decide(l=strlit "leaf") && bool_decide(f=strlit "htab_find_leaf")
|_=>false end.
Definition vector_start(p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "bal_ensure_account") || bool_decide(f=strlit "htab_get")
|_=>false end.
Example vector_calls_checked:
forallb(excluded_entry not_accounts_set vector_member)(functions guestAst)=true /\
forallb(excluded_entry delete_start vector_member)(functions guestAst)=true /\
forallb(excluded_entry vector_start Qce.writer_family)(functions guestAst)=true /\
delete_start(function_body guestFn_htab_del)=true /\
forallb(fun p=>excludes_site not_accounts_set vector_member p &&excludes_site delete_start vector_member p &&
vector_start p &&output_tail_floor_check p &&negb(setter_header p))vector_bodies=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma skip_index_vector:~List.In(strlit "idx_start_account")builder_vector_changes.
Proof. intros [E|[E|[E|[E|[E|[E|[]]]]]]];discriminate. Qed.
Lemma skip_code_vector:~List.In(strlit "get_code")builder_vector_changes.
Proof. intros [E|[E|[E|[E|[E|[E|[]]]]]]];discriminate. Qed.
Local Opaque functions guestAst guest_table.
Lemma account_vector_body f(vs:list(panSem.v 64))p ls rt:List.In f withdrawal_account_changes ->List.In f builder_vector_changes ->
lookup_code guest_table f vs=Some(p,(ls,rt)) ->List.In p vector_bodies.
Proof.
intros Name V Look;destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- exact(False_rect _ (skip_index_vector V)).
- exact(False_rect _ (skip_code_vector V)).
- lookup_merge_table_body Look (function_body guestFn_add_balance_change);cbn[vector_bodies List.map List.In];tauto.
- lookup_merge_table_body Look (function_body guestFn_add_nonce_change);cbn[vector_bodies List.map List.In];tauto.
- lookup_merge_table_body Look (function_body guestFn_add_code_change);cbn[vector_bodies List.map List.In];tauto.
- lookup_merge_table_body Look (function_body guestFn_bal_remove_change);cbn[vector_bodies List.map List.In];tauto.
Qed.
Lemma vector_body_facts p:List.In p vector_bodies ->
excludes_site not_accounts_set vector_member p=true /\excludes_site delete_start vector_member p=true /\
vector_start p=true /\output_tail_floor_check p=true /\setter_header p=false.
Proof.
intros I;destruct vector_calls_checked as(_ & _ & _ & _ & All);rewrite forallb_forall in All;specialize(All _ I).
repeat rewrite Bool.andb_true_iff in All;destruct All as((((A & B) & C) & D) & E);apply Bool.negb_true_iff in E;tauto.
Qed.

Lemma vector_no_delete {F} p(s u:state 64 F):
List.In p vector_bodies ->code s=guest_table ->~reached p s (function_body guestFn_htab_del)u.
Proof.
intros P C At;destruct vector_calls_checked as(_ & Safe & _ & Yes & _).
destruct(vector_body_facts p P)as(_ & Check & _).
pose proof(excluded_reach _ _ Safe p s _ u C Check At);congruence.
Qed.
End Qabd.

Module Qbu8.
Import Base Classical.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qan Qay QbX Qib.
Local Abbreviation merge_body := (function_body guestFn_merge_tx_into_block).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qmx QU.
Import words.
Import asm.
Import QjN QU.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Definition union_header(p:prog 64):=match p with
|Dec k One (panLang.Load One (Op asm.Add [Var Local src;panLang.Const off])) (Dec i One _ (Seq(While _ _) _)) =>
bool_decide(k=strlit "cap" /\src=strlit "src" /\off=n2w 24 /\i=strlit "i")
|_=>false end.
Definition named_union f:=bool_decide(f=strlit "htab_union_into").


Local Opaque guest_table evaluate guestAst.
End Qbu8.

Module Qb1A.
Import Base Classical.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qan Qay QbX Qib.
Local Abbreviation merge_body := (function_body guestFn_merge_tx_into_block).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qmx QU.
Import words.
Import asm.
Import QjN QU.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qbu8 Qg4.
Import Qac Qbn.
Import list.
Import QGf Qdg Qbc.
Import QSq QGt QsA Qar QaD Qad QaH QU QY QG QQ Qae Qab.
Import QP0 Qys QaG.
Import QHg.
Definition pinned_destination_layout {F}(en:state 64 F) ts cell pins dst:=
exists (hp:word 64) r,table_address r=dst /\heap_ptr_at en hp /\w2n hp<=w2n heap_limit /\reusable_instance_ready en hp r /\
forall a,pinned_word ts cell pins a ->separated_row_word hp r a.


Lemma pinned_set_frame {F}(en z:state 64 F)ts cell pins dst key value ret:
mapped en ->pinned_destination_layout en ts cell pins dst ->
has_word en(strlit "t")dst ->has_word en(strlit "key")key ->has_word en(strlit "value")value ->
evaluate(setter,en)=(Some(panSem.Return ret),z) ->forall a,pinned_word ts cell pins a ->memory z a=memory en a.
Proof.
intros M (hp & r & <- & H & Fit & Ready & Sep) T K V Run a Own.
exact(separated_row_set_word en z hp r key value ret a Ready H Fit M T K V Run (Sep a Own)).
Qed.
End Qb1A.

Module Qcv3.
Import Base Classical.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qan Qay QbX Qib.
Local Abbreviation merge_body := (function_body guestFn_merge_tx_into_block).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qmx QU.
Import words.
Import asm.
Import QjN QU.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qbu8 Qg4.
Import Qac Qbn.
Import list.
Import QGf Qdg Qbc.
Import QSq QGt QsA Qar QaD Qad QaH QU QY QG QQ Qae Qab.
Import QP0 Qys QaG.
Import QHg.
Import Qb1A Qbi QaX QZ Qam.
Lemma pinned_layout_from_group {F}(en:state 64 F)hp owns rows target ts cell pins:
heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->reusable_instance_group en hp owns rows ->List.In target rows ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
owns ts 72 ->(exists b n,owns b n /\contained_word b n cell) ->
(forall off tab,List.In(off,tab)pins ->off+8<=72 /\tab<>table_address target /\
exists peer,List.In peer rows /\table_address peer=tab) ->
pinned_destination_layout en ts cell pins(table_address target).
Proof.
intros Hp Fit (Ready & Apart) Member Bounds Tx (base & bytes & Prior & InCell) Pins.
destruct(Ready target Member)as(Live & Frame);exists hp,target;split;[reflexivity|split;[exact Hp|split;[exact Fit|split;[exact Live|]]]].
intros addr [->|[->|(off & tab & Pin & [->| ->])]].
- exists base,bytes;destruct(Bounds _ _ Prior)as(L & Size & Top);split;[exact L|split;[exact Size|split;[exact Top|split;[apply(proj1(apart_as_segments _ _) Frame);exact Prior|exact InCell]]]].
- destruct(Bounds _ _ Tx)as(L & Size & Top);exact(owned_row_slot hp target owns ts 72 16 Frame Tx L Size Top ltac:(lia)).
- destruct(Bounds _ _ Tx)as(L & Size & Top);destruct(Pins _ _ Pin)as(Slot & _);exact(owned_row_slot hp target owns ts 72 off Frame Tx L Size Top Slot).
- destruct(Pins _ _ Pin)as(_ & Ne & peer & In & <-).
pose proof(proj1(Ready peer In))as(L & Width & Wide & Content).
assert(Head:instance_segments peer(table_address peer)88)by(left;auto).
destruct(reusable_table_contents_segments en hp _ _ _ _ Content L Wide _ _ Head)as(Base & Size & Top).
exact(owned_row_slot hp target (instance_segments peer)(table_address peer)88 24
(Apart target peer Member In ltac:(congruence)) Head Base Size Top ltac:(lia)).
Qed.
End Qcv3.

Module QEU.
Import Base Classical.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qan Qay QbX Qib.
Local Abbreviation merge_body := (function_body guestFn_merge_tx_into_block).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qmx QU.
Import words.
Import asm.
Import QjN QU.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qbu8 Qg4.
Import Qac Qbn.
Import list.
Import QGf Qdg Qbc.
Import QSq QGt QsA Qar QaD Qad QaH QU QY QG QQ Qae Qab.
Import QP0 Qys QaG.
Import QHg QPK.
Import Qb1A Qbi QaX QZ Qam.
Import Qcv3 Qbe Qa2 QaR QaJ Qa3.
Definition record_pointer {F}(en:state 64 F)base off:word 64:=
match gas_cell en base off with Word ptr=>ptr end.
Lemma bound_row_addresses {F}(en:state 64 F)base specs items:
List.Forall2(represents_block_row en base)specs items ->
map (record_pointer en base)(map record_offset specs)=map table_address items.
Proof.
intros Rows;induction Rows as[|spec item rest more ((Dom & Slot) & Width & Stride) Bind IH];[reflexivity|].
cbn[map];unfold record_pointer at 1;rewrite Slot,IH;reflexivity.
Qed.
Lemma distinct_mapped_members {A B:Type}(f:A->B)xs x y:List.NoDup(map f xs) ->List.In x xs ->List.In y xs ->
f x=f y ->x=y.
Proof.
induction xs as[|h tl IH];cbn;[tauto|].
intros ND X Y E;inversion ND as[|? ? Fresh Rest];subst.
destruct X as[<-|X],Y as[<-|Y];auto.
- exfalso;apply Fresh;rewrite E;apply in_map;exact Y.
- exfalso;apply Fresh;rewrite <-E;apply in_map;exact X.
Qed.
Definition code_peer_rows (pins:list(N*word 64)):=
forall off tab,List.In(off,tab)pins ->List.In off [24;32;48].

Lemma withdrawal_code_peer_rows pins:
map fst pins=[24;32;48] ->code_peer_rows pins.
Proof.
intros Offsets off tab Present;rewrite <-Offsets;exact(in_map fst pins (off,tab) Present).
Qed.

Lemma code_peer_transaction_rows pins:code_peer_rows pins ->pinned_transaction_rows pins.
Proof.
intros Peers off tab Present.
destruct(Peers off tab Present)as[<-|[<-|[<-|[]]]];vm_compute;tauto.
Qed.

Lemma pinned_bound_tx_code_peers {F}(en:state 64 F)tx pins fresh:
List.Forall2(represents_block_row en tx)tx_rows fresh ->List.NoDup(map table_address fresh) ->
code_peer_rows pins ->
(forall off tab,List.In(off,tab)pins ->gas_cell en tx off=Word tab) ->
forall off tab,List.In(off,tab)pins ->
off+8<=72 /\tab<>record_pointer en tx 40 /\exists peer,List.In peer fresh /\table_address peer=tab.
Proof.
intros Bind ND Offsets Slots off tab In.
pose proof(bound_row_addresses en tx _ _ Bind)as Rows.
pose proof(Offsets off tab In)as O.
assert(Here:List.In off(map record_offset tx_rows))by(destruct O as[<-|[<-|[<-|[]]]];vm_compute;tauto).
assert(Val:record_pointer en tx off=tab)by(unfold record_pointer;now rewrite(Slots _ _ In)).
split;[destruct O as[<-|[<-|[<-|[]]]];lia|split].
- intros Same;rewrite <-Rows in ND.
assert(E:off=40)by(apply(distinct_mapped_members (record_pointer en tx) (map record_offset tx_rows) off 40 ND Here ltac:(vm_compute;tauto));congruence).
destruct O as[<-|[<-|[<-|[]]]];discriminate E.
- assert(Mem:List.In tab(map table_address fresh))by(rewrite <-Rows,<-Val;apply in_map;exact Here).
apply in_map_iff in Mem as(peer & Eq & Peer);exists peer;auto.
Qed.
End QEU.

Module QddL.
Import Base Classical.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qan Qay QbX Qib.
Local Abbreviation merge_body := (function_body guestFn_merge_tx_into_block).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qmx QU.
Import words.
Import asm.
Import QjN QU.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qbu8 Qg4.
Import Qac Qbn.
Import list.
Import QGf Qdg Qbc.
Import QSq QGt QsA Qar QaD Qad QaH QU QY QG QQ Qae Qab.
Import QP0 Qys QaG.
Import QHg.
Import Qb1A Qbi QaX QZ Qam.
Import Qcv3 Qbe Qa2 QaR QaJ Qa3.
Import QEU QbJ QbT Qbd Qdp QzE.
Lemma distinct_app_members {A:Type}(xs ys:list A):List.NoDup(xs++ys) ->
List.NoDup ys /\(forall x,List.In x xs -> ~List.In x ys).
Proof.
induction xs as[|h tl IH];cbn;intros ND;[split;[exact ND|tauto]|].
inversion ND as[|? ? None Rest];subst;destruct(IH Rest)as(End & Disjoint).
split;[exact End|intros x [<-|In] Right;[apply None;apply in_or_app;auto|exact(Disjoint x In Right)]].
Qed.
Lemma pinned_group_destination_for_code_peers {F}(en:state 64 F)hp owns old fresh tx cell pins tab:
heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->reusable_instance_group en hp owns(old++fresh) ->
List.NoDup(map table_address(old++fresh)) ->List.Forall2(represents_block_row en tx)tx_rows fresh ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
owns tx 72 ->(exists b n,owns b n /\contained_word b n cell) ->
code_peer_rows pins ->(forall off p,List.In(off,p)pins ->gas_cell en tx off=Word p) ->
(List.In tab(map table_address old) \/ tab=record_pointer en tx 40) ->
pinned_destination_layout en tx cell pins tab.
Proof.
intros Hp Fit G ND Rows Bounds Tx Prior Offsets Slots Dest.
rewrite map_app in ND;destruct(distinct_app_members _ _ ND)as(Fresh & Cross).
pose proof(pinned_bound_tx_code_peers en tx pins fresh Rows Fresh Offsets Slots)as P.
assert(Bind:tab=record_pointer en tx 40 ->List.In tab(map table_address fresh)).
{ intros ->;rewrite <-(bound_row_addresses en tx _ _ Rows);apply in_map;vm_compute;tauto. }
assert(Any:List.In tab(map table_address(old++fresh))).
{ rewrite map_app;apply in_or_app;destruct Dest as[D|D];[left;exact D|right;exact(Bind D)]. }
apply in_map_iff in Any as(target & E & Mem);rewrite <-E.
refine(pinned_layout_from_group en hp owns _ target tx cell pins Hp Fit G Mem Bounds Tx Prior _).
intros off p Pin;destruct(P off p Pin)as(Size & Ne & peer & In & Ptr).
split;[exact Size|split;[|exists peer;split;[apply in_or_app;auto|exact Ptr]]].
intros Same;destruct Dest as[OldPtr|Code];[|congruence].
apply(Cross tab OldPtr);rewrite <-E,<-Same,<-Ptr;apply in_map;exact In.
Qed.
End QddL.

Module QddM.
Import Qas.
Import Base Classical.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qan Qay QbX Qib.
Local Abbreviation merge_body := (function_body guestFn_merge_tx_into_block).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qmx QU.
Import words.
Import asm.
Import QjN QU.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qbu8 Qg4.
Import Qac Qbn.
Import list.
Import QGf Qdg Qbc.
Import QSq QGt QsA Qar QaD Qad QaH QU QY QG QQ Qae Qab.
Import QP0 Qys QaG.
Import QHg.
Import Qb1A Qbi QaX QZ Qam.
Import Qcv3 Qbe Qa2 QaR QaJ Qa3.
Import QEU QbJ QbT Qbd Qdp QzE.
Import QddL.
Definition withdrawal_group {F}(en:state 64 F)bs tx cell:=
exists hp owns old fresh,heap_ptr_at en hp /\w2n hp<=w2n heap_limit /\reusable_instance_group en hp owns(old++fresh) /\
List.NoDup(map table_address(old++fresh)) /\List.Forall2(represents_block_row en bs)(block_rows++[account_index_table])old /\
List.Forall2(represents_block_row en tx)tx_rows fresh /\(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) /\
owns bs 80 /\owns tx 72 /\(exists b n,owns b n /\contained_word b n cell).
Theorem withdrawal_group_seed {F}(en:state 64 F)bs pl rows n bo arr tx log builder cell:
active_block_transaction_tables en bs pl rows n bo arr tx log builder ->88<=w2n cell ->w2n cell+8<=w2n bs ->
withdrawal_group en bs tx cell.
Proof.
intros(hp & old & fresh & H & _ & Hi & Order & _ & _ & _ & B & T & Unique & Gr & Bounds) Low High.
exists hp, (plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx),old,fresh.
split;[exact H|split;[exact Hi|split;[apply seed_runtime_group;exact Gr|split;[exact Unique|split;[exact B|split;[exact T|split;[exact Bounds|split;[|split]]]]]]]].
- left;left;auto.
- right;auto.
- exists(n2w 88),(w2n bs+80-88);split;[left;unfold withdrawal_block_regions;right;right;right;right;right;auto|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Theorem withdrawal_group_field_for_code_peers {F}(en:state 64 F)bs tx cell pins tab:
withdrawal_group en bs tx cell ->code_peer_rows pins ->
(forall off p,List.In(off,p)pins ->gas_cell en tx off=Word p) ->
((exists off,List.In off(map record_offset block_rows) /\gas_cell en bs off=Word tab) \/gas_cell en tx 40=Word tab) ->
pinned_destination_layout en tx cell pins tab.
Proof.
intros(hp & owns & old & fresh & H & Fit & Group & ND & B & T & Bounds & Bs & Tx & Cell) Offsets Slots D.
apply(pinned_group_destination_for_code_peers en hp owns old fresh tx cell pins tab H Fit Group ND T Bounds Tx Cell Offsets Slots).
destruct D as[(off & In & Field)|Field].
- left;rewrite <-(bound_row_addresses en bs _ _ B).
assert(Ptr:record_pointer en bs off=tab)by(unfold record_pointer;now rewrite Field).
rewrite <-Ptr;apply in_map;rewrite map_app;apply in_or_app;auto.
- right;unfold record_pointer;now rewrite Field.
Qed.
End QddM.

Module QddN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdp QaA QU QZ QQ QaJ Qar QY Qac Qbw QaR QaX Qbe QEU QbJ Qaz QddM QHg Qb1A.
Open Scope N_scope.
Lemma mark_code_frame_for_peers {F}(s t:state 64 F) bs pl rows n bo arr tx log builder cell pins:
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
88<=w2n cell ->w2n cell+8<=w2n bs ->code_peer_rows pins ->
(forall off tab,List.In(off,tab)pins ->gas_cell s tx off=Word tab) ->
let addr:=block_key_address bs in w2n addr+64<=dimword 64 ->has_word s(strlit "k")addr ->evaluate(mark_read_call 40 "k",s)=(None,t) ->
forall a,pinned_word tx cell pins a ->memory t a=memory s a.
Proof.
intros M G Low High Offsets Bind addr FitKey Addr Run;pose proof G as(hp & old & fresh & H & Al & End & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t 40 "k" tx (table_address item)addr (proj1 M) Ts Slot Addr Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:gas_cell en tx(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Slots:forall off tab,List.In(off,tab)pins ->gas_cell en tx off=Word tab).
{ intros off tab In;change(gas_cell(state_frame en)tx off=Word tab);rewrite Entry;exact(Bind off tab In). }
pose proof(withdrawal_group_seed en bs pl rows n bo arr tx log builder cell Ge Low High)as Group.
pose proof(withdrawal_group_field_for_code_peers en bs tx cell pins (table_address item) Group Offsets Slots (or_intror Se))as Layout.
intros a Read;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
exact(pinned_set_frame en fin tx cell pins _ addr (n2w 1) rv Me Layout T K V Body a Read).
Qed.
End QddN.

Module QcNM.
Import Qas.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qys Qfk Qb2 QaE Qfw QbJ Qcq Qbe Qb8 Qa3 QaR Qae Qad QZ Qbd QbT Qam QY QaD.
Open Scope N_scope.
Import Qbj QaJ Qar QaG Qa2 QaX Qbw Qbe.
Import lemmas.
Lemma tx_member_scratch_words {F}(en:state 64 F)bs pl rows n bo arr tx log builder (scratch:word 64) off tab hp:
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables en bs pl rows n bo arr tx log builder ->heap_ptr_at en hp ->
(exists b len,owns b len /\w2n b<=w2n scratch /\w2n scratch+64<=w2n b+len) ->
w2n scratch+64<=w2n tx ->List.In off(map record_offset tx_rows) ->off+8<=72 ->
gas_cell en tx off=Word tab ->
forall a,a=(tx+n2w off)%w \/a=(tab+n2w 24)%w ->w2n a+8<=w2n hp /\(w2n a+8<=w2n scratch \/w2n scratch+64<=w2n a).
Proof.
intros owns (h & old & fresh & H & A & Hi & BsFit & TxFit & Bs & Ts & B & T & Unique & Gr & Bounds)
Ptr0 (b & len & Buf & Lo & E) High Row Off Slot a Sel.
unfold heap_ptr_at in H;rewrite Ptr0 in H;injection H as <-;destruct Sel as[->| ->].
- rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- apply in_map_iff in Row as(spec & <- & In).
destruct(row_binding_member en tx _ _ spec T In)as(pre & peer & post & Eq & (_ & Field) & Size & Stride).
rewrite Slot in Field;injection Field as Ptr.
assert(Member:List.In peer(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr peer Member)as(Ready & Apart).
assert(Head:instance_segments peer(table_address peer)88)by(left;auto).
destruct(instance_span en hp peer _ _ Ready Head)as(Start & End).
destruct(Apart b len _ _ Buf Head)as[Left|Right].
all:rewrite <-Ptr in *;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcNM.

Module QaVu.
Import Qas.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qys Qfk Qb2 QaE Qfw QbJ Qcq Qbe Qb8 Qa3 QaR Qae Qad QZ Qbd QbT Qam QY QaD.
Import QPK.
Open Scope N_scope.
Import Qbj QaJ Qar QaG Qa2 QaX Qbw Qbe.
Import lemmas.
Import QHg QcNM.
Lemma pinned_scratch_geometry_for_rows {F}(en:state 64 F)bs pl rows n bo arr tx log builder (scratch:word 64)hp cell pins:
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables en bs pl rows n bo arr tx log builder ->heap_ptr_at en hp ->
(exists b len,owns b len /\w2n b<=w2n scratch /\w2n scratch+64<=w2n b+len) ->
w2n scratch+64<=w2n tx ->w2n cell+8<=w2n scratch ->pinned_transaction_rows pins ->
(forall off tab,List.In(off,tab)pins ->gas_cell en tx off=Word tab) ->
forall a,pinned_word tx cell pins a ->w2n a+8<=w2n hp /\(w2n a+8<=w2n scratch \/w2n scratch+64<=w2n a).
Proof.
intros owns Gr H Buf Below Old Offsets Slots a [->|[->|(off & tab & Pin & Sel)]].
- destruct Buf as(b & len & O & L & R);destruct Gr as(h & _ & _ & P & _ & _ & _ & E & _).
unfold heap_ptr_at in P;rewrite H in P;injection P as <-;lia.
- destruct Gr as(h & _ & _ & P & _ & _ & _ & E & _);unfold heap_ptr_at in P;rewrite H in P;injection P as <-.
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- pose proof(Offsets off tab Pin)as Row.
exact(tx_member_scratch_words en bs pl rows n bo arr tx log builder scratch off tab hp Gr H Buf Below Row
(transaction_offset_room off Row) (Slots off tab Pin) a Sel).
Qed.
End QaVu.

Module QddO.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qys Qfk Qb2 QaE Qfw QbJ Qcq Qbe Qb8 Qa3 QaR Qae Qad QZ Qbd QbT Qam QY QaD.
Open Scope N_scope.
Import Qbj QaJ Qar QaG Qa2 QaX Qbw Qbe.
Import lemmas.
Import QHg QcNM.
Import QPK QaVu QfB Qaz.
Lemma pinned_code_buffer_for_rows {F}(en:state 64 F)bs pl rows n bo arr tx log builder cell pins:
let buf:=block_key_address bs in active_block_transaction_tables en bs pl rows n bo arr tx log builder ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n cell+8<=w2n bs ->pinned_transaction_rows pins ->
(forall off p,List.In(off,p)pins ->gas_cell en tx off=Word p) ->
forall a,pinned_word tx cell pins a ->w2n a+8<=w2n buf \/w2n buf+52<=w2n a.
Proof.
intros buf Gr Low High Before Offsets Slots a Pin;pose proof Gr as(hp & old & fresh & Ptr & Rest).
destruct(pinned_scratch_geometry_for_rows en bs pl rows n bo arr tx log builder buf hp cell pins Gr Ptr
(ex_intro _ buf(ex_intro _ 64(conj(active_key_region bs pl rows n bo arr tx log builder)(conj(N.le_refl _)(N.le_refl _)))))
High ltac:(lia) Offsets Slots a Pin)as(_ & Away);lia.
Qed.
End QddO.

Module Qcjs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qdp QaA QU QY QQ QbJ Qvy QfB Qaz QHg QEU QddN QddO Qbp QOO Qab Qag QFp Qat Qbn Qcv Qao QSR QcP Qba.
Local Opaque evaluate guest_table.
Open Scope N_scope.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Theorem active_code_preserves_pins {F}(s t:state 64 F)bs pl rows n bo arr tx log builder cell pins ret:
let buf:=block_key_address bs in mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
88<=w2n cell ->w2n cell+8<=w2n bs ->code_peer_rows pins ->
(forall off tab,List.In(off,tab)pins ->gas_cell s tx off=Word tab) ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->forall a,pinned_word tx cell pins a ->memory t a=memory s a.
Proof.
intros buf M G Buf Lo Floor Lc Hc Offsets Slots Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(reached_read_prefix _ (arithmetic_reader_sound 8) _ _ _ (proj1 get_code_read_prefix) s t ret (proj1 M) Run)
as[Data|(en & last & At & Body & Before & Final)].
- intros a _;now rewrite(f_equal fst Data:memory t=memory s).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite <-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(active_same_data s en bs pl rows n bo arr tx log builder G Before De Be)as Ge0.
rewrite(proj1 code_insert_suffix)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(shaped_one val (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(storage_key_result entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt tx);lia) Make)as Id;assert(EqualKey:key=buf)by(now injection Id);
destruct(storage_key_range entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt tx);lia) Make)as(Gz & Around);
pose proof(active_storage_key_frame entry z bs pl rows n bo arr tx log builder Ge0 Lo Floor Gz (proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make)))) Around)as Gz0 end.
assert(BeforeWords:forall a,pinned_word tx cell pins a ->memory z a=memory s a).
{ intros a Pin;rewrite <-(f_equal fst Before:memory en=memory s);apply Around.
exact(pinned_code_buffer_for_rows s bs pl rows n bo arr tx log builder cell pins G Lo Floor Hc (code_peer_transaction_rows pins Offsets) Slots a Pin). }
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence (mark_read_call 40 "k") _ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Key:has_word u(strlit "k")buf)by(rewrite <-EqualKey;unfold u;apply bind_same).
assert(SlotsU:forall off tab,List.In(off,tab)pins ->gas_cell u tx off=Word tab).
{ intros off tab I;unfold gas_cell;change(memory z (tx+n2w off)%w=Word tab);rewrite BeforeWords;[exact(Slots off tab I)|right;right;exists off,tab;auto]. }
pose proof(mark_code_frame_for_peers u mid bs pl rows n bo arr tx log builder cell pins Mu Gz0 Lc Hc Offsets SlotsU ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia) Key Write)as W.
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) after_code_insert (proj2 code_insert_suffix) _ _ _ (proj1 Mm) Last)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
intros a Pin;rewrite(f_equal fst All:memory t=memory mid),(W a Pin);exact(BeforeWords a Pin).
Qed.

Theorem active_withdrawal_code_words {F}(s t:state 64 F)bs pl rows n bo arr tx log builder cell pins ret:
let buf:=block_key_address bs in mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
88<=w2n cell ->w2n cell+8<=w2n bs ->map fst pins=[24;32;48] ->
(forall off tab,List.In(off,tab)pins ->gas_cell s tx off=Word tab) ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->forall a,pinned_word tx cell pins a ->memory t a=memory s a.
Proof.
intros buf M G Key Lo High C Before Offsets Slots Run.
exact(active_code_preserves_pins s t bs pl rows n bo arr tx log builder cell pins ret M G Key Lo High C Before (withdrawal_code_peer_rows pins Offsets) Slots Run).
Qed.
End Qcjs.

Module QaXL.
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
Import QN QT Qaf QJ Qbo QbH QaG QaV Qmx QbY Qbz Qau Qaq Qaa.

Import Qdg QeT.
Local Opaque evaluate guest_table.
Local Abbreviation merge_body := (function_body guestFn_merge_tx_into_block).

Import Qay.
Local Abbreviation builder_body := (function_body guestFn_update_builder_from_tx).
Import Qh2 QVD QP0 QaRI Qys QagY QHh Qid QaT QaA QGt Qaa QG QaD Qah Qqg.
Import QyJ QHg Qbs.
Import Qaki QajB QQ Qab.
Definition pinned_snapshot (ts cell:word 64)(pins:list(N*word 64)) (old:word_heap):heap_assertion.
Proof.
refine {|cells:=pinned_word ts cell pins;holds:=fun m=>forall a,pinned_word ts cell pins a ->m a=old a|}.
intros m m' Same H a P;exact(eq_trans(Same a P)(H a P)).
Defined.
Import Qcjs QbJ Qaz QY.
Open Scope N_scope.
End QaXL.

Module QZn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qat Qae Qad QQ QU Qba Quy Qpi Qes Qao.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Import Qq5 Qw0 Qcy QbQ QaA QdS QaN.
Import Qbe2 QaSy QBD Qft Qa3W QkD QaC Qa6 QaM QJ.
Import Qac QchB Q52 Q0x QfX QaD QpA Qkl QaT QRA QaLR.
Import Qbg2 QoY QcE.
Import QaG Qh9 Qdw QY.
Import alignment byte.
Definition singleton_sender_cells (tab keys stride nodes leaf key:word 64)(a:word 64):Prop:=
(exists i,In i [0;8;32;40;56] /\a=(tab+n2w i)%w) \/a=node_field_word nodes leaf(n2w 24) \/
exists i,i<20 /\(a=byte_align(sender_leaf_key keys stride leaf+n2w i)%w \/a=byte_align(key+n2w i)%w).
Definition singleton_sender_view {F}(s:state 64 F) tab keys stride nodes leaf key:=
leaf_table_slot s tab 0(n2w 20) /\leaf_table_slot s tab 8 stride /\leaf_table_slot s tab 32 keys /\
leaf_table_slot s tab 40 nodes /\leaf_table_slot s tab 56 leaf /\valid_field s nodes leaf 24(n2w 160) /\
leaf<>n2w 0 /\~different_keys s(sender_leaf_key keys stride leaf)key 20.
Lemma singleton_view_index {F}(s:state 64 F) tab keys stride nodes leaf key accept:
singleton_sender_view s tab keys stride nodes leaf key ->accept nodes leaf ->resident_sender_index s tab key accept.
Proof.
intros(Size & Stride & Keys & Ns & Root & Tag & NZ & Same) Allowed.
exists keys,stride,nodes,leaf,(fun i=>i=leaf),(fun _:word 64=>n2w 160).
split;[exact Size|split;[exact Stride|split;[exact Keys|split;[exact Ns|split;[exact Root|split]]]]].
- intros i ->;split;[exact Tag|split;[lia|contradiction]].
- split;[reflexivity|intros i -> _;auto].
Qed.
Lemma singleton_view_frame {F}(s t:state 64 F) tab keys stride nodes leaf key:
memaddrs t=memaddrs s ->be t=be s ->
(forall a,singleton_sender_cells tab keys stride nodes leaf key a ->memory t a=memory s a) ->
singleton_sender_view s tab keys stride nodes leaf key ->singleton_sender_view t tab keys stride nodes leaf key.
Proof.
intros Dom Endian Keep (Size & Stride & Keys & Ns & Root & [Tag InDom] & NZ & Equal).
assert(Header:forall i v,In i [0;8;32;40;56] ->leaf_table_slot s tab i v ->leaf_table_slot t tab i v).
{ intros i v Listed [D W];split;[rewrite Dom;exact D|unfold gas_cell;rewrite Keep;[exact W|left;exists i;auto]]. }
unfold singleton_sender_view;split;[apply Header;[cbn;tauto|exact Size]|split;[apply Header;[cbn;tauto|exact Stride]|split;[apply Header;[cbn;tauto|exact Keys]|split;[apply Header;[cbn;tauto|exact Ns]|split;[apply Header;[cbn;tauto|exact Root]|split]]]]].
- split;[unfold node_link;rewrite Keep;[exact Tag|right;left;reflexivity]|rewrite Dom;exact InDom].
- split;[exact NZ|];intros(i & x & y & Bound & X & Y & D);apply Equal;exists i,x,y;split;[exact Bound|].
unfold loaded_byte,mem_load_byte in *;rewrite Dom,Endian,Keep in X by(right;right;exists i;auto).
rewrite Dom,Endian,Keep in Y by(right;right;exists i;auto);auto.
Qed.
Definition sender_snapshot (read:footprint)(old:word_heap):heap_assertion.
Proof.
refine {|cells:=read;holds:=fun m=>forall a,read a ->m a=old a|}.
intros m m' Same H a R;exact(eq_trans(Same a R)(H a R)).
Defined.
End QZn.

Module Qbab.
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
Import QN QT QU Qcy Qfj QZ QaI QaT QaA Qau QaC QmB Qa8 QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QZd Qcs QfG Qa0.
Import QXn Qac QkD Qd0.
Import Qo2 Q4W Qaj QY Qi4 Qor QaG Qfu QQ Qae Qaa Qad QaC Qat.
Import Qba QVC Qeu Qao QJ Qaf.
Import QcD QUG QaM Qdj Qbo Qall.
Import QasX QGK Qbx Qab.
Import QaBa Qd4 Qdg QUX.
Definition index_pre_reader f:=List.In f [strlit "htab_get";strlit "get_pre_tx_account";strlit "get_pre_tx_storage"].
Import Qaw6 Qrn.
Theorem allocated_builder_index_word {F}(storage:bool) root(start s t:state 64 F) a buf hp rv:
mapped start ->w2n buf+64<=dimword 64 ->(w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->
heap_ptr_at s hp ->w2n a+8<=w2n hp ->w2n hp<=w2n heap_limit ->
(forall (vs:list(panSem.v 64)) body ls rt en u val,
lookup_code guest_table(strlit "htab_set")vs=Some(body,(ls,rt)) ->reached root start body en ->
evaluate(body,en)=(Some(panSem.Return val),u) ->memory u a=memory en a) ->
reached root start(index_record_alloc storage)s ->has_word s(strlit "kb")buf ->
evaluate(index_record_alloc storage,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros M Buffer Away H Old High Setter At K Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & b & ls & rt & ptr & mid & last & Args & Look & Enter & Get & Post & Tail & End & _).
cbn [extra.OPT_MMAP eval]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
destruct(heap_alloc_return _ mid (n2w(index_width storage)) ptr (path_code _ _ (proj1 M) _ _ Enter) eq_refl Get)as(base & Ptr & Grow & Hi & -> & Mem & G).
change(heap_ptr_at s base)in Ptr;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
specialize(Grow High);assert(Fit:w2n hp+index_width storage<=dimword 64)by(destruct storage;cbn[index_width] in *;change(w2n(n2w 32:word 64))with 32 in * || change(w2n(n2w 80:word 64))with 80 in *;pose proof(w2n_lt heap_limit);lia).
rewrite(f_equal(fun x=>memory x a)End:memory t a=memory last a).
transitivity(memory mid a);[|rewrite Mem;reflexivity].
refine(fill_index_record_apart storage root start a buf hp M Buffer Away Old Fit Setter _ _ rv Post _ (bind_same _ _ _) Tail).
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
Qed.
End Qbab.

Module QMO.
Import Base.
Import words.
Import lemmas.
Import Qbd QZ.
Open Scope N_scope.

Import Qas.
Definition active_regions bs pl rows n log bo arr region tx:=
withdrawal_block_regions bs pl rows n log bo arr (builder_base region)(builder_end region tx).
Lemma active_key_region bs pl rows n log bo arr region tx buf:
builder_buffer_binding region buf ->w2n buf+64<=w2n tx ->
exists b len,active_regions bs pl rows n log bo arr region tx b len /\w2n b<=w2n buf /\w2n buf+64<=w2n b+len.
Proof.
intros Bind End;destruct(bound_key_region region tx buf Bind End)as(L & H).
exists(builder_base region),(w2n(builder_end region tx)-w2n(builder_base region));split;[|lia].
unfold active_regions,withdrawal_block_regions;tauto.
Qed.
End QMO.

Module QSS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas.
Import QuM QeL Qar Qbj QaX Qam QaD Qad QZ QbT Qbd QaR Qa2 Qb8 Qbe QaJ Qa3 Qrd QbJ QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcM Qnj.
Import QMO.
Import QPK.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qfy Qcq.
Import Parameters.
Import Qarg QHg Qaki Qdg Qabd QaXL QaG QbR Qgg Qah QcX Qe9 Qan QcB Qcg Qcx Qax QG QaP Qap QgU QbY Qoj Qqg Qay Qbb Qdx QajB QZn Qag.
Import Qbab Qrn Qby QFZ QaVu QPK QsA QaH Qaw6 QasX.
Local Abbreviation alloc_body:=(index_record_alloc false).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Definition withdrawal_index_alloc_sites {F}(s:state 64 F)bs pl rows n bo arr tx log builder cell pins:=
forall hp old fresh,heap_ptr_at s hp ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
forall en tab,reached alloc_body s setter en ->FLOOKUP(globals en)(builder_index_name false)=Some(ValWord tab) ->
exists h r,heap_ptr_at en h /\w2n h<=w2n heap_limit /\table_address r=tab /\reusable_instance_ready en h r /\
forall a,(active_record_cells bs tx(old++fresh)a \/pinned_word tx cell pins a) ->separated_row_word h r a.
Theorem active_index_allocation_for_rows {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder buf cell pins rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start alloc_body s ->
w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n bs ->w2n bs+80<=w2n buf ->builder_buffer_binding builder buf ->w2n buf+64<=w2n tx ->
has_word s(strlit "kb")buf ->pinned_transaction_rows pins ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
pinned_sources s tx pins ->withdrawal_index_alloc_sites s bs pl rows n bo arr tx log builder cell pins ->
evaluate(alloc_body,s)=(Some(panSem.Return rv),t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\forall a,pinned_word tx cell pins a ->memory t a=memory s a.
Proof.
intros M Base At Floor Prior Low Lo Hi K Off Group Pins Sites Run.
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(proj1 Ms)as C.
pose proof Group as(hp & old & fresh & H & A & Max & BL & TL & _ & _ & B & T & _ & Gr & _).
destruct(returning_marked_heap_floor alloc_body s t (w2n hp) rv C eq_refl eq_refl eq_refl
(ex_intro _ hp(conj H(conj(N.le_refl _)Max))) Run)as(stop & Ptr & Grow).
assert(Range:heap_in_range s).
{ exists hp;split;[exact H|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Max A)]]. }
destruct(heap_run_post QG.entry_call start 0 (proj1 M) Base (source_release_marks start M Base)(alloc_body,s)
At eq_refl _ _ Run Logic.I (N.le_0_l _) Range)as(h & P & _ & _ & Align).
rewrite Ptr in P;injection P as <-;destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(active_key_region bs pl rows n log bo arr builder tx buf Lo Hi)as(base0 & size0 & Cover & Bl & Bh).
assert(Region:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx base0 size0)by(left;exact Cover).
assert(Keep:forall xs ys,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])xs ->
List.Forall2(represents_block_row s tx)tx_rows ys ->instance_group s hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(xs++ys) ->
forall a,(active_record_cells bs tx(xs++ys)a \/pinned_word tx cell pins a) ->memory t a=memory s a).
{ intros xs ys X Y All a Owned.
assert(Geo:w2n a+8<=w2n hp /\(w2n a+8<=w2n buf \/w2n buf+64<=w2n a)).
{ destruct Owned as[[Bound|[Bound|(r & b & len & R & Seg & Cell)]]|Pin].
- unfold contained_word in Bound;lia.
- unfold contained_word in Bound;lia.
- destruct(proj1 All r R)as(Ready & Apart);pose proof(instance_span s hp r b len Ready Seg)as Span.
pose proof(Apart _ _ _ _ Region Seg)as Away;unfold segment_apart in Away;unfold contained_word in Cell;lia.
- refine(pinned_scratch_geometry_for_rows s bs pl rows n bo arr tx log builder buf hp cell pins Group H _ Hi ltac:(lia) Off
(fun off tab I=>proj2(proj1(Pins off tab I))) a Pin).
exists base0,size0;split;[exact Region|lia]. }
refine(allocated_builder_index_word false alloc_body s s t a buf hp rv Ms ltac:(pose proof(w2n_lt tx);lia) (proj2 Geo) H (proj1 Geo) Max _ (reached_root _ _) K Run).
intros vs cmd ls rt en fin val Look Site Do;lookup_merge_table_body Look (function_body guestFn_htab_set).
destruct(builder_fill_setter_source false s en C Site)as(tab & key & value & Name & Tab & Key & Val).
destruct(Sites hp xs ys H X Y All en tab Site Name)as(top & r & Hp & Lim & <- & Ready & Sep).
exact(separated_row_set_word en fin top r key value val a Ready Hp Lim (path_mapped _ _ _ _ Ms Site) Tab Key Val Do (Sep a Owned)). }
split.
- refine(active_sparse_frame s t bs pl rows n bo arr tx log builder hp stop Group H Ptr Align Grow _ _ Dom Byte _).
+ exact(run_keeps_key _ _ (proj1 block_pointer_after_init)(alloc_body,s) C eq_refl _ _ Run).
+ exact(run_keeps_key _ _ (proj1 message_transaction_pointer)(alloc_body,s) C eq_refl _ _ Run).
+ intros xs ys X Y All a Owned;exact(Keep xs ys X Y All a (or_introl Owned)).
- intros a Owned;exact(Keep old fresh B T Gr a(or_intror Owned)).
Qed.
End QSS.

Module Qa8l.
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
Import QuM QeL Qar Qbj QaX Qam QaD Qad QZ QbT Qbd QaR Qa2 Qb8 Qbe QaJ Qa3 Qrd QbJ QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcM Qnj.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qfy Qcq.
Import Parameters.
Import Qarg QHg Qaki Qdg Qabd QaXL QaG QbR Qgg Qah QcX Qe9 Qan QcB Qcg Qcx Qax QG QaP Qap QgU QbY Qoj Qqg Qay Qbb Qdx QajB QZn Qag.
Import Qbab Qrn Qby QFZ QaVu QPK QsA QaH Qaw6 QasX.
Local Abbreviation alloc_body:=(index_record_alloc false).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import QiM QSS QjC Qch.
Definition builder_index_destination {F}(s:state 64 F)bs pl rows n bo arr tx log builder:=
forall hp old fresh,heap_ptr_at s hp ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
forall en tab h,reached alloc_body s setter en ->FLOOKUP(globals en)(builder_index_name false)=Some(ValWord tab) ->
heap_ptr_at en h ->exists r,table_address r=tab /\reusable_instance_ready en h r /\apart_from(builder_protected_segments bs tx(old++fresh))r.
Theorem builder_destination_alloc_sites_for_rows {F}(s:state 64 F)bs pl rows n bo arr tx log builder cell pins:
code s=guest_table ->88<=w2n cell ->w2n cell+8<=w2n bs ->pinned_transaction_rows pins ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->pinned_sources s tx pins ->
builder_index_destination s bs pl rows n bo arr tx log builder ->withdrawal_index_alloc_sites s bs pl rows n bo arr tx log builder cell pins.
Proof.
intros C Low Before Off G Pin Dest hp old fresh H Bl Tx Gr en tab At Name.
destruct G as(h & xs & ys & P & Al & Max & BFit & TFit & _).
unfold heap_ptr_at in P;rewrite H in P;injection P as <-.
destruct(observed_output_floor table_set_entry_observer alloc_body s en setter (w2n hp)
setter_floor_checked C ltac:(vm_compute;reflexivity) (ex_intro _ hp(conj H(conj(N.le_refl _)Max))) At eq_refl)as(next & Heap & Grow & Limit).
destruct(Dest hp old fresh H Bl Tx Gr en tab next At Name Heap)as(r & Key & Ready & Apart).
exists next,r;split;[exact Heap|split;[exact Limit|split;[exact Key|split;[exact Ready|]]]].
exact(separated_builder_snapshot_for_rows s bs tx cell pins old fresh hp _ next r Low Before BFit TFit Off Pin Tx Gr Grow Apart).
Qed.
End Qa8l.

Module QaJQ.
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
Import QN QT QU Qcy Qfj QZ QaI QaT QaA Qau QaC QmB Qa8 QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QZd Qcs QfG Qa0.
Import QXn Qac QkD Qd0.
Import Qo2 Q4W Qaj QY Qi4 Qor QaG Qfu QQ Qae Qaa Qad QaC Qat.
Import Qba QVC Qeu Qao QJ Qaf.
Import QcD QUG QaM Qdj Qbo Qall.
Import QasX QGK Qbx Qab.
Import QaBa Qd4 Qdg QUX.
Definition index_pre_reader f:=List.In f [strlit "htab_get";strlit "get_pre_tx_account";strlit "get_pre_tx_storage"].
Import Qaw6 Qrn.
Import Qby Qg4 Qay Qbc Qaf.
Definition fill_setter_call (p:prog 64):=match p with
|Call _ f _|DecCall _ _ f _ _=>named_setter f|_=>false end.
Example fill_routines_no_setter:
forallb(excluded_entry fill_setter_call builder_fill_member)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section BeforeSet.
Context {F:Type}(root:prog 64)(start:state 64 F)(a buf rec:word 64).
Hypothesis M:mapped start.
Definition index_before_set p:=forall(s en:state 64 F)site,reached root start p s ->
has_word s(strlit "kb")buf ->has_word s(strlit "rec")rec ->
reached p s site en ->fill_setter_call site=true ->memory en a=memory s a.
Lemma preceding_fill_step p q:
excludes_site fill_setter_call builder_fill_member p=true ->
framed(strlit "kb")p=true ->framed(strlit "rec")p=true ->
index_norm root start a buf rec p ->index_before_set q ->index_before_set(Seq p q).
Proof.
intros No K R P Q s en site Visit KB Rec At Mark.
destruct(reach_first _ _ _ _ At)as[(<- & _)|(sub & mid & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ fill_routines_no_setter _ _ _ _ (path_code _ _ (proj1 M) _ _ Visit) No Tail)as Bad;congruence.
- lazymatch goal with Run:evaluate(p,s)=(None,_)|-_=>
rewrite <- (P _ _ (reached_child _ _ _ _ _ _ Visit (seq_left_run _ _ _)) KB Rec Run);
apply(Q mid en site (reached_child _ _ _ _ _ _ Visit Edge));[unfold has_word;rewrite(framed_sound _ _ K _ _ _ Run Logic.I);exact KB|
unfold has_word;rewrite(framed_sound _ _ R _ _ _ Run Logic.I);exact Rec|exact Tail|exact Mark] end.
Qed.
Lemma final_fill_set args e:index_before_set (Seq(Call(Some(None,None))(strlit "htab_set")args)(panLang.Return e)).
Proof.
intros s en site Visit KB Rec At Mark;pose proof(path_code _ _ (proj1 M) _ _ Visit)as C.
destruct(reach_first _ _ _ _ At)as[(<- & _)|(sub & mid & Edge & Tail)];[discriminate Mark|];inversion Edge;subst.
- destruct(reach_first _ _ _ _ Tail)as[(_ & <-)|(body & u & E & Next)];[reflexivity|];inversion E;subst.
lazymatch goal with H:QJ.entry_call _ _ _ _ _ _|-_=>
pose proof(excluded_body _ _ fill_routines_no_setter _ _ _ _ _ _ C H eq_refl)as No end.
pose proof(excluded_reach _ _ fill_routines_no_setter _ _ _ _ (path_code _ _ C _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) E)) No Next)as Bad;congruence.
- destruct(reach_first _ _ _ _ Tail)as[(<- & _)|(p & u & E & _)];[discriminate Mark|inversion E].
Qed.
End BeforeSet.
Theorem builder_fill_to_setter {F} storage root(start:state 64 F)a buf rec:
mapped start ->w2n buf+64<=dimword 64 ->(w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->
w2n a+8<=w2n rec ->w2n rec+index_width storage<=dimword 64 ->index_before_set root start a buf rec(index_fields storage).
Proof.
intros M Fit Away Old Room;destruct storage;cbn[index_width]in Room;
cbn[index_fields allocated_index_fields function_body guestFn_idx_start_account guestFn_idx_start_storage body].
all: repeat first[apply final_fill_set;exact M|apply preceding_fill_step;[exact M|reflexivity|reflexivity|reflexivity| |]|
apply index_norm_seq;[reflexivity|reflexivity| |]|apply index_norm_if|
solve[apply(index_norm_apart_key root start a buf rec _ M Fit Away);unfold index_key_piece;auto 6]|
solve[eapply(index_norm_store root start a buf rec _ M Old Room 0);lia]|
solve[eapply(index_norm_store root start a buf rec _ M Old Room 8);lia]|
solve[eapply(index_norm_store root start a buf rec _ M Old Room 16);lia]].
all:intros st t At K R Run.
all:first[exact(index_record_zero st t rec a (path_code _ _ (proj1 M) _ _ At) R Room Old Run)|
eapply(index_record_copy st t rec _ a (path_code _ _ (proj1 M) _ _ At) R Room Old);exact Run].
Qed.
End QaJQ.

Module QaBb.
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
Import QN QT QU Qcy Qfj QZ QaI QaT QaA Qau QaC QmB Qa8 QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QZd Qcs QfG Qa0.
Import QXn Qac QkD Qd0.
Import Qo2 Q4W Qaj QY Qi4 Qor QaG Qfu QQ Qae Qaa Qad QaC Qat.
Import Qba QVC Qeu Qao QJ Qaf.
Import QcD QUG QaM Qdj Qbo Qall.
Import QasX QGK Qbx Qab.
Import QaBa Qd4 Qdg QUX.
Definition index_pre_reader f:=List.In f [strlit "htab_get";strlit "get_pre_tx_account";strlit "get_pre_tx_storage"].
Import Qaw6 Qrn.
Import Qby Qg4 Qay Qbc.
Import QaJQ Qan QbX Qaf.
Local Abbreviation alloc_body:=(index_record_alloc false).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Theorem builder_allocation_setter_older_words {F}storage(s en:state 64 F)hp buf:
let allocation:=index_record_alloc storage in
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "kb")buf ->
w2n buf+64<=dimword 64 ->reached allocation s setter en ->
forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->memory en a=memory s a.
Proof.
intros allocation M Hp Max KB Fit At a Old Away;pose proof(proj1 M)as C.
destruct setter_incoming_checked as(Decl & Parents).
destruct(reached_incoming setter_header (fun _=>false) named_setter Decl Parents allocation s en setter C ltac:(destruct storage;reflexivity) ltac:(destruct storage;reflexivity) At eq_refl)
as(site & caller & Site & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate|].
assert(Mark:fill_setter_call site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];exact Name).
change(memory caller a=memory s a).
destruct(reach_first _ _ _ _ Site)as[(<- & <-)|(sub & y & E & Next)];[discriminate Mark|].
pose proof(reached_child _ _ _ _ _ _ (reached_root _ _) E)as Visit.
change(child_run(DecCall(strlit "rec")One(strlit "alloc")[Const(n2w(index_width storage))](index_fields storage))s sub y)in E;inversion E;subst.
- lazymatch goal with H:QJ.entry_call _ _ _ _ _ _|-_=>
pose proof(excluded_body _ _ fill_routines_no_setter _ _ _ _ _ _ C H eq_refl)as No end.
pose proof(excluded_reach _ _ fill_routines_no_setter _ _ _ _ (path_code _ _ C _ _ Visit) No Next)as Bad;congruence.
- lazymatch goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Tick)end.
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as Ebody Els Eshape;rewrite <-Ebody,<-Els in *|discriminate Look].
lazymatch goal with Run:evaluate(?p,?st)=(Some(panSem.Return ?v),?mid)|-_ =>
destruct(heap_alloc_return st mid (n2w(index_width storage)) v (eq_trans eq_refl C) eq_refl Run)as(base & Ptr & Grow & Hi & -> & Mem & G)end.
change(heap_ptr_at s base)in Ptr;unfold heap_ptr_at in Ptr;rewrite Hp in Ptr;injection Ptr as <-.
specialize(Grow Max).
assert(Width:w2n(n2w(index_width storage):word 64)=index_width storage)by(destruct storage;reflexivity).
rewrite Width in Grow.
lazymatch type of Next with reached _ ?st _ _=>
transitivity(memory st a);[refine(builder_fill_to_setter storage allocation s a buf hp M Fit Away Old ltac:(pose proof(w2n_lt heap_limit);lia)
st caller site Visit _ (bind_same _ _ _) Next Mark);unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact KB|
change(memory u a=memory s a);rewrite Mem;reflexivity] end.
Qed.


Theorem allocation_setter_older_words {F}(s en:state 64 F)hp buf:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "kb")buf ->
w2n buf+64<=dimword 64 ->reached alloc_body s setter en ->
forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->memory en a=memory s a.
Proof. exact(builder_allocation_setter_older_words false s en hp buf). Qed.
End QaBb.

Module QaEm.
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
Import QuM QeL Qar Qbj QaX Qam QaD Qad QZ QbT Qbd QaR Qa2 Qb8 Qbe QaJ Qa3 Qrd QbJ QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcM Qnj.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qfy Qcq.
Import Parameters.
Import Qarg QHg Qaki Qdg Qabd QaXL QaG QbR Qgg Qah QcX Qe9 Qan QcB Qcg Qcx Qax QG QaP Qap QgU QbY Qoj Qqg Qay Qbb Qdx QajB QZn Qag.
Import Qbab Qrn Qby QFZ QaVu QPK QsA QaH Qaw6 QasX.
Local Abbreviation alloc_body:=(index_record_alloc false).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import QiM QSS QjC Qch.
Import Qa8l QaBb Qbi Qjd Qbg Qbs Qam Qah.
Definition incoming_builder_index {F}(s:state 64 F)bs pl rows n bo arr tx log builder buf:=
forall hp old fresh,heap_ptr_at s hp ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
exists r,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address r)) /\reusable_instance_ready s hp r /\
apart_from(builder_protected_segments bs tx(old++fresh))r /\
apart_from(fun b len=>b=buf /\len=64)r.
Example fill_preserves_builder_index:
forallb(Qah.entry_ok (builder_index_name false) builder_fill_member)(functions guestAst)=true /\
keeps_key (builder_index_name false) builder_fill_member alloc_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem incoming_index_destination {F}(s:state 64 F)bs pl rows n bo arr tx log builder buf:
mapped s ->has_word s(strlit "kb")buf ->w2n buf+64<=dimword 64 ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
incoming_builder_index s bs pl rows n bo arr tx log builder buf ->
builder_index_destination s bs pl rows n bo arr tx log builder.
Proof.
intros M KB Fit G Layout hp old fresh H Bl Tx Gr en tab h At Name Heap.
destruct G as(h0 & xs & ys & P & Al & Max & _);unfold heap_ptr_at in P;rewrite H in P;injection P as <-.
destruct(Layout hp old fresh H Bl Tx Gr)as(r & Global & Ready & Apart & Scratch).
rewrite(proj2(reached_keeps_key _ _ (proj1 fill_preserves_builder_index) _ _ _ _ (proj1 M)(proj2 fill_preserves_builder_index) At)),Global in Name;injection Name as <-.
exists r;split;[reflexivity|split;[|exact Apart]].
destruct(observed_output_floor table_set_entry_observer alloc_body s en setter (w2n hp)
setter_floor_checked (proj1 M) ltac:(vm_compute;reflexivity) (ex_intro _ hp(conj H(conj(N.le_refl _)Max))) At eq_refl)as(next & P & Grow & Limit).
unfold heap_ptr_at in P;rewrite Heap in P;injection P as <-.
destruct Ready as(Base & Width & Wide & Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(reusable_contents_frame s en hp h _ _ _ (table_lanes r) _ Content Grow Width eq_refl
(reached_domain _ _ _ _ At)(reached_byte_order _ _ _ _ At) _).
intros b len a Seg Cell;destruct(reusable_table_contents_segments s hp _ _ _ _ Content Base Wide b len Seg)as(L & Size & End).
pose proof(Scratch buf 64 b len (conj eq_refl eq_refl) Seg)as Away.
apply(allocation_setter_older_words s en hp buf M H Max KB Fit At a);unfold contained_word in Cell;unfold segment_apart in Away;lia.
Qed.
End QaEm.

Module QCg.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD Qap.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qgn Qgl Qgm Qfr QaA.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qek Qax Qah.
Import Qgs Qb3 QdW.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import Qaz QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO.
Import Qas.
Import Qbd QbT Qi6 Qdh QaX Qb8.
Import alignment.
Import QzE.
Import QFj QbJ.
Import QdC Qd2.
Import Qam QcM Qho QbW QaEm QiM Qlg Qbg Qby.
Definition active_builder_index {F}(s:state 64 F)bs pl rows n bo arr tx log region buf:=
forall hp old fresh,heap_ptr_at s hp ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr region tx)tx)(old++fresh) ->
exists r,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address r)) /\table_bytes r=28 /\w2n arr+128<=w2n(table_address r) /\
instance_ready s hp r /\apart_from(builder_protected_segments bs tx(old++fresh))r /\apart_from(fun b len=>b=buf /\len=64)r.
Lemma active_index_before_allocation {F}(s:state 64 F)bs pl rows n bo arr tx log region buf:
active_builder_index s bs pl rows n bo arr tx log region buf ->incoming_builder_index s bs pl rows n bo arr tx log region buf.
Proof.
intros Active hp old fresh H Bl Tx Gr;destruct(Active hp old fresh H Bl Tx Gr)as(r & Name & Width & Order & Ready & Apart & Scratch).
exists r;exact(conj Name(conj(fresh_instance_is_reusable s hp r Ready)(conj Apart Scratch))).
Qed.
Definition fresh_index_names:=Eval vm_compute in call_closure 5000 [] [strlit "state_fresh_tx"].
Definition fresh_index_routines f:=existsb(fun k=>bool_decide(k=f))fresh_index_names.
Example fresh_keeps_index_global:
forallb(Qah.entry_ok (builder_index_name false) fresh_index_routines)(functions guestAst)=true /\
keeps_key (builder_index_name false) fresh_index_routines QcC.fresh_tx_call=true.
Proof. vm_compute;split;reflexivity. Qed.
End QCg.

Module QaPN.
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
Import QN QT QU Qaj QY QaT QaC QaI Qi4 Qa6 Qhz.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qor QDe Qat QQ Qad Qae Qfj Qa8 QlC QZ Qau QaB.
Import QHv QaA.
Import QLI.
Import QLW QaG Qfu.
Import Qo2 Qtj.
Import QKd Qpe Qf1.
Import QyP QaC Qaj QY.
Import Qqs QIU QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qgd QaJ Qbw QaD Qfj QZ.
Import QLf QcL.
Import QKJ QJb QMk.

Import Q4X QqN.
Import Qam QtW QbG Qjq.
Import Qb9 Qei.
Theorem publish_account_property_frame {F}(s t:state 64 F)ad heap tab key ret (owns:state 64 F->word 64->Prop) segments:
mapped s ->heap_ptr_at s heap ->aligned 3 heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n tab ->
has_word s(strlit "ad")ad ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) ->has_word s(strlit "addr")key ->
builder_index s heap tab 20 24 segments (fun u=>owns(state_frame u)) ->
framed_builder_value s segments (fun u=>owns(state_frame u)) ad ->
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n heap) ->
(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) ->w2n key+20<=dimword 64 ->
evaluate(ensure_publish,s)=(Some(panSem.Return ret),t) ->
ret=ValWord ad /\exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n heap<=w2n stop<=w2n heap_limit /\
builder_index t stop tab 20 24 segments (fun u=>owns(state_frame u)) /\outer_values t tab (owns(state_frame t)) /\owns(state_frame t)ad /\builder_segments_agree s t segments.
Proof.
intros M H Al High Base Ad Tab Key Table New Bounds Query Fit Run.
destruct(returning_sequence (Call(Some(None,None))_ _) _ _ _ _ eq_refl Run)as(mid & Call & Back).
destruct(returning_local_call s mid None _ _ Call)as(b & ls & sh & v & z & Entry & E & Frame & Loc).
destruct Entry as(vs & Args & Look & Tick).
change(extra.OPT_MMAP(eval s)[Var Global(strlit "bal_accounts");Var Local(strlit "addr");Var Local(strlit "ad")]=Some vs)in Args.
cbn [extra.OPT_MMAP eval]in Args;rewrite Tab,Key,Ad in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of E with evaluate(_,?en)=_=>set(entry:=en)in * end.
rewrite evaluate_eqn in Back;cbn [evaluate_body eval]in Back;rewrite Loc in Back;change(FLOOKUP(restored_bindings s None (v)) (strlit "ad"))with(FLOOKUP(locals s)(strlit "ad"))in Back;rewrite Ad in Back;injection Back as <- <-.
destruct(publish_builder_index entry z tab heap key ad v 20 24 3 segments (fun u=>owns(state_frame u)) Table New Bounds Query Fit H Al High Base (or_introl(or_introl eq_refl)) eq_refl M eq_refl eq_refl eq_refl E)
as(stop & Ptr & Align & Space & Index & Rows).
assert(Kept:builder_segments_agree entry z segments).
{ destruct Table as[Empty|(Live & _)].
- exact(proj2(proj2(first_owned_table_insert entry z tab heap 20 24 segments key ad v Empty Bounds H High M eq_refl eq_refl eq_refl E))).
- exact(proj2(insert_around_segments entry z tab heap key ad v 20 24 3 segments Live Bounds Query Fit H Al High Base (or_introl(or_introl eq_refl)) eq_refl M eq_refl eq_refl eq_refl E)). }
split;[reflexivity|exists stop;split;[change(heap_ptr_at(state_frame mid)stop);rewrite Frame;exact Ptr|split;[exact Align|split;[exact Space|]]]].
change(builder_index(state_frame mid)stop tab 20 24 segments (fun u=>owns(state_frame u)) /\outer_values(state_frame mid)tab(owns(state_frame mid)) /\owns(state_frame mid)ad /\builder_segments_agree s (state_frame mid) segments);rewrite Frame;exact(conj Index(conj Rows(conj(New z Kept) Kept))).
Qed.
End QaPN.

Module QaOV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkU QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkn Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau Qez.
Import Ast.
Import Qda Qgb Qj6.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkp QaI QeR QdQ.
Import asm.
Import QkV Qaj QaC Qaq Qa8.
Import Ql5 Qmv.
Import Qgt Qa0 Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlZ QlT Qld.
Import Parameters.
Import Qk5 Qmj Qmi QmW Qml.
Import Qmr.
Local Opaque guest_table.
Import QlO Qmn QhJ.
Import QmI.
Local Opaque guest_table.
Import Ql8 Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlW QaL QjY Qmq Qax.
Import Qny QlE Qnm QnD.
Import QnE QnH QmL QkM.
Import Qay Qbc Qap Qie QbU Qit Qkr QG QcH Qak Qav.
Import QbR Qjl Qjs.
Import QhL Qan QaP QcB Qcx.
Import Qe9 QgY Qoi Qbh.
Import QN QJ QbH Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcB.
Import Parameters.
Import Qcx Qnd QaP Ql4 QnQ.
Import Qan QbR Qjl Qjs Qay.
Import Qaa Qad Qae Qrs QGp QhO Qgg QuT Qn2.
Import alignment.
Import QmK Qap Qie QcH QbU.
Import Qq4 Qe2 QrI Qbm QaV Qat.
Import panLang.
Import QJb.
Definition account_publish_mark(p:prog 64):=match p with
|Seq(Call _ f [Var Global tab;Var Local addr;Var Local ad])(panLang.Return(Var Local x))=>
bool_decide(f=strlit "htab_set" /\tab=strlit "bal_accounts" /\addr=strlit "addr" /\ad=strlit "ad" /\x=strlit "ad")
|_=>false end.
Example account_publish_observer:forallb(excluded_entry account_publish_mark writer_family)(functions guestAst)=true /\
forallb(excluded_entry account_publish_mark init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem account_publish_alignment {F}(start s:state 64 F)hp:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start ensure_publish s ->
heap_ptr_at s hp ->aligned 3 hp.
Proof.
intros M Base At H;destruct(source_selected_heap account_publish_mark (proj1 account_publish_observer)(proj2 account_publish_observer)
eq_refl eq_refl eq_refl start s ensure_publish M Base eq_refl At)as(p & Ptr & _ & _ & Al).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-;exact Al.
Qed.
End QaOV.

Module QaSM.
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
Import QN QT QU Qaj QY QaT QaC QaI Qi4 Qa6 Qhz.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qor QDe Qat QQ Qad Qae Qfj Qa8 QlC QZ Qau QaB.
Import QHv QaA.
Import QLI.
Import QLW QaG Qfu.
Import Qo2 Qtj.
Import QKd Qpe Qf1.
Import QyP QaC Qaj QY.
Import Qqs QIU QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qgd QaJ Qbw QaD Qfj QZ.
Import QLf QcL.
Import QKJ.

Import QcO Qb9 Qe4 Qi8 Qg5 Qam Qe7 QQ.
Import Qab Qaa Qaf QNJ QJb Qqa QQD QMk Qd4 Qah.
Import list.
Import Qtk Qba.
Local Opaque guestAst.
Import Qeu Qcy.
Theorem account_header_allocation {F}(s t:state 64 F)ad accounts key rv:
mapped s ->heap_ptr_at s ad ->sourceBase<=w2n ad ->w2n ad<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->has_word s(strlit "addr")key ->
evaluate(ensure_allocate,s)=(Some(panSem.Return rv),t) ->
exists entry fin tab1,reached ensure_allocate s ensure_fields entry /\evaluate(ensure_fields,entry)=(Some(panSem.Return rv),fin) /\
state_frame t=state_frame fin /\mapped entry /\heap_ptr_at entry tab1 /\sourceBase<=w2n tab1<=w2n heap_limit /\aligned 3 tab1 /\
has_word entry(strlit "ad")ad /\w2n ad+40<=w2n tab1 /\FLOOKUP(globals entry)(strlit "bal_accounts")=Some(ValWord accounts) /\
has_word entry(strlit "addr")key /\memory entry=memory s /\memaddrs entry=memaddrs s /\be entry=be s.
Proof.
intros M H Low High Table Key Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root ensure_allocate s) Run)as(vs & b & ls & rt & val & z & u & Args & Look & GetAt & Call & At & Tail & Exit & Tick).
cbn [extra.OPT_MMAP eval]in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_ => destruct(heap_alloc_return en z (n2w 40) val (proj1 M) eq_refl Call)as(p & Ptr & Grow & Limit & -> & Mem & G) end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in Ptr;unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
set(tab1:=heap_next ad(n2w 40)).
specialize(Grow High);change(w2n ad+40<=w2n tab1)in Grow.
lazymatch type of Tail with evaluate(_,?en)=_ => set(entry:=en)in * end.
assert(Me:mapped entry)by exact(mapped_preserved _ _ _ _ Call M).
assert(He:heap_ptr_at entry tab1)by(change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord tab1));rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Te:FLOOKUP(globals entry)(strlit "bal_accounts")=Some(ValWord accounts))by(change(FLOOKUP(globals z)(strlit "bal_accounts")=Some(ValWord accounts));rewrite G,FLOOKUP_UPDATE;exact Table).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Endian & _).
exists entry,u,tab1;split;[exact At|split;[exact Tail|split;[exact Exit|split;[exact Me|split;[exact He|]]]]].
split;[split;[lia|exact Limit]|split;[apply aligned_align|split;[exact(bind_same _ _ _)|split;[exact Grow|split;[exact Te|]]]]].
split;[unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key|exact(conj Mem(conj Dom Endian))].
Qed.
End QaSM.

Module QaSN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkU QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkn Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau Qez.
Import Ast.
Import Qda Qgb Qj6.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkp QaI QeR QdQ.
Import asm.
Import QkV Qaj QaC Qaq Qa8.
Import Ql5 Qmv.
Import Qgt Qa0 Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlZ QlT Qld.
Import Parameters.
Import Qk5 Qmj Qmi QmW Qml.
Import Qmr.
Local Opaque guest_table.
Import QlO Qmn QhJ.
Import QmI.
Local Opaque guest_table.
Import Ql8 Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlW QaL QjY Qmq Qax.
Import Qny QlE Qnm QnD.
Import QnE QnH QmL QkM.
Import Qay Qbc Qap Qie QbU Qit Qkr QG QcH Qak Qav.
Import QbR Qjl Qjs.
Import QhL Qan QaP QcB Qcx.
Import Qe9 QgY Qoi Qbh.
Import QN QJ QbH Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcB.
Import Parameters.
Import Qcx Qnd QaP Ql4 QnQ.
Import Qan QbR Qjl Qjs Qay.
Import Qaa Qad Qae Qrs QGp QhO Qgg QuT Qn2.
Import alignment.
Import QmK Qap Qie QcH QbU.
Import Qq4 Qe2 QrI Qbm QaV Qat.
Import panLang.
Import QJb.
Import QaOV Qbc QaM QMk Qh8.
Definition account_mutators:=Eval vm_compute in grow_preparation 12 [strlit "htab_new";strlit "lst_new";strlit "htab_set"].
Definition account_mutator f:=existsb(fun k=>bool_decide(f=k))account_mutators.
Example no_nested_account_publish:forallb(excluded_entry account_publish_mark account_mutator)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition preserves_publish_addr(p:prog 64):=forall F(s t:state 64 F),code s=guest_table ->reached p s ensure_publish t ->
FLOOKUP(locals t)(strlit "addr")=FLOOKUP(locals s)(strlit "addr").
Lemma excluded_publish_addr p:excludes_site account_publish_mark account_mutator p=true ->preserves_publish_addr p.
Proof.
intros Ex F s t C At;discriminate(excluded_reach account_publish_mark account_mutator no_nested_account_publish _ _ _ _ C Ex At).
Qed.
Lemma seq_publish_addr a p:excludes_site account_publish_mark account_mutator a=true ->
framed(strlit "addr")a=true ->preserves_publish_addr p ->preserves_publish_addr(Seq a p).
Proof.
intros Ex Frame Tail F s t C At;destruct(reach_first _ _ _ _ At)as[(_ & ->)|(b & u & Edge & More)];[reflexivity|].
inversion Edge;subst.
- exact(excluded_publish_addr _ Ex F _ _ C More).
- match goal with Run:evaluate(_,_)=_ |- _=>rewrite(Tail F _ _ (eq_trans(evaluate_code_invariant _ _ _ _ Run)C) More);exact(framed_sound _ _ Frame _ _ _ Run Logic.I) end.
Qed.
Lemma binding_publish_addr k sh f args p:account_mutator f=true ->k<>strlit "addr" ->
preserves_publish_addr p ->preserves_publish_addr(DecCall k sh f args p).
Proof.
intros Allowed Other Tail F s t C At;destruct(reach_first _ _ _ _ At)as[(_ & ->)|(b & u & Edge & More)];[reflexivity|].
inversion Edge;subst.
- match goal with Enter:QJ.entry_call _ _ _ _ _ _|-_=>
pose proof(excluded_body account_publish_mark account_mutator no_nested_account_publish _ _ _ _ _ _ C Enter Allowed)as Ex;
pose proof(excluded_reach account_publish_mark account_mutator no_nested_account_publish _ (set_locals ls(dec_clock s)) _ _ C Ex More)as Bad;discriminate Bad end.
- lazymatch type of More with reached _ ?u _ _=>assert(Cu:code u=guest_table)by(match goal with Run:evaluate(_,_)=_ |- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C) end);rewrite(Tail F u t Cu More) end.
cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Theorem account_publish_addr:preserves_publish_addr ensure_fields.
Proof.
unfold ensure_fields,ensure_allocate,first_record_value;cbn [function_body guestFn_bal_ensure_account body].
repeat first[apply seq_publish_addr;[vm_compute;reflexivity|reflexivity|]|
apply binding_publish_addr;[vm_compute;reflexivity|discriminate|]|apply excluded_publish_addr;vm_compute;reflexivity].
Qed.
End QaSN.

Module QYL.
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
Import QN QT QU Qaj QY QaT QaC QaI Qi4 Qa6 Qhz.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qor QDe Qat QQ Qad Qae Qfj Qa8 QlC QZ Qau QaB.
Import QHv QaA.
Import QLI.
Import QLW QaG Qfu.
Import Qo2 Qtj.
Import QKd Qpe Qf1.
Import QyP QaC Qaj QY.
Import Qqs QIU QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qgd QaJ Qbw Qb9 QaD Qfj QZ.
Import QLf QcL.
Import QKJ QJb QMk.

Import Q4X QqN.
Import Qi8 Qtk QNJ Qaa Qqa Qd4 Qah.
Local Opaque guestAst.
Import Qva QaPN QtW QaOV QG QbG Qam.
Import Qab QaSM QaSN.
Import Qd2 Qk8 QaJc Qbd.
Definition directory_segments (tab last hp base:word 64) len :=
88<=w2n base /\24<=len /\w2n base+len<=w2n hp /\
(w2n base+len<=w2n tab \/ w2n last<=w2n base).
Theorem initialized_empty_account_directory {F}(s:state 64 F)tab buf hp:
initialized_builder_tables s tab buf builder_rows ->w2n buf<=w2n hp ->
exists last,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\FLOOKUP(globals s)(strlit "bal_idx_accts")=Some(ValWord last) /\w2n tab+88<=w2n last /\w2n last<=w2n buf /\
empty_owned_table s hp tab 20 24 (directory_segments tab last hp).
Proof.
intros (last & Name & Size & Empty & Rest) Fit.
assert(Index:FLOOKUP(globals s)(strlit "bal_idx_accts")=Some(ValWord last))by(destruct Rest as(b & Index & _);exact Index).
assert(Low:w2n last<=w2n buf)by(destruct Rest as(b & _ & S & _ & c & _ & T & _ & U);cbn in U;lia).
exists last;split;[exact Name|split;[exact Index|split;[exact Size|split;[exact Low|]]]].
destruct Empty as(ks & ns & ord & half & Layout & Header & Root & Min & Ak & An & Ao & End & _).
exists ks,ns,ord,half;split;[exact Layout|split;[exact Header|split;[exact Root|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[lia|]]]]]]]].
intros base len (_ & _ & _ & Away);destruct Layout as((TN & NO & _) & TK & KN & _).
unfold table_outside_segment,segment_apart;destruct Away;[repeat split;left;lia|repeat split;right;lia].
Qed.
End QYL.

Module Qcjt.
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
Import QN QT QU Qaj QY QaT QaC QaI Qi4 Qa6 Qhz.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qor QDe Qat QQ Qad Qae Qfj Qa8 QlC QZ Qau QaB.
Import QHv QaA.
Import QLI.
Import QLW QaG Qfu.
Import Qo2 Qtj.
Theorem pushed_builder_layout {F}(s t:state 64 F)l data hp count cap width frame rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w width) ->
builder_list_layout s l data hp count cap width frame ->
evaluate(function_body guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->
let spare:=count<?cap in let base:=if spare then data else hp in let slots:=if spare then cap else cap*2 in
rv=ValWord(base+n2w count*n2w width)%w /\forall later:word 64,w2n hp<=w2n later ->
builder_list_layout t l base later (count+1) slots width frame.
Proof.
intros M H Limit L W ((D & Nn & K) & Size & Cap & Width & Span & Apart) Run;cbn zeta.
assert(Fit:cap<dimword 64 /\width*cap*2<dimword 64).
{ change(w2n heap_limit)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;nia. }
destruct(count<?cap)eqn:Room.
- apply N.ltb_lt in Room.
assert(Lt:w2n(n2w count:word 64)<w2n(n2w cap:word 64))by(rewrite !w2n_n2w,!N.mod_small by lia;exact Room).
destruct(spare_list_slot s t l data (n2w count)(n2w cap)(n2w width) rv L W D Nn K Lt Run)as(-> & Count & Keep).
split;[reflexivity|intros later High;split].
+ unfold vector_words;rewrite <-word_add_n2w;split;[|split;[exact Count|]];
unfold gas_cell;rewrite Keep;[exact D|intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate|exact K|intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate].
+ split;[lia|split;[exact Cap|split;[exact Width|split;[exact Span|]]]].
intros a Own;destruct(Apart a Own)as(Old & Range & Header);split;[lia|exact(conj Range Header)].
- apply N.ltb_ge in Room;assert(Eq:count=cap)by lia;subst count.
destruct(full_builder_slot s t l hp cap width rv M H Limit (proj2 Fit) L W Nn K Run)as(-> & Base & Number & Capacity & End & Keep).
split;[reflexivity|intros later High;split;[exact(conj Base(conj Number Capacity))|]].
split;[lia|split;[lia|split;[exact Width|split;[nia|]]]].
intros a Own;destruct(Apart a Own)as(Old & Range & Header);split;[lia|split;[left;exact Old|exact Header]].
Qed.
End Qcjt.

Module QcNN.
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
Import QN QT QU Qcy Qfj QZ QaI QaT QaA Qau QaC QmB Qa8 QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QZd Qcs QfG Qa0.
Import QXn QaM Qac QkD Qd0.
Import Qo2 Q4W Qaj QY Qi4 Qor QaG Qfu QQ Qae Qbx Qaa Qad QaC Qat.
Import Qcjt QbBX.
Theorem appended_index_layout {F}(s t:state 64 F)l data hp count cap width frame idx rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w width) ->has_word s(strlit "idx")idx ->
w2n l+24<=w2n data ->w2n l+24<=w2n hp ->builder_list_layout s l data hp count cap width frame ->
evaluate(upsert_append,s)=(Some(panSem.Return rv),t) ->
let base:=if count<?cap then data else hp in let slots:=if count<?cap then cap else cap*2 in
rv=ValWord(base+n2w count*n2w width)%w /\ w2n l+24<=w2n base /\
forall later:word 64,w2n hp<=w2n later ->builder_list_layout t l base later (count+1) slots width frame.
Proof.
intros M H High L W Id BeforeData BeforeHeap Layout E;cbn zeta.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs & body & ls & rt & slot & z & last & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP loc eval]in Args;rewrite L,W in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(function_body guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(En:builder_list_layout entry l data hp count cap width frame)by exact Layout.
destruct(pushed_builder_layout entry z l data hp count cap width frame slot M H High eq_refl eq_refl En Call)as(-> & After).
set(base:=if count<?cap then data else hp)in *;set(slots:=if count<?cap then cap else cap*2)in *.
set(ptr:=(base+n2w count*n2w width)%w)in *.
assert(Below:w2n l+24<=w2n base)by(unfold base;destruct(count<?cap);assumption).
destruct(return_after_store _ _ _ _ _ _ Tail)as(u & Put & Back).
lazymatch type of Put with evaluate(_,?st)=_=>set(writer:=st)in * end.
assert(S:has_word writer(strlit "e")ptr)by(unfold writer,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ix:has_word writer(strlit "idx")idx)by(unfold writer,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Id).
destruct(stored_word writer u (loc "e")(loc "idx") ptr idx S Ix Put)as(_ & _ & Cells).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put))as LU.
rewrite evaluate_eqn in Back;cbn [evaluate_body loc eval]in Back;rewrite LU,S in Back;injection Back as <- <-.
split;[reflexivity|split;[exact Below|]];intros later HighLater.
destruct(After later HighLater)as(Words & Max & Capacity & Width & Span & Rest).
assert(Addr:w2n ptr=w2n base+count*width).
{ unfold ptr;rewrite word_mul_n2w;apply frame_slot_offset;pose proof(w2n_lt heap_limit);nia. }
assert(Keep:forall off,off<=16 ->gas_cell u l off=gas_cell z l off).
{ intros off Bound;unfold gas_cell;rewrite Cells;[reflexivity|].
intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt base);lia);lia. }
split;[|exact(conj Max(conj Capacity(conj Width(conj Span Rest))))].
change(vector_words u l base (count+1) slots);unfold vector_words;rewrite !Keep by lia;exact Words.
Qed.
End QcNN.

Module Qadc.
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
Import QN QT QU Qcy Qfj QZ QaI QaT QaA Qau QaC QmB Qa8 QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QZd Qcs QfG Qa0.
Import QXn QaM Qac QkD Qd0.
Import Qo2 Q4W Qaj QY Qi4 Qor QaG Qfu QQ Qae Qbx Qaa Qad QaC Qat.
Import QbBX QmB.
Import QcNN.
Theorem builder_upsert_layout {F}(s t:state 64 F)l data hp count cap width frame idx rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w width) ->has_word s(strlit "idx")idx ->
w2n l+24<=w2n data ->w2n l+24<=w2n hp ->builder_list_layout s l data hp count cap width frame ->
evaluate(function_body guestFn_lst_upsert_idx,s)=(Some(panSem.Return rv),t) ->
exists ptr base used slots,rv=ValWord ptr /\w2n l+24<=w2n base /\ w2n base<=w2n ptr /\w2n ptr+width<=w2n base+slots*width /\
((base=data /\slots=cap) \/(base=hp /\slots=cap*2)) /\ (used=count \/used=count+1) /\forall later:word 64,w2n hp<=w2n later ->builder_list_layout t l base later used slots width frame.
Proof.
intros M H High L W Id BelowL BelowH Layout Run;pose proof Layout as((D & Nn & K) & Count & Cap & Width & Span & Apart).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & u & Read & Tail & ->).
pose proof(list_field_value s _ l 8 _ _ L Nn Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(p & v & ReadP & Rest & ->).
assert(L1:has_word(set_var(strlit "n")(ValWord(n2w count))s)(strlit "l")l)by(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(list_field_value _ _ l 0 _ _ L1 D ReadP)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(i & z & ReadI & Final & ->);injection ReadI as <-.
lazymatch type of Final with evaluate(_,?st)=_=>set(start:=st)in * end.
change(evaluate(Seq upsert_search upsert_append,start)=(Some(panSem.Return rv),z))in Final.
assert(At:has_word start(strlit "p")data /\has_word start(strlit "i")(n2w 0) /\has_word start(strlit "n")(n2w count) /\has_word start(strlit "esz")(n2w width) /\has_word start(strlit "l")l /\has_word start(strlit "idx")idx).
{ unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct At as(P & J & N & Sz & Ll & Ix).
rewrite evaluate_eqn in Final;cbn [evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(upsert_search,start))as[[res|]q]eqn:R in Final.
- injection Final as -> ->.
destruct(upsert_found_slot data count width 0 start z rv ltac:(lia) P J N Sz R)as(j & Lt & ->).
pose proof(pure_frame upsert_search eq_refl start z _ (proj1 M) R)as Fr.
assert(End:j*width+width<=cap*width)by nia.
assert(Addr:w2n(data+n2w(j*width))%w=w2n data+j*width)by(apply frame_slot_offset;pose proof(w2n_lt heap_limit);lia).
exists(data+n2w(j*width))%w,data,count,cap;split;[reflexivity|split;[exact BelowL|]].
rewrite Addr;split;[lia|split;[lia|split;[left;auto|split;[now left|]]]];intros later HighLater.
assert(Mem:memory z=memory s)by exact(f_equal (@memory 64 F) Fr).
split;[change(vector_words z l data count cap);unfold vector_words,gas_cell;rewrite Mem;exact(proj1 Layout)|].
split;[exact Count|split;[exact Cap|split;[exact Width|split;[exact Span|]]]].
intros a A;destruct(Apart a A)as(Old & Range & Header);split;[lia|exact(conj Range Header)].
- pose proof(pure_frame upsert_search eq_refl start q _ (proj1 M) R)as Fr.
assert(Mem:memory q=memory s)by exact(f_equal (@memory 64 F) Fr).
assert(G:globals q=globals s)by exact(f_equal (@globals 64 F) Fr).
assert(Lq:has_word q(strlit "l")l)by(unfold has_word;rewrite(framed_sound(strlit "l")upsert_search eq_refl _ _ _ R Logic.I);exact Ll).
assert(Wq:has_word q(strlit "esz")(n2w width))by(unfold has_word;rewrite(framed_sound(strlit "esz")upsert_search eq_refl _ _ _ R Logic.I);exact Sz).
assert(Iq:has_word q(strlit "idx")idx)by(unfold has_word;rewrite(framed_sound(strlit "idx")upsert_search eq_refl _ _ _ R Logic.I);exact Ix).
assert(Hq:heap_ptr_at q hp)by(unfold heap_ptr_at;rewrite G;exact H).
assert(Aq:builder_list_layout q l data hp count cap width frame)by(unfold builder_list_layout,vector_words,gas_cell;rewrite Mem;exact Layout).
destruct(appended_index_layout q z l data hp count cap width frame idx rv (mapped_preserved _ _ _ _ R M) Hq High Lq Wq Iq BelowL BelowH Aq Final)as(-> & Below & Post).
set(base:=if count<?cap then data else hp)in *;set(slots:=if count<?cap then cap else cap*2)in *.
destruct(Post hp (N.le_refl _))as(_ & Size & _ & _ & Limit & _).
assert(Addr:w2n(base+n2w count*n2w width)%w=w2n base+count*width)by(rewrite word_mul_n2w;apply frame_slot_offset;pose proof(w2n_lt heap_limit);nia).
exists(base+n2w count*n2w width)%w,base,(count+1),slots;split;[reflexivity|split;[exact Below|]].
rewrite Addr;split;[lia|split;[nia|split;[unfold base,slots;destruct(count<?cap);auto|split;[now right|exact Post]]]].
Qed.
End Qadc.

Module Qb1B.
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
Import QN QT QU Qcy Qfj QZ QaI QaT QaA Qau QaC QmB Qa8 QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QZd Qcs QfG Qa0.
Import QXn QaM Qac QkD Qd0.
Import Qo2 Q4W Qaj QY Qi4 Qor QaG Qfu QQ Qae Qbx Qaa Qad QaC Qat.
Import Qba QVC Qeu Qao QJ Qaf.
Import Qadc QaGb QaHi.
Definition indexed_row_tail width arg body:=DecCall(strlit "e")One(strlit "lst_upsert_idx")[arg;Const(n2w width);loc "idx"]body.
End Qb1B.

Module Q8R.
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
Import QN QT QU Qcy Qfj QZ QaI QaT QaA Qau QaC QmB Qa8 QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QZd Qcs QfG Qa0.
Import QXn QaM Qac QkD Qd0.
Import Qo2 Q4W Qaj QY Qi4 Qor QaG Qfu QQ Qae Qbx Qaa Qad QaC Qat.
Import Qba QVC Qeu Qao QJ Qaf.
Import Qadc QaGb QaHi.
Import Qb1B Qbym Qcp.
Inductive builder_row_kind:= BalanceRow | CodeRow | StorageRow.
Definition row_function kind:=match kind with BalanceRow=>guestFn_add_balance_change|CodeRow=>guestFn_add_code_change|StorageRow=>guestFn_add_storage_write end.
Definition row_width kind:N:=match kind with CodeRow=>24|_=>40 end.
Definition row_list kind:exp 64:=match kind with BalanceRow=>panLang.Load One(increment(strlit "ad")(n2w 16))|CodeRow=>panLang.Load One(increment(strlit "ad")(n2w 32))|StorageRow=>loc "l" end.
Definition row_fields kind:=match kind with BalanceRow=>balance_entry_fields|CodeRow=>code_entry_fields|StorageRow=>storage_value_fields end.
Definition row_update kind:=indexed_row_tail(row_width kind)(row_list kind)(row_fields kind).


Definition row_values {F}kind(s:state 64 F):=match kind with CodeRow=>exists c len,has_word s(strlit "code")c /\has_word s(strlit "code_len")len
| _=>exists payload,FLOOKUP(locals s)(strlit(match kind with BalanceRow=>"post_balance"|_=>"new_value"end))=Some payload /\shape_of payload=Comb[One;One;One;One] end.
End Q8R.

Module QbBY.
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
Import QN QT QU Qcy Qfj QZ QaI QaT QaA Qau QaC QmB Qa8 QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QZd Qcs QfG Qa0.
Import QXn QaM Qac QkD Qd0.
Import Qo2 Q4W Qaj QY Qi4 Qor QaG Qfu QQ Qae Qbx Qaa Qad QaC Qat.
Import Qba QVC Qeu Qao QJ Qaf.
Import Qadc QaGb QaHi.
Import Qb1B Qbym Qcp.
Import Qan Q8R QcU QaV Qay QbX Qbz Qch.
Definition upsert_head(p:prog 64):=match p with
|Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq (While _ _) (DecCall _ _ f _ (Seq (Store _ _) (panLang.Return (Var Local k)))))))=>
bool_decide(f=strlit "lst_push") &&bool_decide(k=strlit "e")|_=>false end.
Definition upsert_name(f:funname):=bool_decide(f=strlit "lst_upsert_idx").
Example upsert_entry_checked:
forallb(declaration_origin upsert_head upsert_name)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent upsert_head(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example upsert_calls_checked:
List.Forall(fun p=>exists kind,p=row_update kind)(guest_sites(QcU.invokes_name(strlit "lst_upsert_idx"))system_incorporate_call).
Proof. assert(Sites:guest_sites(QcU.invokes_name(strlit "lst_upsert_idx"))system_incorporate_call=
[row_update StorageRow;row_update BalanceRow;row_update CodeRow])by(vm_compute;reflexivity).
rewrite Sites;constructor;[exists StorageRow;reflexivity|constructor;[exists BalanceRow;reflexivity|constructor;[exists CodeRow;reflexivity|constructor]]]. Qed.
End QbBY.

Module QbKP.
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
Import QN QT QU Qcy Qfj QZ QaI QaT QaA Qau QaC QmB Qa8 QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QZd Qcs QfG Qa0.
Import QXn QaM Qac QkD Qd0.
Import Qo2 Q4W Qaj QY Qi4 Qor QaG Qfu QQ Qae Qbx Qaa Qad QaC Qat.
Import Qba QVC Qeu Qao QJ Qaf.
Import Qadc QaGb QaHi.
Import Qb1B Qbym Qcp.
Import Qan Q8R QcU QaV Qay QbX Qbz Qch.
Import QbBY Qf1 QyP Qc9.
Definition row_list_pointer {F}(kind:builder_row_kind)(s:state 64 F)l:=match kind with
|StorageRow=>has_word s(strlit "l")l
|BalanceRow=>exists ad,has_word s(strlit "ad")ad /\gas_cell s ad 16=panSem.Word l
|CodeRow=>exists ad,has_word s(strlit "ad")ad /\gas_cell s ad 32=panSem.Word l end.
Lemma row_list_source {F}kind(s:state 64 F)l:eval s(row_list kind)=Some(ValWord l) ->row_list_pointer kind s l.
Proof. destruct kind;intros E;[exact(local_field_pointer s _ 16 l E)|exact(local_field_pointer s _ 32 l E)|exact E]. Qed.
End QbKP.

Module QboP.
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
Import QN QT QU Qaj QY QaT QaC QaI Qi4 Qa6 Qhz.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qor QDe Qat QQ Qad Qae Qfj Qa8 QlC QZ Qau QaB.
Import QHv QaA.
Import QLI.
Import QLW QaG Qfu.
Import Qo2 Qtj.
Import QKd Qpe Qf1.
Import QyP QaC Qaj QY.
Import Qqs QIU QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qgd QaJ Qbw QaD Qfj QZ.
Import QLf QcL.
Import QKJ.

Import QcO Qb9 Qe4 Qi8 Qg5 Qam Qe7 QQ.
Import Qab Qaa Qaf QNJ QJb Qqa QQD QMk Qd4 Qah.
Import list.
Import Qtk Qba.
Local Opaque guestAst.
Import QQB Qcf Qdg Qh8.
Import QqN QCn.
Import QbKP QbBY QbX Qay Qan Q8R Qbz Qch.
Definition account_upsert(p:prog 64):=match p with
|DecCall _ _ f [panLang.Load _ _;_;_] _=>bool_decide(f=strlit "lst_upsert_idx")|_=>false end.
Definition account_binding(p:prog 64):=match p with
|DecCall k One f [Var Local x] _=>bool_decide(k=strlit "ad") &&bool_decide(f=strlit "bal_ensure_account") &&bool_decide(x=strlit "addr")|_=>false end.
Example account_row_origins:
forallb(declaration_origin account_upsert(fun _=>false))(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent account_upsert account_binding)(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma account_binding_shape p:account_binding p=true ->exists tail,p=DecCall(strlit "ad")One(strlit "bal_ensure_account")[Var Local(strlit "addr")]tail.
Proof.
destruct p;try discriminate;match goal with |-context[DecCall ?k ?sh ?f ?args ?tail]=>destruct sh,args as[|a rest];try discriminate;destruct rest;try discriminate;destruct a;try discriminate end.
all:match goal with |-context[Var ?vk _]=>destruct vk;try discriminate end.
cbn [account_binding];intro E;repeat rewrite Bool.andb_true_iff in E;destruct E as((K & Name) & X);apply bool_decide_spec in K,Name,X;subst;eauto.
Qed.
Lemma account_row_entry {F} root(start caller:state 64 F) q:
code start=guest_table ->excludes_site(disallowed_parent account_upsert account_binding)(fun _=>true)root=true ->account_upsert root=false ->
reached root start q caller ->account_upsert q=true ->
exists en fin ptr,reached root start(function_body guestFn_bal_ensure_account)en /\
evaluate(function_body guestFn_bal_ensure_account,en)=(Some(panSem.Return(ValWord ptr)),fin) /\
has_word caller(strlit "ad")ptr /\state_frame caller=state_frame fin.
Proof.
intros C Safe Off At Mark;destruct account_row_origins as(D & Parents).
destruct(reached_incoming account_upsert account_binding (fun _=>false) D Parents root start caller q C Safe Off At Mark)
as(p & u & Visit & Edge & [Parent|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
destruct(account_binding_shape p Parent)as(tail & ->).
assert(Decl:FLOOKUP guest_table(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(function_body guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
all:match goal with Enter:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof Enter as(vs & Args & Look & Tick);unfold lookup_code in Look;rewrite(path_code _ _ C _ _ Visit),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ RetShape|discriminate Look] end.
- discriminate Mark.
- destruct val as[[ptr]| |];try discriminate RetShape.
eexists _,_,_;split;[eapply reached_child;[exact Visit|eapply bound_run;eassumption]|split;[eassumption|split;[apply bind_same|reflexivity]]].
Qed.
End QboP.

Module Qyt.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN QQ QU QJ Qaf Qan Qcx Qcl QcK Qjr Qay Qnq Qgg Qdx Qeo Qd9 Qbh Qc8 QcL Qtr Qwn Qxb QwE QjK QbN Qai QG QY Qab.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import string.
Import Ast.
Import Qbz Qce QaP Qae Qaa.
Import Qch QjC QT.
Import Q8N Qad QZI QfE.
Definition builder_list_observer(p:prog 64):=table_set_entry_observer p ||incorporation_factory p ||
match p with
|DecCall k _ f [Const n] _=>bool_decide(k=strlit "ad") &&bool_decide(f=strlit "alloc") &&(w2n n=?40)
|Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq (While _ _) (DecCall _ _ f _ _))))=>bool_decide(f=strlit "lst_push")
|_=>false end.
Example builder_list_observed:forallb(excluded_entry builder_list_observer Qce.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qyt.

Module Qads.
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
Import QN QT QU Qaj QY QaT QaC QaI Qi4 Qa6 Qhz.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qor QDe Qat QQ Qad Qae Qfj Qa8 QlC QZ Qau QaB.
Import QHv QaA.
Import QLI.
Import QLW QaG Qfu.
Import Qo2 Qtj.
Import QKd Qpe Qf1.
Import QyP QaC Qaj QY.
Import Qqs QIU QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qgd QaJ Qbw QaD Qfj QZ.
Import QLf QcL.
Import QKJ.

Import QcO Qb9 Qe4 Qi8 Qg5 Qam Qe7 QQ.
Import Qab Qaa Qaf QNJ QJb Qqa QQD QMk Qd4 Qah.
Import list.
Import Qtk Qba.
Local Opaque guestAst.
Import QQB Qcf Qdg Qh8.
Import QqN QCn.
Import QbKP QbBY QbX Qay Qan Q8R Qbz Qch.
Import QboP.
Import QkT Qyt QcE Qkl.
Lemma installed_table_floor {F}(s:state 64 F) tab ks ns ord pos size stride cap (hp:word 64):
mapped s ->insertion_table_layout s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n hp ->sourceBase<=w2n hp.
Proof.
intros M ((TN & NO & _) & _ & _ & _ & _ & (Dom & _) & _) Bound.
rewrite(proj2 M),(proj1 WORD_ADD_0)in Dom;pose proof(ordinary_cell _ Dom);lia.
Qed.
Lemma builder_root_floor {F}(s:state 64 F)tab hp:mapped s ->builder_accounts_layout s tab hp ->sourceBase<=w2n hp.
Proof.
intros M [(ks & ns & ord & half & Layout & _ & _ & _ & _ & _ & _ & End & _)|
(ks & ns & ord & half & pos & next & _ & ((Layout & _) & _) & _ & _ & _ & _ & _ & _ & End)];
eapply installed_table_floor;eassumption.
Qed.
End Qads.

Module Qcv4.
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
Import QN QT QU Qaj QY QaT QaC QaI Qi4 Qa6 Qhz.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qor QDe Qat QQ Qad Qae Qfj Qa8 QlC QZ Qau QaB.
Import QHv QaA.
Import QLI.
Import QLW QaG Qfu.
Import Qo2 Qtj.
Import QKd Qpe Qf1.
Import QyP QaC Qaj QY.
Import Qqs QIU QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qgd QaJ Qbw Qb9 QaD Qfj QZ.
Import QLf QcL.
Import QKJ QJb QMk.

Import Q4X QqN.
Import Qi8 Qtk QNJ Qaa Qqa Qd4 Qah.
Local Opaque guestAst.
Import Qab Qva QaPN QtW QaOV QG QbG Qam.
Import Qk8.
Theorem fill_resident_account_root {F}(start s t:state 64 F)ad tab1 accounts rv segments residents:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start ensure_fields s ->
heap_ptr_at s tab1 ->sourceBase<=w2n tab1 ->w2n tab1<=w2n heap_limit ->aligned 3 tab1 ->has_word s(strlit "ad")ad ->
96<=w2n ad ->w2n ad+40<=w2n tab1 ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->sourceBase<=w2n accounts ->
builder_index s ad accounts 20 24 segments (fun u=>resident_account_lists u residents) ->
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n ad) ->
(forall caller key,reached ensure_fields s ensure_publish caller ->has_word caller(strlit "addr")key ->
w2n key+20<=dimword 64 /\forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) ->
evaluate(ensure_fields,s)=(Some(panSem.Return rv),t) ->
rv=ValWord ad /\exists end_fields hp,heap_ptr_at t hp /\aligned 3 hp /\w2n ad+40<=w2n end_fields /\w2n end_fields<=w2n hp<=w2n heap_limit /\
builder_index t hp accounts 20 24 (with_builder_region segments ad end_fields) (fun u=>resident_account_lists u(with_builder_region residents ad end_fields)) /\outer_values t accounts (resident_account_lists t (with_builder_region residents ad end_fields)) /\resident_account_lists t (with_builder_region residents ad end_fields) ad /\builder_segments_agree s t segments.
Proof.
intros M Base Enter H Low High Al A Older Old Tab Floor In Bounds Query Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(ensure_account_publish_frame s t ad tab1 rv Ms H Low High Al A Old Run)
as(caller & fin & tab2 & l1 & l2 & l3 & d1 & d2 & d3 & stop & At & Publish & Exit & Mc & AdC & Hc & S1 & S2 & L1 & D1 & L2 & D2 & L3 & D3 & Before & New).
destruct(publish_table_key caller fin rv (proj1 Mc) Publish)as(tab & key & Table & Key).
destruct accounts_key_preserved as(Entries & Good).
assert(Tc:FLOOKUP(globals caller)(strlit "bal_accounts")=Some(ValWord accounts))by(rewrite(proj2(reached_keeps_key _ _ Entries _ _ _ _ (proj1 Ms) Good At));exact Tab).
rewrite Tc in Table;injection Table as <-.
assert(Dom:memaddrs caller=memaddrs s)by(rewrite(proj2 Ms);exact(proj2 Mc)).
pose proof(extend_builder_index s caller ad stop accounts 20 24 3 segments (fun u=>resident_account_lists u residents) In ltac:(lia) Dom (reached_byte_order _ _ _ _ At) eq_refl (or_introl(or_introl eq_refl)) (fun b len Own=>proj2(proj2(Bounds b len Own))) Before)as Index.
pose proof(account_region_owns_resident_lists caller (n2w 0) ad tab1 tab2 l1 l2 l3 d1 d2 d3 stop segments residents (New (n2w 0) ltac:(right;change(w2n(n2w 0:word 64))with 0;lia)) ltac:(lia) L1 D1 L2 D2 L3 (proj1 D3))as Member.
destruct(Query caller key At Key)as(Fit & Covered).
assert(Space:forall b len,with_builder_region segments ad stop b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n stop).
{ intros b len [B|(-> & ->)];[specialize(Bounds b len B)|];lia. }
destruct(publish_account_property_frame caller fin ad stop accounts key rv (fun u=>resident_account_lists u(with_builder_region residents ad stop)) (with_builder_region segments ad stop) Mc Hc
(account_publish_alignment start caller stop M Base (reached_trans _ _ _ _ _ _ Enter At) Hc) (proj2 D3) Floor AdC Tc Key (resident_builder_index_extend caller stop accounts _ residents ad stop Index) Member Space
ltac:(intros a W;destruct(Covered a W)as(b & len & B & Cell);exists b,len;split;[left;exact B|exact Cell]) Fit Publish)
as(Result & hp & Ptr & Align & Room & Next & Values & Resident & Kept).
split;[exact Result|exists stop,hp;split;[change(heap_ptr_at(state_frame t)hp);rewrite Exit;exact Ptr|split;[exact Align|split;[lia|split;[exact Room|]]]]].
change(builder_index(state_frame t)hp accounts 20 24 (with_builder_region segments ad stop)(fun u=>resident_account_lists u(with_builder_region residents ad stop)) /\outer_values(state_frame t)accounts (resident_account_lists(state_frame t)(with_builder_region residents ad stop)) /\resident_account_lists(state_frame t)(with_builder_region residents ad stop)ad /\builder_segments_agree s (state_frame t) segments);rewrite Exit;split;[exact Next|split;[exact Values|split;[exact Resident|]]].
intros b len a OldSeg Cell;change(memory fin a=memory s a);rewrite(Kept b len a (or_introl OldSeg) Cell);apply Before;specialize(Bounds b len OldSeg);unfold contained_word in Cell;lia.
Qed.
End Qcv4.

Module QaWz.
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
Import QN QT QU Qaj QY QaT QaC QaI Qi4 Qa6 Qhz.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qor QDe Qat QQ Qad Qae Qfj Qa8 QlC QZ Qau QaB.
Import QHv QaA.
Import QLI.
Import QLW QaG Qfu.
Import Qo2 Qtj.
Import QKd Qpe Qf1.
Import QyP QaC Qaj QY.
Import Qqs QIU QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qgd QaJ Qbw Qb9 QaD Qfj QZ.
Import QLf QcL.
Import QKJ QJb QMk.

Import Q4X QqN.
Import Qi8 Qtk QNJ Qaa Qqa Qd4 Qah.
Local Opaque guestAst.
Import Qva QaPN QtW QaOV QG QbG Qam.
Import Qab QaSM QaSN.
Lemma builder_index_transport {F}(s t:state 64 F)hp tab size stride segments owns:
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->builder_index s hp tab size stride segments owns ->builder_index t hp tab size stride segments owns.
Proof. destruct s,t;cbn [panSem.memory panSem.memaddrs panSem.be];intros Mem Dom Endian;subst;exact(fun I=>I). Qed.
Import Qcv4 Qk8.
Theorem allocate_resident_account {F}(start s t:state 64 F)ad accounts key rv segments residents:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start ensure_allocate s ->
heap_ptr_at s ad ->sourceBase<=w2n ad<=w2n heap_limit ->96<=w2n ad ->
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->sourceBase<=w2n accounts ->has_word s(strlit "addr")key ->
builder_index s ad accounts 20 24 segments (fun u=>resident_account_lists u residents) ->
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n ad) ->
(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) ->w2n key+20<=dimword 64 ->
evaluate(ensure_allocate,s)=(Some(panSem.Return rv),t) ->
rv=ValWord ad /\exists end_fields hp,heap_ptr_at t hp /\aligned 3 hp /\w2n ad+40<=w2n end_fields /\w2n end_fields<=w2n hp<=w2n heap_limit /\
builder_index t hp accounts 20 24 (with_builder_region segments ad end_fields) (fun u=>resident_account_lists u(with_builder_region residents ad end_fields)) /\outer_values t accounts (resident_account_lists t(with_builder_region residents ad end_fields)) /\resident_account_lists t(with_builder_region residents ad end_fields)ad /\builder_segments_agree s t segments.
Proof.
intros M B Enter H (Low & High) Older Tab Base Key In Bounds Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(account_header_allocation s t ad accounts key rv Ms H Low High Tab Key Run)
as(entry & fin & tab1 & At & Fill & Exit & Me & He & (Lo & Hi) & Al & Ad & Old & G & Ke & Mem & Dom & Endian).
destruct(fill_resident_account_root start entry fin ad tab1 accounts rv segments residents M B (reached_trans _ _ _ _ _ _ Enter At) He Lo Hi Al Ad Older Old G Base
(builder_index_transport s entry ad accounts 20 24 segments (fun u=>resident_account_lists u residents) Mem Dom Endian In) Bounds
ltac:(intros caller k Here K;unfold has_word in K,Ke;rewrite(account_publish_addr F entry caller (proj1 Me) Here),Ke in K;injection K as <-;exact(conj Fit Query)) Fill)
as(Result & end_fields & hp & Ptr & Align & Size & Room & Next & Values & Resident & Kept).
split;[exact Result|exists end_fields,hp;split;[change(heap_ptr_at(state_frame t)hp);rewrite Exit;exact Ptr|split;[exact Align|split;[exact Size|split;[exact Room|]]]]].
change(builder_index(state_frame t)hp accounts 20 24 (with_builder_region segments ad end_fields)(fun u=>resident_account_lists u(with_builder_region residents ad end_fields)) /\outer_values(state_frame t)accounts (resident_account_lists(state_frame t)(with_builder_region residents ad end_fields)) /\resident_account_lists(state_frame t)(with_builder_region residents ad end_fields)ad /\builder_segments_agree s (state_frame t) segments);rewrite Exit;split;[exact Next|split;[exact Values|split;[exact Resident|]]].
intros b len a OldSeg Cell;change(memory fin a=memory s a);rewrite(Kept b len a OldSeg Cell),Mem;reflexivity.
Qed.
End QaWz.

Module QaUy.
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
Import QN QT QU Qaj QY QaT QaC QaI Qi4 Qa6 Qhz.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qor QDe Qat QQ Qad Qae Qfj Qa8 QlC QZ Qau QaB.
Import QHv QaA.
Import QLI.
Import QLW QaG Qfu.
Import Qo2 Qtj.
Import QKd Qpe Qf1.
Import QyP QaC Qaj QY.
Import Qqs QIU QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qgd QaJ Qbw QaD Qfj QZ.
Import QLf QcL.
Import QKJ.

Import QcO Qb9 Qe4 Qi8 Qg5 Qam Qe7 QQ.
Import Qab Qaa Qaf QNJ QJb Qqa QQD QMk Qd4 Qah.
Import list.
Import Qtk Qba.
Local Opaque guestAst.
Import QQB Qcf Qdg Qh8.
Import QqN QCn.
Import Qeu Qcy.
Theorem account_lookup_paths {F}(s t:state 64 F)accounts key ptr (owns:word 64->Prop):
mapped s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->has_word s(strlit "addr")key ->
outer_values s accounts owns ->evaluate(function_body guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->
(owns ptr /\state_frame t=state_frame s) \/exists entry fin,
reached(function_body guestFn_bal_ensure_account)s ensure_allocate entry /\evaluate(ensure_allocate,entry)=(Some(panSem.Return(ValWord ptr)),fin) /\
state_frame entry=state_frame s /\has_word entry(strlit "addr")key /\state_frame t=state_frame fin.
Proof.
intros M Table Key Owned Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root (function_body guestFn_bal_ensure_account)s) Run)
as(vs & b & ls & rt & val & z & u & Args & Look & GetAt & Call & At & Tail & Exit & Tick).
cbn [extra.OPT_MMAP eval]in Args;rewrite Table,Key in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_ => set(get:=en)in * end.
pose proof(get_return_frame get z _ (proj1 M) Call)as Fr.
destruct(lookup_return_value _ _ _ Call)as[Missing|(st & v & Site & Read & Hit)].
- subst val;right.
lazymatch type of Tail with evaluate(_,?en)=_ => set(entry:=en)in * end.
rewrite evaluate_eqn in Tail;cbn [evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail.
assert(Row:FLOOKUP(locals entry)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)]))by(unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn [evaluate_body eval]in Tail;rewrite Row in Tail;change(evaluate(ensure_allocate,entry)=(Some(panSem.Return(ValWord ptr)),u))in Tail.
exists entry,u;split.
+ eapply reached_child;[exact At|apply seq_right_run].
rewrite evaluate_eqn;cbn [evaluate_body eval];rewrite Row;change(evaluate(Skip,entry)=(None,entry));rewrite evaluate_eqn;reflexivity.
+ split;[exact Tail|split;[exact Fr|split;[unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key|exact Exit]]].
- left;subst val.
lazymatch type of Tail with evaluate(_,?en)=_ => set(entry:=en)in * end.
rewrite evaluate_eqn in Tail;cbn [evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail.
assert(Row:FLOOKUP(locals entry)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);v]))by(unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn [evaluate_body eval]in Tail;rewrite Row in Tail.
change (match evaluate(panLang.Return(RField 1(Var Local(strlit "m"))),entry) with
|(Some _ as res,mid)=>(res,mid)|(None,mid)=>evaluate(ensure_allocate,mid)end=(Some(panSem.Return(ValWord ptr)),u))in Tail.
rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn [evaluate_body eval]in Tail;rewrite Row in Tail.
cbn in Tail;destruct (_<=?_)in Tail;inversion Tail;subst.
split;[exact(outer_hit_owned get z accounts key ptr owns (proj1 M) eq_refl eq_refl Owned Call)|rewrite Exit;exact Fr].
Qed.
End QaUy.

Module QabT.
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
Import QN QT QU Qaj QY QaT QaC QaI Qi4 Qa6 Qhz.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qor QDe Qat QQ Qad Qae Qfj Qa8 QlC QZ Qau QaB.
Import QHv QaA.
Import QLI.
Import QLW QaG Qfu.
Import Qo2 Qtj.
Import QKd Qpe Qf1.
Import QyP QaC Qaj QY.
Import Qqs QIU QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qgd QaJ Qbw QaD Qfj QZ.
Import QLf QcL.
Import QKJ.

Import QcO Qb9 Qe4 Qi8 Qg5 Qam Qe7 QQ.
Import Qab Qaa Qaf QNJ QJb Qqa QQD QMk Qd4 Qah.
Import list.
Import Qtk Qba.
Local Opaque guestAst.
Import QQB Qcf Qdg Qh8.
Import QqN QCn.
Import QbKP QbBY QbX Qay Qan Q8R Qbz Qch.
Import QboP.
Import QkT Qyt QcE Qkl.
Import QtW Q4X QmO Qll.
Theorem builder_index_values {F}(s:state 64 F)hp tab size stride segments owns:
builder_index s hp tab size stride segments owns ->builder_table_layout s tab hp size stride /\outer_values s tab (owns s).
Proof.
intros[Empty|(Live & Rows)].
- destruct Empty as(ks & ns & ord & half & Layout & Header & Root & Min & Ak & An & Ao & End & _).
split;[left;exists ks,ns,ord,half;split;[exact Layout|split;[exact Header|split;[exact Root|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]]]]];intros b len Bad;contradiction|left;exact Root].
- split.
+ right;destruct Live as(ks & ns & ord & half & pos & next & _ & Rest);exists ks,ns,ord,half,pos,next;split;[exact I|exact Rest].
+ eapply live_outer_values;[exact Live|eapply terminal_table_mono;[|exact Rows]].
intros v H;exact(H s (fun _ _ _ _ _=>eq_refl)).
Qed.
Lemma table_address_floor {F}(s:state 64 F)hp tab size stride:mapped s ->builder_table_layout s tab hp size stride ->sourceBase<=w2n tab.
Proof.
intros M [(ks & ns & ord & half & Layout & _)|(ks & ns & ord & half & pos & next & _ & ((Layout & _) & _) & _)];
destruct Layout as(_ & _ & _ & _ & _ & (Dom & _) & _);rewrite(proj2 M),(proj1 WORD_ADD_0)in Dom;exact(proj1(ordinary_cell _ Dom)).
Qed.
End QabT.

Module Qafc.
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
Import QN QT QU Qaj QY QaT QaC QaI Qi4 Qa6 Qhz.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qor QDe Qat QQ Qad Qae Qfj Qa8 QlC QZ Qau QaB.
Import QHv QaA.
Import QLI.
Import QLW QaG Qfu.
Import Qo2 Qtj.
Import QKd Qpe Qf1.
Import QyP QaC Qaj QY.
Import Qqs QIU QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qgd QaJ Qbw Qb9 QaD Qfj QZ.
Import QLf QcL.
Import QKJ QJb QMk.

Import Q4X QqN.
Import Qi8 Qtk QNJ Qaa Qqa Qd4 Qah.
Local Opaque guestAst.
Import Qva QaPN QtW QaOV QG QbG Qam.
Import Qab QaSM QaSN.
Import Qads QaWz Qk8 QaUy QabT QkT.
Theorem ensure_resident_account_frame {F}(start s t:state 64 F)hp accounts key ptr segments residents:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(function_body guestFn_bal_ensure_account)s ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->96<=w2n hp ->
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->has_word s(strlit "addr")key ->
builder_index s hp accounts 20 24 segments (fun u=>resident_account_lists u residents) ->
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) ->w2n key+20<=dimword 64 ->
evaluate(function_body guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists next more resident',heap_ptr_at t next /\aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\
(forall b len,segments b len ->more b len) /\(forall b len,more b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n next) /\
builder_index t next accounts 20 24 more (fun u=>resident_account_lists u resident') /\resident_account_lists t resident' ptr /\
builder_segments_agree s t segments /\(resident'=residents \/ exists stop,w2n hp+40<=w2n stop<=w2n next /\resident'=with_builder_region residents hp stop).
Proof.
intros M B Enter H Al High Older Table Key In Bounds Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(builder_index_values s hp accounts 20 24 segments (fun u=>resident_account_lists u residents) In)as(Layout & Values).
pose proof(table_address_floor s hp accounts 20 24 Ms Layout)as Base.
pose proof(builder_root_floor s accounts hp Ms Layout)as Low.
destruct(account_lookup_paths s t accounts key ptr (resident_account_lists s residents) Ms Table Key Values Run)as[(Member & Fr)|(entry & fin & At & Tail & Pre & K & Exit)].
- exists hp,segments,residents;split;[change(heap_ptr_at(state_frame t)hp);rewrite Fr;exact H|split;[exact Al|split;[lia|split;[auto|split;[exact Bounds|]]]]].
split;[change(builder_index(state_frame t)hp accounts 20 24 segments (fun u=>resident_account_lists u residents));rewrite Fr;exact In|split;[change(resident_account_lists(state_frame t) residents ptr);rewrite Fr;exact Member|split;[intros b len a Seg Cell;change(memory(state_frame t)a=memory s a);rewrite Fr;reflexivity|left;reflexivity]]].
- assert(He:heap_ptr_at entry hp)by(change(heap_ptr_at(state_frame entry)hp);rewrite Pre;exact H).
assert(Te:FLOOKUP(globals entry)(strlit "bal_accounts")=Some(ValWord accounts))by(change(FLOOKUP(globals(state_frame entry))(strlit "bal_accounts")=Some(ValWord accounts));rewrite Pre;exact Table).
assert(Ie:builder_index entry hp accounts 20 24 segments (fun u=>resident_account_lists u residents))by(change(builder_index(state_frame entry)hp accounts 20 24 segments (fun u=>resident_account_lists u residents));rewrite Pre;exact In).
destruct(allocate_resident_account start entry fin hp accounts key (ValWord ptr) segments residents M B (reached_trans _ _ _ _ _ _ Enter At) He (conj Low High) Older Te Base K Ie Bounds Query Fit Tail)
as(Result & end_fields & next & Ptr & Align & Size & Room & Next & Rows & Member & Kept).
injection Result as Eq;subst ptr.
exists next,(with_builder_region segments hp end_fields),(with_builder_region residents hp end_fields);split;[change(heap_ptr_at(state_frame t)next);rewrite Exit;exact Ptr|split;[exact Align|split;[lia|split;[intros;left;assumption|split]]]].
+ intros b len [Old|(-> & ->)];[specialize(Bounds b len Old)|];lia.
+ split;[change(builder_index(state_frame t)next accounts 20 24 (with_builder_region segments hp end_fields)(fun u=>resident_account_lists u(with_builder_region residents hp end_fields)));rewrite Exit;exact Next|split].
* change(resident_account_lists(state_frame t)(with_builder_region residents hp end_fields)hp);rewrite Exit;exact Member.
* split.
-- intros b len a Seg Cell;change(memory(state_frame t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Kept b len a Seg Cell);change(memory(state_frame entry)a=memory s a);rewrite Pre;reflexivity.
-- right;exists end_fields;split;[lia|reflexivity].
Qed.

Theorem ensure_resident_account {F}(start s t:state 64 F)hp accounts key ptr segments residents:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(function_body guestFn_bal_ensure_account)s ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->96<=w2n hp ->
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->has_word s(strlit "addr")key ->
builder_index s hp accounts 20 24 segments (fun u=>resident_account_lists u residents) ->
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) ->w2n key+20<=dimword 64 ->
evaluate(function_body guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists next more resident',heap_ptr_at t next /\aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\
(forall b len,segments b len ->more b len) /\(forall b len,more b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n next) /\
builder_index t next accounts 20 24 more (fun u=>resident_account_lists u resident') /\resident_account_lists t resident' ptr /\
(resident'=residents \/ exists stop,w2n hp+40<=w2n stop<=w2n next /\resident'=with_builder_region residents hp stop).
Proof.
intros M B Enter H Al High Older Table Key In Bounds Query Fit Run.
destruct(ensure_resident_account_frame start s t hp accounts key ptr segments residents M B Enter H Al High Older Table Key In Bounds Query Fit Run)
as(next & more & regions & Ptr & A & Grow & Ext & Sized & Index & Lists & Kept & Shape).
exists next,more,regions;exact(conj Ptr(conj A(conj Grow(conj Ext(conj Sized(conj Index(conj Lists Shape))))))).
Qed.
End Qafc.

Module QcNO.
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
Import QN QT QU Qaj QY QaT QaC QaI Qi4 Qa6 Qhz.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qor QDe Qat QQ Qad Qae Qfj Qa8 QlC QZ Qau QaB.
Import QHv QaA.
Import QLI.
Import QLW QaG Qfu.
Import Qo2 Qtj.
Import QKd Qpe Qf1.
Import QyP QaC Qaj QY.
Import Qqs QIU QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qgd QaJ Qbw QaD Qfj QZ.
Import QLf QcL.
Import QKJ.

Import QcO Qb9 Qe4 Qi8 Qg5 Qam Qe7 QQ.
Import Qab Qaa Qaf QNJ QJb Qqa QQD QMk Qd4 Qah.
Import list.
Import Qtk Qba.
Local Opaque guestAst.
Import QQB Qcf Qdg Qh8.
Import QqN QCn.
Import Qeu Qcy.
Theorem account_setup_paths {F}(s t:state 64 F)accounts key rv:
mapped s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_bal_ensure_account,s)=(Some(panSem.Return rv),t) ->
state_frame t=state_frame s \/exists entry fin,
reached(function_body guestFn_bal_ensure_account)s ensure_allocate entry /\evaluate(ensure_allocate,entry)=(Some(panSem.Return rv),fin) /\
state_frame entry=state_frame s /\has_word entry(strlit "addr")key /\state_frame t=state_frame fin.
Proof.
intros M Table Key Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root (function_body guestFn_bal_ensure_account)s) Run)
as(vs & b & ls & rt & val & z & u & Args & Look & GetAt & Call & At & Tail & Exit & Tick).
cbn [extra.OPT_MMAP eval]in Args;rewrite Table,Key in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_ => set(get:=en)in * end.
pose proof(get_return_frame get z _ (proj1 M) Call)as Fr.
destruct(lookup_return_value _ _ _ Call)as[Missing|(st & v & Site & Read & Hit)].
- subst val;right.
lazymatch type of Tail with evaluate(_,?en)=_ => set(entry:=en)in * end.
rewrite evaluate_eqn in Tail;cbn [evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail.
assert(Row:FLOOKUP(locals entry)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)]))by(unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn [evaluate_body eval]in Tail;rewrite Row in Tail;change(evaluate(ensure_allocate,entry)=(Some(panSem.Return rv),u))in Tail.
exists entry,u;split.
+ eapply reached_child;[exact At|apply seq_right_run].
rewrite evaluate_eqn;cbn [evaluate_body eval];rewrite Row;change(evaluate(Skip,entry)=(None,entry));rewrite evaluate_eqn;reflexivity.
+ split;[exact Tail|split;[exact Fr|split;[unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key|exact Exit]]].
- left;subst val.
lazymatch type of Tail with evaluate(_,?en)=_ => set(entry:=en)in * end.
rewrite evaluate_eqn in Tail;cbn [evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail.
assert(Row:FLOOKUP(locals entry)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);v]))by(unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn [evaluate_body eval]in Tail;rewrite Row in Tail.
change (match evaluate(panLang.Return(RField 1(Var Local(strlit "m"))),entry) with
|(Some _ as res,mid)=>(res,mid)|(None,mid)=>evaluate(ensure_allocate,mid)end=(Some(panSem.Return rv),u))in Tail.
rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn [evaluate_body eval]in Tail;rewrite Row in Tail.
cbn in Tail;destruct (_<=?_)in Tail;inversion Tail;subst.
rewrite Exit;exact Fr.
Qed.
End QcNO.

Module Qam5.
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
Import QN QT QU Qaj QY QaT QaC QaI Qi4 Qa6 Qhz.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qor QDe Qat QQ Qad Qae Qfj Qa8 QlC QZ Qau QaB.
Import QHv QaA.
Import QLI.
Import QLW QaG Qfu.
Import Qo2 Qtj.
Import QKd Qpe Qf1.
Import QyP QaC Qaj QY.
Import Qqs QIU QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qgd QaJ Qbw Qb9 QaD Qfj QZ.
Import QLf QcL.
Import QKJ QJb QMk.

Import Q4X QqN.
Import Qi8 Qtk QNJ Qaa Qqa Qd4 Qah.
Local Opaque guestAst.
Import Qva QaPN QtW QaOV QG QbG Qam.
Import Qab QaSM QaSN.
Import Qads QaWz Qk8 QaUy QabT QkT.
Import Qafc QboP Qay QbX QaG Qo2.
Definition resident_directory_entry {F}(en:state 64 F) frame :=
exists hp accounts key segments residents,
heap_ptr_at en hp /\ aligned 3 hp /\ w2n hp<=w2n heap_limit /\ 96<=w2n hp /\
FLOOKUP(globals en)(strlit "bal_accounts")=Some(ValWord accounts) /\ has_word en(strlit "addr")key /\
builder_index en hp accounts 20 24 segments(fun u=>resident_account_lists u residents) /\
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) /\
(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) /\w2n key+20<=dimword 64 /\
owned_below frame hp /\(forall x,cells frame x ->forall b len,residents b len ->Qo2.outside_bytes x b len).
Theorem resident_account_row_layout {F} root(start before caller:state 64 F) q frame ad off width l:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root before ->
excludes_site(disallowed_parent account_upsert account_binding)(fun _=>true)root=true ->account_upsert root=false ->
(forall en,reached root before(function_body guestFn_bal_ensure_account)en ->resident_directory_entry en frame) ->
reached root before q caller ->account_upsert q=true ->has_word caller(strlit "ad")ad ->
(off=16 /\width=40 \/ off=32 /\width=24) ->gas_cell caller ad off=Word l ->
exists hp data n cap,heap_ptr_at caller hp /\w2n l+24<=w2n data /\builder_list_layout caller l data hp n cap width frame.
Proof.
intros M B Enter Safe Outside Directory At Mark Ad Field Slot.
destruct(account_row_entry root before caller q (proj1(path_mapped _ _ _ _ M Enter)) Safe Outside At Mark)
as(en & fin & ptr & Here & Run & Local & Eq).
unfold has_word in Ad,Local;rewrite Ad in Local;injection Local as <-.
destruct(Directory en Here)as(hp & accounts & key & segments & residents & H & A & Hi & Lo & Table & Key & I & Bounds & Query & Fit & Bound & Away).
destruct(ensure_resident_account start en fin hp accounts key ad segments residents M B (reached_trans _ _ _ _ _ _ Enter Here)
H A Hi Lo Table Key I Bounds Query Fit Run)as(next & more & regions & Ptr & Align & Room & Ext & Sized & Index & Lists & G).
assert(Post:resident_account_lists caller regions ad)by(change(resident_account_lists(state_frame caller)regions ad);rewrite Eq;exact Lists).
assert(One:resident_account_list caller regions ad off width)by(destruct Post as(Bal & Nonce & Code);destruct Field as[(-> & ->)|(-> & ->)];assumption).
destruct(resident_list_at_use caller regions ad off width l next frame One Slot)as(data & n & cap & Before & Layout).
- intros x X;specialize(Bound x X);lia.
- intros x X b len R;destruct G as[->|(stop & Size & ->)];[exact(Away x X b len R)|].
destruct R as[R|(-> & ->)];[exact(Away x X b len R)|left;exact(Bound x X)].
- exists next,data,n,cap;split;[change(heap_ptr_at(state_frame caller)next);rewrite Eq;exact Ptr|auto].
Qed.
End Qam5.

Module QanG.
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
Import QN QT QU Qaj QY QaT QaC QaI Qi4 Qa6 Qhz.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qor QDe Qat QQ Qad Qae Qfj Qa8 QlC QZ Qau QaB.
Import QHv QaA.
Import QLI.
Import QLW QaG Qfu.
Import Qo2 Qtj.
Import QKd Qpe Qf1.
Import QyP QaC Qaj QY.
Import Qqs QIU QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qgd QaJ Qbw Qb9 QaD Qfj QZ.
Import QLf QcL.
Import QKJ QJb QMk.

Import Q4X QqN.
Import Qi8 Qtk QNJ Qaa Qqa Qd4 Qah.
Local Opaque guestAst.
Import Qva QaPN QtW QaOV QG QbG Qam.
Import Qab QaSM QaSN.
Import Qads QaWz Qk8 QaUy QabT QkT.
Import Qafc QboP Qay QbX QaG Qo2.
Import QcNO Qam5.
Definition framed_directory_entry {F}(en:state 64 F) frame :=
exists hp accounts key segments residents,
heap_ptr_at en hp /\ aligned 3 hp /\ w2n hp<=w2n heap_limit /\ 96<=w2n hp /\
FLOOKUP(globals en)(strlit "bal_accounts")=Some(ValWord accounts) /\ has_word en(strlit "addr")key /\
builder_index en hp accounts 20 24 segments(fun u=>resident_account_lists u residents) /\
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) /\
(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) /\w2n key+20<=dimword 64 /\
owned_below frame hp /\(forall x,cells frame x ->forall b len,residents b len ->Qo2.outside_bytes x b len) /\(forall x,cells frame x ->exists b len,segments b len /\contained_word b len x).
Lemma framed_directory_readable {F}(en:state 64 F) frame:framed_directory_entry en frame ->resident_directory_entry en frame.
Proof.
intros(hp & accounts & key & segments & residents & H & A & Hi & Lo & Table & Key & I & Bounds & Query & Fit & Bound & Away & Coverage).
exists hp,accounts,key,segments,residents;exact(conj H(conj A(conj Hi(conj Lo(conj Table(conj Key(conj I(conj Bounds(conj Query(conj Fit(conj Bound Away))))))))))).
Qed.
Theorem account_setup_frame {F}(start s t:state 64 F)frame rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(function_body guestFn_bal_ensure_account)s ->
framed_directory_entry s frame ->evaluate(function_body guestFn_bal_ensure_account,s)=(Some(panSem.Return rv),t) ->
forall a,cells frame a ->memory t a=memory s a.
Proof.
intros M B Enter (hp & accounts & key & segments & residents & H & A & Hi & Lo & Table & Key & I & Bounds & Query & Fit & Bound & Away & Coverage) Run a Own.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(account_setup_paths s t accounts key rv Ms Table Key Run)as[Fr|(entry & fin & At & Tail & Pre & K & Exit)].
- change(memory(state_frame t)a=memory s a);rewrite Fr;reflexivity.
- destruct(builder_index_values s hp accounts 20 24 segments (fun u=>resident_account_lists u residents) I)as(Layout & Values).
pose proof(table_address_floor s hp accounts 20 24 Ms Layout)as Base.
pose proof(builder_root_floor s accounts hp Ms Layout)as Low.
assert(He:heap_ptr_at entry hp)by(change(heap_ptr_at(state_frame entry)hp);rewrite Pre;exact H).
assert(Te:FLOOKUP(globals entry)(strlit "bal_accounts")=Some(ValWord accounts))by(change(FLOOKUP(globals(state_frame entry))(strlit "bal_accounts")=Some(ValWord accounts));rewrite Pre;exact Table).
assert(Ie:builder_index entry hp accounts 20 24 segments (fun u=>resident_account_lists u residents))by(change(builder_index(state_frame entry)hp accounts 20 24 segments (fun u=>resident_account_lists u residents));rewrite Pre;exact I).
destruct(allocate_resident_account start entry fin hp accounts key rv segments residents M B (reached_trans _ _ _ _ _ _ Enter At) He (conj Low Hi) Lo Te Base K Ie Bounds Query Fit Tail)
as(_ & last & next & Ptr & Align & Size & Room & Next & Rows & Member & Kept).
destruct(Coverage a Own)as(b & len & Seg & Cell);change(memory(state_frame t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Kept b len a Seg Cell);change(memory(state_frame entry)a=memory s a);rewrite Pre;reflexivity.
Qed.
End QanG.

Module QTG.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD Qap.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qgn Qgl Qgm Qfr QaA.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qek Qax Qah.
Import Qgs Qb3 QdW.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import Qaz QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO.
Import Qbd QbT Qi6 Qdh QaX Qb8.
Import alignment.
Import QzE.
Import QFj QbJ.
Import QdC Qd2.
Import QcM Qho QbW QaEm QiM Qlg Qbg Qby.
Import QCg QYL Qva Qk8 QtW QanG Qam.
Definition resident_directory_state {F}(s:state 64 F)hp tab segments regions:=
heap_ptr_at s hp /\FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\88<=w2n tab /\
builder_index s hp tab 20 24 segments(fun u=>resident_account_lists u regions) /\
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) /\
(forall b len,regions b len ->w2n b+len<=w2n hp).


Example fresh_keeps_directory:
forallb(Qah.entry_ok (strlit "bal_accounts") fresh_index_routines)(functions guestAst)=true /\
keeps_key (strlit "bal_accounts") fresh_index_routines QcC.fresh_tx_call=true.
Proof. vm_compute;split;reflexivity. Qed.
End QTG.

Module Qcw.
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
Import QN QT QU Qaj QY QaT QaC QaI Qi4 Qa6 Qhz.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qor QDe Qat QQ Qad Qae Qfj Qa8 QlC QZ Qau QaB.
Import QHv QaA.
Import QLI.
Import QLW QaG Qfu.
Import Qo2 Qtj.
Import QKd Qpe Qf1.
Import QyP QaC Qaj QY.
Import Qqs QIU QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qgd QaJ Qbw Qb9 QaD Qfj QZ.
Import QLf QcL.
Import QKJ QJb QMk.

Import Q4X QqN.
Import Qi8 Qtk QNJ Qaa Qqa Qd4 Qah.
Local Opaque guestAst.
Import QtW QJb QIU Qam.
Import Qva QQD.
Import Qll QTk Q1p.
Import Qk8 Qtc.
Import Qabc QTG.
Definition list_zones:=word 64->account_list_kind->word 64->N->Prop.
Definition catalog_regions (records:word 64->Prop)(zones:list_zones)b len:=exists ad k,records ad /\zones ad k b len.
Record account_list_catalog {F}(s:state 64 F)(hp:word 64)(segments:word 64->N->Prop)(records:word 64->Prop)(zones:list_zones):Prop:={
catalog_lists:forall ad,records ad ->forall k,resident_account_list s(zones ad k)ad(account_list_offset k)(account_list_width k);
catalog_records:forall ad,records ad ->covers_list_region segments ad 40;
catalog_coverage:forall ad k b len,records ad ->zones ad k b len ->covers_list_region segments b len;
catalog_record_apart:forall ad peer k b len,records ad ->records peer ->zones peer k b len ->segment_apart ad 40 b len;
catalog_lists_apart:forall ad peer k j,records ad ->records peer ->(ad<>peer \/k<>j) ->forall b len q size,zones ad k b len ->zones peer j q size ->segment_apart b len q size;
catalog_limit:forall ad k b len,records ad ->zones ad k b len ->w2n b+len<=w2n hp
}.
Lemma resident_list_enlarge {F}(s:state 64 F)(small large:word 64->N->Prop)ad off width:
(forall b len,small b len ->large b len) ->resident_account_list s small ad off width ->resident_account_list s large ad off width.
Proof.
intros Grow(l & d & n & cap & Fld & W & Used & Cap & Width & Order & Before & Span & (b & len & R & L & H) & (q & size & A & L' & H')).
exists l,d,n,cap;split;[exact Fld|split;[exact W|split;[exact Used|split;[exact Cap|split;[exact Width|split;[exact Order|split;[exact Before|split;[exact Span|split]]]]]]]].
- exists b,len;exact(conj(Grow b len R)(conj L H)).
- exists q,size;exact(conj(Grow q size A)(conj L' H')).
Qed.
Theorem catalog_directory_state {F}(s:state 64 F)hp tab segments records zones:
heap_ptr_at s hp ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) ->88<=w2n tab ->
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
builder_index s hp tab 20 24 segments(fun _ ad=>records ad) ->account_list_catalog s hp segments records zones ->
resident_directory_state s hp tab segments(catalog_regions records zones).
Proof.
intros H Name Base Bounds I [Lists RowCover Cover SeparatedRanges Pairs Limit].
split;[exact H|split;[exact Name|split;[exact Base|split;[|split;[exact Bounds|intros b len(ad & k & A & R);exact(Limit ad k b len A R)]]]]].
destruct I as[E|(Layout & Values)];[left;exact E|right;split;[exact Layout|]].
refine(terminal_table_mono s tab _ _ _ _ Values);intros ad Known u Same.
assert(A:records ad)by(exact(Known s ltac:(unfold builder_segments_agree;intros;reflexivity))).
assert(All:forall k,resident_account_list u(catalog_regions records zones)ad(account_list_offset k)(account_list_width k)).
{ intros k;apply(resident_list_enlarge u (zones ad k) _ ad _ _);[intros b len R;exists ad,k;auto|].
refine(resident_list_reads_frame s u _ ad k (Lists ad A k) _).
intros x [->|(b & len & R & Cell)].
- destruct(RowCover ad A)as(b & len & R & L & Upper);apply(Same b len _ R).
assert(O:account_list_offset k<=32)by(destruct k;cbn;lia);specialize(Bounds b len R);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- destruct(Cover ad k b len A R)as(q & size & S & L & U);apply(Same q size x S);unfold contained_word in *;lia. }
exact(conj(All BalanceList)(conj(All NonceList)(All CodeList))).
Qed.
Definition catalog_directory {F}(s:state 64 F)hp tab segments records zones:=
heap_ptr_at s hp /\FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\88<=w2n tab /\
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) /\
builder_index s hp tab 20 24 segments(fun _ ad=>records ad) /\account_list_catalog s hp segments records zones.
Lemma catalog_directory_resident {F}(s:state 64 F)hp tab segments records zones:
catalog_directory s hp tab segments records zones ->resident_directory_state s hp tab segments(catalog_regions records zones).
Proof. intros(H & Name & Low & B & Index & Lists);exact(catalog_directory_state s hp tab segments records zones H Name Low B Index Lists). Qed.
Import QYL.
End Qcw.

Module Q8A.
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
Import QN QT QU Qaj QY QaT QaC QaI Qi4 Qa6 Qhz.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qor QDe Qat QQ Qad Qae Qfj Qa8 QlC QZ Qau QaB.
Import QHv QaA.
Import QLI.
Import QLW QaG Qfu.
Import Qo2 Qtj.
Import QKd Qpe Qf1.
Import QyP QaC Qaj QY.
Import Qqs QIU QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qgd QaJ Qbw Qb9 QaD Qfj QZ.
Import QLf QcL.
Import QKJ QJb QMk.

Import Q4X QqN.
Import Qi8 Qtk QNJ Qaa Qqa Qd4 Qah.
Local Opaque guestAst.
Import QtW QJb QIU Qam.
Import Qva QQD.
Import Qll QTk Q1p.
Import Qk8 Qtc.
Import Qabc QTG.
Import Qcw.
Lemma catalog_read_segment {F}(s:state 64 F)hp segments records zones ad k x:
account_list_catalog s hp segments records zones ->
(forall b len,segments b len ->w2n b+len<=w2n hp) ->records ad ->account_list_reads ad k(zones ad k)x ->
exists b len,segments b len /\contained_word b len x.
Proof.
intros [_ R C _ _ _] Bounds A [->|(b & len & In & Cell)].
- destruct(R ad A)as(b & len & S & L & H);exists b,len;split;[exact S|].
assert(O:account_list_offset k<=32)by(destruct k;cbn;lia);specialize(Bounds b len S);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- destruct(C ad k b len A In)as(q & n & S & Lo & Hi);exists q,n;split;[exact S|unfold contained_word in *;lia].
Qed.
Theorem catalog_frame {F}(s t:state 64 F)hp (stop:word 64) segments (more:word 64->N->Prop) records zones:
account_list_catalog s hp segments records zones ->w2n hp<=w2n stop ->
(forall b len,segments b len ->w2n b+len<=w2n hp) ->(forall b len,segments b len ->more b len) ->
builder_segments_agree s t segments ->account_list_catalog t stop more records zones.
Proof.
intros Catalog Grow Bounds Extend Keep.
destruct Catalog as[Lists R C Apart Pairs Limit].
assert(Cover:forall b len,covers_list_region segments b len ->covers_list_region more b len)by(intros b len(q & size & S & L & H);exists q,size;auto).
constructor.
- intros ad A k;refine(resident_list_reads_frame s t (zones ad k) ad k (Lists ad A k) _).
intros x X;destruct(catalog_read_segment s hp segments records zones ad k x ltac:(constructor;assumption) Bounds A X)as(b & len & S & Cell);exact(Keep b len x S Cell).
- intros;apply Cover,R;assumption.
- intros;apply Cover;eapply C;eassumption.
- exact Apart.
- exact Pairs.
- intros ad k b len A B;specialize(Limit ad k b len A B);lia.
Qed.
End Q8A.

Module Qadt.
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
Import QN QT QU Qaj QY QaT QaC QaI Qi4 Qa6 Qhz.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qor QDe Qat QQ Qad Qae Qfj Qa8 QlC QZ Qau QaB.
Import QHv QaA.
Import QLI.
Import QLW QaG Qfu.
Import Qo2 Qtj.
Import QKd Qpe Qf1.
Import QyP QaC Qaj QY.
Import Qqs QIU QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qgd QaJ Qbw Qb9 QaD Qfj QZ.
Import QLf QcL.
Import QKJ QJb QMk.

Import Q4X QqN.
Import Qi8 Qtk QNJ Qaa Qqa Qd4 Qah.
Local Opaque guestAst.
Import QtW QJb QIU Qam.
Import Qva QQD.
Import Qll QTk Q1p.
Import Qk8 Qtc.
Import Qabc QTG.
Import Qcw.
Import Q8A QZn.
Theorem catalog_sibling_layout {F}(s:state 64 F)hp segments records zones ad peer k j l:
account_list_catalog s hp segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->
records ad ->records peer ->(ad<>peer \/k<>j) ->gas_cell s ad(account_list_offset k)=Word l ->
let frame:=sender_snapshot(account_list_reads peer j(zones peer j))(memory s) in
exists data n cap,w2n l+24<=w2n data /\builder_list_layout s l data hp n cap(account_list_width k)frame.
Proof.
intros Cat Bounds A P Dist Slot frame;pose proof Cat as [Lists Rows Cover Apart Pairs Limit].
apply(resident_list_at_use s (zones ad k) ad (account_list_offset k)(account_list_width k)l hp frame (Lists ad A k) Slot).
- intros x Read;destruct(catalog_read_segment s hp segments records zones peer j x Cat Bounds P Read)as(b & len & R & C);specialize(Bounds b len R);unfold contained_word in C;lia.
- intros x Read b len R;change(account_list_reads peer j(zones peer j)x)in Read.
destruct Read as[->|(q & size & S & C)].
+ destruct(Rows peer P)as(q & size & Seg & L & H);specialize(Bounds q size Seg).
pose proof(Apart peer ad k b len P A R)as D;assert(O:account_list_offset j<=32)by(destruct j;cbn;lia).
unfold Qo2.outside_bytes;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);destruct D;[left|right];lia.
+ pose proof(Pairs ad peer k j A P Dist b len q size R S)as D;unfold contained_word in C;unfold Qo2.outside_bytes;destruct D;[right|left];lia.
Qed.
End Qadt.

Module Qadu.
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
Import QN QT QU Qcy Qfj QZ QaI QaT QaA Qau QaC QmB Qa8 QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QZd Qcs QfG Qa0.
Import QXn QaM Qac QkD Qd0.
Import Qo2 Q4W Qaj QY Qi4 Qor QaG Qfu QQ Qae Qbx Qaa Qad QaC Qat.
Import Qba QVC Qeu Qao QJ Qaf.
Import Qadc QaGb QaHi.
Definition indexed_row_tail width arg body:=DecCall(strlit "e")One(strlit "lst_upsert_idx")[arg;Const(n2w width);loc "idx"]body.
Import QVC.
Theorem written_builder_row_frame {F}(s t:state 64 F)width arg body l data hp count cap frame idx rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->eval s arg=Some(ValWord l) ->has_word s(strlit "idx")idx ->
builder_list_layout s l data hp count cap width frame ->
(forall (writer fin:state 64 F) ptr,has_word writer(strlit "e")ptr ->
(forall k,k<>strlit "e" ->FLOOKUP(locals writer)k=FLOOKUP(locals s)k) ->
w2n ptr+width<=w2n heap_limit ->evaluate(body,writer)=(Some(panSem.Return rv),fin) ->
forall a,outside_bytes a ptr width ->memory fin a=memory writer a) ->
evaluate(indexed_row_tail width arg body,s)=(Some(panSem.Return rv),t) ->
forall a,cells frame a ->memory t a=memory s a.
Proof.
intros M H High Arg Id Layout Writer Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & slot & z & fin & Args & Look & Call & Tail & ->).
change(extra.OPT_MMAP(eval s)[arg;Const(n2w width);loc "idx"]=Some vs)in Args.
cbn [extra.OPT_MMAP]in Args;rewrite Arg in Args;change(eval s(loc "idx"))with(FLOOKUP(locals s)(strlit "idx"))in Args;rewrite Id in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "lst_upsert_idx")=Some([(strlit "l",One);(strlit "esz",One);(strlit "idx",One)],(function_body guestFn_lst_upsert_idx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(builder_upsert_slot entry z l data hp count cap width frame idx slot M H High eq_refl eq_refl eq_refl Layout Call)
as(ptr & -> & Fit & Fr).
lazymatch type of Tail with evaluate(_,?st)=_=>set(writer:=st)in * end.
assert(Same:forall k,k<>strlit "e" ->FLOOKUP(locals writer)k=FLOOKUP(locals s)k).
{ intros k Ne;unfold writer;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
intros a Owned;destruct(Fr a Owned)as(Away & SameCell).
change(memory fin a=memory s a);rewrite(Writer writer fin ptr (bind_same _ _ _) Same Fit Tail a Away);exact SameCell.
Qed.
Import Q8R QaHi QaGb Qbym.
Theorem concrete_builder_row_frame {F}kind(s t:state 64 F)l data hp count cap frame idx rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->eval s(row_list kind)=Some(ValWord l) ->has_word s(strlit "idx")idx ->row_values kind s ->
builder_list_layout s l data hp count cap (row_width kind) frame ->
evaluate(row_update kind,s)=(Some(panSem.Return rv),t) ->
forall a,cells frame a ->memory t a=memory s a.
Proof.
intros M H High Arg Id V Layout Run.
refine(written_builder_row_frame s t _ _ _ l data hp count cap frame idx rv M H High Arg Id Layout _ Run).
intros writer fin ptr E Same Fit Write;destruct kind.
- destruct V as(payload & V & Ty);apply(store_u256_entry writer fin ptr (strlit "post_balance") payload rv E);try assumption;rewrite Same by discriminate;exact V.
- destruct V as(c & len & C & L);apply(write_code_entry writer fin ptr c len rv E);try assumption;unfold has_word;rewrite Same by discriminate;assumption.
- destruct V as(payload & V & Ty);apply(store_u256_entry writer fin ptr (strlit "new_value") payload rv E);try assumption;rewrite Same by discriminate;exact V.
Qed.
End Qadu.

Module Qafr.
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
Import QN QT QU Qaj QY QaT QaC QaI Qi4 Qa6 Qhz.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qor QDe Qat QQ Qad Qae Qfj Qa8 QlC QZ Qau QaB.
Import QHv QaA.
Import QLI.
Import QLW QaG Qfu.
Import Qo2 Qtj.
Import QKd Qpe Qf1.
Import QyP QaC Qaj QY.
Import Qqs QIU QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qgd QaJ Qbw Qb9 QaD Qfj QZ.
Import QLf QcL.
Import QKJ QJb QMk.

Import Q4X QqN.
Import Qi8 Qtk QNJ Qaa Qqa Qd4 Qah.
Local Opaque guestAst.
Import QtW QJb QIU Qam.
Import Qva QQD.
Import Qll QTk Q1p.
Import Qk8 Qtc.
Import Qabc QTG.
Import Qcw.
Import Q8A QZn.
Import Qadt Q8R Qadu.
Theorem catalog_row_sibling {F}kind(s t:state 64 F)hp segments records zones ad peer k j l idx rv:
account_list_catalog s hp segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->
records ad ->records peer ->(ad<>peer \/k<>j) ->gas_cell s ad(account_list_offset k)=Word l ->row_width kind=account_list_width k ->
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->eval s(row_list kind)=Some(ValWord l) ->has_word s(strlit "idx")idx ->row_values kind s ->
evaluate(row_update kind,s)=(Some(panSem.Return rv),t) ->
resident_account_list t(zones peer j)peer(account_list_offset j)(account_list_width j).
Proof.
intros Cat Bounds A P Dist Slot W M H High Arg Id V Run.
destruct(catalog_sibling_layout s hp segments records zones ad peer k j l Cat Bounds A P Dist Slot)as(data & n & cap & Before & Layout).
rewrite <- W in Layout.
pose proof(concrete_builder_row_frame kind s t l data hp n cap _ idx rv M H High Arg Id V Layout Run)as Keep.
refine(resident_list_reads_frame s t (zones peer j) peer j _ Keep);destruct Cat as [Lists Rows Cover Apart Pairs Limit];exact(Lists peer P j).
Qed.
End Qafr.

Module Qaes.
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
Import QN QT QU Qaj QY QaT QaC QaI Qi4 Qa6 Qhz.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qor QDe Qat QQ Qad Qae Qfj Qa8 QlC QZ Qau QaB.
Import QHv QaA.
Import QLI.
Import QLW QaG Qfu.
Import Qo2 Qtj.
Import QKd Qpe Qf1.
Import QyP QaC Qaj QY.
Import Qqs QIU QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qgd QaJ Qbw Qb9 QaD Qfj QZ.
Import QLf QcL.
Import QKJ QJb QMk.

Import Q4X QqN.
Import Qi8 Qtk QNJ Qaa Qqa Qd4 Qah.
Local Opaque guestAst.
Import QtW QJb QIU Qam.
Import Qva QQD.
Import Qll QTk Q1p.
Import Qk8 Qtc.
Import Qabc QTG.
Import Qcw.
Definition replace_list_zones (zones:list_zones)(ad:word 64) k (updated:word 64->N->Prop):list_zones:=
fun p j=>if decide(p=ad /\j=k) then updated else zones p j.
Theorem catalog_update_list {F}(s t:state 64 F)hp (stop:word 64) segments (more:word 64->N->Prop) records zones ad k (updated:word 64->N->Prop):
account_list_catalog s hp segments records zones ->records ad ->w2n hp<=w2n stop ->
(forall b len,segments b len ->w2n b+len<=w2n hp) ->(forall b len,segments b len ->more b len) ->
(forall b len,updated b len ->zones ad k b len \/(w2n hp<=w2n b /\w2n b+len<=w2n stop /\covers_list_region more b len)) ->
resident_account_list t updated ad(account_list_offset k)(account_list_width k) ->
(forall p j,records p ->(ad<>p \/k<>j) ->resident_account_list t(zones p j)p(account_list_offset j)(account_list_width j)) ->
account_list_catalog t stop more records (replace_list_zones zones ad k updated).
Proof.
intros [Lists Rows Cover Apart Pairs Limit] A Grow Bounds Ext Shape Live Other.
assert(RecLow:forall p,records p ->w2n p+40<=w2n hp)by(intros p R;destruct(Rows p R)as(b & n & B & L & H);specialize(Bounds b n B);lia).
assert(Inc:forall b n,covers_list_region segments b n ->covers_list_region more b n)by(intros b n(q & z & Q & L & H);exists q,z;auto).
assert(Dist:forall (p:word 64)(j:account_list_kind),~(p=ad /\j=k) ->ad<>p \/k<>j)by(intros p j N;destruct(decide(ad=p))as[->|D];[right;intro E;apply N;split;congruence|left;exact D]).
constructor.
- intros p P j;unfold replace_list_zones;destruct(decide _)as[(-> & ->)|N];[exact Live|apply Other;auto].
- intros;apply Inc,Rows;assumption.
- intros p j b n P;unfold replace_list_zones;destruct(decide _)as[(-> & ->)|N];intro S.
+ destruct(Shape b n S)as[Old|(_ & _ & C)];[apply Inc;exact(Cover ad k b n A Old)|exact C].
+ apply Inc;exact(Cover p j b n P S).
- intros p q j b n P Q;unfold replace_list_zones;destruct(decide _)as[(-> & ->)|N];intro S.
+ destruct(Shape b n S)as[Old|(L & H & C)];[exact(Apart p ad k b n P A Old)|left;specialize(RecLow p P);lia].
+ exact(Apart p q j b n P Q S).
- intros p q i j P Q D b n c z;unfold replace_list_zones;destruct(decide(p=ad /\i=k))as[(-> & ->)|N],(decide(q=ad /\j=k))as[(-> & ->)|N'];intros X Y.
+ destruct D;congruence.
+ destruct(Shape b n X)as[B|(L & H & C)];[exact(Pairs ad q k j A Q D b n c z B Y)|right;pose proof(Limit q j c z Q Y);lia].
+ destruct(Shape c z Y)as[B|(L & H & C)];[exact(Pairs p ad i k P A D b n c z X B)|left;pose proof(Limit p i b n P X);lia].
+ exact(Pairs p q i j P Q D b n c z X Y).
- intros p j b n P;unfold replace_list_zones;destruct(decide _)as[(-> & ->)|N];intro S.
+ destruct(Shape b n S)as[B|(_ & H & _)];[pose proof(Limit ad k b n A B);lia|exact H].
+ pose proof(Limit p j b n P S);lia.
Qed.
End Qaes.

Module QaeU.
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
Import QN QT QU Qaj QY QaT QaC QaI Qi4 Qa6 Qhz.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qor QDe Qat QQ Qad Qae Qfj Qa8 QlC QZ Qau QaB.
Import QHv QaA.
Import QLI.
Import QLW QaG Qfu.
Import Qo2 Qtj.
Import QKd Qpe Qf1.
Import QyP QaC Qaj QY.
Import Qqs QIU QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qgd QaJ Qbw Qb9 QaD Qfj QZ.
Import QLf QcL.
Import QKJ QJb QMk.

Import Q4X QqN.
Import Qi8 Qtk QNJ Qaa Qqa Qd4 Qah.
Local Opaque guestAst.
Import QtW QJb QIU Qam.
Import Qva QQD.
Import Qll QTk Q1p.
Import Qk8 Qtc.
Import Qabc QTG.
Import Qcw.
Import Qaes.
Theorem catalog_finish_write {F}(s t:state 64 F)hp (stop:word 64) segments records zones ad k updated:
account_list_catalog s hp segments records zones ->records ad ->w2n hp<=w2n stop ->
(forall b len,segments b len ->w2n b+len<=w2n hp) ->
((updated=zones ad k /\stop=hp) \/(updated=with_builder_region(zones ad k)hp stop /\w2n hp+24<=w2n stop)) ->
resident_account_list t updated ad(account_list_offset k)(account_list_width k) ->
(forall p j,records p ->(ad<>p \/k<>j) ->resident_account_list t(zones p j)p(account_list_offset j)(account_list_width j)) ->
exists more,(more=segments \/(more=with_builder_region segments hp stop /\w2n hp+24<=w2n stop)) /\
account_list_catalog t stop more records (replace_list_zones zones ad k updated).
Proof.
intros Cat A G B [(-> & ->)|(-> & Size)] Live Other.
- exists segments;split;[left;reflexivity|].
eapply catalog_update_list;[exact Cat|exact A|lia|exact B|auto|intros;left;assumption|exact Live|exact Other].
- exists(with_builder_region segments hp stop);split;[right;auto|].
eapply catalog_update_list;[exact Cat|exact A|exact G|exact B|intros;left;assumption| |exact Live|exact Other].
intros b len [S|(-> & ->)];[left;exact S|right;split;[lia|split;[lia|]]].
exists hp,(w2n stop-w2n hp);split;[right;auto|lia].
Qed.
End QaeU.

Module QbKQ.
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
Import QN QT QU Qaj QY QaT QaC QaI Qi4 Qa6 Qhz.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qor QDe Qat QQ Qad Qae Qfj Qa8 QlC QZ Qau QaB.
Import QHv QaA.
Import QLI.
Import QLW QaG Qfu.
Import Qo2 Qtj.
Import QKd Qpe Qf1.
Import QyP QaC Qaj QY.
Import Qqs QIU QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qgd QaJ Qbw Qb9 QaD Qfj QZ.
Import QLf QcL.
Import QKJ QJb QMk.

Import Q4X QqN.
Import Qi8 Qtk QNJ Qaa Qqa Qd4 Qah.
Local Opaque guestAst.
Import QtW QJb QIU Qam.
Import Qva QQD.
Import Qll QTk Q1p.
Import Qk8.
Lemma resident_slot_at_update {F}(s:state 64 F)regions ad off width l hp:
resident_account_list s regions ad off width ->gas_cell s ad off=Word l ->off+8<=40 ->
(forall b len,regions b len ->w2n b+len<=w2n hp) ->
exists d n cap,w2n ad+40<=w2n l /\w2n l+24<=w2n d /\w2n d+cap*width<=w2n hp /\covers_list_region regions l 24 /\covers_list_region regions d(cap*width) /\
builder_list_layout s l d hp n cap width(word_points_to(ad+n2w off)%w(Word l)).
Proof.
intros(l' & d & n & cap & Slot & Words & Count & Cap & Width & Order & Before & Span & Head & Buf) Read FieldOff Regions.
rewrite Read in Slot;injection Slot as <-.
assert(Old:w2n d+cap*width<=w2n hp)by(destruct Buf as(b & len & R & _ & End);specialize(Regions b len R);lia).
set(a:=(ad+n2w off)%w);set(frame:=word_points_to a(Word l)).
assert(A:w2n a=w2n ad+off)by(unfold a;apply frame_slot_offset;pose proof(w2n_lt l);lia).
assert(Layout:builder_list_layout s l d hp n cap width frame).
{ split;[exact Words|split;[exact Count|split;[exact Cap|split;[exact Width|split;[exact Span|]]]]].
intros x Own;change(x=a)in Own;subst x;split;[lia|split;[left;lia|]];intros i J Eq;apply(f_equal w2n)in Eq.
change(w2n a=w2n(l+n2w i)%w)in Eq;assert(Small:i<=16)by(destruct J as[<-|[<-|[<-|[]]]];lia).
rewrite(frame_slot_offset l i)in Eq by(pose proof(w2n_lt d);lia);lia. }
exists d,n,cap;exact(conj Order(conj Before(conj Old(conj Head(conj Buf Layout))))).
Qed.
End QbKQ.

Module QbGf.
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
Import QN QT QU Qaj QY QaT QaC QaI Qi4 Qa6 Qhz.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qor QDe Qat QQ Qad Qae Qfj Qa8 QlC QZ Qau QaB.
Import QHv Qa0.
Import Qah QcM.
Definition growth_copy_names:=Eval vm_compute in call_closure 5000 [] [strlit "memcpy"].
Definition growth_copy_call f:=existsb(fun k=>bool_decide(k=f))growth_copy_names.
Example growth_copy_heap_closed:forallb(Qah.entry_ok (strlit "heap_ptr")growth_copy_call)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem list_growth_frontier {F}(s t:state 64 F)hp count width:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->width*count*2<dimword 64 ->
has_word s(strlit "esz")(n2w width) ->has_word s(strlit "cap")(n2w count) ->
evaluate(list_growth,s)=(None,t) ->
heap_ptr_at t(heap_next hp(n2w(width*count*2))) /\w2n hp+width*count*2<=w2n(heap_next hp(n2w(width*count*2)))<=w2n heap_limit.
Proof.
intros M H High Fit Es Cap Run;cbv[list_growth function_body guestFn_lst_push body]in Run.
lazymatch type of Run with evaluate(DecCall _ _ _ [?e] ?tail,_)=_ =>
assert(A:eval s e=Some(ValWord(n2w(width*count*2))))by(cbn[eval extra.OPT_MMAP];rewrite Es,Cap;change(Some(ValWord((((n2w width:word 64)*n2w count)*n2w 2)%w))=Some(ValWord(n2w(width*count*2))));now rewrite !word_mul_n2w);
destruct(normal_allocate_binding s t _ e tail _ hp M H High A Run)as(b & fin & Mb & Lb & Mem & Ptr & Room & Lim & Tail & Mt & G & _);
unfold heap_ptr_at;rewrite G,(run_keeps_key _ _ growth_copy_heap_closed (tail,b) (proj1 Mb) eq_refl _ _ Tail);rewrite w2n_n2w,N.mod_small in Room by exact Fit;auto end.
Qed.
End QbGf.

Module QI5.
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
Import QN QT QU Qaj QY QaT QaC QaI Qi4 Qa6 Qhz.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qor QDe Qat QQ Qad Qae Qfj Qa8 QlC QZ Qau QaB.
Import QHv QaA.
Import QLI.
Import QbGf Qah.
Theorem pushed_list_frontier {F}(s t:state 64 F)l hp count cap width rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->cap<dimword 64 ->count<=cap ->width*cap*2<dimword 64 ->
has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w width) ->gas_cell s l 8=Word(n2w count) ->gas_cell s l 16=Word(n2w cap) ->
evaluate(function_body guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->
let spare:=count<?cap in let stop:=if spare then hp else heap_next hp(n2w(width*cap*2)) in
heap_ptr_at t stop /\w2n hp+(if spare then 0 else width*cap*2)<=w2n stop<=w2n heap_limit.
Proof.
intros M H Lim Fit Counts Room List Size N Cap Run.
set(n:=n2w count:word 64)in *;set(c:=n2w cap:word 64)in *;set(esz:=n2w width:word 64)in *.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & z & Read & B & ->).
pose proof(list_field_value s _ l 8 _ _ List N Read)as ->.
set(one:=set_var(strlit "n")(ValWord n)s)in *.
assert(L:has_word one(strlit "l")l)by(unfold one,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact List).
destruct(returned_decl _ _ _ _ _ _ _ B)as(v & last & ReadCap & SeqRun & ->).
pose proof(list_field_value one _ l 16 _ _ L Cap ReadCap)as ->.
lazymatch type of SeqRun with evaluate(_,?en)=_=>set(entry:=en)in SeqRun end.
assert(Bind:has_word entry(strlit "l")l /\has_word entry(strlit "n")n /\has_word entry(strlit "cap")c /\has_word entry(strlit "esz")esz).
{ unfold entry,one,has_word;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Bind as(Le & Ne & Ce & Se).
lazymatch type of SeqRun with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q _ _ _ eq_refl SeqRun)as(g & Guard & Tail)end.
assert(Mg:mapped g)by(eapply mapped_preserved;[exact Guard|exact M]).
rewrite evaluate_eqn in Guard;cbn[evaluate_body eval]in Guard;rewrite Ne,Ce in Guard;cbn[ValWord word_cmp]in Guard.
assert(GuardTest:(n<+c)%w=(count<?cap))by(unfold n,c;rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by lia;reflexivity).
rewrite GuardTest in Guard;cbn zeta.
lazymatch type of Tail with evaluate(?p,g)=_=>assert(HeapTail:forall stop,heap_ptr_at g stop ->heap_ptr_at last stop)
by(intros stop P;unfold heap_ptr_at;rewrite(run_keeps_key _ _ growth_copy_heap_closed (p,g) (proj1 Mg) eq_refl _ _ Tail);exact P) end.
destruct(count<?cap)eqn:Spare;cbn iota in Guard.
- change(evaluate(Skip,entry)=(None,g))in Guard;rewrite evaluate_eqn in Guard;injection Guard as <-.
split;[apply HeapTail;exact H|lia].
- apply N.ltb_ge in Spare;assert(count=cap)by lia;subst count.
destruct(list_growth_frontier entry g hp cap width M H Lim Room Se Ce Guard)as(P & Span);split;[apply HeapTail;exact P|exact Span].
Qed.
End QI5.

Module QbVf.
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
Import QN QT QU Qcy Qfj QZ QaI QaT QaA Qau QaC QmB Qa8 QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QZd Qcs QfG Qa0.
Import QXn QaM Qac QkD Qd0.
Import Qo2 Q4W Qaj QY Qi4 Qor QaG Qfu QQ Qae Qbx Qaa Qad QaC Qat.
Import Qcjt QbBX.
Import QI5 QbGf Qah.
Definition pushed_end (hp:word 64)(count cap width:N):=if count<?cap then hp else heap_next hp(n2w(width*cap*2)).
Theorem appended_index_frontier {F}(s t:state 64 F)l data hp count cap width frame rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w width) ->
builder_list_layout s l data hp count cap width frame ->evaluate(upsert_append,s)=(Some(panSem.Return rv),t) ->
heap_ptr_at t(pushed_end hp count cap width) /\w2n hp+(if count<?cap then 0 else width*cap*2)<=w2n(pushed_end hp count cap width)<=w2n heap_limit.
Proof.
intros M H High L W ((D & Nn & K) & Count & Cap & Width & Span & Apart) E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs & body & ls & rt & slot & z & last & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP loc eval]in Args;rewrite L,W in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(function_body guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Fit:cap<dimword 64 /\width*cap*2<dimword 64)by(change(w2n heap_limit)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;nia).
destruct(pushed_list_frontier entry z l hp count cap width slot M H High (proj1 Fit) Count (proj2 Fit) eq_refl eq_refl Nn K Call)as(Ptr & Room).
split;[|exact Room];change(heap_ptr_at last(pushed_end hp count cap width)).
lazymatch type of Tail with evaluate(?p,?en)=_=>unfold heap_ptr_at;rewrite(run_keeps_key _ _ growth_copy_heap_closed (p,en) (proj1(mapped_preserved _ _ _ _ Call M)) eq_refl _ _ Tail);exact Ptr end.
Qed.
End QbVf.

Module Qafd.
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
Import QN QT QU Qcy Qfj QZ QaI QaT QaA Qau QaC QmB Qa8 QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QZd Qcs QfG Qa0.
Import QXn QaM Qac QkD Qd0.
Import Qo2 Q4W Qaj QY Qi4 Qor QaG Qfu QQ Qae Qbx Qaa Qad QaC Qat.
Import QbBX QmB.
Import QcNN.
Import QbVf.
Theorem upsert_storage_extent {F}(s t:state 64 F)l data hp count cap width frame idx rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w width) ->has_word s(strlit "idx")idx ->
w2n l+24<=w2n data ->w2n data+cap*width<=w2n hp ->builder_list_layout s l data hp count cap width frame ->
evaluate(function_body guestFn_lst_upsert_idx,s)=(Some(panSem.Return rv),t) ->
exists stop base used slots,heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\w2n l+24<=w2n base /\w2n base+slots*width<=w2n stop /\
((base=data /\slots=cap /\stop=hp) \/(base=hp /\slots=cap*2 /\stop=heap_next hp(n2w(width*cap*2)))) /\
(used=count \/used=count+1) /\builder_list_layout t l base stop used slots width frame.
Proof.
intros M H High L W Id BelowL OldSpan Layout Run;pose proof Layout as((D & Nn & K) & Count & Cap & Width & Span & Apart).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & u & Read & Tail & ->).
pose proof(list_field_value s _ l 8 _ _ L Nn Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(p & v & ReadP & Rest & ->).
assert(L1:has_word(set_var(strlit "n")(ValWord(n2w count))s)(strlit "l")l)by(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(list_field_value _ _ l 0 _ _ L1 D ReadP)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(i & z & ReadI & Final & ->);injection ReadI as <-.
lazymatch type of Final with evaluate(_,?st)=_=>set(start:=st)in * end.
change(evaluate(Seq upsert_search upsert_append,start)=(Some(panSem.Return rv),z))in Final.
assert(At:has_word start(strlit "p")data /\has_word start(strlit "i")(n2w 0) /\has_word start(strlit "n")(n2w count) /\has_word start(strlit "esz")(n2w width) /\has_word start(strlit "l")l /\has_word start(strlit "idx")idx).
{ unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct At as(P & J & N & Sz & Ll & Ix).
rewrite evaluate_eqn in Final;cbn [evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(upsert_search,start))as[[res|]q]eqn:R in Final.
- injection Final as -> ->.
pose proof(pure_frame upsert_search eq_refl start z _ (proj1 M) R)as Fr.
exists hp,data,count,cap;split;[change(heap_ptr_at(state_frame z)hp);rewrite Fr;exact H|split;[lia|split;[exact BelowL|split;[exact OldSpan|split;[left;auto|split;[now left|]]]]]].
change(builder_list_layout(state_frame z)l data hp count cap width frame);rewrite Fr;exact Layout.
- pose proof(pure_frame upsert_search eq_refl start q _ (proj1 M) R)as Fr.
assert(Mem:memory q=memory s)by exact(f_equal (@memory 64 F) Fr).
assert(G:globals q=globals s)by exact(f_equal (@globals 64 F) Fr).
assert(Lq:has_word q(strlit "l")l)by(unfold has_word;rewrite(framed_sound(strlit "l")upsert_search eq_refl _ _ _ R Logic.I);exact Ll).
assert(Wq:has_word q(strlit "esz")(n2w width))by(unfold has_word;rewrite(framed_sound(strlit "esz")upsert_search eq_refl _ _ _ R Logic.I);exact Sz).
assert(Iq:has_word q(strlit "idx")idx)by(unfold has_word;rewrite(framed_sound(strlit "idx")upsert_search eq_refl _ _ _ R Logic.I);exact Ix).
assert(Hq:heap_ptr_at q hp)by(unfold heap_ptr_at;rewrite G;exact H).
assert(Aq:builder_list_layout q l data hp count cap width frame)by(unfold builder_list_layout,vector_words,gas_cell;rewrite Mem;exact Layout).
pose proof(mapped_preserved _ _ _ _ R M)as Mq.
destruct(appended_index_layout q z l data hp count cap width frame idx rv Mq Hq High Lq Wq Iq BelowL ltac:(nia) Aq Final)as(_ & Below & Post).
destruct(appended_index_frontier q z l data hp count cap width frame rv Mq Hq High Lq Wq Aq Final)as(Ptr & Room).
unfold pushed_end in *;destruct(count<?cap).
+ exists hp,data,(count+1),cap;split;[exact Ptr|split;[lia|split;[exact Below|split;[exact OldSpan|split;[left;auto|split;[now right|exact(Post hp(N.le_refl _))]]]]]].
+ exists(heap_next hp(n2w(width*cap*2))),hp,(count+1),(cap*2);split;[exact Ptr|split;[nia|split;[exact Below|split;[nia|split;[right;auto|split;[now right|apply Post;nia]]]]]].
Qed.
End Qafd.

Module QddP.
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
Import QN QT QU Qaj QY QaT QaC QaI Qi4 Qa6 Qhz.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qor QDe Qat QQ Qad Qae Qfj Qa8 QlC QZ Qau QaB.
Import QHv QaA.
Import QLI.
Import QLW QaG Qfu.
Import Qo2 Qtj.
Import QKd Qpe Qf1.
Import QyP QaC Qaj QY.
Import Qqs QIU QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qgd QaJ Qbw Qb9 QaD Qfj QZ.
Import QLf QcL.
Import QKJ QJb QMk.

Import Q4X QqN.
Import Qi8 Qtk QNJ Qaa Qqa Qd4 Qah.
Local Opaque guestAst.
Import QtW QJb QIU Qam.
Import Qva QQD.
Import Qll QTk Q1p.
Import Qk8 QbKQ Qadc Qafd QVC.
Theorem resident_list_upsert {F}(s t:state 64 F)regions ad off width l hp idx rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w width) ->has_word s(strlit "idx")idx ->
resident_account_list s regions ad off width ->gas_cell s ad off=Word l ->off+8<=40 ->
(forall b len,regions b len ->w2n b+len<=w2n hp) ->
evaluate(function_body guestFn_lst_upsert_idx,s)=(Some(panSem.Return rv),t) ->
exists ptr stop more,rv=ValWord ptr /\w2n l+24<=w2n ptr /\w2n ptr+width<=w2n heap_limit /\gas_cell t ad off=Word l /\heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\
((more=regions /\stop=hp) \/(more=with_builder_region regions hp stop /\w2n hp+2*width<=w2n stop)) /\
(forall b len,more b len ->w2n b+len<=w2n stop) /\resident_account_list t more ad off width.
Proof.
intros M H High L W I Resident Read FieldOff Regions Run.
destruct(resident_slot_at_update s regions ad off width l hp Resident Read FieldOff Regions)as(d & n & cap & Order & Before & Old & Head & Buf & Layout).
set(a:=(ad+n2w off)%w)in *;set(frame:=word_points_to a(Word l))in *.
destruct(builder_upsert_slot s t l d hp n cap width frame idx rv M H High L W I Layout Run)as(ptr & Rv & End & Keep).
assert(Value:gas_cell t ad off=Word l)by(change(memory t a=Word l);rewrite(proj2(Keep a eq_refl));exact Read).
destruct(builder_upsert_layout s t l d hp n cap width frame idx rv M H High L W I Before ltac:(pose proof(proj1(proj2 Layout));nia) Layout Run)
as(p & base0 & used0 & cap0 & Rv' & Lower & Start & _);rewrite Rv in Rv';injection Rv' as <-.
assert(Above:w2n l+24<=w2n ptr)by lia.
destruct(upsert_storage_extent s t l d hp n cap width frame idx rv M H High L W I Before Old Layout Run)
as(stop & base & used & slots & Ptr & Grow & Below & Fit & Shape & Change & Layout').
destruct Layout' as(Words' & Count' & Cap' & Width' & Span' & _).
destruct Shape as[(-> & -> & ->)|(-> & -> & Size)].
- exists ptr,hp,regions;split;[exact Rv|split;[exact Above|split;[exact End|split;[exact Value|]]]];split;[exact Ptr|split;[exact Grow|split;[left;auto|split;[exact Regions|]]]].
exists l,d,used,cap;auto 12.
- exists ptr,stop,(with_builder_region regions hp stop);split;[exact Rv|split;[exact Above|split;[exact End|split;[exact Value|]]]];split;[exact Ptr|split;[exact Grow|split;[right;split;[reflexivity|pose proof(proj1(proj2(proj2 Layout)));nia]|split]]].
+ intros b len [R|(-> & ->)];[specialize(Regions b len R)|];lia.
+ exists l,hp,used,(cap*2);split;[exact Value|split;[exact Words'|split;[exact Count'|split;[exact Cap'|split;[exact Width'|split;[exact Order|split;[exact Below|split;[exact Span'|split]]]]]]]].
* destruct Head as(b & len & R & Low & HeadEnd);exists b,len;split;[left;exact R|auto].
* exists hp,(w2n stop-w2n hp);split;[right;auto|lia].
Qed.
End QddP.

Module Qafs.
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
Import QN QT QU Qcy Qfj QZ QaI QaT QaA Qau QaC QmB Qa8 QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QZd Qcs QfG Qa0.
Import QXn QaM Qac QkD Qd0.
Import Qo2 Q4W Qaj QY Qi4 Qor QaG Qfu QQ Qae Qbx Qaa Qad QaC Qat.
Import Qba QVC Qeu Qao QJ Qaf.
Import Qadc QaGb QaHi.
Import Q8R Qb1B Qk8 QddP Qah QbGf Qva Qbym.
Theorem written_resident_account_row {F}kind(s t:state 64 F)regions ad off l hp idx rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->eval s(row_list kind)=Some(ValWord l) ->has_word s(strlit "idx")idx ->row_values kind s ->
resident_account_list s regions ad off(row_width kind) ->gas_cell s ad off=Word l ->off+8<=40 ->
(forall b len,regions b len ->w2n b+len<=w2n hp) ->
evaluate(row_update kind,s)=(Some(panSem.Return rv),t) ->
exists stop more,heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\((more=regions /\stop=hp) \/(more=with_builder_region regions hp stop /\w2n hp+24<=w2n stop)) /\
(forall b len,more b len ->w2n b+len<=w2n stop) /\gas_cell t ad off=Word l /\resident_account_list t more ad off(row_width kind).
Proof.
intros M H High Arg Id V Resident Cell Off Regions Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & slot & z & fin & Args & Look & Call & Tail & ->).
change(extra.OPT_MMAP(eval s)[row_list kind;Const(n2w(row_width kind));loc "idx"]=Some vs)in Args.
cbn [extra.OPT_MMAP]in Args;rewrite Arg in Args;change(eval s(loc "idx"))with(FLOOKUP(locals s)(strlit "idx"))in Args;rewrite Id in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "lst_upsert_idx")=Some([(strlit "l",One);(strlit "esz",One);(strlit "idx",One)],(function_body guestFn_lst_upsert_idx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(resident_list_upsert entry z regions ad off (row_width kind) l hp idx slot M H High eq_refl eq_refl eq_refl Resident Cell Off Regions Call)
as(ptr & stop & more & -> & Lower & Fit & Field & Ptr & Grow & Shape & Bounded & Live).
lazymatch type of Tail with evaluate(_,?st)=_=>set(writer:=st)in * end.
assert(Same:forall k,k<>strlit "e" ->FLOOKUP(locals writer)k=FLOOKUP(locals s)k).
{ intros k Ne;unfold writer;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Keep:forall a,outside_bytes a ptr(row_width kind) ->memory fin a=memory writer a).
{ destruct kind.
- destruct V as(payload & V & Ty);apply(store_u256_entry writer fin ptr (strlit "post_balance") payload rv (bind_same _ _ _));try assumption;rewrite Same by discriminate;exact V.
- destruct V as(c & len & C & L);apply(write_code_entry writer fin ptr c len rv (bind_same _ _ _));try assumption;unfold has_word;rewrite Same by discriminate;assumption.
- destruct V as(payload & V & Ty);apply(store_u256_entry writer fin ptr (strlit "new_value") payload rv (bind_same _ _ _));try assumption;rewrite Same by discriminate;exact V. }
assert(Key:keeps_key(strlit "heap_ptr")growth_copy_call(row_fields kind)=true)by(destruct kind;reflexivity).
assert(P:heap_ptr_at fin stop)by(unfold heap_ptr_at;rewrite(run_keeps_key _ _ growth_copy_heap_closed (_,writer) (proj1(mapped_preserved _ _ _ _ Call M)) Key _ _ Tail);exact Ptr).
destruct Live as(l' & d & n & cap & Slot & Words & Used & Cap & Width & Order & Before & Span & Head & Buf);rewrite Field in Slot;injection Slot as <-.
assert(Ct:gas_cell fin ad off=Word l).
{ unfold gas_cell;rewrite Keep;[exact Field|left;rewrite frame_slot_offset by(pose proof(w2n_lt l);lia);lia]. }
assert(Header:forall i,i<=16 ->gas_cell fin l i=gas_cell z l i).
{ intros i Bound;unfold gas_cell;rewrite Keep;[reflexivity|left;rewrite frame_slot_offset by(pose proof(w2n_lt d);lia);lia]. }
exists stop,more;split;[exact P|split;[exact Grow|split;[destruct Shape as[S|(S & G)];[left;exact S|right;split;[exact S|destruct kind;cbn in G;lia]]|split;[exact Bounded|split;[exact Ct|]]]]].
exists l,d,n,cap;split;[exact Ct|split;[change(vector_words fin l d n cap);unfold vector_words;rewrite !Header by lia;exact Words|]].
exact(conj Used(conj Cap(conj Width(conj Order(conj Before(conj Span(conj Head Buf))))))).
Qed.
End Qafs.

Module QcNP.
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
Import QN QT QU Qaj QY QaT QaC QaI Qi4 Qa6 Qhz.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qor QDe Qat QQ Qad Qae Qfj Qa8 QlC QZ Qau QaB.
Import QHv QaA.
Import QLI.
Import QLW QaG Qfu.
Import Qo2 Qtj.
Import QKd Qpe Qf1.
Import QyP QaC Qaj QY.
Import Qqs QIU QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qgd QaJ Qbw Qb9 QaD Qfj QZ.
Import QLf QcL.
Import QKJ QJb QMk.

Import Q4X QqN.
Import Qi8 Qtk QNJ Qaa Qqa Qd4 Qah.
Local Opaque guestAst.
Import QtW QJb QIU Qam.
Import Qva QQD.
Import Qll QTk Q1p.
Import Qk8 Qtc.
Import Qabc QTG.
Import Qcw.
Import Q8A QZn.
Import Qadt Q8R Qadu.
Import QXn.
Theorem catalog_remove_sibling {F}(s t:state 64 F)hp segments records zones ad peer k j l rv:
account_list_catalog s hp segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->
records ad ->records peer ->(ad<>peer \/k<>j) ->gas_cell s ad(account_list_offset k)=Word l ->
code s=guest_table ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w(account_list_width k)) ->
evaluate(function_body guestFn_bal_list_remove_idx,s)=(Some(panSem.Return rv),t) ->
resident_account_list t(zones peer j)peer(account_list_offset j)(account_list_width j).
Proof.
intros Cat Bounds A P Dist Slot C L W Run.
destruct(catalog_sibling_layout s hp segments records zones ad peer k j l Cat Bounds A P Dist Slot)as(d & n & cap & Before & (D & Nn & K) & Used & Cap & Width & Span & Apart).
refine(resident_list_reads_frame s t (zones peer j) peer j _ _).
- destruct Cat as[Lists Rows Cover SeparatedRanges Pairs Limit];exact(Lists peer P j).
- intros a Read;destruct(Apart a Read)as(_ & Away & Different).
assert(Small:account_list_width k+32<dimword 64 /\w2n d+n*account_list_width k<=dimword 64)by(change(w2n heap_limit)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;nia).
apply(builder_remove_list_frame s t l d n (account_list_width k) rv C L W D Nn Width (proj1 Small)(proj2 Small) Run a (Different 8 ltac:(cbn;auto))).
destruct Away;[left;assumption|right;nia].
Qed.
End QcNP.

Module QddQ.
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
Import QN QT QU Qcy Qfj QZ QaI QaT QaA Qau QaC QmB Qa8 QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QZd Qcs QfG Qa0.
Import QY Qaj QXn.
Theorem remove_match_count {F}(s t:state 64 F) l data i n width ret:
code s=guest_table ->has_word s(strlit "l")l ->has_word s(strlit "p")data ->has_word s(strlit "i")(n2w i) ->
has_word s(strlit "n")(n2w n) ->has_word s(strlit "esz")(n2w width) ->
i<n ->0<width ->width+32<dimword 64 ->w2n data+n*width<=dimword 64 ->
evaluate(remove_match,s)=(Some(panSem.Return ret),t) ->
gas_cell t l 8=panSem.Word(n2w(n-1)).
Proof.
intros C L P I Nn W Less Pos Small Fit E.
destruct(returning_sequence shuffle_last _ s t ret eq_refl E)as(u & Move & Tail).
destruct(shuffle_last_frame s u data i n width C P I W Less Pos Small Fit Move)as(Loc & Frame).
destruct(returning_sequence shorten_list _ u t ret eq_refl Tail)as(z & Store & Exit).
pose proof(return_state _ _ _ _ Exit)as ->.
assert(A:eval u(Op Add[loc "l";Const(n2w 8)])=Some(ValWord(l+n2w 8)%w)).
{ cbn [eval extra.OPT_MMAP loc];rewrite Loc,L;reflexivity. }
assert(V:eval u remove_last=Some(ValWord(n2w n-n2w 1)%w)).
{ unfold remove_last;cbn [eval extra.OPT_MMAP loc];rewrite Loc,Nn;reflexivity. }
destruct(stored_word u z _ _ _ _ A V Store)as(_ & Updated & _).
rewrite <-n2w_sub in Updated by lia;exact Updated.
Qed.
Theorem remove_loop_count {F}(l data:word 64)n width:
0<width ->width+32<dimword 64 ->w2n data+n*width<=dimword 64 ->
forall i(s t:state 64 F)r,i<=n ->code s=guest_table ->has_word s(strlit "l")l ->has_word s(strlit "p")data ->
has_word s(strlit "i")(n2w i) ->has_word s(strlit "n")(n2w n) ->has_word s(strlit "esz")(n2w width) ->
evaluate(While remove_guard remove_step,s)=(r,t) ->(r=None \/ exists rv,r=Some(panSem.Return rv)) ->gas_cell t l 8=match r with None=>gas_cell s l 8|_=>panSem.Word(n2w(n-1))end.
Proof.
intros Pos Small Fit i s;remember(clock s)as fuel;revert i s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros i s -> t r Le C L P Id Nn W E G.
rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s remove_guard)as[[[test]| | ]|]eqn:Guard in E;try solve[injection E as <- <-;destruct G as[H|[rv H]];discriminate H].
destruct(negb _)eqn:On in E;[|injection E as <- <-;reflexivity].
assert(Lt:i<n).
{ destruct(N.eq_dec i n)as[->|Ne];[|lia];cbn [remove_guard loc eval]in Guard;rewrite Id,Nn in Guard.
cbn [ValWord word_cmp]in Guard;rewrite word_lt_Zs,Z.ltb_irrefl in Guard;injection Guard as <-;discriminate On. }
destruct(clock s=?0)eqn:Tick in E;[injection E as <- <-;destruct G as[H|[rv H]];discriminate H|apply N.eqb_neq in Tick].
destruct(evaluate(remove_step,dec_clock s))as[[res|]u]eqn:Row in E;
pose proof(remove_step_cases (dec_clock s)u i _ Id Row)as Case.
- destruct res;try contradiction;try solve[injection E as <- <-;destruct G as[H|[rv H]];discriminate H].
injection E as <- <-;exact(remove_match_count (dec_clock s)u l data i n width _ C L P Id Nn W Lt Pos Small Fit Case).
- pose proof(evaluate_clock _ _ _ _ Row)as Less;change(clock u<=clock s-1)in Less.
change(u=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock s)) in Case.
specialize(IH (clock u) ltac:(lia) (i+1) u eq_refl t r ltac:(lia));rewrite Case in IH,E;apply(IH C);try exact E;try exact G;
unfold has_word in *;cbn [set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;try reflexivity;assumption.
Qed.
End QddQ.

Module QaeV.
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
Import QN QT QU Qcy Qfj QZ QaI QaT QaA Qau QaC QmB Qa8 QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QZd Qcs QfG Qa0.
Import Qae Qad QY Qaj QXn QddQ Qo2 Qfu QaG Qat.
Theorem builder_remove_occupancy {F}(s t:state 64 F)l data n width ret:
code s=guest_table ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w width) ->
gas_cell s l 0=panSem.Word data ->gas_cell s l 8=panSem.Word(n2w n) ->
0<width ->width+32<dimword 64 ->w2n data+n*width<=dimword 64 ->
evaluate(function_body guestFn_bal_list_remove_idx,s)=(Some(panSem.Return ret),t) ->
gas_cell t l 8=panSem.Word(n2w n) \/gas_cell t l 8=panSem.Word(n2w(n-1)).
Proof.
intros C L W D Nn Pos Small Fit E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(count & u & Read & Tail & ->).
pose proof(returning_list_field s l 8 (n2w n) count L Nn Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(p & v & ReadP & Rest & ->).
assert(L1:has_word(set_var(strlit "n")(ValWord(n2w n))s)(strlit "l")l)by(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(returning_list_field _ l 0 data p L1 D ReadP)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(i & z & ReadI & Final & ->);injection ReadI as <-.
lazymatch type of Final with evaluate(_,?st)=_=>set(start:=st)in * end.
change(evaluate(Seq(While remove_guard remove_step)(panLang.Return(Const(n2w 0))),start)=(Some(panSem.Return ret),z))in Final.
assert(H:forall u r,evaluate(While remove_guard remove_step,start)=(r,u) ->(r=None \/exists v,r=Some(panSem.Return v)) ->gas_cell u l 8=match r with None=>gas_cell s l 8|_=>panSem.Word(n2w(n-1))end).
{ intros q r Run Flow;apply(remove_loop_count l data n width Pos Small Fit 0 start q r ltac:(lia) C);try assumption;
unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;try reflexivity;assumption. }
rewrite evaluate_eqn in Final;cbn [evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(While remove_guard remove_step,start))as[[res|]q]eqn:R in Final.
- injection Final as -> ->;right;apply(H z _ R);right;eauto.
- pose proof(return_state _ _ _ _ Final)as ->;left;change(gas_cell q l 8=panSem.Word(n2w n));rewrite(H q _ R (or_introl eq_refl));exact Nn.
Qed.
Theorem removed_builder_layout {F}(s t:state 64 F)l data hp count cap width frame rv:
code s=guest_table ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w width) ->
w2n l+24<=w2n data ->builder_list_layout s l data hp count cap width frame ->
evaluate(function_body guestFn_bal_list_remove_idx,s)=(Some(panSem.Return rv),t) ->
exists used,(used=count \/used=count-1) /\builder_list_layout t l data hp used cap width frame.
Proof.
intros C L W Below ((D & Nn & K) & Size & Cap & Width & Span & Apart) Run.
assert(Small:width+32<dimword 64 /\w2n data+count*width<=dimword 64).
{ change(w2n heap_limit)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;nia. }
pose proof(builder_remove_list_frame s t l data count width rv C L W D Nn Width (proj1 Small)(proj2 Small) Run)as Keep.
assert(Header:forall off,off=0 \/off=16 ->gas_cell t l off=gas_cell s l off).
{ intros off [->| ->];unfold gas_cell;apply Keep;try(intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate);left;rewrite frame_slot_offset by(pose proof(w2n_lt data);lia);lia. }
destruct(builder_remove_occupancy s t l data count width rv C L W D Nn Width (proj1 Small)(proj2 Small) Run)as[H|H];
[exists count|exists(count-1)];split;try solve[auto];split.
all:try(unfold vector_words;rewrite(Header 0 (or_introl eq_refl)),(Header 16 (or_intror eq_refl));exact(conj D(conj H K))).
all:split;[lia|exact(conj Cap(conj Width(conj Span Apart)))].
Qed.
End QaeV.

Module Qcju.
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
Import QN QT QU Qaj QY QaT QaC QaI Qi4 Qa6 Qhz.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qor QDe Qat QQ Qad Qae Qfj Qa8 QlC QZ Qau QaB.
Import QHv QaA.
Import QLI.
Import QLW QaG Qfu.
Import Qo2 Qtj.
Import QKd Qpe Qf1.
Import QyP QaC Qaj QY.
Import Qqs QIU QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qgd QaJ Qbw Qb9 QaD Qfj QZ.
Import QLf QcL.
Import QKJ QJb QMk.

Import Q4X QqN.
Import Qi8 Qtk QNJ Qaa Qqa Qd4 Qah.
Local Opaque guestAst.
Import QtW QJb QIU Qam.
Import Qva QQD.
Import Qll QTk Q1p.
Import Qk8.
Import QbKQ QaeV QXn.
Theorem resident_list_remove {F}(s t:state 64 F)regions ad off width l(hp:word 64) rv:
code s=guest_table ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w width) ->
resident_account_list s regions ad off width ->gas_cell s ad off=Word l ->off+8<=40 ->
(forall b len,regions b len ->w2n b+len<=w2n hp) ->
evaluate(function_body guestFn_bal_list_remove_idx,s)=(Some(panSem.Return rv),t) ->
resident_account_list t regions ad off width.
Proof.
intros C L W Resident Read Off Regions Run.
destruct(resident_slot_at_update s regions ad off width l hp Resident Read Off Regions)as(d & n & cap & Order & Before & Old & Head & Buf & Layout).
set(a:=(ad+n2w off)%w)in *;set(frame:=word_points_to a(Word l))in *.
destruct(removed_builder_layout s t l d hp n cap width frame rv C L W Before Layout Run)as(used & Count & (Words & Size & Cap & Width & Span & _)).
destruct Layout as((D & Nn & K) & Used & _ & _ & _ & Apart).
destruct(Apart a eq_refl)as(_ & Away & Different).
assert(Small:width+32<dimword 64 /\w2n d+n*width<=dimword 64)by(change(w2n heap_limit)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;nia).
pose proof(builder_remove_list_frame s t l d n width rv C L W D Nn Width (proj1 Small)(proj2 Small) Run a (Different 8 ltac:(cbn;auto)) ltac:(destruct Away;[left;assumption|right;nia]))as Keep.
exists l,d,used,cap;split;[change(memory t a=Word l);rewrite Keep;exact Read|exact(conj Words(conj Size(conj Cap(conj Width(conj Order(conj Before(conj Span(conj Head Buf))))))))].
Qed.
End Qcju.

Module QafG.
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
Import QN QT QU Qaj QY QaT QaC QaI Qi4 Qa6 Qhz.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qor QDe Qat QQ Qad Qae Qfj Qa8 QlC QZ Qau QaB.
Import QHv QaA.
Import QLI.
Import QLW QaG Qfu.
Import Qo2 Qtj.
Import QKd Qpe Qf1.
Import QyP QaC Qaj QY.
Import Qqs QIU QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qgd QaJ Qbw Qb9 QaD Qfj QZ.
Import QLf QcL.
Import QKJ QJb QMk.

Import Q4X QqN.
Import Qi8 Qtk QNJ Qaa Qqa Qd4 Qah.
Local Opaque guestAst.
Import QtW QJb QIU Qam.
Import Qva QQD.
Import Qll QTk Q1p.
Import Qk8 Qtc.
Import Qabc QTG.
Import Qcw.
Import Q8A QZn.
Import Qadt Q8R Qadu.
Import QcNP Qcju.
Theorem catalog_remove_update {F}(s t:state 64 F)hp segments records zones ad k l rv:
account_list_catalog s hp segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->
records ad ->gas_cell s ad(account_list_offset k)=Word l ->
code s=guest_table ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w(account_list_width k)) ->
evaluate(function_body guestFn_bal_list_remove_idx,s)=(Some(panSem.Return rv),t) ->
account_list_catalog t hp segments records zones.
Proof.
intros Cat B A Slot C L W Run;pose proof Cat as [Lists Rows Cover Apart Pairs Limit];constructor;try assumption.
intros peer P j;destruct(decide(ad=peer))as[<-|D],(decide(k=j))as[<-|J].
- apply(resident_list_remove s t (zones ad k) ad (account_list_offset k)(account_list_width k) l hp rv C L W (Lists ad A k) Slot ltac:(destruct k;cbn;lia)(fun b len Own=>Limit ad k b len A Own) Run).
- exact(catalog_remove_sibling s t hp segments records zones ad ad k j l rv Cat B A P (or_intror J) Slot C L W Run).
- exact(catalog_remove_sibling s t hp segments records zones ad peer k k l rv Cat B A P (or_introl D) Slot C L W Run).
- exact(catalog_remove_sibling s t hp segments records zones ad peer k j l rv Cat B A P (or_introl D) Slot C L W Run).
Qed.
End QafG.

Module Qapp.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfZ QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjc Qbz Qf1 Qai QbN QG.

Import Qgd QfE QbY.
Import Qaa QjC Qj9 Qka QhF QcO Qcf QcE QcS Qad.
Import QjE Qg4 Qib Qac.
Import QcF Qfq QhO QaN.
Import Qg3 Qe7 QeN.
Import alignment.
Import Qkb Qg2 QdS.
Import QjQ.
Import Qkg Qeb Qgh.

Import QiK QjN.

Import Qkh Qki.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QjS Qei Qam Qe4.
Import QcQ Qdt QaD QbG.
Import QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM QY.
Import Qg5 Qb9 Qll QmO QkP Qj1.
Import Qva Qi8 QtW QaJ Qo2.
Definition outside_directory_segments (segments:word 64->N->Prop) (hp x:word 64):=
w2n x+8<=w2n hp /\forall b len,segments b len ->Qo2.outside_bytes x b len.
Theorem constant_directory_frame {F}(s t:state 64 F) heap stop tab size stride lanes segments more (records:word 64->Prop):
builder_index s heap tab size stride segments (fun _ p=>records p) ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->stride=8*lanes ->table_key_width size ->
(more=segments \/more=with_builder_region segments heap stop) ->
(forall x,outside_directory_segments segments heap x ->memory t x=memory s x) ->
builder_index t stop tab size stride more (fun _ p=>records p).
Proof.
intros In Grows Dom Endian Step Width Shape Same.
assert(Cell:forall ks ns ord pos cap,insertion_table_layout s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n heap ->
separated_segments segments tab stride ks ns ord cap ->forall b len a,table_segment tab ks ns ord cap stride b len ->contained_word b len a ->memory t a=memory s a).
{ intros ks ns ord pos cap Layout End Sep b len a Seg C;apply Same;split.
- pose proof(Qva.table_segments_fit s _ _ _ _ _ _ _ _ heap Layout End b len Seg);unfold contained_word in C;lia.
- intros q n Q;destruct(Sep q n Q)as(T & K & Nn & O);destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold contained_word in C;unfold Qo2.outside_bytes;[destruct T|destruct K|destruct Nn|destruct O];first [left;lia|right;lia]. }
assert(Widen:forall ks ns ord pos cap,insertion_table_layout s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n heap ->
separated_segments segments tab stride ks ns ord cap ->separated_segments more tab stride ks ns ord cap).
{ intros ks ns ord pos cap Layout End Sep;destruct Shape as[->| ->];[exact Sep|];intros b len [Old|(-> & ->)];[exact(Sep b len Old)|].
destruct Layout as((LowN & NR & OR) & LowK & KR & _);unfold table_outside_segment;repeat split;right;lia. }
assert(Move:forall v,framed_builder_value s segments (fun _ p=>records p) v ->framed_builder_value t more (fun _ p=>records p) v).
{ intros v Owned future Next;apply(Owned s);intros b len a Old InCell;reflexivity. }
destruct In as[Empty|(Pop & Rows)].
- left;apply(empty_header_transport s t heap stop tab size stride more);[|exact Grows|exact Dom|].
destruct Empty as(ks & ns & ord & half & Layout & Head & Root & Min & Ak & An & Ao & End & Sep).
exists ks,ns,ord,half;split;[exact Layout|split;[exact Head|split;[exact Root|split;[exact Min|]]]].
split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|exact(Widen _ _ _ _ _ Layout End Sep)]]]].
intros off O;destruct Empty as(ks & ns & ord & half & Layout & Head & Root & Min & Ak & An & Ao & End & Sep).
unfold gas_cell;apply(Cell ks ns ord _ _ Layout End Sep tab 88 _ (or_introl(conj eq_refl eq_refl)));unfold contained_word;destruct Layout as((Nf & Nr & _) & Kf & Kr & _);rewrite frame_slot_offset by(pose proof(w2n_lt ns);lia);lia.
- right.
destruct Pop as(ks & ns & ord & half & pos & next & Sep & Ready & Nx & Twice & Min & Ak & An & Ao & End).
pose proof Ready as((Layout & H) & _).
pose proof Layout as((Floor & NR & OR) & _ & _ & _ & _ & _ & _ & _ & Nodes & _).
assert(Ready2:ready_routed_table t tab ks ns ord size stride (2*half) pos next).
{ apply(frame_routed_table s t tab ks ns ord size stride lanes (2*half) pos next Ready ltac:(lia) Ak Step Width Dom Endian).
exact(Cell ks ns ord pos (2*half) Layout End Sep). }
split.
+ exists ks,ns,ord,half,pos,next;split;[exact(Widen _ _ _ _ _ Layout End Sep)|split;[exact Ready2|]];repeat split;try assumption;lia.
+ pose proof Ready2 as(((_ & _ & _ & _ & _ & _ & _ & _ & N2 & _) & H2) & _).
exists ns,next;split;[exact N2|split;[apply H2;right;left;reflexivity|]].
pose proof(owned_table_records s tab ns next _ _ Nodes (H 64 next (or_intror(or_introl eq_refl))) Rows) as Records.
intros i v I Tag Val;apply Move.
assert(C:forall k,k<=24 ->memory t(node_field_word ns i(n2w k))=memory s(node_field_word ns i(n2w k))).
{ intros k B;assert(O:w2n(n2w k:word 64)=k) by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(k<18446744073709551616);lia]).
apply(Cell ks ns ord pos (2*half) Layout End Sep ns ((2*half+1)*32) _ (or_intror(or_intror(or_introl(conj eq_refl eq_refl)))));unfold contained_word;rewrite(bounded_node_field ns i (n2w k) (2*half) ltac:(pose proof(w2n_lt ord);lia) ltac:(lia) ltac:(lia)),O;lia. }
apply(Records i v I);unfold node_link in Tag,Val |- *;[rewrite <-(C 24 ltac:(lia));exact Tag|rewrite <-(C 8 ltac:(lia));exact Val].
Qed.
End Qapp.

Module Qcv5.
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
Import QN QT QU Qaj QY QaT QaC QaI Qi4 Qa6 Qhz.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qor QDe Qat QQ Qad Qae Qfj Qa8 QlC QZ Qau QaB.
Import QHv QaA.
Import QLI.
Import QLW QaG Qfu.
Import Qo2 Qtj.
Import QKd Qpe Qf1.
Import QyP QaC Qaj QY.
Import Qqs QIU QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qgd QaJ Qbw Qb9 QaD Qfj QZ.
Import QLf QcL.
Import QKJ QJb QMk.

Import Q4X QqN.
Import Qi8 Qtk QNJ Qaa Qqa Qd4 Qah.
Local Opaque guestAst.
Import QtW QJb QIU Qam.
Import Qva QQD.
Import Qll QTk Q1p.
Import Qk8 Qtc.
Import Qabc QTG.
Import Qcw.
Import Q8A QZn.
Import Qapp.
Theorem catalog_directory_list_layout {F}(s:state 64 F)hp segments records zones ad k l:
account_list_catalog s hp segments records zones ->records ad ->gas_cell s ad(account_list_offset k)=Word l ->
let frame:=sender_snapshot(outside_directory_segments segments hp)(memory s) in
exists data n cap,w2n l+24<=w2n data /\builder_list_layout s l data hp n cap(account_list_width k)frame.
Proof.
intros [Lists Rows Cover Apart Pairs Limit] A Slot frame.
apply(resident_list_at_use s (zones ad k) ad (account_list_offset k)(account_list_width k)l hp frame (Lists ad A k) Slot).
- intros a [Bound _];exact Bound.
- intros a [_ Outside] b len Z;destruct(Cover ad k b len A Z)as(q & n & Q & L & H).
specialize(Outside q n Q);unfold Qo2.outside_bytes in *;destruct Outside;[left|right];lia.
Qed.
End Qcv5.

Module QafZ.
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
Import QN QT QU Qaj QY QaT QaC QaI Qi4 Qa6 Qhz.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qor QDe Qat QQ Qad Qae Qfj Qa8 QlC QZ Qau QaB.
Import QHv QaA.
Import QLI.
Import QLW QaG Qfu.
Import Qo2 Qtj.
Import QKd Qpe Qf1.
Import QyP QaC Qaj QY.
Import Qqs QIU QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qgd QaJ Qbw Qb9 QaD Qfj QZ.
Import QLf QcL.
Import QKJ QJb QMk.

Import Q4X QqN.
Import Qi8 Qtk QNJ Qaa Qqa Qd4 Qah.
Local Opaque guestAst.
Import QtW QJb QIU Qam.
Import Qva QQD.
Import Qll QTk Q1p.
Import Qk8 Qtc.
Import Qabc QTG.
Import Qcw.
Import Q8A QZn.
Import Qadt Q8R Qadu.
Import QcNP Qcju.
Import QafG Qcv5 Qapp QXn.
Theorem directory_remove_update {F}(s t:state 64 F)hp segments records zones tab ad k l rv:
builder_index s hp tab 20 24 segments(fun _ p=>records p) ->
account_list_catalog s hp segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->
records ad ->gas_cell s ad(account_list_offset k)=Word l ->
mapped s ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w(account_list_width k)) ->
evaluate(function_body guestFn_bal_list_remove_idx,s)=(Some(panSem.Return rv),t) ->
builder_index t hp tab 20 24 segments(fun _ p=>records p) /\account_list_catalog t hp segments records zones.
Proof.
intros Index Cat B A Slot M L W Run;split;[|exact(catalog_remove_update s t hp segments records zones ad k l rv Cat B A Slot (proj1 M) L W Run)].
destruct(catalog_directory_list_layout s hp segments records zones ad k l Cat A Slot)as(d & n & cap & Before & (D & Nn & K) & Used & Cap & Width & Span & Apart).
eapply(constant_directory_frame s t hp hp tab 20 24 3 segments segments records Index (N.le_refl _));[rewrite(proj2 M);exact(proj2(mapped_preserved _ _ _ _ Run M))|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))|reflexivity|left;left;reflexivity|left;reflexivity|].
intros a Read;destruct(Apart a Read)as(_ & Away & Different).
assert(Small:account_list_width k+32<dimword 64 /\w2n d+n*account_list_width k<=dimword 64)by(change(w2n heap_limit)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;nia).
apply(builder_remove_list_frame s t l d n (account_list_width k) rv (proj1 M) L W D Nn Width (proj1 Small)(proj2 Small) Run a (Different 8 ltac:(cbn;auto))).
destruct Away;[left;assumption|right;nia].
Qed.
End QafZ.

Module QaWA.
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
Import QN QT QU Qaj QY QaT QaC QaI Qi4 Qa6 Qhz.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qor QDe Qat QQ Qad Qae Qfj Qa8 QlC QZ Qau QaB.
Import QHv QaA.
Import QLI.
Import QLW QaG Qfu.
Import Qo2 Qtj.
Import QKd Qpe Qf1.
Import QyP QaC Qaj QY.
Import Qqs QIU QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qgd QaJ Qbw Qb9 QaD Qfj QZ.
Import QLf QcL.
Import QKJ QJb QMk.

Import Q4X QqN.
Import Qi8 Qtk QNJ Qaa Qqa Qd4 Qah.
Local Opaque guestAst.
Import QtW QJb QIU Qam.
Import Qva QQD.
Import Qll QTk Q1p.
Import Qk8 Qtc.
Import Qabc QTG.
Import Qcw.
Definition added_record (records:word 64->Prop)(ad p:word 64):=p=ad \/records p.
Definition added_zones (zones:list_zones)(ad:word 64)(fresh:account_list_kind->word 64->N->Prop):list_zones:=
fun p k=>if decide(p=ad) then fresh k else zones p k.
Theorem catalog_add_account {F}(s:state 64 F)ad stop segments records zones fresh:
account_list_catalog s ad segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n ad) ->
w2n ad+40<=w2n stop ->
(forall k,resident_account_list s(fresh k)ad(account_list_offset k)(account_list_width k)) ->
(forall k b len,fresh k b len ->w2n ad+40<=w2n b /\w2n b+len<=w2n stop) ->
(forall k j,k<>j ->forall b len q size,fresh k b len ->fresh j q size ->segment_apart b len q size) ->
account_list_catalog s stop(with_builder_region segments ad stop)(added_record records ad)(added_zones zones ad fresh).
Proof.
intros [Lists RecordCover Cover Apart Pairs Limit] Bounds Room New NewBounds NewPairs.
assert(RecLow:forall p,records p ->w2n p+40<=w2n ad).
{ intros p P;destruct(RecordCover p P)as(b & len & R & L & H);specialize(Bounds b len R);lia. }
assert(Inside:forall b len,w2n ad<=w2n b ->w2n b+len<=w2n stop ->covers_list_region(with_builder_region segments ad stop)b len).
{ intros;exists ad,(w2n stop-w2n ad);split;[right;auto|lia]. }
assert(OldCover:forall b len,covers_list_region segments b len ->covers_list_region(with_builder_region segments ad stop)b len).
{ intros b len(q & size & R & L & H);exists q,size;split;[left;exact R|auto]. }
assert(Old:forall p,added_record records ad p ->p<>ad ->records p)by(intros p [->|R] N;congruence).
constructor.
- intros p In k;unfold added_zones;destruct(decide(p=ad))as[->|N];[apply New|apply Lists;auto].
- intros p [->|R];[apply Inside;lia|apply OldCover,RecordCover;exact R].
- intros p k b len In;unfold added_zones;destruct(decide(p=ad))as[->|N];intro S.
+ specialize(NewBounds k b len S);apply Inside;lia.
+ apply OldCover;exact(Cover p k b len (Old p In N) S).
- intros p q k b len P Q;unfold added_zones;destruct(decide(q=ad))as[->|N];intro S.
+ specialize(NewBounds k b len S);destruct P as[->|P];[left;lia|specialize(RecLow p P);left;lia].
+ specialize(Old q Q N)as A;destruct P as[->|P];[specialize(Limit q k b len A S);right;lia|exact(Apart p q k b len P A S)].
- intros p q k j P Q Different b len c size;unfold added_zones;destruct(decide(p=ad))as[->|N],(decide(q=ad))as[->|N'];intros X Y.
+ apply(NewPairs k j ltac:(tauto) b len c size X Y).
+ specialize(NewBounds k b len X);pose proof(Limit q j c size (Old q Q N') Y);right;lia.
+ specialize(NewBounds j c size Y);pose proof(Limit p k b len (Old p P N) X);left;lia.
+ exact(Pairs p q k j (Old p P N)(Old q Q N') Different b len c size X Y).
- intros p k b len P;unfold added_zones;destruct(decide(p=ad))as[->|N];intro S.
+ exact(proj2(NewBounds k b len S)).
+ pose proof(Limit p k b len (Old p P N) S);lia.
Qed.
End QaWA.

Module QfF.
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
Import QN QT QU Qaj QY QaT QaC QaI Qi4 Qa6 Qhz.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qor QDe Qat QQ Qad Qae Qfj Qa8 QlC QZ Qau QaB.
Import QHv QaA.
Import QLI.
Import QLW QaG Qfu.
Import Qo2 Qtj.
Import QKd Qpe Qf1.
Import QyP QaC Qaj QY.
Import Qqs QIU QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qgd QaJ Qbw Qb9 QaD Qfj QZ.
Import QLf QcL.
Import QKJ QJb QMk.

Import Q4X QqN.
Import Qi8 Qtk QNJ Qaa Qqa Qd4 Qah.
Local Opaque guestAst.
Import QtW QJb QIU Qam.
Import Qva QQD.
Import Qll QTk Q1p.
Import Qk8 Qtc.
Import Qabc QTG.
Import Qcw.
Import Qaes QaWA.
Definition catalog_region_transition (hp:word 64)(old new:word 64->N->Prop):=
forall b len,new b len ->old b len \/w2n hp<=w2n b.
Lemma region_transition_trans hp (mid:word 64) old next final:
w2n hp<=w2n mid ->catalog_region_transition hp old next ->catalog_region_transition mid next final ->catalog_region_transition hp old final.
Proof. intros G A B b len F;destruct(B b len F)as[X|L];[exact(A b len X)|right;lia]. Qed.


Lemma region_transition_update (hp stop:word 64) records (zones:list_zones) ad k (updated:word 64->N->Prop):
(updated=zones ad k \/updated=with_builder_region(zones ad k)hp stop) ->
catalog_region_transition hp(catalog_regions records zones)(catalog_regions records(replace_list_zones zones ad k updated)).
Proof.
intros Shape b len(p & j & P & S);unfold replace_list_zones in S;destruct(decide _)as[(-> & ->)|N].
- destruct Shape as[->| ->];[left;exists ad,k;auto|];destruct S as[S|(-> & ->)];[left;exists ad,k;auto|right;lia].
- left;exists p,j;auto.
Qed.
Lemma region_transition_new_record (hp:word 64) records zones (fresh:account_list_kind->word 64->N->Prop):
(forall k b len,fresh k b len ->w2n hp<=w2n b) ->
catalog_region_transition hp(catalog_regions records zones)(catalog_regions(added_record records hp)(added_zones zones hp fresh)).
Proof.
intros Low b len(p & k & A & S);unfold added_zones in S;destruct(decide(p=hp))as[->|N];[right;exact(Low k b len S)|].
left;exists p,k;destruct A as[Eq|A];[contradiction|auto].
Qed.
Definition directory_growth (hp:word 64)(segments:word 64->N->Prop) records zones (more:word 64->N->Prop) rs zs:=
(forall b len,segments b len ->more b len) /\(forall p,rs p ->records p \/w2n hp<=w2n p) /\catalog_region_transition hp(catalog_regions records zones)(catalog_regions rs zs).
Lemma directory_growth_refl hp segments records zones:directory_growth hp segments records zones segments records zones.
Proof. split;[auto|split;[auto|intros b len R;left;exact R]]. Qed.
Lemma directory_growth_trans hp (mid:word 64) seg records zones next rs zs more final fs:
w2n hp<=w2n mid ->directory_growth hp seg records zones next rs zs ->directory_growth mid next rs zs more final fs ->
directory_growth hp seg records zones more final fs.
Proof. intros G [E [R P]] [E' [R' P']];split;[auto|split;[|exact(region_transition_trans hp mid _ _ _ G P P')]].
intros p F;destruct(R' p F)as[X|L];[exact(R p X)|right;lia]. Qed.
End QfF.

Module QddR.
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
Import QN QT QU Qaj QY QaT QaC QaI Qi4 Qa6 Qhz.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qor QDe Qat QQ Qad Qae Qfj Qa8 QlC QZ Qau QaB.
Import QHv QaA.
Import QLI.
Import QLW QaG Qfu.
Import Qo2 Qtj.
Import QKd Qpe Qf1.
Import QyP QaC Qaj QY.
Import Qqs QIU QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qgd QaJ Qbw Qb9 QaD Qfj QZ.
Import QLf QcL.
Import QKJ QJb QMk.

Import Q4X QqN.
Import Qi8 Qtk QNJ Qaa Qqa Qd4 Qah.
Local Opaque guestAst.
Import QtW QJb QIU Qam.
Import Qva QQD.
Import Qll QTk Q1p.
Import Qk8 Qtc.
Import Qabc QTG.
Import Qcw.
Import Q8A QZn.
Import Qadt Q8R Qadu.
Import Qafr QaeU Qaes Qafs.
Import QfF.
Theorem catalog_row_update {F}kind(s t:state 64 F)hp segments records zones ad k l idx rv:
account_list_catalog s hp segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->
records ad ->gas_cell s ad(account_list_offset k)=Word l ->row_width kind=account_list_width k ->
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->eval s(row_list kind)=Some(ValWord l) ->has_word s(strlit "idx")idx ->row_values kind s ->
evaluate(row_update kind,s)=(Some(panSem.Return rv),t) ->
exists stop more zones',heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\(more=segments \/(more=with_builder_region segments hp stop /\w2n hp+24<=w2n stop)) /\directory_growth hp segments records zones more records zones' /\account_list_catalog t stop more records zones'.
Proof.
intros Cat B A Slot W M H High Arg Id V Run.
pose proof Cat as [Lists Rows Cover Apart Pairs Limit].
pose proof(Lists ad A k)as Live;rewrite <- W in Live.
destruct(written_resident_account_row kind s t (zones ad k) ad (account_list_offset k) l hp idx rv M H High Arg Id V Live Slot ltac:(destruct k;cbn;lia) (fun b len Own=>Limit ad k b len A Own) Run)
as(stop & updated & Ptr & Grow & Shape & Bounded & Slot' & Post).
rewrite W in Post.
destruct(catalog_finish_write s t hp stop segments records zones ad k updated Cat A (proj1 Grow) B Shape Post
(fun peer j Reg Dist=>catalog_row_sibling kind s t hp segments records zones ad peer k j l idx rv Cat B A Reg Dist Slot W M H High Arg Id V Run))
as(more & Same & Final).
exists stop,more,(replace_list_zones zones ad k updated);split;[exact Ptr|split;[exact Grow|split;[exact Same|split;[|exact Final]]]].
split;[intros b len S;destruct Same as[->|(-> & _)];[exact S|left;exact S]|].
split;[auto|]. apply(region_transition_update hp stop records zones ad k updated);destruct Shape as[(S & _)|(S & _)];auto.
Qed.
End QddR.

Module Qaf0.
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
Import QN QT QU Qaj QY QaT QaC QaI Qi4 Qa6 Qhz.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qor QDe Qat QQ Qad Qae Qfj Qa8 QlC QZ Qau QaB.
Import QHv QaA.
Import QLI.
Import QLW QaG Qfu.
Import Qo2 Qtj.
Import QKd Qpe Qf1.
Import QyP QaC Qaj QY.
Import Qqs QIU QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qgd QaJ Qbw Qb9 QaD Qfj QZ.
Import QLf QcL.
Import QKJ QJb QMk.

Import Q4X QqN.
Import Qi8 Qtk QNJ Qaa Qqa Qd4 Qah.
Local Opaque guestAst.
Import QtW QJb QIU Qam.
Import Qva QQD.
Import Qll QTk Q1p.
Import Qk8 Qtc.
Import Qabc QTG.
Import Qcw.
Import Q8A QZn.
Import Qadt Q8R Qadu.
Import Qafr QaeU Qaes Qafs.
Import QddR Qcv5 Qapp.
Import QfF.
Theorem directory_row_update {F}kind(s t:state 64 F)hp segments records zones tab ad k l idx rv:
builder_index s hp tab 20 24 segments(fun _ p=>records p) ->
account_list_catalog s hp segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->
records ad ->gas_cell s ad(account_list_offset k)=Word l ->row_width kind=account_list_width k ->
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->eval s(row_list kind)=Some(ValWord l) ->has_word s(strlit "idx")idx ->row_values kind s ->
evaluate(row_update kind,s)=(Some(panSem.Return rv),t) ->
exists stop more zones',heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\(more=segments \/(more=with_builder_region segments hp stop /\w2n hp+24<=w2n stop)) /\directory_growth hp segments records zones more records zones' /\builder_index t stop tab 20 24 more(fun _ p=>records p) /\account_list_catalog t stop more records zones'.
Proof.
intros Index Cat B A Slot W M H High Arg Id V Run.
destruct(catalog_row_update kind s t hp segments records zones ad k l idx rv Cat B A Slot W M H High Arg Id V Run)as(stop & more & new & Ptr & Grow & Shape & Progress & Final).
destruct(catalog_directory_list_layout s hp segments records zones ad k l Cat A Slot)as(data & n & cap & Before & Layout);rewrite <-W in Layout.
pose proof(concrete_builder_row_frame kind s t l data hp n cap _ idx rv M H High Arg Id V Layout Run)as Keep.
exists stop,more,new;split;[exact Ptr|split;[exact Grow|split;[exact Shape|split;[exact Progress|split;[|exact Final]]]]].
eapply(constant_directory_frame s t hp stop tab 20 24 3 segments more records Index (proj1 Grow));[rewrite(proj2 M);exact(proj2(mapped_preserved _ _ _ _ Run M))|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))|reflexivity|left;left;reflexivity|destruct Shape as[S|(S & _)];auto|exact Keep].
Qed.
End Qaf0.

Module Qb9n.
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
Import QN QT QU Qcy Qfj QZ QaI QaT QaA Qau QaC QmB Qa8 QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QZd Qcs QfG Qa0.
Import QXn QaM Qac QkD Qd0.
Import Qo2 Q4W Qaj QY Qi4 Qor QaG Qfu QQ Qae Qbx Qaa Qad QaC Qat.
Import QVC Qeu Qao QJ Qaf.
Import list.
Import QaGb Qej Q0z.
Import QaHi.
Import Qba.
Import Qcjt QbPB.
Lemma nonce_appended_layout {F}(s t:state 64 F)l data hp count cap frame idx val ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "l")l ->
w2n l+24<=w2n data ->w2n l+24<=w2n hp ->builder_list_layout s l data hp count cap 16 frame ->has_word s(strlit "idx")idx ->has_word s(strlit "new_nonce")val ->
evaluate(nonce_append,s)=(Some(panSem.Return ret),t) ->
let base:=if count<?cap then data else hp in let slots:=if count<?cap then cap else cap*2 in
w2n l+24<=w2n base /\forall later:word 64,w2n hp<=w2n later ->builder_list_layout t l base later (count+1) slots 16 frame.
Proof.
intros M H High L BelowD BelowH Layout Id Value Run;cbn zeta.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root nonce_append s) Run)as(vs & b & ls & rt & slot & z & last & Args & Look & Enter & Get & Post & Tail & End & _).
assert(Fn:FLOOKUP guest_table(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(function_body guestFn_lst_push,One)))by(vm_compute;reflexivity).
cbn [extra.OPT_MMAP loc eval]in Args;rewrite L in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(pushed_builder_layout entry z l data hp count cap 16 frame slot M H High eq_refl eq_refl Layout Get)as(-> & After).
set(base:=if count<?cap then data else hp)in *;set(slots:=if count<?cap then cap else cap*2)in *.
set(ptr:=(base+n2w count*n2w 16)%w)in *.
assert(Below:w2n l+24<=w2n base)by(unfold base;destruct(count<?cap);assumption).
destruct(returning_sequence (Store(loc "e")(loc "idx")) _ _ _ _ eq_refl Tail)as(u & Put & Next).
lazymatch type of Put with evaluate(_,?st)=_=>set(writer:=st)in * end.
assert(S:has_word writer(strlit "e")ptr)by(apply bind_same).
assert(Ix:has_word writer(strlit "idx")idx)by(unfold writer,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Id).
assert(Nv:has_word writer(strlit "new_nonce")val)by(unfold writer,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Value).
destruct(stored_word writer u (loc "e")(loc "idx") ptr idx S Ix Put)as(_ & _ & Cells).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put))as LU.
assert(Su:has_word u(strlit "e")ptr)by(unfold has_word;rewrite LU;exact S).
assert(Vu:has_word u(strlit "new_nonce")val)by(unfold has_word;rewrite LU;exact Nv).
destruct(return_after_store _ _ _ _ _ _ Next)as(v & PutN & Exit);pose proof(return_state _ _ _ _ Exit)as ->.
destruct(stored_word u v _ (loc "new_nonce") _ _ (increment_eval u _ _ (n2w 8) Su) Vu PutN)as(_ & _ & CellsN).
split;[exact Below|intros later HighLater].
destruct(After later HighLater)as(Words & Max & Capacity & Width & Span & Rest).
assert(Addr:w2n ptr=w2n base+count*16)by(unfold ptr;rewrite word_mul_n2w;apply frame_slot_offset;pose proof(w2n_lt heap_limit);lia).
assert(Header:forall off,off<=16 ->gas_cell t l off=gas_cell z l off).
{ intros off Bound;unfold gas_cell;rewrite(f_equal(fun x=>memory x (l+n2w off)%w)End:memory t _=memory v _),CellsN,Cells;[reflexivity| |];
intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt heap_limit);lia);lia. }
split;[|exact(conj Max(conj Capacity(conj Width(conj Span Rest))))];unfold vector_words;rewrite !Header by lia;exact Words.
Qed.
End Qb9n.

Module Qb9o.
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
Import QN QT QU Qcy Qfj QZ QaI QaT QaA Qau QaC QmB Qa8 QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QZd Qcs QfG Qa0.
Import QXn QaM Qac QkD Qd0.
Import Qo2 Q4W Qaj QY Qi4 Qor QaG Qfu QQ Qae Qbx Qaa Qad QaC Qat.
Import QVC Qeu Qao QJ Qaf.
Import list.
Import QaGb Qej Q0z.
Import QaHi.
Import Qba.
Import Qcjt QbPB.
Import QI5 QbVf Qah QbGf.
Lemma nonce_append_frontier {F}(s t:state 64 F)l data hp count cap frame ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "l")l ->
builder_list_layout s l data hp count cap 16 frame ->evaluate(nonce_append,s)=(Some(panSem.Return ret),t) ->
heap_ptr_at t(pushed_end hp count cap 16) /\w2n hp+(if count<?cap then 0 else 16*cap*2)<=w2n(pushed_end hp count cap 16)<=w2n heap_limit.
Proof.
intros M H High L ((D & Nn & K) & Count & Cap & Width & Span & Apart) Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root nonce_append s) Run)as(vs & b & ls & rt & slot & z & last & Args & Look & Enter & Get & Post & Tail & End & _).
assert(Fn:FLOOKUP guest_table(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(function_body guestFn_lst_push,One)))by(vm_compute;reflexivity).
cbn [extra.OPT_MMAP loc eval]in Args;rewrite L in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Fit:cap<dimword 64 /\16*cap*2<dimword 64)by(change(w2n heap_limit)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;lia).
destruct(pushed_list_frontier entry z l hp count cap 16 slot M H High (proj1 Fit) Count (proj2 Fit) eq_refl eq_refl Nn K Get)as(Ptr & Room).
split;[|exact Room];change(heap_ptr_at(state_frame t)(pushed_end hp count cap 16));rewrite End;change(heap_ptr_at last(pushed_end hp count cap 16)).
lazymatch type of Tail with evaluate(?p,?en)=_=>unfold heap_ptr_at;rewrite(run_keeps_key _ _ growth_copy_heap_closed (p,en) (proj1(mapped_preserved _ _ _ _ Get M)) eq_refl _ _ Tail);exact Ptr end.
Qed.
End Qb9o.

Module QcNQ.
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
Import QN QT QU Qcy Qfj QZ QaI QaT QaA Qau QaC QmB Qa8 QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QZd Qcs QfG Qa0.
Import QXn QaM Qac QkD Qd0.
Import Qo2 Q4W Qaj QY Qi4 Qor QaG Qfu QQ Qae Qbx Qaa Qad QaC Qat.
Import QVC Qeu Qao QJ Qaf.
Import list.
Import QaGb Qej Q0z.
Import QaHi.
Import Qba.
Import Qb1y QbPB Qab QUX Qaj QY QJJ Qci Qc9 QaM Qac.
Import Qb9n Q1p.
Import Qk8 QbKQ Qb9o QbVf QbGf Qah Qva.
Import Q8A QZn.
Import Qadt Q8R Qadu.
Import Qtc Qcw Qabc.
Theorem catalog_nonce_sibling {F}(s t:state 64 F)hp segments records zones ad peer j l idx val ret:
account_list_catalog s hp segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->
records ad ->records peer ->(ad<>peer \/NonceList<>j) ->gas_cell s ad 24=Word l ->
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "l")l ->has_word s(strlit "idx")idx ->has_word s(strlit "new_nonce")val ->
evaluate(nonce_count_entry,s)=(Some(panSem.Return ret),t) ->
resident_account_list t(zones peer j)peer(account_list_offset j)(account_list_width j).
Proof.
intros Cat Bounds A Reg Dist Slot M H High L Id Value Run.
destruct(catalog_sibling_layout s hp segments records zones ad peer NonceList j l Cat Bounds A Reg Dist Slot)as(data & count & cap & BeforeData & Layout).
set(frame:=sender_snapshot(account_list_reads peer j(zones peer j))(memory s))in *.
change(builder_list_layout s l data hp count cap 16 frame)in Layout.
refine(resident_list_reads_frame s t (zones peer j) peer j _ _);[destruct Cat as[Lists Rows Cover SeparatedRanges Pairs Limit];exact(Lists peer Reg j)|].
intros a Owned;change(cells frame a)in Owned.
pose proof Layout as((D & Nn & K) & Size & Cap & Width & Span & Apart).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & u & Read & Tail & ->).
pose proof(returning_list_field s l 8 (n2w count) v L Nn Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(p & v & ReadP & Rest & ->).
assert(L1:has_word(set_var(strlit "n")(ValWord(n2w count))s)(strlit "l")l)by(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(returning_list_field _ l 0 data p L1 D ReadP)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(i & z & ReadI & Final & ->);injection ReadI as <-.
lazymatch type of Final with evaluate(_,?st)=_=>set(scan:=st)in * end.
change(evaluate(Seq(While remove_guard nonce_step)nonce_append,scan)=(Some(panSem.Return ret),z))in Final.
assert(At:has_word scan(strlit "p")data /\has_word scan(strlit "i")(n2w 0) /\has_word scan(strlit "n")(n2w count) /\has_word scan(strlit "new_nonce")val /\has_word scan(strlit "idx")idx /\has_word scan(strlit "l")l).
{ unfold scan,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct At as(P & J & N & V & I & ListPtr).
rewrite evaluate_eqn in Final;cbn [evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(While remove_guard nonce_step,scan))as[[res|]q]eqn:R in Final.
- injection Final as -> ->.
exact(nonce_loop_frame data count val a ltac:(pose proof(w2n_lt heap_limit);lia)
ltac:(destruct(Apart a Owned)as(_ & Away & _);unfold Qo2.outside_bytes in *;unfold outside_bytes;lia)
0 scan z _ ltac:(lia) P J N V R (or_intror(ex_intro _ ret eq_refl))).
- pose proof(nonce_miss_frame 0 scan q J R)as Same.
assert(Lq:has_word q(strlit "l")l /\has_word q(strlit "idx")idx /\has_word q(strlit "new_nonce")val).
{ repeat split;unfold has_word;lazymatch goal with |- FLOOKUP _ ?key=_=>rewrite(framed_sound key (While remove_guard nonce_step) eq_refl _ _ _ R Logic.I);assumption end. }
destruct Lq as(Lq & Iq & Vq).
assert(Hq:heap_ptr_at q hp)by(change(heap_ptr_at(state_frame q)hp);rewrite Same;exact H).
assert(Layq:builder_list_layout q l data hp count cap 16 frame)by(change(builder_list_layout(state_frame q)l data hp count cap 16 frame);rewrite Same;exact Layout).
change(memory z a=memory s a);rewrite(nonce_append_frame q z l data hp count cap frame idx val ret (mapped_preserved _ scan _ _ R M) Hq High Lq Layq Iq Vq Final a Owned).
change(memory(state_frame q)a=memory s a);rewrite Same;reflexivity.
Qed.
End QcNQ.

Module QcNR.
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
Import QN QT QU Qcy Qfj QZ QaI QaT QaA Qau QaC QmB Qa8 QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QZd Qcs QfG Qa0.
Import QXn QaM Qac QkD Qd0.
Import Qo2 Q4W Qaj QY Qi4 Qor QaG Qfu QQ Qae Qbx Qaa Qad QaC Qat.
Import QVC Qeu Qao QJ Qaf.
Import list.
Import QaGb Qej Q0z.
Import QaHi.
Import Qba.
Import Qb1y QbPB Qab QUX Qaj QY QJJ Qci Qc9 QaM Qac.
Import Qb9n Q1p.
Import Qk8 QbKQ Qb9o QbVf QbGf Qah Qva.
Theorem written_resident_nonce {F}(s t:state 64 F)regions ad l hp idx val ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "l")l ->has_word s(strlit "idx")idx ->has_word s(strlit "new_nonce")val ->
resident_account_list s regions ad 24 16 ->gas_cell s ad 24=Word l ->(forall b len,regions b len ->w2n b+len<=w2n hp) ->
evaluate(nonce_count_entry,s)=(Some(panSem.Return ret),t) ->
exists stop more,heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\((more=regions /\stop=hp) \/(more=with_builder_region regions hp stop /\w2n hp+24<=w2n stop)) /\
(forall b len,more b len ->w2n b+len<=w2n stop) /\gas_cell t ad 24=Word l /\resident_account_list t more ad 24 16.
Proof.
intros M H High L Id Value Resident Cell Regions Run.
destruct(resident_slot_at_update s regions ad 24 16 l hp Resident Cell ltac:(lia) Regions)as(data & count & cap & Order & BeforeData & Old & Head & Buf & Layout).
set(a:=(ad+n2w 24)%w)in *;set(frame:=word_points_to a(Word l))in *.
assert(BeforeHeap:w2n l+24<=w2n hp)by lia.
pose proof Layout as((D & Nn & K) & Size & Cap & Width & Span & Apart).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & u & Read & Tail & ->).
pose proof(returning_list_field s l 8 (n2w count) v L Nn Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(p & v & ReadP & Rest & ->).
assert(L1:has_word(set_var(strlit "n")(ValWord(n2w count))s)(strlit "l")l)by(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(returning_list_field _ l 0 data p L1 D ReadP)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(i & z & ReadI & Final & ->);injection ReadI as <-.
lazymatch type of Final with evaluate(_,?st)=_=>set(scan:=st)in * end.
change(evaluate(Seq(While remove_guard nonce_step)nonce_append,scan)=(Some(panSem.Return ret),z))in Final.
assert(At:has_word scan(strlit "p")data /\has_word scan(strlit "i")(n2w 0) /\has_word scan(strlit "n")(n2w count) /\has_word scan(strlit "new_nonce")val /\has_word scan(strlit "idx")idx /\has_word scan(strlit "l")l).
{ unfold scan,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct At as(P & J & N & V & I & ListPtr).
rewrite evaluate_eqn in Final;cbn [evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(While remove_guard nonce_step,scan))as[[res|]q]eqn:R in Final.
- injection Final as -> ->.
assert(Header:forall off,off<=16 ->gas_cell z l off=gas_cell s l off).
{ intros off Bound;refine(nonce_loop_frame data count val (l+n2w off)%w ltac:(pose proof(w2n_lt heap_limit);lia) _ 0 scan z _ ltac:(lia) P J N V R (or_intror(ex_intro _ ret eq_refl))).
left;rewrite frame_slot_offset by(pose proof(w2n_lt data);lia);lia. }
assert(Field:gas_cell z ad 24=Word l).
{ change(memory z a=Word l);rewrite(nonce_loop_frame data count val a ltac:(pose proof(w2n_lt heap_limit);lia)
ltac:(left;unfold a;rewrite frame_slot_offset by(pose proof(w2n_lt l);lia);lia) 0 scan z _ ltac:(lia) P J N V R (or_intror(ex_intro _ ret eq_refl)));exact Cell. }
assert(Ptr:heap_ptr_at z hp)by(unfold heap_ptr_at;rewrite(run_keeps_key _ _ growth_copy_heap_closed (While remove_guard nonce_step,scan) (proj1 M) eq_refl _ _ R);exact H).
exists hp,regions;split;[exact Ptr|split;[lia|split;[left;auto|split;[exact Regions|split;[exact Field|]]]]].
exists l,data,count,cap;split;[exact Field|split;[change(vector_words z l data count cap);unfold vector_words;rewrite !Header by lia;exact(proj1 Layout)|]].
exact(conj Size(conj Cap(conj Width(conj Order(conj BeforeData(conj Span(conj Head Buf))))))).
- pose proof(nonce_miss_frame 0 scan q J R)as Same.
assert(Lq:has_word q(strlit "l")l /\has_word q(strlit "idx")idx /\has_word q(strlit "new_nonce")val).
{ repeat split;unfold has_word;lazymatch goal with |- FLOOKUP _ ?key=_=>rewrite(framed_sound key (While remove_guard nonce_step) eq_refl _ _ _ R Logic.I);assumption end. }
destruct Lq as(Lq & Iq & Vq).
assert(Hq:heap_ptr_at q hp)by(change(heap_ptr_at(state_frame q)hp);rewrite Same;exact H).
assert(Layq:builder_list_layout q l data hp count cap 16 frame)by(change(builder_list_layout(state_frame q)l data hp count cap 16 frame);rewrite Same;exact Layout).
destruct(nonce_appended_layout q z l data hp count cap frame idx val ret (mapped_preserved _ scan _ _ R M) Hq High Lq BeforeData BeforeHeap Layq Iq Vq Final)as(Below & Post).
pose proof(mapped_preserved _ scan _ _ R M)as Mq.
destruct(nonce_append_frontier q z l data hp count cap frame ret Mq Hq High Lq Layq Final)as(Ptr & Room).
assert(Field:gas_cell z ad 24=Word l).
{ change(memory z a=Word l);rewrite(nonce_append_frame q z l data hp count cap frame idx val ret Mq Hq High Lq Layq Iq Vq Final a eq_refl).
change(memory(state_frame q)a=Word l);rewrite Same;exact Cell. }
unfold pushed_end in *;destruct(count<?cap).
+ exists hp,regions;split;[exact Ptr|split;[lia|split;[left;auto|split;[exact Regions|split;[exact Field|]]]]].
destruct(Post hp(N.le_refl _))as(Words & NewCount & _);exists l,data,(count+1),cap;split;[exact Field|exact(conj Words(conj NewCount(conj Cap(conj Width(conj Order(conj Below(conj Span(conj Head Buf))))))))].
+ set(stop:=heap_next hp(n2w(16*cap*2)))in *;exists stop,(with_builder_region regions hp stop);split;[exact Ptr|split;[lia|split;[right;split;[reflexivity|lia]|split]]].
* intros b len [S|(-> & ->)];[specialize(Regions b len S)|];lia.
* split;[exact Field|]. destruct(Post stop ltac:(lia))as(Words & NewCount & NewCap & _ & NewSpan & _).
exists l,hp,(count+1),(cap*2);split;[exact Field|split;[exact Words|split;[exact NewCount|split;[exact NewCap|split;[exact Width|split;[exact Order|split;[exact Below|split;[exact NewSpan|split]]]]]]]].
-- destruct Head as(b & len & Rb & Low & End);exists b,len;split;[left;exact Rb|auto].
-- exists hp,(w2n stop-w2n hp);split;[right;auto|lia].
Qed.
End QcNR.

Module QddS.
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
Import QN QT QU Qcy Qfj QZ QaI QaT QaA Qau QaC QmB Qa8 QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QZd Qcs QfG Qa0.
Import QXn QaM Qac QkD Qd0.
Import Qo2 Q4W Qaj QY Qi4 Qor QaG Qfu QQ Qae Qbx Qaa Qad QaC Qat.
Import QVC Qeu Qao QJ Qaf.
Import list.
Import QaGb Qej Q0z.
Import QaHi.
Import Qba.
Import Qb1y QbPB Qab QUX Qaj QY QJJ Qci Qc9 QaM Qac.
Import Qb9n Q1p.
Import Qk8 QbKQ Qb9o QbVf QbGf Qah Qva.
Import Q8A QZn.
Import Qadt Q8R Qadu.
Import Qtc Qcw Qabc.
Import QcNQ QaeU Qaes QcNR.
Import QfF.
Theorem catalog_nonce_update {F}(s t:state 64 F)hp segments records zones ad l idx val ret:
account_list_catalog s hp segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->
records ad ->gas_cell s ad 24=Word l ->mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "l")l ->has_word s(strlit "idx")idx ->has_word s(strlit "new_nonce")val ->
evaluate(nonce_count_entry,s)=(Some(panSem.Return ret),t) ->
exists stop more zones',heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\(more=segments \/(more=with_builder_region segments hp stop /\w2n hp+24<=w2n stop)) /\directory_growth hp segments records zones more records zones' /\account_list_catalog t stop more records zones'.
Proof.
intros Cat B A Slot M H High L I V Run.
pose proof Cat as [Lists Rows Cover Apart Pairs Limit].
destruct(written_resident_nonce s t (zones ad NonceList) ad l hp idx val ret M H High L I V (Lists ad A NonceList) Slot (fun b len Own=>Limit ad NonceList b len A Own) Run)
as(stop & updated & Ptr & Grow & Shape & Bounded & Slot' & Post).
destruct(catalog_finish_write s t hp stop segments records zones ad NonceList updated Cat A (proj1 Grow) B Shape Post
(fun peer j Reg Dist=>catalog_nonce_sibling s t hp segments records zones ad peer j l idx val ret Cat B A Reg Dist Slot M H High L I V Run))
as(more & Same & Final).
exists stop,more,(replace_list_zones zones ad NonceList updated);split;[exact Ptr|split;[exact Grow|split;[exact Same|split;[|exact Final]]]].
split;[intros b len S;destruct Same as[->|(-> & _)];[exact S|left;exact S]|].
split;[auto|]. apply(region_transition_update hp stop records zones ad NonceList updated);destruct Shape as[(S & _)|(S & _)];auto.
Qed.
End QddS.

Module QcNS.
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
Import QN QT QU Qcy Qfj QZ QaI QaT QaA Qau QaC QmB Qa8 QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QZd Qcs QfG Qa0.
Import QXn QaM Qac QkD Qd0.
Import Qo2 Q4W Qaj QY Qi4 Qor QaG Qfu QQ Qae Qbx Qaa Qad QaC Qat.
Import QVC Qeu Qao QJ Qaf.
Import list.
Import QaGb Qej Q0z.
Import QaHi.
Import Qba.
Import Qb1y QbPB Qab QUX Qaj QY QJJ Qci Qc9 QaM Qac.
Import Qb9n Q1p.
Import Qk8 QbKQ Qb9o QbVf QbGf Qah Qva.
Import Q8A QZn.
Import Qadt Q8R Qadu.
Import Qtc Qcw Qabc.
Theorem nonce_count_frame {F}(s t:state 64 F)hp l idx val ret data count cap frame:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "l")l ->has_word s(strlit "idx")idx ->has_word s(strlit "new_nonce")val ->
builder_list_layout s l data hp count cap 16 frame ->evaluate(nonce_count_entry,s)=(Some(panSem.Return ret),t) ->
forall a,cells frame a ->memory t a=memory s a.
Proof.
intros M H High L Id Value Layout Run a Owned.
pose proof Layout as((D & Nn & K) & Size & Cap & Width & Span & Apart).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & u & Read & Tail & ->).
pose proof(returning_list_field s l 8 (n2w count) v L Nn Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(p & v & ReadP & Rest & ->).
assert(L1:has_word(set_var(strlit "n")(ValWord(n2w count))s)(strlit "l")l)by(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(returning_list_field _ l 0 data p L1 D ReadP)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(i & z & ReadI & Final & ->);injection ReadI as <-.
lazymatch type of Final with evaluate(_,?st)=_=>set(scan:=st)in * end.
change(evaluate(Seq(While remove_guard nonce_step)nonce_append,scan)=(Some(panSem.Return ret),z))in Final.
assert(At:has_word scan(strlit "p")data /\has_word scan(strlit "i")(n2w 0) /\has_word scan(strlit "n")(n2w count) /\has_word scan(strlit "new_nonce")val /\has_word scan(strlit "idx")idx /\has_word scan(strlit "l")l).
{ unfold scan,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct At as(P & J & N & V & I & ListPtr).
rewrite evaluate_eqn in Final;cbn [evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(While remove_guard nonce_step,scan))as[[res|]q]eqn:R in Final.
- injection Final as -> ->.
exact(nonce_loop_frame data count val a ltac:(pose proof(w2n_lt heap_limit);lia)
ltac:(destruct(Apart a Owned)as(_ & Away & _);unfold Qo2.outside_bytes in *;unfold outside_bytes;lia)
0 scan z _ ltac:(lia) P J N V R (or_intror(ex_intro _ ret eq_refl))).
- pose proof(nonce_miss_frame 0 scan q J R)as Same.
assert(Lq:has_word q(strlit "l")l /\has_word q(strlit "idx")idx /\has_word q(strlit "new_nonce")val).
{ repeat split;unfold has_word;lazymatch goal with |- FLOOKUP _ ?key=_=>rewrite(framed_sound key (While remove_guard nonce_step) eq_refl _ _ _ R Logic.I);assumption end. }
destruct Lq as(Lq & Iq & Vq).
assert(Hq:heap_ptr_at q hp)by(change(heap_ptr_at(state_frame q)hp);rewrite Same;exact H).
assert(Layq:builder_list_layout q l data hp count cap 16 frame)by(change(builder_list_layout(state_frame q)l data hp count cap 16 frame);rewrite Same;exact Layout).
change(memory z a=memory s a);rewrite(nonce_append_frame q z l data hp count cap frame idx val ret (mapped_preserved _ scan _ _ R M) Hq High Lq Layq Iq Vq Final a Owned).
change(memory(state_frame q)a=memory s a);rewrite Same;reflexivity.
Qed.
End QcNS.

Module Qaf1.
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
Import QN QT QU Qcy Qfj QZ QaI QaT QaA Qau QaC QmB Qa8 QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QZd Qcs QfG Qa0.
Import QXn QaM Qac QkD Qd0.
Import Qo2 Q4W Qaj QY Qi4 Qor QaG Qfu QQ Qae Qbx Qaa Qad QaC Qat.
Import QVC Qeu Qao QJ Qaf.
Import list.
Import QaGb Qej Q0z.
Import QaHi.
Import Qba.
Import Qb1y QbPB Qab QUX Qaj QY QJJ Qci Qc9 QaM Qac.
Import Qb9n Q1p.
Import Qk8 QbKQ Qb9o QbVf QbGf Qah Qva.
Import Q8A QZn.
Import Qadt Q8R Qadu.
Import Qtc Qcw Qabc.
Import QcNQ QaeU Qaes QcNR.
Import QddS Qcv5 QcNS Qapp QtW.
Import QfF.
Theorem directory_nonce_update {F}(s t:state 64 F)hp segments records zones tab ad l idx val ret:
builder_index s hp tab 20 24 segments(fun _ p=>records p) ->
account_list_catalog s hp segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->
records ad ->gas_cell s ad 24=Word l ->mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "l")l ->has_word s(strlit "idx")idx ->has_word s(strlit "new_nonce")val ->
evaluate(nonce_count_entry,s)=(Some(panSem.Return ret),t) ->
exists stop more zones',heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\(more=segments \/(more=with_builder_region segments hp stop /\w2n hp+24<=w2n stop)) /\directory_growth hp segments records zones more records zones' /\builder_index t stop tab 20 24 more(fun _ p=>records p) /\account_list_catalog t stop more records zones'.
Proof.
intros Index Cat B A Slot M H High L I V Run.
destruct(catalog_nonce_update s t hp segments records zones ad l idx val ret Cat B A Slot M H High L I V Run)as(stop & more & new & Ptr & Grow & Shape & Progress & Final).
destruct(catalog_directory_list_layout s hp segments records zones ad NonceList l Cat A Slot)as(data & n & cap & Before & Layout).
pose proof(nonce_count_frame s t hp l idx val ret data n cap _ M H High L I V Layout Run)as Keep.
exists stop,more,new;split;[exact Ptr|split;[exact Grow|split;[exact Shape|split;[exact Progress|split;[|exact Final]]]]].
eapply(constant_directory_frame s t hp stop tab 20 24 3 segments more records Index (proj1 Grow));[rewrite(proj2 M);exact(proj2(mapped_preserved _ _ _ _ Run M))|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))|reflexivity|left;left;reflexivity|destruct Shape as[S|(S & _)];auto|exact Keep].
Qed.
End Qaf1.

Module Qaft.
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
Import QN QT QU Qaj QY QaT QaC QaI Qi4 Qa6 Qhz.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qor QDe Qat QQ Qad Qae Qfj Qa8 QlC QZ Qau QaB.
Import QHv QaA.
Import QLI.
Import QLW QaG Qfu.
Import Qo2 Qtj.
Import QKd Qpe Qf1.
Import QyP QaC Qaj QY.
Import Qqs QIU QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qgd QaJ Qbw Qb9 QaD Qfj QZ.
Import QLf QcL.
Import QKJ QJb QMk.

Import Q4X QqN.
Import Qi8 Qtk QNJ Qaa Qqa Qd4 Qah.
Local Opaque guestAst.
Import QtW QJb QIU Qam.
Import Qva QQD.
Import Qll QTk Q1p.
Import Qk8 Qtc.
Import Qabc QTG.
Import Qcw.
Import Q8A QZn.
Import Qadt Q8R Qadu.
Import Qafr QaeU Qaes Qafs.
Import QafG QafZ Qaf0 Qaf1 Qtk Qd4 Qah.
Lemma repack_catalog_directory {F}(s t:state 64 F)hp (stop:word 64) tab segments more records oldzones newzones:
catalog_directory s hp tab segments records oldzones ->heap_ptr_at t stop ->88<=w2n hp ->w2n hp<=w2n stop ->
(more=segments \/(more=with_builder_region segments hp stop /\w2n hp+24<=w2n stop)) ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
builder_index t stop tab 20 24 more(fun _ p=>records p) ->account_list_catalog t stop more records newzones ->
catalog_directory t stop tab more records newzones.
Proof.
intros(_ & Name & Floor & Bounds & _ & _) H Lower G Shape Tab Index Cat;split;[exact H|split;[rewrite Tab;exact Name|split;[exact Floor|split;[|auto]]]].
intros b len Seg;destruct Shape as[->|(-> & Room)];[specialize(Bounds b len Seg);lia|].
destruct Seg as[S|(-> & ->)];[specialize(Bounds b len S);lia|].
lia.
Qed.
End Qaft.
