From Candidate Require Import ProofBatch0023 ProofBatch0022 ProofBatch0011 ProofBatch0006 ProofBatch0009 ProofBatch0000 ProofBatch0016 ProofBatch0019 ProofBatch0005 ProofBatch0007 ProofBatch0003 ProofBatch0004 ProofBatch0026 ProofBatch0014 ProofBatch0012 ProofBatch0027 ProofBatch0018 ProofBatch0028 ProofBatch0024 ProofBatch0001 ProofBatch0015 ProofBatch0036 ProofBatch0042 ProofBatch0037 ProofBatch0029 ProofBatch0035 ProofBatch0043 ProofBatch0030 ProofBatch0046 ProofBatch0064 ProofBatch0090 ProofBatch0063 ProofBatch0084 ProofBatch0059 ProofBatch0073 ProofBatch0045 ProofBatch0031 ProofBatch0072 ProofBatch0062 ProofBatch0013 ProofBatch0066 ProofBatch0044 ProofBatch0061 ProofBatch0088 ProofBatch0082 ProofBatch0008 ProofBatch0065 ProofBatch0052 ProofBatch0081 ProofBatch0054 ProofBatch0086 ProofBatch0087 ProofBatch0076 ProofBatch0057 ProofBatch0074 ProofBatch0056 ProofBatch0055 ProofBatch0075 ProofBatch0069 ProofBatch0067 ProofBatch0039 ProofBatch0038 ProofBatch0058 ProofBatch0049 ProofBatch0083 ProofBatch0040 ProofBatch0078 ProofBatch0077 ProofBatch0080 ProofBatch0053 ProofBatch0047 ProofBatch0089 ProofBatch0041 ProofBatch0071 ProofBatch0010 ProofBatch0017 ProofBatch0025 ProofBatch0032 ProofBatch0033 ProofBatch0020 ProofBatch0021 ProofBatch0034 ProofBatch0060 ProofBatch0050 ProofBatch0051 ProofBatch0079 ProofBatch0070 ProofBatch0068.
From Galette Require Base Classical.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Guest Require Ast GasLimit HostMemory.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require SourceSemantics Parameters SubmissionModel NatE Challenge Observations SourceAllocation.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From InitE.Baseline Require Submission.
From Stdlib Require ZArith Relations.Relation_Operators Relations.
From Galette.HOL.src.coretypes Require option.

Module QcxN.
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
Import Qqz QvA Qb5 QeQ QrM.
Open Scope N_scope.
Import Qfg Qpo QsZ Qaj QY QN QT QU Qc5 QbO QaF QaB.
Import QB3 Qqz Qbf Qec QeQ.
Import QcY QpO Qc0.
Import Qa6 QbD QvV.
Import QvW.
Import QbM QzN QBl Qoc Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBe QAE QhV.
Import Qfd QfH Qku QjF.
Import Qdm QbA QQ QBM Qkc QbL QZ.
Import QDN Qvd QsO Qev Qee QaU Qag Qac QbS.
Import QpP QoB.
Local Opaque evaluate.
Import Qck Qof QaS Qco Qau QeX Qbs Qaf QG.
Import SourceSemantics.
Import Qak Qao.
Import Qah Qcn Qbo QbH Qbt Qan Qa4.
Import QeS QrK Qof QbS Qck Qx8 QmT.
Import QoU Qbm QgH QEs QcY Qab.
Import QFs.
Import QOB QcD Q1y Qjx Q3l QeY Quk Qbp Qcc Q8e QbC Qaq QaC QaI QkX Qd3 Qca.
Import QhG QGR Q2e Qh8 Qay Qbc QaM Qbq.
Import QZ QnT Q4H.
Import asm.
Import panLang.
Import Qe2 QPi QKS.
Import Parameters.
Import Qly.
Import QtR Qnh Qo8 Qaa.
Import QBN QBO.
Import QIz Qbv Qqv QsR QbS QhN Qak Qav.
Import SourceSemantics Parameters.
Import Q6K.
Import Qpg.
Import QCH QmH.
Import Qvn QF4 QGk Qn4.
Import QG6 QaaW QaG.
Import Qsh.
Import QagD Qaou QpH Qab6.
Import QaoQ Qal5 QbFC.
Import QdO QcxM Qdb Qh8 Qb5.
Local Opaque guestAst guest_table evaluate.
Definition rlp_record_store_sites:=Eval vm_compute in
List.filter any_store (subs(function_body guestFn__rlp_validate_items_body)++subs(function_body guestFn_rlp_list_to_slices)).


Definition unlisted_rlp_store (q:prog 64):=match q with
|Store _ _=>negb(existsb(fun p=>bool_decide(p=q))rlp_record_store_sites)
|StoreByte _ _=>true|_=>false end.
Definition decoder_rlp_callees:=Eval vm_compute in grow_preparation 12 decoder_rlp_names.
Definition in_decoder_rlp:=member_name decoder_rlp_callees.
Example rlp_writers_closed:forallb(excluded_entry unlisted_rlp_store in_decoder_rlp)(functions guestAst)=true.
Proof.
vm_compute;repeat match goal with |-context[excluded_middle_informative ?P] =>
destruct(excluded_middle_informative P);try congruence end;reflexivity.
Qed.
Lemma rlp_member g:List.In g decoder_rlp_names ->in_decoder_rlp g=true.
Proof. intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Definition rlp_writes_miss {F}(en:state 64 F) addr:=forall a e u dst v,
List.In (Store a e) rlp_record_store_sites ->reached decoder_body en (Store a e) u ->
eval u a=Some(ValWord dst) ->eval u e=Some v ->misses_words addr dst(flatten v).
Theorem decoder_from_rlp_stores input ctxt s0 k site s args b ls rt addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start site s ->calls_here site(strlit "decode_account_from_leaf")args ->
QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->scratchStart<=w2n addr ->
rlp_writes_miss (set_locals ls(dec_clock s))addr ->table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros D start At Here Enter High Safe.
apply(decoder_high_writes input ctxt s0 k site s args b ls rt addr D At Here Enter High).
intros q u g xs body loc sh Visit Call In Entry.
assert(Cs:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ start Cs _ _ At)as C.
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C decoder_code L)as ->.
set(en:=set_locals ls(dec_clock s))in *;pose proof(path_code _ en C _ _ Visit)as Cu.
pose proof(excluded_body _ _ rlp_writers_closed u g xs body loc sh Cu Entry (rlp_member g In))as Checked.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Visit Call Entry)as AtBody.
split.
- intros a e st dst v Hit Dest Val.
pose proof(excluded_reach _ _ rlp_writers_closed _ (set_locals loc(dec_clock u)) _ _ Cu Checked Hit)as Listed.
cbn[unlisted_rlp_store]in Listed;apply Bool.negb_false_iff in Listed;apply existsb_exists in Listed as(p & Ip & Eq).
apply bool_decide_spec in Eq;subst p;exact(Safe a e st dst v Ip (reached_trans _ _ _ _ _ _ AtBody Hit) Dest Val).
- intros a e st dst Hit;pose proof(excluded_reach _ _ rlp_writers_closed _ (set_locals loc(dec_clock u)) _ _ Cu Checked Hit);discriminate.
Qed.
End QcxN.

Module QcPK.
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
Import Qqz QvA Qb5 QeQ QrM.
Open Scope N_scope.
Import Qfg Qpo QsZ Qaj QY QN QT QU Qc5 QbO QaF QaB.
Import QB3 Qqz Qbf Qec QeQ.
Import QcY QpO Qc0.
Import Qa6 QbD QvV.
Import QvW.
Import QbM QzN QBl Qoc Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBe QAE QhV.
Import Qfd QfH Qku QjF.
Import Qdm QbA QQ QBM Qkc QbL QZ.
Import QDN Qvd QsO Qev Qee QaU Qag Qac QbS.
Import QpP QoB.
Local Opaque evaluate.
Import Qck Qof QaS Qco Qau QeX Qbs Qaf QG.
Import SourceSemantics.
Import Qak Qao.
Import Qah Qcn Qbo QbH Qbt Qan Qa4.
Import QeS QrK Qof QbS Qck Qx8 QmT.
Import QoU Qbm QgH QEs QcY Qab.
Import QFs.
Import QOB QcD Q1y Qjx Q3l QeY Quk Qbp Qcc Q8e QbC Qaq QaC QaI QkX Qd3 Qca.
Import QhG QGR Q2e Qh8 Qay Qbc QaM Qbq.
Import QZ QnT Q4H.
Import asm.
Import panLang.
Import Qe2 QPi QKS.
Import Parameters.
Import Qly.
Import QtR Qnh Qo8 Qaa.
Import QBN QBO.
Import QIz Qbv Qqv QsR QbS QhN Qak Qav.
Import SourceSemantics Parameters.
Import Q6K.
Import Qpg.
Import QCH QmH.
Import Qvn QF4 QGk Qn4.
Import QG6 QaaW QaG.
Import Qsh.
Import QagD Qaou QpH Qab6.
Import QaoQ Qal5 QbFC.
Import QdO QcxM Qdb Qh8 Qb5.
Local Opaque guestAst guest_table evaluate.

Import QcxN Qbr QboY QCf QBG Qa5k QaI.
Definition push_locals:list(varname*shape):=[(strlit "after",One);(strlit "end",One);(strlit "top",One)].
Lemma parser_push_writes {F}(en:state 64 F) addr:
code en=guest_table ->tab_shaped push_locals en ->msg_scratch_avoids en addr ->
table_writes_separate allocate_and_save en addr.
Proof.
intros C Loc Room;unfold allocate_and_save.
apply(fresh_decall en _ _ _ _ push_locals [] 24 addr C);try reflexivity.
- exact Loc.
- intros h I;contradiction.
- exact(scratch_room en (n2w 24) addr C Room).
Qed.
Definition push_stores:=Eval vm_compute in List.filter any_store(subs save_frame).
Definition push_write(q:prog 64):=match q with Store a (Var Local k)=>
match fixed_offset(strlit "rec")a with Some _=>member_name(map strlit ["after";"end";"top"]) k|_=>false end|_=>false end.
Definition at_push(q:prog 64):=match q with DecCall k One f [Const n] _ =>
bool_decide(k=strlit "rec") && bool_decide(f=strlit "scratch_alloc") && (w2n n=?24)|_=>false end.
Definition decoder_push_names:=Eval vm_compute in grow_preparation 12 [strlit "decode_account_from_leaf"].
Definition decoder_push_call:=member_name decoder_push_names.
Example parser_push_cut:
forallb(cut_entry at_push push_write decoder_push_call)(functions guestAst)=true /\
before_cut at_push push_write decoder_push_call decoder_body=true.
Proof.
vm_compute;repeat match goal with |-context[excluded_middle_informative ?P] =>
destruct(excluded_middle_informative P);try congruence end;auto.
Qed.
Import QaV.
Example push_bindings:guest_sites at_push decoder_body=[allocate_and_save].
Proof. vm_compute;reflexivity. Qed.
Example marked_push_stores:forallb push_write push_stores=true.
Proof. vm_compute;reflexivity. Qed.
Definition slice_stores:=Eval vm_compute in List.filter any_store(subs(function_body guestFn_rlp_list_to_slices)).
Example parser_store_partition:rlp_record_store_sites=push_stores++slice_stores.
Proof. reflexivity. Qed.
Theorem decoder_parser_stores {F}(en:state 64 F) addr:
code en=guest_table ->
(forall x,reached decoder_body en allocate_and_save x ->tab_shaped push_locals x /\msg_scratch_avoids x addr) ->
(forall a e u dst v,List.In(Store a e)slice_stores ->reached decoder_body en(Store a e)u ->
eval u a=Some(ValWord dst) ->eval u e=Some v ->misses_words addr dst(flatten v)) ->
rlp_writes_miss en addr.
Proof.
intros C Push Slices a e u dst v Listed Visit Dest Value;rewrite parser_store_partition in Listed.
apply in_app_or in Listed as[Ip|Ip];[|exact(Slices _ _ _ _ _ Ip Visit Dest Value)].
assert(Bad:before_cut at_push push_write decoder_push_call(Store a e)=false).
{ cbn[before_cut at_push];assert(W:push_write(Store a e)=true)by(exact((proj1(forallb_forall _ _))marked_push_stores _ Ip)).
now rewrite W. }
destruct(reached_cut _ _ _ (proj1 parser_push_cut) _ _ _ _ C (proj2 parser_push_cut) Bad Visit)as(q & x & K & At & R).
pose proof(reached_selected at_push _ _ _ _ C At K)as Pick;rewrite push_bindings in Pick;destruct Pick as[<-|[]];destruct(Push x At)as(Sh & Room).
exact(proj1(parser_push_writes x addr(path_code _ _ C _ _ At) Sh Room) a e u dst v R Dest Value).
Qed.
End QcPK.

Module Qdia.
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
Import Qqz QvA Qb5 QeQ QrM.
Open Scope N_scope.
Import Qfg Qpo QsZ Qaj QY QN QT QU Qc5 QbO QaF QaB.
Import QB3 Qqz Qbf Qec QeQ.
Import QcY QpO Qc0.
Import Qa6 QbD QvV.
Import QvW.
Import QbM QzN QBl Qoc Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBe QAE QhV.
Import Qfd QfH Qku QjF.
Import Qdm QbA QQ QBM Qkc QbL QZ.
Import QDN Qvd QsO Qev Qee QaU Qag Qac QbS.
Import QpP QoB.
Local Opaque evaluate.
Import Qck Qof QaS Qco Qau QeX Qbs Qaf QG.
Import SourceSemantics.
Import Qak Qao.
Import Qah Qcn Qbo QbH Qbt Qan Qa4.
Import QeS QrK Qof QbS Qck Qx8 QmT.
Import QoU Qbm QgH QEs QcY Qab.
Import QFs.
Import QOB QcD Q1y Qjx Q3l QeY Quk Qbp Qcc Q8e QbC Qaq QaC QaI QkX Qd3 Qca.
Import QhG QGR Q2e Qh8 Qay Qbc QaM Qbq.
Import QZ QnT Q4H.
Import asm.
Import panLang.
Import Qe2 QPi QKS.
Import Parameters.
Import Qly.
Import QtR Qnh Qo8 Qaa.
Import QBN QBO.
Import QIz Qbv Qqv QsR QbS QhN Qak Qav.
Import SourceSemantics Parameters.
Import Q6K.
Import Qpg.
Import QCH QmH.
Import Qvn QF4 QGk Qn4.
Import QG6 QaaW QaG.
Import Qsh.
Import QagD Qaou QpH Qab6.
Import QaoQ Qal5 QbFC.
Import QdO QcxM Qdb Qh8 Qb5.
Local Opaque guestAst guest_table evaluate.

Import QcxN Qbr QboY QCf QBG Qa5k QaI.

Import alist.
Import QcPK QlP QlO QaM Qa9 QB0 QaV.
Definition push_shape x sh:=match tab_find push_locals x with Some expected=>bool_decide(sh=expected)|None=>true end.
Lemma push_shape_update {F}(s:state 64 F) x sh v:tab_shaped push_locals s ->
push_shape x sh=true ->shape_of v=sh ->tab_shaped push_locals(set_var x v s).
Proof.
intros P Ty <- y sy w Y Found;cbn[set_var set_locals locals]in Found;rewrite FLOOKUP_UPDATE in Found.
destruct(decide _)as[->|_];[injection Found as <-;unfold push_shape in Ty;rewrite Y in Ty;now apply bool_decide_spec in Ty|exact(P _ _ _ Y Found)].
Qed.
Lemma push_shape_run {F} p(s t:state 64 F) r:
shape_checked p=true ->tab_shaped push_locals s ->evaluate(p,s)=(r,t) ->resumes r ->tab_shaped push_locals t.
Proof.
intros Check P Run Ok x sh v X V.
pose proof(shape_checked_sound x p Check s t r Run Ok)as Same;unfold slot_shape in Same;rewrite V in Same.
destruct(FLOOKUP(locals s)x)as[w|]eqn:Old;[injection Same as ->;exact(P _ _ _ X Old)|discriminate].
Qed.
Lemma parser_lexical_shapes {F} p(s u:state 64 F) q:
shape_checked p=true ->decls_good push_shape p=true ->tab_shaped push_locals s ->
lreach p s q u ->tab_shaped push_locals u.
Proof.
intros S D P R;assert(I:shape_checked q=true /\decls_good push_shape q=true /\tab_shaped push_locals u).
{ induction R as[|a st b fin Visit IH Edge];[auto|destruct IH as(C & G & Ts)].
destruct Edge;cbn[shape_checked decls_good]in C,G;try discriminate C.
- apply andb_true_iff in G as[K G];split;[exact C|split;[exact G|eapply push_shape_update;eauto]].
- apply andb_true_iff in G;apply andb_true_iff in C;tauto.
- apply andb_true_iff in G as[_ G];apply andb_true_iff in C as[K C];split;[exact C|split;[exact G|exact(push_shape_run _ _ _ _ K Ts H Logic.I)]].
- apply andb_true_iff in G;apply andb_true_iff in C;destruct(negb _);tauto.
- auto.
- split;[exact C|split;[exact G|apply(push_shape_run _ (dec_clock s0) _ _ C Ts H2);destruct H3 as[->| ->];exact Logic.I]].
- destruct dst as[[sc nm]|];try destruct sc;discriminate C.
- apply andb_true_iff in G as[K G];split;[exact C|split;[exact G|eapply(push_shape_update (set_locals(locals s0)u));eauto]].
} tauto.
Qed.
Definition push_owner(d:funname*(list(varname*shape)*(prog 64*shape))):=
match collect_sites at_push(fst(snd(snd d)))with []=>true|_=>function_good push_shape d &&shape_checked(fst(snd(snd d)))end.
Example push_owners:forallb push_owner(functions guestAst)=true.
Proof. vm_compute;destruct(excluded_middle_informative (One=One));congruence. Qed.
Theorem decoder_push_shapes {F}(en x:state 64 F):
code en=guest_table ->reached decoder_body en allocate_and_save x ->tab_shaped push_locals x.
Proof.
intros C Hit;destruct(activation_split _ _ _ _ Hit)as[Inside|(site & s & f & args & b & ls & rt & At & Here & Entry & Inside)].
- pose proof(ProofBatch0073.QB0.selected_lexical_site _ _ _ _ at_push Inside eq_refl)as Bad;change(List.In allocate_and_save [])in Bad;contradiction.
- pose proof(ProofBatch0073.QB0.selected_lexical_site _ _ _ _ at_push Inside eq_refl)as Mark.
pose proof(path_code _ _ C _ _ At)as Cs.
destruct Entry as(vs & Args & Look & Clock);unfold lookup_code in Look;rewrite Cs in Look.
destruct(FLOOKUP guest_table f)as[[ps[body sh]]|]eqn:Fn in Look;[|discriminate Look].
destruct(_ && _)%bool eqn:OK in Look;[injection Look as <- <- <-|discriminate Look].
pose proof((proj1(forallb_forall _ _))push_owners _(guest_table_in f _ Fn))as Owner.
unfold push_owner in Owner;cbn[fst snd]in Owner;destruct(collect_sites at_push body);[contradiction|].
apply andb_true_iff in Owner as[G Shape];apply andb_true_iff in G as[Body Params].
refine(parser_lexical_shapes body _ x allocate_and_save Shape Body _ Inside).
intros key sy v T L;cbn[set_locals locals]in L.
rewrite FLOOKUP_FUPDATE_LIST,FLOOKUP_EMPTY in L;destruct(ALOOKUP _ _)as[w|]eqn:A;[injection L as ->|discriminate].
apply ALOOKUP_In in A;apply List.in_rev in A;apply andb_true_iff in OK as[_ OK];apply bool_decide_spec in OK.
pose proof((proj1(forallb_forall _ _))Params _(zip_shapes ps vs key v OK A))as K.
change(push_shape key(shape_of v)=true)in K;unfold push_shape in K;rewrite T in K;now apply bool_decide_spec in K.
Qed.

Definition decoder_parser_sites {F}(en:state 64 F) addr:=
(forall x,reached decoder_body en allocate_and_save x ->msg_scratch_avoids x addr) /\
(forall a e u dst v,List.In(Store a e)slice_stores ->reached decoder_body en(Store a e)u ->
eval u a=Some(ValWord dst) ->eval u e=Some v ->misses_words addr dst(flatten v)).
Theorem decoder_parser_sites_sound {F}(en:state 64 F) addr:
code en=guest_table ->decoder_parser_sites en addr ->rlp_writes_miss en addr.
Proof.
intros C [Room Slices];apply(decoder_parser_stores en addr C);[|exact Slices].
intros x At;split;[exact(decoder_push_shapes en x C At)|exact(Room x At)].
Qed.
End Qdia.

Module Qdib.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QkT Qae QEp Qa9 QB0 QaV QQ QN QJ Qaf Qan Qaa Qak QCf Qb5 QbH Qab QlP Qy7 Qn8 QFM QcB QcX QG.
Import SourceSemantics.
Open Scope N_scope.
Local Opaque guestAst guest_table evaluate.

Definition slice_descriptor_store (q:prog 64):=match q with
|Store(Op Add(Var Local arr::_))e=>bool_decide(arr=strlit "arr") &&
match e with
|Var Local t=>bool_decide(t=strlit "total")
|Op Add[Var Local p;Var Local off]=>bool_decide(p=strlit "p") &&bool_decide(off=strlit "off")
|_=>false end
|_=>false end.
Definition descriptor_owner(d:funname*(list(varname*shape)*(prog 64*shape))):=
match collect_sites slice_descriptor_store(fst(snd(snd d)))with
|[]=>true|_=>bool_decide(fst d=strlit "rlp_list_to_slices")end.
Example descriptor_owners:forallb descriptor_owner(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem descriptor_store_misses_gap input ctxt initial k root en u de dv dst v addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)root en ->
mapped en ->collect_sites slice_descriptor_store root=[] ->
slice_descriptor_store(Store de dv)=true ->reached root en(Store de dv)u ->
eval u de=Some(ValWord dst) ->eval u dv=Some v ->scratchStart<=w2n addr ->
misses_words addr dst(flatten v).
Proof.
intros Decls Origin M NoneAtRoot Mark Hit D V Gap.
destruct(activation_split _ _ _ _ Hit)as[Inside|(site & s & f & args & b & ls & rt & At & Here & Entry & Inside)].
- pose proof(ProofBatch0073.QB0.selected_lexical_site _ _ _ _ _ Inside Mark)as E;rewrite NoneAtRoot in E;contradiction.
- pose proof(ProofBatch0073.QB0.selected_lexical_site _ _ _ _ _ Inside Mark)as InBody.
pose proof(path_code _ _ (proj1 M) _ _ At)as C;pose proof Entry as(vs & _ & Look & _).
unfold lookup_code in Look;rewrite C in Look.
destruct(FLOOKUP guest_table f)as[[ps[body sh]]|]eqn:Fn in Look;[|discriminate Look].
destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
pose proof((proj1(forallb_forall _ _))descriptor_owners _(guest_table_in f _ Fn))as Owner.
unfold descriptor_owner in Owner;cbn[fst snd]in Owner;destruct(collect_sites slice_descriptor_store body);[contradiction|].
apply bool_decide_spec in Owner;subst f;destruct sl_lookup as(rf & Lk).
destruct(entry2w s _ _ _ _ _ args body ls rt Lk C Entry)as(-> & P & Len & ->).
pose proof(reached_child _ _ _ _ _ _ At(enter_child _ _ _ _ _ _ _ Here Entry))as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
destruct(sl_store_bound _ u 0 P Len de dv dst v Me
ltac:(cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)
ltac:(cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)
ltac:(intros y shape0 argv tl st Within;
destruct(initialized_allocation_room input ctxt initial k y shape0 argv tl st Decls
(reached_trans _ _ _ _ _ _ Origin(reached_trans _ _ _ _ _ _ Re(lreach_reached _ _ _ _ Within))))
as(hp & Ptr & _ & Hi & _);exists hp;split;[exact Ptr|split;[lia|exact Hi]])
Inside D V)as(_ & Below & Scalar).
apply flatten_one;[exact Scalar|intro E;subst addr;change(w2n heap_limit)with scratchStart in Below;lia].
Qed.
End Qdib.

Module Qdic.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbo QN QJ Qaf Qaa QaP QnX Qiy QOd Qd6 QnS Qd3 Qay QhL QiC Qan QiJ.
Open Scope N_scope.
Import QN5 Qj8 Q3S.
Import Qa5k QBG QG.
Definition parser_alloc_site(p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "scratch_alloc")|_=>false end.
Example parser_outside_arena_writers:
forallb(excluded_entry parser_alloc_site arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem depth_parser_order {F}(en st:state 64 F) cap:
code en=guest_table ->scratch_order cap(globals en) ->
reached depth_prepare en allocate_and_save st ->scratch_order cap(globals st).
Proof.
intros Code Init To.
assert(Prior:before_depth_marks en cap 0).
{ intros u sh tail At _;exact(depth_reached_order en u cap _ Code Init At eq_refl). }
assert(Walk:forall p s,reached depth_prepare en p s ->
(directly_safe p /\scratch_order cap(globals s)) \/excludes_site parser_alloc_site arena_family p=true).
{ intros p s Path;induction Path.
- left;exact(conj depth_locally_safe Init).
- pose proof(path_code _ _ Code _ _ Path)as C.
destruct IHPath as[(Safe & Range)|Closed].
+ destruct(arena_child_class _ _ _ _ H C Safe)as[Child|Writer].
* left;split;[exact Child|exact(depth_child_order en cap 0 Code Prior _ _ _ _ Path Safe Range H (N.le_0_l _))].
* right;destruct Writer as(f & args & ls & sh & In & _ & Enter & _).
exact(excluded_body parser_alloc_site arena_family parser_outside_arena_writers _ _ _ _ _ _ C Enter (arena_writer_allowed f In)).
+ right;exact(exclusion_step parser_alloc_site arena_family parser_outside_arena_writers _ _ _ _ C H Closed). }
destruct(Walk _ _ To)as[(_ & Good)|Bad];[exact Good|].
pose proof(excluded_reach _ _ parser_outside_arena_writers _ st _ st (path_code _ _ Code _ _ To) Bad(reached_root _ _))as E.
change(true=false)in E;discriminate.
Qed.
End Qdic.

Module Qdid.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qfj QaA QbP Qad QFM QcB Qae QcX QU QT QN QJ Qan Qaf Q3b QaT QaB QaI QG Qat.

Open Scope N_scope.
Local Opaque evaluate.

Import extra.
Import QboY QZ QF4 QbH QbS QpH Qak Qao QdO.
Local Opaque guestAst guest_table.


Import lemmas.
Import QaGj QaPM QbLh Q7F Q8u Qaa Qa9 Qdb QlQ QkW Qn8 Qui.

Import QbdH QPN QQR Q2O Qp2 QGk Qbv Qqv QsR Qab Qb5 Qav QCH Qn4 QQ.

Import Qarn Qavc Qazy.

Import QbVH QpS Qdv Quv.
Definition code_h_tail:=match code_root with DecCall _ _ _ _ tail=>tail|_=>Skip end.
Definition code_eq_tail:=match code_h_tail with Seq _(DecCall _ _ _ _ tail)=>tail|_=>Skip end.
Definition code_slice_tail:=match code_eq_tail with Seq(If _(DecCall _ _ _ _ tail)_)_=>tail|_=>Skip end.
Definition code_account_tail:=match code_eq_tail with Seq _(DecCall _ _ _ _ tail)=>tail|_=>Skip end.
Definition code_offset (k:varname)(i:N):exp 64:=Op asm.Add[Var Local k;Const(n2w i)].
Lemma code_offset_dst {F}(s:state 64 F) k i hp dst:has_word s k hp ->
eval s(code_offset k i)=Some(ValWord dst) ->dst=(hp+n2w i)%w.
Proof. intros H E;cbn[code_offset eval extra.OPT_MMAP]in E;rewrite H in E;cbn in E;
rewrite (proj1 WORD_ADD_0)in E;now injection E. Qed.

Theorem set_code_lexical_store input ctxt s0 k en u de dv dst v addr src n:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start code_root en ->has_word en(strlit "code")src ->has_word en(strlit "code_len")n ->
scratchStart<=w2n addr ->lreach code_root en(Store de dv)u ->eval u de=Some(ValWord dst) ->
eval u dv=Some v ->misses_words addr dst(flatten v).
Proof.
intros D start Origin Src Len High L Dest Value.
assert(C0:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(SrcU:has_word u(strlit "code")src)by(unfold has_word;rewrite(lreach_lkeep (strlit "code") code_root en _ u eq_refl L);exact Src).
assert(LenU:has_word u(strlit "code_len")n)by(unfold has_word;rewrite(lreach_lkeep (strlit "code_len") code_root en _ u eq_refl L);exact Len).
change(lreach(DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)]code_h_tail)en(Store de dv)u)in L.
apply lreach_deccall_inv in L;destruct L as[[Eq _]|(b & ls & rt & h & z & Entry & Run & Sh & Got & L)];[discriminate Eq|].
destruct(shape_word h Sh)as[hp ->].
set(x:=set_var(strlit "h")(ValWord hp)(set_locals(locals en)z))in *.
assert(HU:has_word u(strlit "h")hp).
{ unfold has_word;rewrite(lreach_lkeep (strlit "h") code_h_tail x _ u eq_refl L);unfold x;cbn[set_var set_locals locals];try rewrite FLOOKUP_UPDATE;reflexivity. }
assert(To:reached QG.entry_call start code_h_tail x)by
exact(reached_child _ _ _ _ _ _ Origin(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Run Sh Got)).
cbn[code_h_tail code_root function_body guestFn_set_code]in L;fold code_eq_tail in L.
apply lreach_seq_inv in L;destruct L as[[Eq _]|[L|(y & Hash & L)]];[discriminate Eq|sfree L|].
pose proof(reached_child _ _ _ _ _ _ To(seq_right_run _ _ _ _ Hash))as Mid.
apply lreach_deccall_inv in L;destruct L as[[Eq _]|(b1 & ls1 & rt1 & eq & z1 & E1 & R1 & Sh1 & Got1 & L)];[discriminate Eq|].
pose proof(reached_child _ _ _ _ _ _ Mid(continuation_run _ _ _ _ _ _ _ _ _ _ _ E1 R1 Sh1 Got1))as ToEq.
set(x1:=set_var(strlit "eq")eq(set_locals(locals y)z1))in *.
cbn[code_eq_tail code_h_tail code_root function_body guestFn_set_code]in L;fold code_slice_tail code_account_tail in L.
apply lreach_seq_inv in L;destruct L as[[Eq _]|[L|(y2 & Cond & L)]];[discriminate Eq| |].
- pose proof(reached_child _ _ _ _ _ _ ToEq(seq_left_run _ _ _))as IfAt.
apply lreach_if_inv in L;destruct L as[[Eq _]|(w & Guard & L)];[discriminate Eq|].
pose proof(reached_child _ _ _ _ _ _ IfAt(branch_run _ _ _ _ _ Guard))as Alloc.
destruct(negb(bool_decide(w=n2w 0)))eqn:Choose in Alloc,L;[|sfree L].
apply lreach_deccall_inv in L;destruct L as[[Eq _]|(bs & lsl & rts & sl & zs & Es & Rs & _ & _ & L)];[discriminate Eq|].
destruct(bounded_heap_room x1(n2w 16)addr(path_code _ _ C0 _ _ Alloc)
(initialized_allocation_room input ctxt s0 k _ _ _ _ _ D Alloc)High _ _ _ _ _ Es Rs)
as(base & -> & Bound & Apart).
assert(Sl:has_word u(strlit "sl")base).
{ unfold has_word;rewrite(lreach_lkeep (strlit "sl") code_slice_tail _ _ u eq_refl L);
cbn[set_var set_locals locals];try rewrite FLOOKUP_UPDATE;reflexivity. }
unfold code_slice_tail in L;apply lreach_seq_inv in L;destruct L as[[Eq _]|[L|(y3 & _ & L)]];[discriminate Eq| |].
+ destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & _).
change(FLOOKUP(locals u)(strlit "sl")=Some(ValWord dst))in Dest;rewrite Sl in Dest;injection Dest as <-.
change(FLOOKUP(locals u)(strlit "code")=Some v)in Value;rewrite SrcU in Value;injection Value as <-.
apply flatten_one;[eexists;reflexivity|change(w2n(n2w 16:word 64))with 16 in Apart;intro E;subst;lia].
+ apply lreach_seq_inv in L;destruct L as[[Eq _]|[L|(last & _ & L)]];[discriminate Eq| |sfree L].
destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & _).
pose proof(code_offset_dst u _ 8 base dst Sl Dest)as ->.
change(FLOOKUP(locals u)(strlit "code_len")=Some v)in Value;rewrite LenU in Value;injection Value as <-.
apply flatten_one;[eexists;reflexivity|intro E;subst addr;change(w2n(n2w 16:word 64))with 16 in Bound,Apart;
rewrite frame_slot_offset in Apart by lia;lia].
- pose proof(reached_child _ _ _ _ _ _ ToEq(seq_right_run _ _ _ _ Cond))as Acc.
apply lreach_deccall_inv in L;destruct L as[[Eq _]|(ba & la & ra & va & za & Ea & Ra & Sha & Gota & L)];[discriminate Eq|].
pose proof(reached_child _ _ _ _ _ _ Acc(continuation_run _ _ _ _ _ _ _ _ _ _ _ Ea Ra Sha Gota))as Tail.
unfold code_account_tail in L;apply lreach_seq_inv in L;destruct L as[[Eq _]|[L|(after & Copy & L)]];[discriminate Eq|sfree L|].
pose proof(reached_child _ _ _ _ _ _ Tail(seq_left_run _ _ _))as Cp.
destruct(initialized_copy_local_account input ctxt s0 k (strlit "a") _ after addr D Cp
(path_code _ _ C0 _ _ Cp) High Copy)as(base & A & Bound & _).
apply lreach_seq_inv in L;destruct L as[[Eq _]|[L|(last & _ & L)]];[discriminate Eq| |sfree L].
destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->).
pose proof(code_offset_dst _ _ 48 base dst A Dest)as ->.
change(FLOOKUP(locals after)(strlit "h")=Some v)in Value;rewrite HU in Value;injection Value as <-.
apply flatten_one;[eexists;reflexivity|intro E;subst addr;rewrite frame_slot_offset in High by(change scratchStart with 2952790016 in Bound;change(dimword 64)with 18446744073709551616;lia);lia].
Qed.
End Qdid.

Module Q3y.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QCc QzC QuQ QnN Qfb Qpk Qxx QBz QxC QjI QAJ QQR QUp QaaC Qaan QeS Qwi Qaao QAz Qqi QkG Q9U QlN Qoq Qow QG Qo0 QoD QyO QgQ Qb1 Qdk Qav Qak QQ QT QN QJ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst baselineSubmission with_budget.
Import Qan Qd3 Qo9 QpK Qn4 QoU QY QG QcxN QQR Qwi Qvn QPj QPM Qca QeS QaK QZ QnT Qaq Qa6 QaG QbH QbC Qaa Qaf QJ QU QbL QdL.
Import finite_map.
Import Qdia QcPK Qdib Qa5k QBG QkT QaV Qaou Qsh Qab.
Import Qdic Q3S Qd6 Qab6 Qao QdO.
Example slice_descriptor_marks:forallb slice_descriptor_store slice_stores=true.
Proof. reflexivity. Qed.
Import Qarn QbdH QbVH Qazy Qdid.
Import Qae2 Qagn Qa60 QcPf Qlr Q5R QxB.
Definition authorization_writer_site {F} site f b (en:state 64 F) addr:=
f<>strlit "decode_account_from_leaf" ->if bool_decide(f=strlit "increment_nonce") then journal_table_layouts (function_body guestFn_increment_nonce) en
else if bool_decide(f=strlit "set_code") then journal_table_layouts code_root en
else if bool_decide(f=strlit "htab_set") then sender_setter site=false ->recipient_setter site=false ->exists hp r,set_ready en hp r
else if bool_decide(f=strlit "recover_authority") then True else table_writes_separate b en addr.

Lemma cursor_order_for {F}(start en:state 64 F) rec cap:
panSem.code start=guest_table ->reached QG.entry_call start depth_prepare en ->
FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec<=cap ->
scratch_order cap(globals en).
Proof.
intros C Depth Cur Bound;destruct(reached_depth_record_order _ _ C Depth)as(_ & actual & Name & fp & sp & Fp & Sp & Range).
rewrite Cur in Name;injection Name as <-;exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
Qed.

Theorem decoder_at_depth_writes input ctxt s0 k en site s args b ls rt addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start depth_prepare en ->reached depth_prepare en site s ->
calls_here site(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
scratchStart<=w2n addr ->scratch_order(w2n addr)(globals en) ->
table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros D start Depth Within Here Enter Floor Order.
pose proof(reached_trans _ _ _ _ _ _ Depth Within)as At.
apply(decoder_from_rlp_stores input ctxt s0 k site s args b ls rt addr D At Here Enter Floor).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
apply(decoder_parser_sites_sound (set_locals ls(dec_clock s)) addr (proj1 Ms));split.
- intros x Push;pose proof Enter as(vs & _ & L & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) decoder_code L)as ->.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Within Here Enter)as Inside.
destruct(depth_parser_order en x (w2n addr)(Qaf.path_code _ _ (proj1 M) _ _ Depth) Order
(reached_trans _ _ _ _ _ _ Inside Push))as(fp & sp & Fp & Sp & Range).
exists fp,sp;split;[exact Fp|split;[exact Sp|split;[lia|right;lia]]].
- intros de dv u dst val Listed Visit Dest Value.
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) decoder_code L)as ->.
exact(descriptor_store_misses_gap input ctxt s0 k decoder_body (set_locals ls(dec_clock s)) u de dv dst val addr D
(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter) Ms
eq_refl ((proj1(forallb_forall _ _))slice_descriptor_marks _ Listed) Visit Dest Value Floor).
Qed.
Example nonce_declaration:FLOOKUP guest_table(strlit "increment_nonce")=
Some([(strlit "addr",One)],(function_body guestFn_increment_nonce,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem authorization_writer_sound input ctxt s0 k en entry site s f args b ls rt addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start depth_prepare en ->reached depth_prepare en deleg_body entry ->reached deleg_body entry site s ->
calls_here site f args ->QJ.entry_call s f args b ls rt ->
scratchStart<=w2n addr ->scratch_order(w2n addr)(globals en) ->
authorization_writer_site site f b (set_locals ls(dec_clock s))addr ->
table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros D start Depth Deleg Local Here Enter High Order Sites.
pose proof(reached_trans _ _ _ _ _ _ Deleg Local)as Within.
destruct(decide(f=strlit "decode_account_from_leaf"))as[->|Diff].
{ exact(decoder_at_depth_writes input ctxt s0 k en site s args b ls rt addr D Depth Within Here Enter High Order). }
specialize(Sites Diff);assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Depth Deleg)as Root.
destruct(bool_decide(f=strlit "increment_nonce"))eqn:Eq in Sites.
2:{ destruct(bool_decide(f=strlit "set_code"))eqn:Sc in Sites.
2:{ destruct(bool_decide(f=strlit "htab_set"))eqn:S in Sites.
2:{ destruct(bool_decide(f=strlit "recover_authority"))eqn:Rec in Sites;[|exact Sites].
apply bool_decide_spec in Rec;subst f;pose proof(reached_trans _ _ _ _ _ _ Root Local)as At.
assert(Fn:FLOOKUP guest_table(strlit "recover_authority")=Some([(strlit "auth",One)],(ra_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & Av & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (Qaf.path_code _ _ C _ _ At) Fn Look)as ->.
exact(initialized_recovery_writes input ctxt s0 k _ addr D (entry_reached _ _ _ _ _ _ _ _ _ At Here Enter) High). }
apply bool_decide_spec in S;subst f;apply(initialized_high_insertion input ctxt s0 k s args b ls rt addr D Enter
(entry_reached _ _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Root Local) Here Enter) High).
destruct(sender_setter site)eqn:Mark;[exact(sender_setter_ready input ctxt s0 k entry site s args b ls rt D Root Local Mark Here Enter)|].
destruct(recipient_setter site)eqn:Rec;[exact(recipient_setter_ready input ctxt s0 k entry site s args b ls rt D Root Local Rec Here Enter)|exact(Sites eq_refl eq_refl)]. }
apply bool_decide_spec in Sc;subst f.
destruct(delegation_set_code_entry entry s site args b ls rt
(Qaf.path_code _ _ C _ _ Root) Local Here Enter)as(-> & src & n & Src & Len & Small).
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Local Here Enter)as Inside.
apply(code_update_writes input ctxt s0 k entry _ n addr D Root Inside Len Small High).
{ split;[exact(initialized_journal_sites input ctxt s0 k code_root _ addr D (reached_trans _ _ _ _ _ _ Root Inside) High Sites)|intros de dv u dst v;exact(set_code_lexical_store input ctxt s0 k _ u de dv dst v addr src n
D (reached_trans _ _ _ _ _ _ Root Inside) Src Len High)]. }
intros q u xs body loc sh Visit Call E.
exact(decoder_at_depth_writes input ctxt s0 k en q u xs body loc sh addr D Depth
(reached_trans _ _ _ _ _ _ Deleg(reached_trans _ _ _ _ _ _ Inside Visit)) Call E High Order). }
apply bool_decide_spec in Eq;subst f.
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _
(Qaf.path_code _ _ C _ _ (reached_trans _ _ _ _ _ _ Root Local)) nonce_declaration L)as ->.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Local Here Enter)as Inside.
apply(initialized_nonce_writes input ctxt s0 k _ addr D (reached_trans _ _ _ _ _ _ Root Inside) High).
apply(nonce_journal_writers input ctxt s0 k entry _ addr D Root Inside High
(initialized_journal_sites input ctxt s0 k (function_body guestFn_increment_nonce) _ addr D
(reached_trans _ _ _ _ _ _ Root Inside) High Sites)).
intros q u xs body loc sh Visit Call E.
exact(decoder_at_depth_writes input ctxt s0 k en q u xs body loc sh addr D Depth
(reached_trans _ _ _ _ _ _ Deleg(reached_trans _ _ _ _ _ _ Inside Visit)) Call E High Order).
Qed.
End Q3y.

Module Q0p.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import finite_map.
Import QaDU QaNn QmH Qah Qcn QaK Qag Qaq Qca Qbr2 Qbo1 Qa60 Q3y Qae2 Qagn Qn4 QaPR Qaa QJ Qan Qaf QG QPj QdO Qazy QbdH QQ QN QT Qarn Qab Qav Qak Qxx Qao Qd3 QY QCH Q5R QxB.
Open Scope N_scope.
Local Opaque evaluate.

Theorem layout_writer_sites {F}(en:state 64 F):
code en=guest_table ->journal_table_layouts deleg_body en ->
forall site s f args b ls rt,reached deleg_body en site s ->calls_here site f args ->
delegation_unproved f=true ->f<>strlit "keccak256" ->QJ.entry_call s f args b ls rt ->
forall addr,authorization_writer_site site f b(set_locals ls(dec_clock s))addr.
Proof.
intros C Layout site s f args b ls rt Visit Here Class Diff Enter addr.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Visit Here Enter)as Inside.
assert(Child:journal_table_layouts b(set_locals ls(dec_clock s))).
{ intros q u g xs body loc sh L H K E;exact(Layout _ _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Inside L)H K E). }
unfold delegation_unproved in Class;apply existsb_exists in Class as(g & InG & Eq);apply bool_decide_spec in Eq;subst g.
cbn[List.map]in InG;destruct InG as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- intros _ _ _;exact(Layout site s _ args b ls rt Visit Here eq_refl Enter).
- intros _;exact Logic.I.
- intros _;destruct(delegation_set_code_entry _ _ _ _ _ _ _ C Visit Here Enter)as(-> & _);exact Child.
- intros _;pose proof Enter as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _
(path_code _ _ C _ _ Visit) nonce_declaration L)as ->;exact Child.
- intros FalseEq;contradiction.
- contradiction.
Qed.

Import QaHK QN5 Qax QrF.
End Q0p.

Module Qbav.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QZ Qyr QaDU QtL QaQ Qbm QaS Qah Qi7 Qai Qc7 Qk3 QY QeQ QJ Qaf QG Qag QQ QN QT Qab QeC Qbn Qad QaC Qae Qak QU.
Import Qav Qv5 Qax.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem opened_recipient_words input ctxt s0 k o ls rt t child (depth:state 64 HostMemory.HostMemory) lower msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start root_open o ->
QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]frame_open_body ls rt ->
evaluate(frame_open_body,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) ->
lower<=clock t ->memory_globals depth=memory_globals t ->has_word o(strlit "msg")msg ->
depth_recipient_words o msg ->
gas_cell depth child 112=Word msg /\depth_recipient_words depth msg.
Proof.
intros D start U P Ro Enter Run Time Same Arg (key & hp & H & Sized & Base & End & Slot).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
set(en:=set_locals ls(dec_clock o))in *.
assert(V:reached QG.entry_call start frame_open_body en).
{ eapply reached_child;[exact Ro|unfold root_open;apply bound_run with(rt:=rt);exact Enter]. }
pose proof(opening_uses_clock en t _ Run)as Step.
destruct(opening_entry_arenas start en (lower+1) Map (declaration_base _ _ _ D) U P V ltac:(lia))
as(h & fp & sp & (Ptr & _) & _ & Cap & _).
change(FLOOKUP(globals o)(strlit "heap_ptr")=Some(ValWord h))in Ptr.
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
destruct(opened_root_heap_words input ctxt s0 k o ls rt t child lower D U P Ro Enter Run Time msg Arg ltac:(lia))as(Field & Keep).
assert(C:code o=guest_table)by exact(path_code QG.entry_call start (evaluate_decls_functions _ guestAst s0 D) _ _ Ro).
pose proof(run_keeps_key _ _ opening_heap_table (frame_open_body,set_locals ls(dec_clock o)) C opening_heap_check _ t Run)as Heap.
assert(M:memory depth=memory t)by exact(f_equal fst Same).
assert(G:globals depth=globals t)by exact(f_equal snd Same).
split;[unfold gas_cell;rewrite M;exact Field|].
exists key,hp;split;[unfold heap_ptr_at;rewrite G,Heap;exact H|].
split;[exact Sized|split;[exact Base|split;[exact End|]]].
unfold gas_cell;rewrite M,Keep;[exact Slot|].
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qbav.

Module QcPL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qyr QaDU QtL QaQ Qbm QaS Qah Qi7 Qai Qc7 Qk3 QY QeQ QJ Qaf QG Qag QQ QN QT Qab QeC Qbn Qad QaC Qae Qak QU.
Import Q7j Qbh Qav Qk7 QZ QaZ Qa5 QmE QFk Qh1 Qqd Qpd Qfe Qax QcI QcU.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem system_route_open_empty input ctxt s0 k sc e w (o:state 64 HostMemory.HostMemory) msg lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start system_route sc ->lower<=clock sc ->has_word sc(strlit "m")msg ->
reached QG.entry_call start route_body e ->has_word e(strlit "msg")msg ->memory_globals e=memory_globals sc ->
follows_route to_ordinary route_body e (plain_route(strlit "process_message")) w ->memory o=memory w ->
exists te,empty_message o msg te.
Proof.
intros D start U P Rc Time Mc Re Me Same Route MemO.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(system_message_target start sc msg lower M (declaration_base _ _ _ D) Rc U P Time Mc)as(ptr & _ & Region & Field).
destruct(system_message_authorization input ctxt s0 k sc msg lower D Rc U P Time Mc)as(te & _ & TEnd & MEnd & E & Z).
assert(Gl:globals e=globals sc)by exact(f_equal snd Same).
assert(Mem:memory e=memory sc)by exact(f_equal fst Same).
pose proof(region_globals sc e msg Gl Region)as Reg.
assert(C:code e=guest_table)by exact(path_code _ _ (proj1 M) _ _ Re).
change(follows_route(out_path++[seq_first;conditional_no])route_body e (plain_route(strlit "process_message"))w)in Route.
destruct(follows_app _ _ _ _ _ _ Route)as(r & mid & Pre & Tail).
assert(Cell:gas_cell e msg 24=Word ptr)by(unfold gas_cell;rewrite Mem;exact Field).
destruct(output_prefix_target e mid r msg ptr C Me Reg Cell Pre)as(-> & _).
pose proof(route_tail_state _ _ _ Tail)as ->.
destruct Reg as(hp & fp & sp & Ptr & Ord & Ext).
destruct(output_prefix_heap e mid route_site hp fp sp C Ptr Ord Pre)as(_ & _ & _ & Keep).
exists te;split;[exact MEnd|split;[exact TEnd|]].
split;unfold gas_cell;rewrite MemO,Keep,Mem;[exact E|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|exact Z|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
Qed.
End QcPL.

Module Qa5P.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qyr QaDU QtL QaQ Qbm QaS Qah Qi7 Qai Qc7 Qk3 QY QeQ QJ Qaf QG Qag QQ QN QT Qab QeC Qbn Qad QaC Qae Qak QU.
Import Q7j Qav Qk7 QZ QaZ Qa5 QmE QFk Qh1 Qqd Qpd Qfe Qax QcI QcU.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import QcPL Qaax Q7x QanQ QaP.
Definition ordinary_open_origin {F}(start o:state 64 F)msg:=exists en w,
reached process_body en root_open o /\memory_globals o=memory_globals w /\
((reached QG.entry_call start create_route w /\has_word w(strlit "msg")msg /\reached create_route w process_body en) \/
(exists sc e,reached QG.entry_call start invoke_message sc /\has_word sc(strlit "m")msg /\
reached invoke_message sc route_body e /\has_word e(strlit "msg")msg /\memory_globals e=memory_globals sc /\
follows_route to_ordinary route_body e(plain_route(strlit "process_message"))w /\
reached(plain_route(strlit "process_message"))w process_body en)).
Theorem root_open_recipient_origin input ctxt s0 k o msg lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start root_open o ->lower<=clock o ->has_word o(strlit "msg")msg ->
(exists te,empty_message o msg te) \/ordinary_open_origin start o msg.
Proof.
intros D start U P Ro Time Omsg.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(reached_root_message_path start o msg C Ro Omsg)as(en & Ren & Men & Gen & Path).
destruct(recover_caller_path _ _ _ _ _ start en process_callers C Ren)as(site & w & m & I & Rw & Mw & Me & Gw & Pw).
unfold has_word in Me,Men;rewrite Men in Me;injection Me as <-.
assert(Data:memory_globals o=memory_globals w)by exact(eq_trans Gen Gw).
destruct I as[<-|[<-|[]]];[right;exists en,w;split;[exact Path|split;[exact Data|left;auto]]|].
destruct(recover_route _ _ _ _ start w ordinary_route_checked C Rw)as(e & Re & Route).
destruct(recover_caller_path _ _ _ _ _ start e route_callers C Re)as(c & sc & m & I & Rc & Mc & Msg & Gc & Pc).
pose proof(routed_local _ _ _ _ (strlit "msg") e w ordinary_route_checked(proj1 msg_routes_keep_pointer)(path_code _ _ C _ _ Re)Route)as L.
unfold has_word in Mw,Msg;rewrite Mw,Msg in L;injection L as ->.
destruct I as[<-|[<-|[]]].
- left;apply(system_route_open_empty input ctxt s0 k sc e w o _ lower D U P Rc);[|exact Mc|exact Re|exact Msg|exact Gc|exact Route|exact(f_equal fst Data)].
pose proof(lexical_reached _ _ _ _ _ _ _ (reached_root _ _)Route)as Steps.
pose proof(path_clock_bound _ _ _ _ Pc);pose proof(path_clock_bound _ _ _ _ Steps);
pose proof(path_clock_bound _ _ _ _ Pw);pose proof(path_clock_bound _ _ _ _ Path);lia.
- right;exists en,w;split;[exact Path|split;[exact Data|right;exists sc,e;auto 8]].
Qed.
End Qa5P.

Module QaZo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QZ Qyr QaDU QtL QaQ Qbm QaS Qah Qi7 Qai Qc7 Qk3 QY QeQ QJ Qaf QG Qag QQ QN QT Qab QeC Qbn Qad QaC Qae Qak QU.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qbav Qeq Qd3 QaP QaK Qcn QmH QKw.
Import Qa5P Qv5.
Definition ordinary_open_recipients {F}(start:state 64 F)lower:=forall o msg,
reached QG.entry_call start root_open o ->lower<=clock o ->has_word o(strlit "msg")msg ->
ordinary_open_origin start o msg ->(exists te,empty_message o msg te) \/depth_recipient_words o msg.
End QaZo.

Module Qa64.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QG Qd3 Qj8 Qck Qbm QbX QaDH Qaf Qan QaV Qay QeQ QaS Qao Qyr.
Import Q3S Qag Qac Qaa QQ.
Local Opaque evaluate guest_table guestAst.
Lemma returned_snapshot_data {F}(s t:state 64 F) v:evaluate(snapshot_body,s)=(Some(panSem.Return v),t) ->memory_globals t=memory_globals s.
Proof.
intro E;change(evaluate(panLang.Return(Var Global(strlit "journal_n")),s)=(Some(panSem.Return v),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(FLOOKUP _ _)in E;[|discriminate E].
destruct(_<=?_)in E;[injection E as _ <-;reflexivity|discriminate E].
Qed.
Theorem depth_preparation_origin {F}(start en:state 64 F):
code start=guest_table ->reached QG.entry_call start depth_prepare en ->
exists prep,reached QG.entry_call start preparation prep /\reached preparation prep depth_prepare en /\
memory_globals en=memory_globals prep.
Proof.
intros C Site;destruct depth_origins as((D & P) & Only).
destruct(reached_incoming _ _ _ D P QG.entry_call start en depth_prepare C eq_refl eq_refl Site eq_refl)
as(p & s & Seen & Edge & [Bad|(f & xs & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
assert(Inv:invokes_depth p=true)by(destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];exact Name).
pose proof(reached_selected _ _ _ _ _ C Seen Inv)as In;rewrite Only in In;destruct In as[<-|[]].
destruct checked_child_restore_parents as(_ & _ & _ & _ & A & B & D1 & E & G).
destruct(recover_sole_parent _ _ _ _ _ A C Seen eq_refl)as(u5 & P5 & X5).
destruct(recover_sole_parent _ _ _ _ _ B C P5 eq_refl)as(u6 & P6 & X6).
destruct(recover_sole_parent _ _ _ _ _ D1 C P6 eq_refl)as(u7 & P7 & X7).
destruct(recover_sole_parent _ _ _ _ _ E C P7 eq_refl)as(u8 & P8 & X8).
exists u8;split;[exact P8|split].
- refine(reached_child _ _ _ _ _ _ _ Edge).
refine(reached_child _ _ _ _ _ _ _ X5).
refine(reached_child _ _ _ _ _ _ _ X6).
refine(reached_child _ _ _ _ _ _ _ X7).
exact(reached_child _ _ _ _ _ _ (reached_root _ _) X8).
- assert(G5:memory_globals s=memory_globals u5)by(unfold error_binding in X5;inversion X5;subst;reflexivity).
assert(G6:memory_globals u5=memory_globals u6)by(unfold reservoir_binding in X6;inversion X6;subst;reflexivity).
assert(G7:memory_globals u6=memory_globals u7).
{ pose proof(path_code _ _ C _ _ P7) as Cu.
assert(Fn:FLOOKUP guest_table(strlit "state_snapshot")=Some([],(snapshot_body,One)))by(vm_compute;reflexivity).
unfold snapshot_arm in X7;inversion X7;subst;
match goal with En:QJ.entry_call _ _ _ _ _ _ |- _=>destruct En as(vs & Args & L & _);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cu Fn L)as Eq end.
- discriminate Eq.
- subst;match goal with H:evaluate(_,_)=(Some(panSem.Return _),_)|-_=>exact(returned_snapshot_data _ _ _ H)end. }
assert(G8:memory_globals u7=memory_globals u8)by(inversion X8;subst;reflexivity).
change(memory_globals s=memory_globals u8);now rewrite G5,G6,G7,G8.
Qed.
End Qa64.

Module Qa65.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QZ Qyr QaDU QtL QaQ Qbm QaS Qah Qi7 Qai Qc7 Qk3 QY QeQ QJ Qaf QG Qag QQ QN QT Qab QeC Qbn Qad QaC Qae Qak QU.
Import Qav Qv5 Qax.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qa64 QaDH QkN Qd3 Q56 QgL.
Theorem preparation_returned_open {F}(start prep:state 64 F):
code start=guest_table ->reached QG.entry_call start preparation prep ->
exists o ls rt child t msg,
reached QG.entry_call start root_open o /\
QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]frame_open_body ls rt /\
evaluate(frame_open_body,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) /\
prep=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\has_word o(strlit "msg")msg.
Proof.
intros C P.
destruct preparation_origins as(_ & Mid & Upper);destruct checked_child_restore_parents as(_ & _ & _ & _ & _ & _ & _ & _ & First).
destruct(recover_sole_parent _ _ _ _ _ First C P eq_refl)as(v & Pv & Ev).
unfold Qbm.after_open_site in Ev;inversion Ev;subst.
destruct(recover_sole_parent _ _ _ _ _ Mid C Pv eq_refl)as(w & Pw & Ew).
unfold root_open_cont in Ew;inversion Ew;subst.
match goal with Run:evaluate(Skip,_)=(None,_)|-_=>rewrite evaluate_eqn in Run;injection Run as <- end.
destruct(recover_sole_parent _ _ _ _ _ Upper C Pw eq_refl)as(o & Ro & Edge).
pose proof(path_code _ _ C _ _ Ro)as Co.
unfold root_open in Edge;inversion Edge;subst;
match goal with Ent:QJ.entry_call o _ _ ?b ?ls ?rt |- _=>destruct(frame_open_entry o b ls rt Co Ent)as(Eb & msg & Msg) end.
- exfalso;assert(Mk:open_cont_mark root_open_cont=true)by(vm_compute;reflexivity).
rewrite Eb in Mk;vm_compute in Mk;discriminate Mk.
- subst;match goal with Sh:shape_of ?v=One |- _=>destruct(shaped_one v Sh)as(child & ->) end.
match goal with E:evaluate(frame_open_body,set_locals ?ls(dec_clock o))=(Some(panSem.Return(ValWord child)),?z),Ent:QJ.entry_call o _ _ _ ?ls ?rt |- _=>
exists o,ls,rt,child,z,msg end.
split;[exact Ro|split;[assumption|split;[assumption|auto]]].
Qed.
End Qa65.

Module Qa1W.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QZ Qyr QaDU QtL QaQ Qbm QaS Qah Qi7 Qai Qc7 Qk3 QY QeQ QJ Qaf QG Qag QQ QN QT Qab QeC Qbn Qad QaC Qae Qak QU.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qbav Qeq Qd3 QaP QaK Qcn QmH QKw.
Import Qa5P Qv5.
Import QaZo Qa65.
Theorem prepared_positive_recipient input ctxt s0 k prep (depth:state 64 HostMemory.HostMemory) lower ev msg te count:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
ordinary_open_recipients start(lower+1) ->reached QG.entry_call start preparation prep ->lower<=clock prep ->memory_globals depth=memory_globals prep ->
active_child depth ev ->gas_cell depth ev 112=Word msg ->gas_cell depth msg 8=Word te ->
gas_cell depth te 152=Word count ->count<>n2w 0 ->depth_recipient_words depth msg.
Proof.
intros D start U P Cases At Time Same Active Message Env Count Pos.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(preparation_returned_open start prep C At)as(o & ls & rt & child & t & m & Ro & Enter & Run & -> & Named).
change(lower<=clock t)in Time;rename Time into T.
change(memory_globals depth=memory_globals t)in Same.
destruct(opened_root_layout input ctxt s0 k o ls rt t child lower D U P Ro Enter Run T)as(_ & _ & Ev & _).
assert(G:globals depth=globals t)by exact(f_equal snd Same).
unfold active_child in Active;rewrite G,Ev in Active;injection Active as <-.
pose proof(opening_uses_clock _ _ _ Run)as Step.
change(clock t<clock o-1)in Step.
assert(To:lower+1<=clock o)by lia.
assert(Choice:(exists env,empty_message o m env) \/depth_recipient_words o m).
{ destruct(root_open_recipient_origin input ctxt s0 k o m (lower+1) D U P Ro To Named)as[Empty|Ordinary];[now left|exact(Cases o m Ro To Named Ordinary)]. }
destruct Choice as[(env & Empty)|Recipient].
- destruct(opened_system_environment input ctxt s0 k o ls rt t child lower D U P Ro Enter Run T m env Named Empty)
as(Link & _ & _ & E & Z).
assert(M:memory depth=memory t)by exact(f_equal fst Same).
unfold gas_cell in Message,Env,Count;rewrite M in Message,Env,Count.
unfold gas_cell in Link,E,Z;rewrite Link in Message;injection Message as <-.
rewrite E in Env;injection Env as <-;rewrite Z in Count;injection Count as <-;contradiction.
- destruct(opened_recipient_words input ctxt s0 k o ls rt t child depth lower m
D U P Ro Enter Run T Same Named Recipient)as(Link & Words).
rewrite Link in Message;injection Message as <-;exact Words.
Qed.
End Qa1W.

Module QIx.
Import Base.
Import words.
Import panSem.
Import QY QcQ QaQ.

Definition message_sender_region {F}(s:state 64 F)(bs tx msg fence first:word 64):Prop:=
exists from (regions:word 64->N->Prop),gas_cell s msg 16=Word from /\owned_query 20 regions from /\
runtime_tables_owning s bs tx msg fence first regions.

Import Qbk Qad QpZ QZ.
Open Scope N_scope.

Lemma message_sender_older {F}(s t:state 64 F)bs tx msg fence first h top:
message_sender_region s bs tx msg fence first ->table_heap_frame s t h top ->
w2n msg+176<=w2n h ->message_sender_region t bs tx msg fence first.
Proof.
intros(sender & regions & Cell & Query & Group) Frame Limit.
pose proof Group as(h0 & os & fs & ws & H0 & A & _).
pose proof(eq_trans(eq_sym H0)(table_heap_before _ _ _ _ Frame))as Eq;injection Eq as <-.
exists sender,regions;split.
- unfold gas_cell;rewrite(table_older_words _ _ _ _ Frame);[exact Cell|rewrite frame_slot_offset by(pose proof(w2n_lt h0);lia);lia].
- split;[exact Query|exact(reserved_tables_across_older_frame s t bs tx msg fence first h0 top regions Group H0
(table_heap_after _ _ _ _ Frame) (table_heap_aligned _ _ _ _ Frame) (table_heap_span _ _ _ _ Frame) (table_block_pointer _ _ _ _ Frame)
(table_transaction_pointer _ _ _ _ Frame)(table_memory_domain _ _ _ _ Frame)(table_byte_order _ _ _ _ Frame)(table_older_words _ _ _ _ Frame))].
Qed.
End QIx.

Module QHB.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QM2 QU0 Qpw Qfy QbJ Qas QdH QbZ Qap Qad QcL QG QJ Qa5 Qbh Qez Qaa Qax QaP Qai Qby QU QN QT QQ Qak Qaf Qab.
Open Scope N_scope.




Import Qd4 QKF.
Import Qy4 QAr Qhv Qafv QY Qae.
Definition environment_input_recipient {F}(e:state 64 F)(bs:word 64):=
exists tx key,has_word e(strlit "tx")tx /\gas_cell e tx 152=panSem.Word key /\
(key=n2w 0 \/w2n sponge_frontier<=w2n key /\w2n key+20<=w2n bs).

Lemma warmed_input_recipient {F}(e site:state 64 F) msg bs:
warmed_recipient site msg(environment_recipient_value e) ->
environment_input_recipient e bs ->
warmed_recipient site msg(fun key=>key=n2w 0 \/sourceBase<=w2n key /\w2n key+20<=w2n bs).
Proof.
intros(key & Target & Dest & Safe & FromTx)(tx & actual & Named & Cell & Range).
specialize(FromTx tx Named);rewrite Cell in FromTx;injection FromTx as <-.
exists actual;split;[exact Target|split;[exact Dest|]];destruct Range as[Zero|Range];[now left|].
destruct Safe as[Zero|Low];[now left|right;lia].
Qed.

Import QoJ QfS Qcm Qaw.
Import Qk3 QY.
Import QIx.
Definition warmed_catalog_range {F}(start site:state 64 F) bo arr pl rows n bs c protected:=
exists tx log buf directory floor fence e,
reached QG.entry_call start environment_allocation e /\reached environment_allocation e invoke_message site /\heap_ptr_at e fence /\
FLOOKUP(globals site)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals site)builder_key=Some(ValWord buf) /\
w2n buf+64<=w2n tx /\w2n arr+128<=floor /\
active_block_transaction_tables site bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before site bs pl rows n bo arr tx log buf c directory floor(w2n fence) /\
wrapper_scan_seed site bs pl rows n bo arr tx log buf c directory floor fence /\
(forall msg first,warmed_message_tables site msg fence first ->message_tables_owning site bs tx msg fence first
(with_receipt_region(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)protected arr) /\cold_message_rows site bs tx fence /\storage_before site tx fence) /\
exists msg first,has_word site(strlit "m")msg /\warmed_message_tables site msg fence first /\(exists gas,gas_cell site msg 40=Word gas /\w2n gas<=16777216) /\message_sender_region site bs tx msg fence first /\(gas_cell site msg 24=Word(n2w 0) ->empty_message site msg fence) /\warmed_recipient site msg(fun key=>key=n2w 0 \/sourceBase<=w2n key /\w2n key+20<=w2n bs).

Lemma warmed_catalog_regular_cap {F}(start site:state 64 F)bo arr pl rows n bs c protected msg:
warmed_catalog_range start site bo arr pl rows n bs c protected ->has_word site(strlit "m")msg ->
exists gas,gas_cell site msg 40=Word gas /\w2n gas<=16777216.
Proof.
intros (tx & log & buf & dir & floor & fence & e & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & m & first & Named & _ & Cap & _) Ptr.
unfold has_word in Named,Ptr;rewrite Ptr in Named;injection Named as <-;exact Cap.
Qed.
End QHB.

Module QbV1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qyr QaDU QtL QaQ Qbm QaS Qah Qi7 Qai Qc7 Qk3 QY QeQ QJ Qaf QG Qag QQ QN QT Qab QeC Qbn Qad QaC Qae Qak QU.
Import Q7j Qbh Qav Qk7 QZ QaZ Qa5 QmE QFk Qh1 Qqd Qpd Qfe Qax QcI QcU.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qaa Qbh QaP Qrj QrJ QHB QAr Qcm Qhv.
Local Lemma positive_source_key (key:word 64):sourceBase<=w2n key ->key<>n2w 0.
Proof. intros Low ->;vm_compute in Low;intuition congruence. Qed.

Theorem invoke_open_recipient {F}(start sc e w o:state 64 F)msg lower bo arr pl rows n bs c protected:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start invoke_message sc ->lower<=clock sc ->has_word sc(strlit "m")msg ->
warmed_catalog_range start sc bo arr pl rows n bs c protected ->
reached invoke_message sc route_body e ->memory_globals e=memory_globals sc ->
follows_route to_ordinary route_body e(plain_route(strlit "process_message"))w ->memory_globals o=memory_globals w ->
(exists te,empty_message o msg te) \/depth_recipient_words o msg.
Proof.
intros M B U P Rc Time Mc Cat Entry G0 Route Out.
destruct Cat as(tx & log & buf & dir & floor & fence & anchor & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Install &
mv & first & Named & Warm & _ & _ & Empty & key & Target & (Dest & _) & Safe).
unfold has_word in Named,Mc;rewrite Mc in Named;injection Named as <-.
destruct(Install msg first Warm)as((top & old & fresh & warm & H & A & Cap & Bs & Tx & Fence & Msg & Top & _) & _).
assert(Reg:allocated_region sc msg).
{ apply(local_transaction_region_at_call start sc msg M);[|exact Rc|exact Mc].
intros en R Before;eapply (paired_earlier_constructors start lower M B U P);[right;reflexivity|exact R|lia]. }
destruct(region_globals sc e msg (f_equal snd G0) Reg)as(hp & fp & sp & Ptr & Ord & Ext).
assert(Me:memory e=memory sc)by exact(f_equal fst G0).
assert(Ge:globals e=globals sc)by exact(f_equal snd G0).
pose proof(proj1 Ptr)as He;unfold heap_ptr_at in H;rewrite Ge,H in He;injection He as <-.
assert(C:code e=guest_table)by exact(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Rc Entry)).
change(follows_route(out_path++[seq_first;conditional_no])route_body e(plain_route(strlit "process_message"))w)in Route.
destruct(follows_app _ _ _ _ _ _ Route)as(r & mid & Pre & Tail).
destruct(output_prefix_slot e mid r C Pre)as(_ & ->).
pose proof(route_tail_state _ _ _ Tail)as ->.
destruct(output_prefix_heap e mid route_site top fp sp C Ptr Ord Pre)as(New & _ & Grow & Keep).
assert(Mo:memory o=memory mid)by exact(f_equal fst Out).
assert(Go:globals o=globals mid)by exact(f_equal snd Out).
destruct Safe as[Zero|(Low & High)].
- left;rewrite Zero in Target;destruct(Empty Target)as(Sized & Gap & Link & Z).
exists fence;split;[exact Sized|split;[exact Gap|]];split;unfold gas_cell;rewrite Mo,Keep,Me;
[exact Link|rewrite frame_slot_offset by(pose proof(w2n_lt top);lia);lia|exact Z|rewrite frame_slot_offset by(pose proof(w2n_lt top);lia);lia].
- assert(Ne:key<>n2w 0)by exact(positive_source_key key Low).
right;exists key,(heap_next top(n2w 96));split;[unfold heap_ptr_at;rewrite Go;exact(proj1 New)|].
split;[lia|split;[exact Low|split;[lia|]]];unfold gas_cell;rewrite Mo,Keep,Me;[exact(Dest Ne)|].
rewrite frame_slot_offset by(pose proof(w2n_lt top);lia);lia.
Qed.
End QbV1.

Module Qxr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qyr QaDU QtL QaQ Qbm QaS Qah Qi7 Qai Qc7 Qk3 QY QeQ QJ Qaf QG Qag QQ QN QT Qab QeC Qbn Qad QaC Qae Qak QU.
Import Q7j Qbh Qav Qk7 QZ QaZ Qa5 QmE QFk Qh1 Qqd Qpd Qfe Qax QcI QcU.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qaa Qbh QaP Qrj QrJ QHB QAr Qcm Qhv.

Import QbV1 QaZo Qa5P Qu0.
Definition invocation_warming_catalogs {F}(start:state 64 F)lower:=forall sc,
reached QG.entry_call start invoke_message sc ->lower<=clock sc ->
exists bo arr pl rows n bs c protected,warmed_catalog_range start sc bo arr pl rows n bs c protected.
Definition creation_authorization_environment {F}(start:state 64 F)lower:=forall w msg,
reached QG.entry_call start create_route w ->lower<=clock w ->has_word w(strlit "msg")msg ->
(exists te,empty_message w msg te) \/depth_recipient_words w msg.
Lemma recipient_words_same {F}(s t:state 64 F)msg:
memory_globals t=memory_globals s ->depth_recipient_words s msg ->depth_recipient_words t msg.
Proof.
intros D (key & hp & H & Msg & Low & High & Slot).
exists key,hp;split;[unfold heap_ptr_at;rewrite(f_equal snd D:globals t=globals s);exact H|].
split;[exact Msg|split;[exact Low|split;[exact High|unfold gas_cell;rewrite(f_equal fst D:memory t=memory s);exact Slot]]].
Qed.
Theorem catalog_open_recipients {F}(start:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
invocation_warming_catalogs start lower ->creation_authorization_environment start lower ->ordinary_open_recipients start lower.
Proof.
intros M B U P Catalog Create o msg Ro Time Name (en & w & Path & Same & [Creation|Call]).
pose proof(path_clock_bound _ _ _ _ Path)as ToOpen.
- destruct Creation as(Rw & Mw & Pw);pose proof(path_clock_bound _ _ _ _ Pw).
destruct(Create w msg Rw ltac:(lia) Mw)as[(te & Empty)|Words].
+ left;exists te;unfold empty_message,gas_cell;rewrite(f_equal fst Same:memory o=memory w);exact Empty.
+ right;exact(recipient_words_same w o msg Same Words).
- destruct Call as(sc & e & Rc & Mc & Entry & Me & G & Route & Pw).
pose proof(path_clock_bound _ _ _ _ Path);pose proof(path_clock_bound _ _ _ _ Pw);
pose proof(lexical_clock _ _ _ _ _ Route);pose proof(path_clock_bound _ _ _ _ Entry).
assert(T:lower<=clock sc)by lia.
destruct(Catalog sc Rc T)as(bo & arr & pl & rows & n & bs & c & prot & Cat).
exact(invoke_open_recipient start sc e w o msg lower bo arr pl rows n bs c prot M B U P Rc T Mc Cat Entry G Route Same).
Qed.
End Qxr.

Module Qjz.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import finite_map.
Import QaDU QaNn QmH Qah Qcn QaK Qag Qaq Qca Qbr2 Qbo1 Qa60 Q3y Qae2 Qagn Qn4 QaPR Qaa QJ Qan Qaf QG QPj QdO Qazy QbdH QQ QN QT Qarn Qab Qav Qak Qxx Qao Qd3 QY QCH Q5R QxB.
Open Scope N_scope.
Local Opaque evaluate.

Import QaHK Qax QrF Q0p QbH QQR QPM QaDU Qd6 Qca QPj QF4 QGk QYB.
Import QaS QeQ Qai Qc7 Qa1W QaZo Qxr.
Definition depth_authorizations {F}(en:state 64 F):=forall ev msg te count,
active_child en ev ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->
gas_cell en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->gas_cell en msg 8=panSem.Word te ->
gas_cell en te 152=panSem.Word count ->count<>n2w 0 ->forall entry,
reached depth_prepare en deleg_body entry ->depth_recipient_words en msg /\authorization_source_rows entry.
End Qjz.

Module Qdie.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QZ Qla Qcj QyW Qlv Qcn Qah Qaq Qkx QcM QJ Qaf QN QT Qg9 Qqy Qa9 QbH QlP QlM QqF Qbo Qan.

Open Scope N_scope.

 
Fixpoint ev_stores_avoid_handles_buf (se:senv)(p:prog 64):bool:=
match p with
|Seq a b|If _ a b=>ev_stores_avoid_handles_buf se a && ev_stores_avoid_handles_buf se b
|While _ b=>ev_stores_avoid_handles_buf se b
|Dec key sh _ b|DecCall key sh _ _ b=>ev_stores_avoid_handles_buf((key,sh)::se)b
|Call(Some(_,Some(_,(key,b))))_ _=>ev_stores_avoid_handles_buf(srem key se)b
|Store dst value=>match ev_offset dst with
|None=>true
|Some offset=>match vsize se value with
|Some count=>(w2n offset+8*count<=?8) ||
((48<=?w2n offset) && (w2n offset+8*count<=?168)) ||
((184<=?w2n offset) && (w2n offset+8*count<=?232)) ||
((240<=?w2n offset) && (w2n offset+8*count<=?280))
|None=>false
end
end
|_=>true
end.

Local Lemma ev_stores_avoid_handles_step_buf {F} p(s:state 64 F) q u se:
ev_stores_avoid_handles_buf se p=true ->sok se s ->lchild p s q u ->
exists se',ev_stores_avoid_handles_buf se' q=true /\sok se' u.
Proof.
intros Check Shape Step;destruct Step;cbn[ev_stores_avoid_handles_buf]in Check.
- exists((x,sh)::se);split;[exact Check|exact(sok_cons _ _ _ _ _ Shape(eq_sym H0))].
- exists se;apply andb_true_iff in Check;tauto.
- exists se;apply andb_true_iff in Check as[_ Right];split;[exact Right|].
exact(sok_SP se s u Shape(run_keeps_shapes(p,s)None u H (or_introl eq_refl))).
- exists se;apply andb_true_iff in Check as[Left Right];split;[destruct(negb _);assumption|exact Shape].
- exists se;exact(conj Check Shape).
- exists se;split;[exact Check|].
exact(sok_SP se(dec_clock s)u Shape(run_keeps_shapes(p,dec_clock s)r u H2
ltac:(destruct H3 as[->| ->];[left|right;right];reflexivity))).
- exists(srem key se);split;[exact Check|].
apply(sok_rem se s _ key Shape);intros x Apart.
rewrite set_var_key by(intro Eq;apply Apart;exact(eq_sym Eq));reflexivity.
- exists((key,sh)::se);split;[exact Check|].
exact(sok_cons se(set_locals(locals s)u)key sh val Shape H1).
Qed.

Local Lemma ev_stores_avoid_handles_at_buf {F} root(start s:state 64 F) se p:
ev_stores_avoid_handles_buf se root=true ->sok se start ->lreach root start p s ->
exists se',ev_stores_avoid_handles_buf se' p=true /\sok se' s.
Proof.
intros Check Shape At.
induction At as[|a u b t Path [se' [Ok Exact]] Edge];[exists se;auto|].
exact(ev_stores_avoid_handles_step_buf a u b t se' Ok Exact Edge).
Qed.

Theorem lexical_ev_store_avoids_handles_buf {F} root(start s:state 64 F) se dst value offset v:
ev_stores_avoid_handles_buf se root=true ->sok se start ->
lreach root start (Store dst value) s ->
ev_offset dst=Some offset ->eval s value=Some v ->
w2n offset+8*LENGTH(flatten v)<=8 \/
(48<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=168) \/
(184<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=232) \/
(240<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=280).
Proof.
intros Check Shape At Offset Value.
destruct(ev_stores_avoid_handles_at_buf root start s se _ Check Shape At)as(se' & Test & Exact).
cbn[ev_stores_avoid_handles_buf]in Test;rewrite Offset in Test.
destruct(vsize se' value)as[count|]eqn:Size;[|discriminate Test].
rewrite(vsize_sound se' s value v count Exact Value Size).
rewrite !orb_true_iff, !andb_true_iff, !N.leb_le in Test; tauto.
Qed.
Local Example precompile_handle_table_buf:
forallb(fun item=>negb(precompile_reachable(fst item)) ||
ev_stores_avoid_handles_buf(fst(snd item))(fst(snd(snd item))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate guest_table.
Local Strategy opaque [precompile_reachable].
Local Lemma entered_handle_check_buf {F}(s:state 64 F) f args body ls rt:
code s=guest_table ->precompile_reachable f=true ->
QJ.entry_call s f args body ls rt ->ev_stores_avoid_handles_buf(params f)body=true.
Proof.
intros Code Reach(vs & Args & Lookup & Tick).
unfold lookup_code in Lookup;rewrite Code in Lookup.
destruct(FLOOKUP guest_table f)as[[ps[p result_shape]]|]eqn:D;[|discriminate Lookup].
destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
pose proof(proj1(forallb_forall _ _)precompile_handle_table_buf _
(QlP.guest_table_in _ _ D))as Checked.
cbn[fst snd]in Checked;rewrite Reach in Checked.
unfold params;rewrite D;exact Checked.
Qed.

Import Qwz Q2L.
Theorem precompile_handle_store_buf {F}
(caller u:state 64 F) f args body ls rt e value offset dst v ev off:
code caller=guest_table ->portable_precompile f=true ->
QJ.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
reached body(set_locals ls(dec_clock caller))(Store e value)u ->
frame_record ev ->(off=24 \/ off=32 \/ off=40) ->
ev_offset e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->
misses_words (ev+n2w off)%w dst(flatten v).
Proof.
intros Code Name Entry Active Visit Record Outside Offset Address Value.
pose proof(portable_precompile_keeps_active caller f args body ls rt ev Code Name Entry Active _ _ Visit)
as At.
rewrite(ev_offset_eval u e offset ev dst Offset At Address).
assert (Safe : w2n offset+8*LENGTH(flatten v)<=8 \/
(48<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=168) \/
(184<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=232) \/
(240<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=280)).
{
destruct(activation_split body(set_locals ls(dec_clock caller))_ _ Visit)
as[Within|(p & s & g & actual & b & als & art & Site & Here & Call & Within)].
- exact(lexical_ev_store_avoids_handles_buf body(set_locals ls(dec_clock caller))u(params f)e value offset v
(entered_handle_check_buf caller f args body ls rt Code(portable_precompile_reachable f Name)Entry)
(entry_sok caller f args body ls rt Code Entry)Within Offset Value).
- assert(Cs:code s=guest_table).
{ exact(path_code body(set_locals ls(dec_clock caller))Code p s Site). }
pose proof(portable_precompile_callees caller f args body ls rt Code Name Entry p s g actual Site Here)
as Reach.
exact(lexical_ev_store_avoids_handles_buf b(set_locals als(dec_clock s))u(params g)e value offset v
(entered_handle_check_buf s g actual b als art Cs Reach Call)
(entry_sok s g actual b als art Cs Call)Within Offset Value). }
pose proof (proj1 (proj2 Record)) as Bound.
change scratchEnd with 2965299200 in Bound.
rewrite LENGTH_length in Safe.
apply outside_misses; rewrite !frame_slot_offset by
(change (dimword 64) with 18446744073709551616; lia).
- change (dimword 64) with 18446744073709551616; lia.
- lia.
Qed.
End Qdie.

Module QGZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QK7 QyW Qlv Qcn Qah Qaq Qkx QcM QJ Qaf QN QT Qg9 Qqy Qa9 QbH QlP QlM QqF Qbo Qan.

Open Scope N_scope.

Import Qb1H Qwz QZ.
 
Import QEy Qdie.

 
Definition precompile_observed_cell_bf (ev a:word 64) :=
precompile_observed_cell ev a \/(exists off, (off=24 \/ off=32 \/ off=40) /\ a=(ev+n2w off)%w).

Theorem precompile_observed_store_bf {F}
(caller u:state 64 F) f args body ls rt e value offset dst v ev a:
code caller=guest_table ->portable_precompile f=true ->
QJ.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
reached body(set_locals ls(dec_clock caller))(Store e value)u ->
frame_record ev ->precompile_observed_cell_bf ev a ->
ev_offset e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->
misses_words a dst(flatten v).
Proof.
intros C Family Entry Active Reach Fr [Old|(i & Off & ->)] Offset Address Value.
- exact (precompile_observed_store caller u f args body ls rt e value offset dst v ev a
C Family Entry Active Reach Fr Old Offset Address Value).
- exact (precompile_handle_store_buf caller u f args body ls rt e value offset dst v ev i
C Family Entry Active Reach Fr Off Offset Address Value).
Qed.

Theorem portable_precompile_observed_cell_bf {F}
summary (caller:state 64 F) f args body ls rt ev a:
code caller=guest_table ->portable_precompile f=true ->
QJ.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell_bf ev a ->
let en:=set_locals ls(dec_clock caller)in
(forall b entry dst value s ptr v,act summary body en b entry (Store dst value) s ->
ev_offset dst=None ->eval s dst=Some(ValWord ptr) ->eval s value=Some v ->
w2n ptr+8*LENGTH(flatten v)<=scratchStart) ->
(forall b entry dst value s ptr,act summary body en b entry (StoreByte dst value) s ->
eval s dst=Some(ValWord ptr) ->w2n ptr+1<=scratchStart) ->
(forall b entry site s g actual pc ls0 sh0,
act summary body en b entry site s ->calls_here site g actual ->summary g=true ->
QJ.entry_call s g actual pc ls0 sh0 ->invocation_cell_post a s pc ls0) ->
invocation_cell_post a caller body ls.
Proof.
intros Code Name Entry Active Record Above Outside en Raw Bytes Called r t Run Flow.
refine(activation_keeps_cell summary body en a Code
(checked_callee _ _ _ _ _ _ Code Entry)
(portable_precompile_handlers caller f args body ls rt Code Name Entry)
_ Called r t Run _).
- intros b entry p s At.
destruct p;try exact Logic.I.
+ intros dst v Address Value.
destruct(ev_offset e)as[offset|]eqn:Place.
* exact(precompile_observed_store_bf caller s f args body ls rt e e0 offset dst v ev a
Code Name Entry Active (act_reached _ _ _ _ _ _ _ At) Record Outside Place Address Value).
* apply misses_below.
pose proof(Raw b entry e e0 s dst v At Place Address Value);lia.
+ intros dst Address Same;apply(f_equal w2n)in Same.
unfold byte_align in Same;rewrite w2n_align in Same.
change(w2n a=w2n dst/8*8)in Same.
pose proof(Bytes b entry e e0 s dst At Address);lia.
- destruct r as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.

Import QqF QxV QsC QbPJ QjT QeM QeK Qfg Qaq Qbo QbH Qkj SiteEm QJ QN QT.

Import QzZ.
Local Example buffer_read_quiet:evm_quiet_fn(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.

Local Example scratch_narrow:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Theorem standard_helper_observed_cell_bf {F}(s:state 64 F) f args body ls rt ev a rs:
code s=guest_table ->standard_precompile_helper f=true ->
QJ.entry_call s f args body ls rt ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell_bf ev a ->
wreq1 f args=Some rs ->
(forall e n addr,In(e,n)rs ->eval s e=Some(ValWord addr) ->w2n addr+n<=scratchStart) ->
invocation_cell_post a s body ls.
Proof.
intros Code Standard Entry Active Record Above Outside Need Fits.
destruct Outside as [Old|(off & Handle & ->)].
{ exact (standard_helper_observed_cell s f args body ls rt ev a rs Code Standard Entry Active Record Above Old Need Fits). }
set (a := (ev+n2w off)%w) in *.
unfold standard_precompile_helper in Standard;repeat rewrite orb_true_iff in Standard.
destruct Standard as[[Heap|Scalar]|Mem].
- intros r t Run _;exact(heap_helper_keeps_cell s t f args body ls rt r Code Heap Entry Run a).
- apply(invocation_cell_from_stores s f args body ls rt a Code Entry).
exact(checked_scalar_writer_stores s f args body ls rt scratchStart rs
(memb_in _ _ Scalar)Code Entry Need Fits(N.le_refl _)ltac:(pose proof scratch_narrow;lia)a Above).
- apply memb_in in Mem;cbn[map In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[]]]]].
+ apply(invocation_cell_from_stores s _ args body ls rt a Code Entry).
exact(checked_memzero_stores s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+ apply(invocation_cell_from_stores s _ args body ls rt a Code Entry).
exact(checked_memcpy_stores s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+ intros r t Run Flow.
destruct(quiet_call_finishes_as_return s t (strlit "buffer_read") args body ls rt r Code
buffer_read_quiet Entry Run Flow)as(ret & ->).
exact(proj2(checked_buffer_read_effect s t args body ls rt ret scratchStart rs
Code Entry Need Fits scratch_narrow Run)a Above).
+ intros r t Run Flow.
refine(charge_gas_keeps_cell s t args body ls rt r ev Code Active Entry Run Flow a _ _).
all:intro Eq;apply(f_equal w2n)in Eq;unfold a in Eq;rewrite !frame_address in Eq
by (destruct Record as(_ & Room & _);unfold scratchEnd in Room;
change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QGZ.

Module Q5B.
Import QEy.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QiV Qq3 QTS QsC Qg9 Qvs QBh Qlv QmS Qwz QzZ QAI QqF Qaq QG QJ Qan Qaf QN QT QQ.

Open Scope N_scope.
Local Opaque evaluate.

Import Q3v QGZ.
Local Example batch1_call_check_bf:
forallb(fun r=>checked_activation_calls isW1
(QiV.bodyof r)(rootS r)standard_precompile_helper)closed=true.
Proof. vm_compute;reflexivity. Qed.

Local Example batch4_call_check_bf:
checked_activation_calls isW3
(QiV.bodyof b2R)b2S standard_precompile_helper=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch1_portable_bf r:In r closed ->portable_precompile r=true.
Proof.
cbn[closed map In];intro Seen.
repeat destruct Seen as[<-|Seen];try contradiction;vm_compute;reflexivity.
Qed.

Local Example scratch_word_bf:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque [b2S rootS].

Theorem initialized_batch1_whole_frame_observed_bf input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call (set_clock k initial)site caller ->
In r closed ->calls_here site r args ->
QJ.entry_call caller r args(QiV.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell_bf ev a ->
invocation_cell_post a caller(QiV.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch1_portable_bf r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(initialized_precompile_entry_layout input ctxt initial k site caller r args
(QiV.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map & _ & _ & _ & Heap).
assert(Code:code caller=guest_table)by exact(proj1 Map).
refine(portable_precompile_observed_cell_bf isW1 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(act_store isW1 wreq1 spT _ [] scratchStart (QiV.bodyof r)en [] []
(proj1 Map)scratch_word_bf(N.le_refl _)Heap(closed_chk r Batch)
(okG0 r scratchStart en)(okH0 _ _)(sok0 _)(closed_fall r Batch)).
- exact(closed_byte r scratchStart en Batch (proj1 Map)scratch_word_bf(N.le_refl _)Heap).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ _ (proj1 Map) _ _ AtSite)as Cs.
pose proof(activation_calls_sound isW1 (QiV.bodyof r)en
(rootS r)standard_precompile_helper b be p s f actual (proj1 Map)
(proj1(forallb_forall _ _)batch1_call_check_bf r Batch)At Called Summary)as Standard.
pose proof(portable_precompile_keeps_active caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(closed_wcall r scratchStart en Batch (proj1 Map)scratch_word_bf(N.le_refl _)Heap
b be p s f actual At Called Summary)as(rs & Need & Fits).
exact(standard_helper_observed_cell_bf s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
Qed.




Theorem initialized_batch4_whole_frame_observed_bf input ctxt initial k site caller args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call (set_clock k initial)site caller ->
calls_here site b2R args ->
QJ.entry_call caller b2R args(QiV.bodyof b2R)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell_bf ev a ->
invocation_cell_post a caller(QiV.bodyof b2R)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside.
assert(Name:portable_precompile b2R=true)by(vm_compute;reflexivity).
set(en:=set_locals ls(dec_clock caller)).
destruct(initialized_precompile_entry_layout input ctxt initial k site caller b2R args
(QiV.bodyof b2R)ls rt Decls Visit Name Here Entry)
as(Map & Room & _ & _ & Heap).
assert(Code:code caller=guest_table)by exact(proj1 Map).
refine(portable_precompile_observed_cell_bf isW3 caller b2R args _ ls rt ev a Code Name Entry
Active Record Above Outside _ _ _).
- exact(actI_store isW3 wreq3 b2sp inB statT b2isp scratchStart(QiV.bodyof b2R)en
[] [] (proj1 Map)scratch_word_bf(N.le_refl _)Heap(proj1 b2_ok)
(b4_HG scratchStart en (proj1 Map)Room)(okH4 _ _)(sok4 _)b4_fall).
- exact(closed4_byte scratchStart en (proj1 Map)scratch_word_bf(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ _ (proj1 Map) _ _ AtSite)as Cs.
pose proof(activation_calls_sound isW3 (QiV.bodyof b2R)en
b2S standard_precompile_helper b be p s f actual (proj1 Map)
batch4_call_check_bf At Called Summary)as Standard.
pose proof(portable_precompile_keeps_active caller b2R args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(closed4_wcall scratchStart en (proj1 Map)scratch_word_bf(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs & Need & Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(standard_helper_observed_cell_bf s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
Qed.
End Q5B.

Module Q5S.
Import QEy.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QtV QiV QsC Qg9 QBh Qlv QmS Qwz QzZ QAI QqF Qaq QbCh Qqy Qdb Qay Qaa QeK QeM QG QJ Qan Qaf QN QT QQ QaG Qkx QbH Qkj SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Import Q3w QGZ Q5B.
Local Definition division_callers_bf f:=memb f(strlit "divmnu"::dvC).
Local Definition byte_store_bf (p:prog 64):bool:=match p with StoreByte _ _=>true|_=>false end.
Local Example division_without_bytes_bf:
forallb(excluded_entry byte_store_bf division_callers_bf)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Definition signature_helper_bf f:=standard_precompile_helper f ||
bool_decide(f=strlit "divmnu") || bool_decide(f=strlit "keccak256").
Local Example signature_helpers_checked_bf:
forallb(fun r=>checked_activation_calls isW1 (QiV.bodyof r)(rootS r)
signature_helper_bf)closed2=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch2_portable_bf r:In r closed2 ->portable_precompile r=true.
Proof. cbn[closed2 map In];intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_bf:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque [rootS].
Local Opaque guest_table.

Theorem initialized_batch2_whole_frame_observed_bf input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call (set_clock k initial)site caller ->
In r closed2 ->calls_here site r args ->
QJ.entry_call caller r args(QiV.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell_bf ev a ->
invocation_cell_post a caller(QiV.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch2_portable_bf r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(initialized_precompile_entry_layout input ctxt initial k site caller r args
(QiV.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map & Room & _ & _ & Heap).
assert(Code:code caller=guest_table)by exact(proj1 Map).
refine(portable_precompile_observed_cell_bf isW1 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(act_store isW1 wreq1 spT _ statT scratchStart (QiV.bodyof r)en [] []
(proj1 Map)scratch_word_bf(N.le_refl _)Heap(c2_chk r Batch)
(c2_HG r scratchStart en Batch (proj1 Map)Room)(okH2 _ _)(sok2 _)(c2_fall r Batch)).
- exact(closed2_byte r scratchStart en Batch (proj1 Map)scratch_word_bf(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ _ (proj1 Map) _ _ AtSite)as Cs.
pose proof(activation_calls_sound isW1 (QiV.bodyof r)en (rootS r)
signature_helper_bf b be p s f actual (proj1 Map)
(proj1(forallb_forall _ _)signature_helpers_checked_bf r Batch)At Called Summary)as Checked.
unfold signature_helper_bf in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Div]|Hash].
+ pose proof(portable_precompile_keeps_active caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(closed2_wcall r scratchStart en Batch (proj1 Map)scratch_word_bf(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs & Need & Fits).
exact(standard_helper_observed_cell_bf s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
+ apply bool_decide_spec in Div;subst f.
apply(invocation_cell_from_stores s _ actual bd als art a Cs Enter).
split.
* intros de dv u dst v AtWrite Address Value.
destruct(ev_offset de)as[offset|]eqn:Place.
-- assert(Descendant:reached(QiV.bodyof r)en(Store de dv)u).
{ eapply reached_trans;[|exact AtWrite].
eapply reached_child;[exact AtSite|exact(call_child p s _ actual bd als art Called Enter)]. }
exact(precompile_observed_store_bf caller u r args _ ls rt de dv offset dst v ev a
Code Name Entry Active Descendant Record Outside Place Address Value).
-- apply misses_below.
pose proof(closed2_divmnu_stores r scratchStart en Batch (proj1 Map)scratch_word_bf
(N.le_refl _)Heap Room Map b be p s actual bd als art de dv u dst v At Called Enter
AtWrite Place Address Value)as Bound.
exact(N.le_trans _ _ _ Bound Above).
* intros de dv u dst AtWrite _.
assert(Safe:excludes_site byte_store_bf division_callers_bf bd=true).
{ exact(excluded_body _ _ division_without_bytes_bf _ _ _ _ _ _ Cs Enter eq_refl). }
pose proof(excluded_reach _ _ division_without_bytes_bf bd(set_locals als(dec_clock s))
_ _ Cs Safe AtWrite)as Impossible.
discriminate Impossible.
+ apply bool_decide_spec in Hash;subst f;intros o t Run Flow.
destruct(quiet_call_finishes_as_return s t (strlit "keccak256") actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret & ->).
assert(Own:holds(word_points_to a(memory s a))(memory s))by reflexivity.
assert(Fits:forall addr,cells(word_points_to a(memory s a))addr ->scratchStart<=w2n addr).
{ intros addr Eq;change(addr=a)in Eq;subst;exact Above. }
exact(initialized_signature_keccak_keeps_assertion input ctxt initial k site caller r args ls rt
Decls Visit Batch Here Entry b be p s actual bd als art ret t At Called Enter Run
(word_points_to a(memory s a))Fits Own).
Qed.
End Q5S.

Module Q6a.
Import QEy.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qq3 QiV QsC Qg9 QBh Qlv QmS ShaEffect RmdEffect Qs9 Qtq QBC QeK QeM Qwz QyW QzZ QAI QqF Qaq Qkx QG QJ Qan Qaf QN QT QQ Qae Qad Qkj SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Import Q3u QGZ Q5B Q5S.
Local Definition omitted3_bf := map strlit["divmnu";"keccak256"].
Local Example known_helpers_checked_bf:
forallb(fun f=>standard_precompile_helper f || memb f omitted3_bf)g1W=true.
Proof. vm_compute;reflexivity. Qed.

Local Example batch3_omits_bf:
forallb(fun r=>forallb(fun f=>checked_activation_arguments isW3
(QiV.bodyof r)(rootS3 r) f (fun _=>false))omitted3_bf)closed3=true.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque [rootS3].
Local Opaque guest_table.

Local Lemma batch3_helper_cases_bf f:isW3 f=true ->
standard_precompile_helper f=true \/f=strlit "sha256" \/f=strlit "ripemd160" \/In f omitted3_bf.
Proof.
unfold isW3;rewrite orb_true_iff;intros[Ordinary|Hash].
- unfold isW1 in Ordinary;apply memb_in in Ordinary.
pose proof(proj1(forallb_forall _ _)known_helpers_checked_bf f Ordinary)as Check.
apply orb_true_iff in Check as[Known|Other];[left;exact Known|].
right;right;right;apply memb_in;exact Other.
- apply memb_in in Hash;cbn[hashW map In]in Hash.
destruct Hash as[<-|[<-|[]]];auto.
Qed.
Local Lemma batch3_portable_bf r:In r closed3 ->portable_precompile r=true.
Proof. cbn[closed3 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_bf:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Theorem initialized_batch3_whole_frame_observed_bf input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call (set_clock k initial)site caller ->
In r closed3 ->calls_here site r args ->
QJ.entry_call caller r args(QiV.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell_bf ev a ->
invocation_cell_post a caller(QiV.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch3_portable_bf r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(initialized_precompile_entry_layout input ctxt initial k site caller r args
(QiV.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map & Room & Sha & Rmd & Heap).
assert(Code:code caller=guest_table)by exact(proj1 Map).
refine(portable_precompile_observed_cell_bf isW3 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- intros b be de dv s dst v At Raw Address Value.
exact(act_store isW3 wreq3 spT3 _ statT scratchStart (QiV.bodyof r)en [] []
(proj1 Map)scratch_word_bf(N.le_refl _)Heap(c3_chk r Batch)
(c3_HG r scratchStart en Batch (proj1 Map)Room)(okH3 _ _)(sok3 _)
(c3_fall r Batch)b be de dv s dst v At Raw Address Value).
- exact(closed3_byte r scratchStart en Batch (proj1 Map)scratch_word_bf(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ _ (proj1 Map) _ _ AtSite)as Cs.
destruct(batch3_helper_cases_bf f Summary)as[Standard|[Hash|[Ripe|Omitted]]].
+ pose proof(portable_precompile_keeps_active caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(closed3_wcall r scratchStart en Batch (proj1 Map)scratch_word_bf(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs & Need & Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(standard_helper_observed_cell_bf s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
+ subst f;intros o t Run Flow.
destruct(quiet_call_finishes_as_return s t (strlit "sha256") actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret & ->).
exact(proj2(closed3_sha256_effect r scratchStart en Batch (proj1 Map)scratch_word_bf
(N.le_refl _)Heap Room Map Sha b be p s actual bd als art ret t At Called Enter Run)a Above).
+ subst f;intros o t Run Flow.
destruct(quiet_call_finishes_as_return s t (strlit "ripemd160") actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret & ->).
exact(closed3_ripemd160_effect r scratchStart en Batch (proj1 Map)scratch_word_bf
(N.le_refl _)Heap Room Rmd b be p s actual bd als art ret t At Called Enter Run a Above).
+ exfalso.
pose proof(proj1(forallb_forall _ _)batch3_omits_bf r Batch)as Check.
exact(Bool.diff_false_true(activation_arguments_sound isW3 (QiV.bodyof r)en
(rootS3 r) f (fun _=>false)b be p s actual (proj1 Map)
(proj1(forallb_forall _ _)Check f Omitted)At Called)).
Qed.
End Q6a.

Module Q6l.
Import QEy.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Q0C QiV Qq3 QsC Qg9 QwT Qb12 Qlv Qwz QyW QzZ QAI QjT QqF Qaq QG QJ Qan Qaf QN QT Qaa QQ Qkj SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Import Q3g QGZ Q5B Q5S Q6a.
Local Definition pairing_helper_bf f:=standard_precompile_helper f ||
bool_decide(f=strlit "bn254_init") || bool_decide(f=strlit "fq12_inv").
Local Example pairing_helpers_checked_bf:
forallb(fun r=>checked_activation_calls isWB
(QiV.bodyof r)nSB pairing_helper_bf)closed5=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch5_portable_bf r:In r closed5 ->portable_precompile r=true.
Proof. cbn[closed5 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_bf:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque [nSB].
Local Opaque guest_table.

Local Lemma entered_equivalent_operands_bf {F}(s:state 64 F) f args body ls rt rewrite_arg:
QJ.entry_call s f args body ls rt ->
(forall e v,eval s e=Some v ->eval s(rewrite_arg e)=Some v) ->
QJ.entry_call s f(map rewrite_arg args)body ls rt.
Proof.
intros(vs & Args & Lookup & Tick) Same.
exists vs;split;[|exact(conj Lookup Tick)].
clear Lookup Tick;revert vs Args;induction args as[|e args IH];intros vs Args;[exact Args|].
cbn[extra.OPT_MMAP map]in *.
destruct(eval s e)as[v|]eqn:Read;[|discriminate Args].
destruct(extra.OPT_MMAP(eval s)args)as[rest|]eqn:Reads;[|discriminate Args].
injection Args as <-;rewrite(Same _ _ Read),(IH _ eq_refl);reflexivity.
Qed.

Definition inverse_summary_bf {F}(s:state 64 F) args body ls rt a:Prop:=
code s=guest_table -> QJ.entry_call s(strlit "fq12_inv")args body ls rt ->
(exists dst src addr,args=[dst;src] /\eval s dst=Some(ValWord addr) /\
w2n addr+384<=scratchStart) ->
invocation_cell_post a s body ls.

Theorem initialized_batch5_whole_frame_observed_bf input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call (set_clock k initial)site caller ->
In r closed5 ->calls_here site r args ->
QJ.entry_call caller r args(QiV.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell_bf ev a ->
let en:=set_locals ls(dec_clock caller)in
(forall p s actual body als art,reached(QiV.bodyof r)en p s ->
calls_here p(strlit "fq12_inv")actual ->inverse_summary_bf s actual body als art a) ->
invocation_cell_post a caller(QiV.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside en Inverse.
pose proof(batch5_portable_bf r Batch)as Name.
assert(Mark:portable_precompile_call site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];exact Name. }
destruct(initialized_batch5_layout input ctxt initial k site caller r args ls rt
Decls Visit Batch Here Entry)as(Map & Heap & Statics).
assert(Code:code caller=guest_table)by exact(proj1 Map).
assert(Room:forall p s,reached(QiV.bodyof r)en p s ->okG scratchStart statB s)
by(intros p s At;exact(proj2(Statics p s At))).
refine(portable_precompile_observed_cell_bf isWB caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(actA_store isWB wreqB nalts (fun g=>memb g nSB) statB scratchStart
(QiV.bodyof r)en [] [] (proj1 Map)scratch_word_bf(N.le_refl _)Heap
(b5_root r Batch)Room(okH5 _ _)(sok5 _)(b5_fall)).
- exact(closed5_byte r scratchStart en Batch (proj1 Map)scratch_word_bf(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isWB _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ _ (proj1 Map) _ _ AtSite)as Cs.
pose proof(activation_calls_sound isWB (QiV.bodyof r)en nSB
pairing_helper_bf b be p s f actual (proj1 Map)
(proj1(forallb_forall _ _)pairing_helpers_checked_bf r Batch)At Called Summary)as Checked.
unfold pairing_helper_bf in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Init]|Invert].
+ pose proof(portable_precompile_keeps_active caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(closed5_wcall r scratchStart en Batch (proj1 Map)scratch_word_bf(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(ie & rs & _ & Need & Fits & Same).
assert(Ordinary:forall name,In name(map strlit["bn254_init";"fq12_inv";"sha256";"ripemd160"]) ->
bool_decide(f=name)=false).
{ intros name Member;apply Bool.not_true_iff_false;intro SameName.
apply bool_decide_spec in SameName;subst f;cbn[map In]in Member.
destruct Member as[<-|[<-|[<-|[<-|[]]]]];discriminate Standard. }
unfold wreqB,wreq3 in Need.
rewrite(Ordinary (strlit "bn254_init") ltac:(cbn[map In];auto)),
(Ordinary (strlit "fq12_inv") ltac:(cbn[map In];auto)),
(Ordinary (strlit "sha256") ltac:(cbn[map In];auto)),
(Ordinary (strlit "ripemd160") ltac:(cbn[map In];auto))in Need.
exact(standard_helper_observed_cell_bf s f _ bd als art ev a rs Cs Standard
(entered_equivalent_operands_bf s _ _ _ _ _ _ Enter Same)Current
Record Above Outside Need Fits).
+ apply bool_decide_spec in Init;subst f.
assert(ReachedInit:reached site caller p s).
{ eapply reached_trans;[|exact AtSite].
eapply reached_child;[apply reached_root|exact(call_child site caller r args _ ls rt Here Entry)]. }
intros flow out Run _.
exact(f_equal(fun m=>m a)(initialized_bn_warm_call input ctxt initial k site caller p s
actual bd als art flow out Decls Visit Mark ReachedInit Called Cs Enter Run)).
+ apply bool_decide_spec in Invert;subst f.
destruct(closed5_wcall r scratchStart en Batch (proj1 Map)scratch_word_bf(N.le_refl _)Heap Room
b be p s(strlit "fq12_inv")actual At Called Summary)as(ie & rs & _ & Need & Fits & Same).
destruct actual as[|dst[|src[|extra more]]];try discriminate Need.
change(Some[(csub ie dst,384)]=Some rs)in Need;injection Need as <-.
refine(Inverse p s [dst;src] bd als art AtSite Called Cs Enter _).
assert(Declaration:FLOOKUP guest_table(strlit "fq12_inv")=
Some([(strlit "d",One);(strlit "a",One)],(function_body guestFn_fq12_inv,One))).
{ vm_compute;reflexivity. }
destruct(checked_scalar_call_argument s(strlit "fq12_inv")[dst;src]bd als art
_ _ _ 0%nat(strlit "d")dst Cs Enter Declaration eq_refl eq_refl)
as(addr & _ & Address & _).
exists dst,src,addr;split;[reflexivity|split;[exact Address|]].
exact(Fits(csub ie dst)384 addr(or_introl eq_refl)(Same _ _ Address)).
Qed.
End Q6l.

Module Q6z.
Import QEy.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ZArith.
Import Ast.
Import SourceSemantics Parameters.
Import Quv Qyf QiV Qq3 Qg9 Qxi LinRel Qwz QyW QzZ QAI QjT QqF Qaq QxV QeM QeK Qm9 QBh QrI Qu5 QJ Qan Qaf QN QT QG QQ Qkj SiteEm Qlv QU QmS.

Open Scope N_scope.
Local Opaque evaluate.

Import Qr5 QGZ Q5B Q5S Q6a Q6l.
Local Definition modular_helpers_bf f:=heap_helper f ||
memb f(map strlit["charge_gas";"buffer_read";"memcpy";"memzero";"bn_divmnu"]).
Local Example modular_helpers_checked_bf:
checked_activation_calls isWR (QiV.bodyof mR)rS modular_helpers_bf=true.
Proof. vm_compute;reflexivity. Qed.

Local Example modular_portable_bf:portable_precompile mR=true.
Proof. vm_compute;reflexivity. Qed.

Local Example scratch_word_bf:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Example memcpy_decl_bf:
FLOOKUP guest_table(strlit "memcpy")=
Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example memzero_decl_bf:
FLOOKUP guest_table(strlit "memzero")=
Some([(strlit "dst",One);(strlit "n",One)],(function_body guestFn_memzero,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_decl_bf:
FLOOKUP guest_table(strlit "buffer_read")=
Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);
(strlit "size",One);(strlit "out",One)],(function_body guestFn_buffer_read,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_quiet_bf:evm_quiet_fn(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example division_decl_bf:
FLOOKUP guest_table(strlit "bn_divmnu")=
Some(map(fun key=>(strlit key,One))["q";"r";"u";"m";"v";"n";"un";"vn"],
(function_body guestFn_bn_divmnu,One)).
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque [rS].
Local Opaque guest_table.

Local Lemma evaluated_nth_bf {A B}(f:A->option B) xs ys i x y:
extra.OPT_MMAP f xs=Some ys ->nth_error xs i=Some x ->f x=Some y ->nth_error ys i=Some y.
Proof.
revert ys i;induction xs as[|a rest IH];intros ys i M Index E;[destruct i;discriminate Index|].
cbn[extra.OPT_MMAP]in M;destruct(f a)as[b|]eqn:Read;[|discriminate M].
destruct(extra.OPT_MMAP f rest)as[List|]eqn:Map;[|discriminate M].
injection M as <-;destruct i as[|j];cbn[nth_error]in Index|-*.
- injection Index as <-;rewrite Read in E;exact E.
- exact(IH List j eq_refl Index E).
Qed.

Local Lemma relative_argument_room_bf {F}(s:state 64 F) args vs i j dx ex dst len:
extra.OPT_MMAP(eval s)args=Some vs ->
nth_error args i=Some dx ->nth_error args j=Some ex ->
eval s dx=Some(ValWord dst) ->eval s ex=Some(ValWord len) ->
prel_holds scratchStart(i,(0%Z,[(j,1%Z)]))vs ->
w2n dst+w2n len<=scratchStart.
Proof.
intros Map D L EvalD EvalL Room.
pose proof(evaluated_nth_bf _ _ _ _ _ _ Map D EvalD)as AtD.
pose proof(evaluated_nth_bf _ _ _ _ _ _ Map L EvalL)as AtL.
destruct(Room dst AtD)as(pv & PV & Fit).
unfold pval in PV;cbn[fst snd]in PV;rewrite(pvt_cons vs j 1%Z [] len AtL),pvt_nil in PV.
cbn[option_map]in PV;injection PV as <-.
apply N2Z.inj_le;rewrite N2Z.inj_add.
change((Z.of_N(w2n dst)+(0+(1*Z.of_N(w2n len)+0))<=Z.of_N scratchStart)%Z)in Fit.
rewrite Z.mul_1_l,!Z.add_0_r,Z.add_0_l in Fit;exact Fit.
Qed.

Local Lemma mapped_argument_length_bf {A B}(f:A->option B) xs ys:
extra.OPT_MMAP f xs=Some ys ->length xs=length ys.
Proof.
revert ys;induction xs as[|x xs IH];intros ys E;cbn[extra.OPT_MMAP]in E.
- injection E as <-;reflexivity.
- destruct(f x)as[v|];[|discriminate E].
destruct(extra.OPT_MMAP f xs)as[vals|];[|discriminate E].
injection E as <-;cbn[length];rewrite(IH vals eq_refl);reflexivity.
Qed.

Local Lemma entered_values_length_bf {F}(s:state 64 F) f params (vs:list(panSem.v 64)) body ls rt rt0:
code s=guest_table ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->
(exists program,FLOOKUP guest_table f=Some(params,(program,rt0))) ->
length vs=length params.
Proof.
intros Code Lookup(program & Decl);unfold lookup_code in Lookup;rewrite Code,Decl in Lookup.
destruct(_&&_)%bool eqn:Valid in Lookup;[|discriminate Lookup].
apply andb_true_iff in Valid as(_ & Shape);apply bool_decide_spec in Shape.
symmetry;exact(rel_len _ _ Shape).
Qed.

Local Lemma entered_arguments_length_bf {F}(s:state 64 F) f args body ls rt params rt0:
code s=guest_table ->QJ.entry_call s f args body ls rt ->
(exists program,FLOOKUP guest_table f=Some(params,(program,rt0))) ->
length args=length params.
Proof.
intros Code(vs & Args & Lookup & Tick) Decl.
rewrite(mapped_argument_length_bf _ _ _ Args).
exact(entered_values_length_bf s f params vs body ls rt rt0 Code Lookup Decl).
Qed.

Local Lemma modular_copy_frame_bf {F}(s:state 64 F)args vs body ls rt a:
code s=guest_table ->QJ.entry_call s(strlit "memcpy")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
prel_holds scratchStart(0%nat,(0%Z,[(2%nat,1%Z)]))vs ->
scratchStart<=w2n a ->invocation_cell_post a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length_bf s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memcpy_decl_bf))as Arity.
destruct args as[|dst[|src[|size[|extra remaining]]]];cbn[length]in Arity;try lia.
destruct(checked_scalar_call_argument s (strlit "memcpy")[dst;src;size] body ls rt
_ _ _ 0%nat(strlit "dst")dst Code Enter memcpy_decl_bf eq_refl eq_refl)
as(base & -> & EvalD & Base).
destruct(checked_scalar_call_argument s (strlit "memcpy")[dst;src;size] _ ls rt
_ _ _ 2%nat(strlit "n")size Code Enter memcpy_decl_bf eq_refl eq_refl)
as(len & _ & EvalL & Count).
pose proof(relative_argument_room_bf s _ vs 0%nat 2%nat dst size base len
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(invocation_cell_from_stores s _ _ _ ls rt a Code Enter).
assert(Length:has_word (set_locals ls(dec_clock s))(strlit "n")(n2w(w2n len)))by(rewrite n2w_w2n;exact Count).
exact(memcpy_reached_writes (set_locals ls(dec_clock s))base(w2n len)a Base Length
ltac:(pose proof scratch_word_bf;lia)ltac:(lia)).
Qed.

Local Lemma modular_zero_frame_bf {F}(s:state 64 F)args vs body ls rt a:
code s=guest_table ->QJ.entry_call s(strlit "memzero")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
prel_holds scratchStart(0%nat,(0%Z,[(1%nat,1%Z)]))vs ->
scratchStart<=w2n a ->invocation_cell_post a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length_bf s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memzero_decl_bf))as Count.
destruct args as[|dst[|size[|extra remaining]]];cbn[length]in Count;try lia.
destruct(checked_scalar_call_argument s (strlit "memzero")[dst;size] body ls rt
_ _ _ 0%nat(strlit "dst")dst Code Enter memzero_decl_bf eq_refl eq_refl)
as(base & -> & EvalD & Base).
destruct(checked_scalar_call_argument s (strlit "memzero")[dst;size] _ ls rt
_ _ _ 1%nat(strlit "n")size Code Enter memzero_decl_bf eq_refl eq_refl)
as(len & _ & EvalL & Length).
pose proof(relative_argument_room_bf s _ vs 0%nat 1%nat dst size base len
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(invocation_cell_from_stores s _ _ _ ls rt a Code Enter).
refine(memzero_reached_writes (set_locals ls(dec_clock s))base(w2n len)a Base _ _ _).
- rewrite n2w_w2n;exact Length.
- pose proof scratch_word_bf;lia.
- lia.
Qed.

Local Lemma modular_buffer_frame_bf {F}(s:state 64 F)args vs body ls rt a:
code s=guest_table ->QJ.entry_call s(strlit "buffer_read")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
prel_holds scratchStart(4%nat,(0%Z,[(3%nat,1%Z)]))vs ->
scratchStart<=w2n a ->invocation_cell_post a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length_bf s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ buffer_decl_bf))as Count.
destruct args as[|buf[|len[|start[|size[|out[|extra remaining]]]]]];
cbn[length]in Count;try lia.
destruct(checked_scalar_call_argument s (strlit "buffer_read")[buf;len;start;size;out] body ls rt
_ _ _ 4%nat(strlit "out")out Code Enter buffer_decl_bf eq_refl eq_refl)
as(dst & -> & EvalD & Dst).
destruct(checked_scalar_call_argument s (strlit "buffer_read")[buf;len;start;size;out] _ ls rt
_ _ _ 3%nat(strlit "size")size Code Enter buffer_decl_bf eq_refl eq_refl)
as(n & _ & EvalL & Size).
destruct(checked_scalar_call_argument s (strlit "buffer_read")[buf;len;start;size;out] _ ls rt
_ _ _ 1%nat(strlit "buf_len")len Code Enter buffer_decl_bf eq_refl eq_refl)
as(total & _ & _ & Length).
destruct(checked_scalar_call_argument s (strlit "buffer_read")[buf;len;start;size;out] _ ls rt
_ _ _ 2%nat(strlit "start")start Code Enter buffer_decl_bf eq_refl eq_refl)
as(off & _ & _ & Offset).
pose proof(relative_argument_room_bf s _ vs 4%nat 3%nat out size dst n
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
intros r t Run Flow.
destruct(quiet_call_finishes_as_return s t (strlit "buffer_read") _ _ ls rt r
Code buffer_quiet_bf Enter Run Flow)as(ret & ->).
pose proof scratch_word_bf as Narrow.
destruct(buffer_read_range (set_locals ls(dec_clock s))t dst n total off ret
Code Dst Size Length Offset ltac:(lia)ltac:(lia)Run)as(_ & Outside).
change(memory s a)with(memory(set_locals ls(dec_clock s))a).
apply Outside;right;lia.
Qed.

Definition modexp_division_room_bf (vs:list(panSem.v 64))(H:N):Prop:=
exists q r u m v n un vn,
vs=[q;r;u;ValWord m;v;ValWord n;un;vn] /\
w2n n<=w2n m /\1<=w2n n /\w2n m<=4096 /\
(forall p,q=ValWord p ->w2n p+8*w2n m<=H) /\
(forall p,r=ValWord p ->w2n p+8*w2n n<=H) /\
(forall p,un=ValWord p ->w2n p+8*w2n m+8<=H) /\
(forall p,vn=ValWord p ->w2n p+8*w2n n<=H).

Definition modular_division_memory_frame_bf {F}(a:word 64):Prop:=
forall(s:state 64 F) args vs body ls rt,
code s=guest_table ->
QJ.entry_call s(strlit "bn_divmnu")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
modexp_division_room_bf vs scratchStart ->
invocation_cell_post a s body ls.

Theorem initialized_modexp_batch7_frame_observed_bf input ctxt initial k site caller args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call (set_clock k initial)site caller ->
calls_here site mR args ->
QJ.entry_call caller mR args(QiV.bodyof mR)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell_bf ev a ->
@modular_division_memory_frame_bf HostMemory.HostMemory a ->
invocation_cell_post a caller(QiV.bodyof mR)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside Division.
set(en:=set_locals ls(dec_clock caller)).
destruct(initialized_precompile_entry_layout input ctxt initial k site caller mR args _ ls rt
Decls Visit modular_portable_bf Here Entry)as(Map & Statics & _ & _ & Alloc).
assert(Code:code caller=guest_table)by exact(proj1 Map).
assert(Hd:scratchStart<dimword 64)by(pose proof scratch_word_bf;lia).
refine(portable_precompile_observed_cell_bf isWR caller mR args _ ls rt ev a Code modular_portable_bf Entry Active
Record Above Outside _ _ _).
- exact(actR_store isWR ralts (fun g=>memb g rS) statT retsR prelR prrR rrelR scratchStart
(QiV.bodyof mR)en [] [] ([],[]) Code Hd(N.le_refl _)Alloc(proj1 b7_ok)
(b7_HG scratchStart en Code Statics)(okH7 _ _)(okR_nil _ _)(sok7 _)(b7_fall)
retsR_sound rrelR_sound).
- exact(closed7_byte scratchStart en Code Hd(N.le_refl _)Alloc Statics).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isWR _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ en Code _ _ AtSite)as Cs.
pose proof(activation_calls_sound isWR (QiV.bodyof mR)en rS
modular_helpers_bf b be p s f actual Code modular_helpers_checked_bf At Called Summary)as Checked.
pose proof Enter as(vs & Operands & Lookup & Tick).
destruct(closed7_wcall scratchStart en Code Hd(N.le_refl _)Alloc Statics
b be p s f actual vs At Called Operands)as(Relative & Relations).
unfold modular_helpers_bf in Checked;apply orb_true_iff in Checked as[Heap|Other].
+ intros r out Run _;exact(heap_helper_keeps_cell s out f actual bd als art r Cs Heap Enter Run a).
+ apply memb_in in Other;cbn[map In]in Other;destruct Other as[<-|[<-|[<-|[<-|[<-|[]]]]]].
* pose proof(portable_precompile_keeps_active caller mR args _ ls rt ev Code modular_portable_bf Entry Active
_ _ AtSite)as Current.
exact(standard_helper_observed_cell_bf s (strlit "charge_gas") actual bd als art ev a [] Cs
eq_refl Enter Current Record Above Outside eq_refl ltac:(intros e n addr Empty;contradiction)).
* exact(modular_buffer_frame_bf s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
* exact(modular_copy_frame_bf s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
* exact(modular_zero_frame_bf s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
* apply(Division s actual vs bd als art Cs Enter Operands).
pose proof(entered_values_length_bf s _ _ vs bd als art _ Cs Lookup(ex_intro _ _ division_decl_bf))as Arity.
destruct vs as[|q[|r[|u[|m[|v[|n[|un[|vn[|extra remaining]]]]]]]]];
cbn[length map]in Arity;try lia.
destruct(closed7_divmnu scratchStart en Code Hd(N.le_refl _)Alloc Statics
b be p s actual q r u m v n un vn At Called Operands)
as(mw & nw & -> & -> & Order & Pos & Limit & Q & R & Un & Vn).
exists q,r,u,mw,v,nw,un,vn;auto 8.
Qed.
End Q6z.

Module QMa.
Import QEy.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q0M Qjx QiV QtV Qq3 QTS Q0C Q3u Q3v Q3w Q3g Q4g Qr5 QqF Qlv Qcn Qah Qaq QG QJ Qan Qaf QN QT Qaa Qg9 Qdb QaG Qa4 Qkj SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Import QKu QGZ Q5B Q5S Q6a Q6l Q6z.
Local Definition dispatch_cases_bf:=closed++closed2++closed3++[b2R]++
closed5++[strlit "pre_modexp"].
Local Example portable_cases_checked_bf:
forallb(fun f=>memb f dispatch_cases_bf)portable_precompile_names=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma portable_cases_bf f:portable_precompile f=true ->
In f closed \/In f closed2 \/In f closed3 \/f=b2R \/In f closed5 \/f=strlit "pre_modexp".
Proof.
unfold portable_precompile;rewrite existsb_exists;intros(g & In & Eq).
apply bool_decide_spec in Eq;subst g.
pose proof(memb_in _ _ (proj1(forallb_forall _ _)portable_cases_checked_bf f In))as Cases.
unfold dispatch_cases_bf in Cases;repeat rewrite in_app_iff in Cases.
cbn[List.In]in Cases;intuition congruence.
Qed.

Local Example dispatch_keeps_ev_bf:leaves_active(strlit "run_precompile")=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma declared_code_bf input ctxt initial k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
code(set_clock k initial)=guest_table.
Proof. intro D;change(code initial=guest_table);exact(evaluate_decls_functions _ _ _ D). Qed.
Local Opaque guest_table.

Theorem initialized_dispatch_keeps_observed_cell_bf input ctxt initial k site caller args ls rt ev a r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call (set_clock k initial)site caller ->
calls_here site(strlit "run_precompile")args ->
QJ.entry_call caller(strlit "run_precompile")args precompile_dispatch ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell_bf ev a ->
let en:=set_locals ls(dec_clock caller)in
@modular_division_memory_frame_bf HostMemory.HostMemory a ->
evaluate(precompile_dispatch,en)=(r,t) ->finish_or_error r ->
memory t a=memory caller a.
Proof.
intros Decls Visit Here Entry Active Record Above Outside en Modexp Run Flow.
pose proof(declared_code_bf input ctxt initial k Decls)as C0.
pose proof(path_code _ _ C0 _ _ Visit)as Code.
assert(Dispatch:reached QG.entry_call(set_clock k initial)precompile_dispatch en).
{ exact(reached_child _ _ _ _ _ _ Visit(call_child site caller _ args _ ls rt Here Entry)). }
pose proof(allowed_callee _ _ (proj1 active_writer_table) _ _ _ _ _ _ Code Entry dispatch_keeps_ev_bf)
as Preserve.
pose proof(dispatch_keeps_assertion en t r (word_points_to a(memory caller a)) Code)as Frame.
refine(Frame _ Run Flow _);[|reflexivity].
intros p s f actual bd als art _ At Called Name Enter addr Eq.
change(addr=a)in Eq;subst addr.
assert(Actual:reached QG.entry_call(set_clock k initial)p s).
{ exact(reached_trans _ _ _ _ _ _ Dispatch At). }
assert(Current:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) precompile_dispatch en
p s Code Preserve At));exact Active. }
pose proof(path_code precompile_dispatch en Code p s At)as Cs.
pose proof(Qdb.entry_body s f actual bd als art Cs Enter)as ->.
destruct(portable_cases_bf f Name)as[B1|[B2|[B3|[B4|[B5|Exp]]]]].
- exact(initialized_batch1_whole_frame_observed_bf input ctxt initial k p s f actual als art ev a
Decls Actual B1 Called Enter Current Record Above Outside).
- exact(initialized_batch2_whole_frame_observed_bf input ctxt initial k p s f actual als art ev a
Decls Actual B2 Called Enter Current Record Above Outside).
- exact(initialized_batch3_whole_frame_observed_bf input ctxt initial k p s f actual als art ev a
Decls Actual B3 Called Enter Current Record Above Outside).
- subst f;exact(initialized_batch4_whole_frame_observed_bf input ctxt initial k p s actual als art ev a
Decls Actual Called Enter Current Record Above Outside).
- refine(initialized_batch5_whole_frame_observed_bf input ctxt initial k p s f actual als art ev a
Decls Actual B5 Called Enter Current Record Above Outside _).
intros q u inverse_args inv ils irt Route CallInverse Cu InverseEntry Target.
assert(InverseSite:reached QG.entry_call (set_clock k initial)q u).
{ eapply reached_trans;[|exact Route].
exact(reached_child _ _ _ _ _ _ Actual(call_child p s f actual _ als art Called Enter)). }
exact(initialized_inverse_invocation_frame input ctxt initial k q u inverse_args inv ils irt a Decls
InverseSite CallInverse Above Cu InverseEntry Target).
- subst f;exact(initialized_modexp_batch7_frame_observed_bf input ctxt initial k p s actual als art ev a
Decls Actual Called Enter Current Record Above Outside Modexp).
Qed.




Import Qyc QZ.
 
End QMa.

Module Q6A.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qao QeY Qbt Qag Qev QN3 QG QJ Qaf QN QT Qan Qaa Qa4 QbC Qjx QKu Qyc Qaq Qah Qcn.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition dispatch_cell_callee f:=index_allow f ||bool_decide(f=strlit "run_precompile").
Example dispatch_cell_checked:invariant_check(read_only index_allow)dispatch_cell_callee prologue_dispatch=true.
Proof. vm_compute;reflexivity. Qed.
Import QEy QGZ QMa.
Theorem initialized_prologue_dispatch_observed_bf input ctxt initial k mid ev a r last:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call (set_clock k initial) prologue_dispatch mid ->
FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
scratchStart<=w2n a ->precompile_observed_cell_bf ev a ->
evaluate(prologue_dispatch,mid)=(r,last) ->launch_flow r ->
memory last a=memory mid a.
Proof.
intros D Site Active Record Floor Outside Run Flow.
assert(C0:code(set_clock k initial)=guest_table)by(change(code initial=guest_table);exact(evaluate_decls_functions _ guestAst initial D)).
pose proof(path_code _ _ C0 _ _ Site)as C.
set(P:=fun s:state 64 HostMemory.HostMemory=>FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\memory s a=memory mid a).
assert(Same:forall s t,memory_globals t=memory_globals s ->P s ->P t).
{ intros s t E;unfold P;rewrite(f_equal snd E:globals t=globals s),(f_equal fst E:memory t=memory s);auto. }
assert(Keep:preserves_phrase prologue_dispatch mid P prologue_dispatch).
{ refine(invariant_check_sound _ _ P Same _ _ _ _ _ dispatch_cell_checked).
- intros p Q s rr t At H E _;apply(Same s t);[|exact H].
exact(read_only_sound _ index_allow_sound p Q s t rr (path_code _ _ C _ _ At) E).
- intros p f args Yes Here s b ls rt rr t At H Enter Body Good.
assert(Cs:=path_code _ _ C _ _ At).
apply orb_true_iff in Yes as[Read|Mut].
+ destruct Enter as(vs & _ & L & _);rewrite Cs in L;apply(Same s t);[|exact H].
exact(index_allow_sound _ Read _ _ _ _ L (set_locals ls(dec_clock s)) t rr Cs Body).
+ apply bool_decide_spec in Mut;subst f.
assert(Fn:FLOOKUP guest_table(strlit "run_precompile")=Some([(strlit "idx",One)],(precompile_dispatch,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Lookup & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cs Fn Lookup)as ->.
assert(Enter:QJ.entry_call s(strlit "run_precompile")args precompile_dispatch ls rt)by(exists vs;auto).
split.
* pose proof(allowed_callee _ _ (proj1 active_writer_table) _ _ _ _ _ _ Cs Enter (eq_refl:leaves_active(strlit "run_precompile")=true))as B.
rewrite(run_keeps_key _ _ (proj1 active_writer_table) (_,set_locals ls(dec_clock s)) Cs B rr t Body);exact(proj1 H).
* rewrite(initialized_dispatch_keeps_observed_cell_bf input ctxt initial k p s args ls rt ev a rr t D
(reached_trans _ _ _ _ _ _ Site At) Here Enter (proj1 H) Record Floor Outside (modexp_division_frame a Floor) Body Good).
exact(proj2 H). }
exact(proj2(Keep mid r last (reached_root _ _)(conj Active eq_refl)Run Flow)).
Qed.
End Q6A.

Module QMm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QeY Qbt Qag Qev QN3 QG QJ Qaf QN QT Qan Qaa Qa4 QbC Qjx QKu Qyc Qaq Qah Qcn.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qaj QqP QY Q1D.
Local Opaque guestAst.
Import QEy QGZ Q6A.
Theorem initialized_quiet_prologue_observed_bf input ctxt initial k en ev msg a r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call (set_clock k initial) prologue en ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
scratchStart<=w2n a ->precompile_observed_cell_bf ev a ->
gas_cell en ev 112=panSem.Word msg ->quiet_transfer en msg ->
evaluate(prologue,en)=(r,t) ->finish_or_error r ->memory t a=memory en a.
Proof.
intros D Site Active Record Floor Outside Ptr Quiet Run Flow.
assert(C0:code(set_clock k initial)=guest_table)by(change(code initial=guest_table);exact(evaluate_decls_functions _ guestAst initial D)).
pose proof(path_code _ _ C0 _ _ Site)as C.
assert(Good:r<>Some Error)by(intros ->;exact Flow).
destruct(quiet_prologue_dispatch en t ev msg r C Active Ptr Quiet Good Run)as[(_ & Same)|(mid & last & Prefix & Msg & Same & Dispatch & End)].
{ rewrite(f_equal fst Same:memory t=memory en);reflexivity. }
destruct(prologue_domains en t ev msg r Active Ptr Run Good)as(Domain & _).
pose proof(prologue_loads_message en ev msg Active Domain Ptr)as Read.
set(decl:=Dec(strlit "msg")One(gas_load(strlit "ev")112)(Seq prologue_prefix prologue_dispatch):prog 64).
assert(Body:reached prologue en decl en).
{ change(reached(Seq panLang.Skip decl)en decl en);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue en (Seq prologue_prefix prologue_dispatch)(prologue_entry en msg)).
{ eapply reached_child;[exact Body|apply dec_run;[exact Read|reflexivity]]. }
assert(Actual:reached QG.entry_call(set_clock k initial)prologue_dispatch mid).
{ eapply reached_trans;[exact Site|];eapply reached_child;[exact Both|exact(seq_right_run _ _ _ _ Prefix)]. }
rewrite(f_equal fst End:memory t=memory last).
assert(Ev:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev))by(now rewrite(f_equal snd Same:globals mid=globals en)).
rewrite(initialized_prologue_dispatch_observed_bf input ctxt initial k mid ev a r last D Actual Ev Record Floor Outside Dispatch).
- now rewrite(f_equal fst Same:memory mid=memory en).
- destruct r;exact Flow || contradiction.
Qed.
End QMm.

Module QIa.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import QH4 QE1 Qxv QMV Qfs Qec Qaj Qbf Qc5 QaU QbM QbO QMB QiE QU QT QN.
Open Scope N_scope.
Definition residual_byte_test x:=negb(x=?86) && negb(x=?87) &&
negb(existsb(N.eqb x)buffer_or_arithmetic_bytes) && negb(x=?81).
Definition funded_residual_bytes:=List.filter residual_byte_test remaining_bank_bytes.
Example funded_residual_bytes_checked:funded_residual_bytes=
[32;49;55;57;59;60;62;63;71;82;83;84;85;93;94;160;161;162;163;164;240;241;242;243;244;245;250;253;255].
Proof. unfold funded_residual_bytes;rewrite remaining_bank_bytes_checked;vm_compute;reflexivity. Qed.

Definition residual_byte_fetch {F}(s:state 64 F):=exists pc (b:word 8),
eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
List.In(w2n b)funded_residual_bytes.

Local Lemma residual_member (test bank:N->bool) x:
x<256 ->bank x=false ->test x=true ->
List.In x (List.filter test (List.map N.of_nat
(List.filter(fun i=>negb(bank(N.of_nat i)))opcode_bytes))).
Proof.
intros Range Bad Keep;apply filter_In;split;[|exact Keep].
apply in_map_iff;exists(N.to_nat x);split;[apply N2Nat.id|].
apply filter_In;split;[apply List.in_seq;lia|now rewrite N2Nat.id,Bad].
Qed.

Lemma residual_fetched_byte {F}(s t:state 64 F) j:after_mload_cases s t j ->
cleanup_step s t j \/residual_byte_fetch s.
Proof.
intros([Clean|([Clean|(pc & b & Pc & Fetch & Bad & J & Ji)] & NoAr)] & [Clean0|NoLoad]);
try(now left).
right;exists pc,b;split;[exact Pc|split;[exact Fetch|]].
refine(residual_member residual_byte_test extended_bank_byte (w2n b) _ Bad _).
- exact(w2n_lt b).
- assert(A:existsb(N.eqb(w2n b))buffer_or_arithmetic_bytes=false).
{ destruct(existsb _ _)eqn:E;[|reflexivity];exfalso;apply NoAr.
apply existsb_exists in E as(v & Iv & Eq);apply N.eqb_eq in Eq;subst v;exists pc,b;auto. }
assert(L:w2n b<>81).
{ intro E;apply NoLoad;exists pc;split;[exact Pc|].
change(eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(n2w(w2n b))))in Fetch.
now rewrite E in Fetch. }
apply N.eqb_neq in J,Ji,L;unfold residual_byte_test;now rewrite J,Ji,A,L.
Qed.
End QIa.

Module QOf.
Import QY.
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
Import Qmz Qwb QdL QbS Qav QeX QaS QbM Qbf.
Import QnN Qpk QbB Qb4 QE6.
Import Qqi QGS QqV QGm Qnx Qcu Qdy Qax Qwy Qj8 QeE Qu0 QgC QgN QdN QbA QKw Qbm QaI.
Import QFA QaF QaO Qlu Qjy QpP Qag QfC Qau QEs.
Import QrK QeY QbC Qbp Qcc QaP Qbt QmR.
Import Q4P.
Import QU.
Import QHT Qhb QnL QaC QZ Qa4 QbL QaK Qa9 QcZ Qaa QFD QpQ QcY.
Import QGU QKu QEy Qjx Qah Qcn QbH Qdb.
Import QsT QgH Qao QUH QOv.
Import QfH.
Import QI8.
Import QY QT Qfg Qaq Qaj Qyc Qai Qev QHz QjI Qaf QJ Qac Qco Qof QN QG QoS QQ0 QoU Q3x.
Import Q3Z QPM QYB QeS QkX Qd3 Qca Qo9 QpK QhD QhK QSz Qe2 QQ Qak Qab Qan QBz.
Import Qrw QqP QCk.
Import Qpm Qd6.
Import Base.
Import SourceSemantics.
Import QH1 QT Qym QU Qap Qak Q1i Q29 Qrg QaE QQ QcZ Qa7 QeK Qab Qai QeM Q0k Qaf Qan QJ Qbt Qaa QN Qhr QG Qaz Qbv Qao QUI.
Import Qp6 Q3h QY Qaq QbA QaK Qev QOv Qpm Qe6 QdO Qd6 QQX Qb6 Qag.
Import Parameters.
Import extra.
Import QKV QWb Qbg.
Import QjI QhK QBz.
Import QQR QUp QPj QGk QF4 QdO QbH Qn4 QmH Qvn QCH Qa6 Qav.

Import QxC.
Import Qjz QQ0 QLN.
Import QeM Q6x Q3t Q5O Qr5 Qfg QoU QqF QeK Qkj QcM Qay QoS Q5y Qai Qfb Qco Qof Qd6 QeS.
Import Qac QcZ.
Import Qo9 Qa9.
Import QXq QUH QSB QrK QpK QZ Qpm QaK QQ.
Import QsT QfH QbL Qcj QaC QaY QaF.
Import QeY Qbt Qag Qev QN3 QG QJ Qaf QN QT Qan Qaa Qa4 QbC Qjx QKu Qyc Qaq Qah Qcn.
Import Qaj QqP QY Q1D.
Import QGZ Q6A.
Import QEy.
Import list.
Import Q0M Qjx QiV QtV Qq3 QTS Q0C Q3u Q3v Q3w Q3g Q4g Qr5 QqF Qlv Qcn Qah Qaq QG QJ Qan Qaf QN QT Qaa Qg9 Qdb QaG Qa4 Qkj SiteEm.
Import QKu QGZ Q5B Q5S Q6a Q6l Q6z.
Import Qyc QZ.
Import QHz QHT QMm QMa Qpm QxC QoS QpK QkC.

Import QFA QuN.

Open Scope N_scope.

 
Theorem root_placement_from_fields1 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
(forall s t ev,reached QG.entry_call start preparation s ->active_child s ev ->lower<=clock t ->
evaluate(preparation,s)=(None,t) ->operand_fields_preserved s t ev) ->
(forall s t ev,reached QG.entry_call start process_launch_tail s ->active_child s ev ->lower+1<=clock t ->
evaluate(Qco.start_call,s)=(None,t) ->operand_fields_preserved s t ev) ->
forall head,reached QG.entry_call start driver head ->lower+1<=clock head ->root_operand_placement head.
Proof.
intros D start U P Prep Begin head At Time ev rec E Cur.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(timed_driver_startup_cutoff _ _ (proj1 M) At)as(x & y & Cl & Cy & Xt & Call & End).
destruct(timed_snapshot start x (proj1 M) Xt)as(post & z & T & Ready & Store & Eq & w & Snap).
destruct(timed_preparation_origin start post (proj1 M) Ready)as(open & s & op & fin & out & _ & _ & _ & _ & _ & _ & _ & _ & After & Run).
assert(Site:reached QG.entry_call start preparation s)by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(initialized_preparation_operand_bank input ctxt s0 k lower s D U P Site ltac:(lia))
as(child & r & Fr & Lo & Gap & (Ev & R & Empty & Stack) & Bank).
pose proof(normal_preparation_keys s post(path_code _ _ (proj1 M) _ _ Site)Run)as Keys.
destruct(store_keeps_bindings _ _ _ _ Store)as(_ & G).
assert(KeysX:forall key,key=strlit "ev" \/key=strlit "cur_cont" ->FLOOKUP(globals x)key=FLOOKUP(globals s)key).
{ intros key K;rewrite G,(f_equal snd Eq:globals z=globals post);auto. }
assert(Head:forall key,key=strlit "ev" \/key=strlit "cur_cont" ->FLOOKUP(globals head)key=FLOOKUP(globals x)key).
{ intros key [->| ->];rewrite(f_equal snd End:globals head=globals y).
- exact(run_keeps_key _ _ (proj1 active_writer_table)(Qco.start_call,x)(path_code _ _ (proj1 M) _ _ Xt) eq_refl _ _ Call).
- exact(run_keeps_key _ _ (proj2 active_writer_table)(Qco.start_call,x)(path_code _ _ (proj1 M) _ _ Xt) eq_refl _ _ Call). }
unfold active_child in E,Ev;rewrite Head,KeysX,Ev in E by auto;injection E as <-.
rewrite Head,KeysX,R in Cur by auto;injection Cur as <-.
assert(Cz:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord r))by(rewrite(f_equal snd Eq:globals z=globals post),Keys by auto;exact R).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval z _ r 24 Cz) (Snap:eval z (Var Local(strlit "snapshot"))=_) Store)as(_ & _ & Keep).
assert(Fields:operand_fields_preserved s head child).
{ intros a A;rewrite(f_equal fst End:memory head=memory y).
rewrite(Begin x y child Xt ltac:(unfold active_child;rewrite KeysX by auto;exact Ev) ltac:(lia) Call a A).
rewrite Keep;[rewrite(f_equal fst Eq:memory z=memory post);exact(Prep s post child Site Ev ltac:(lia) Run a A)|].
pose proof(proj2(operand_stack_field_offset child r a Fr Gap A))as Above.
intro Bad;subst a;rewrite frame_slot_offset in Above by(pose proof(w2n_lt child);lia);lia. }
destruct(driver_initial_cursor start head (proj1 M) At)as(r0 & R0 & fp & top & Fp & Top & Order).
rewrite Head,KeysX,R in R0 by auto;injection R0 as <-.
pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head _ (prefix_entry head)))as Loop.
destruct(consumer_arenas start _ frame_loop (lower+1) M (declaration_base _ _ _ D) U P eq_refl Loop Time)
as(h & f & sp & (_ & Fp' & _) & _ & _ & Floor & _);change(FLOOKUP(globals head)(strlit "frame_mem_ptr")=Some(ValWord f))in Fp'.
rewrite Fp in Fp';injection Fp' as <-.
split.
- apply(placed_stack_from_fields s head child Stack Fields);exists fp,top;intuition lia.
- destruct Bank as(b & cap & top0 & B & C & _ & _ & Side).
exists b,cap,top;assert(W:forall i,List.In i [8;16;232] ->gas_cell head child i=gas_cell s child i)
by(intros i I;apply Fields;exists i;auto).
rewrite(W 8 ltac:(cbn;auto)),(W 232 ltac:(cbn;auto));intuition lia.
Qed.

 



Import QRW QhK Qct QsG QXq QgK Qmz QLe QfH.

 
End QOf.

Module Qy3.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QCc QzC QuQ QnN Qfb Qpk Qxx QBz QxC QjI QAJ QQR QUp QaaC Qaan QeS Qwi Qaao QAz Qqi QkG Q9U QlN Qoq Qow QG Qo0 QoD QyO QgQ Qb1 Qdk Qav Qak QQ QT QN QJ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst baselineSubmission with_budget.
Import Relations.Relation_Operators.
Import Ql1 QKv Qb4 Qwi Qai Qfb QaP QeE Qtw QbM Qbf QU QaK QZ QbE QiW Qec QbD Qaa Qab QYb QY QbB QdL QbS QAJ QMc Qqz QaS.
Definition continuing_capacity_step {F}(x y:state 64 F):=
enters_loop frame_guard x=true /\ evaluate(frame_iteration,dec_clock x)=(None,y).
Definition capacity_crossing {F}(start target:state 64 F):=
exists head before after,reached QG.entry_call start driver head /\Qb4.driver_prefix head before /\
continuing_capacity_step before after /\enters_loop frame_guard after=true /\
31<=active_capacity before /\active_capacity after<31 /\
clos_refl_trans _ continuing_capacity_step after target.








Definition crossing_saturated_returns {F} root(start:state 64 F) credit:=forall s t b price n,
let e:=opcode_returned b price in
reached root start frame_loop s ->mapped s ->driver_active s ->clock s<>0 ->
evaluate(frame_iteration,dec_clock s)=(None,t) ->driver_active t ->event_step(dec_clock s)t e ->
unpriced_spill_case e ->gas_potential s n ->2^64<=n<=credit ->aligned_store_event s t ->
(exists ev,active_child s ev /\w2n(load_table(memory s)ev 64)=18446744073709551615) ->
store_extends_current_memory s b ->capacity_crossing start s ->exists m,gas_potential t m /\m<n.
End Qy3.

Module Q7l.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbfC QaQ Qai3 Qhr Qe8 Qcr QhK QSz QJ Qan Qaf QG Qe2 Qaw Qa3 QaR QaJ QU QaD QY.
Open Scope N_scope.

Definition preparation_setter_rows {F}(start:state 64 F):=forall en site s xs b ls rt,
reached QG.entry_call start dispatch_body en ->reached dispatch_body en site s ->
calls_here site(strlit "htab_set")xs ->QJ.entry_call s(strlit "htab_set")xs b ls rt ->
let call:=set_locals ls(dec_clock s) in exists bs tx msg fence first owns,
runtime_tables_owning call bs tx msg fence first owns /\
(forall ev tab key,field_table_entry call warm_addresses ev tab key ->leaf_table_slot call msg 152 tab).

Theorem preparation_rows_supply_setters {F}(start:state 64 F):
preparation_setter_rows start ->reached_dispatch_setter_tables start.
Proof.
intros Rows en site s xs b ls rt Root Visit H E field h tab key At;right.
destruct(Rows en site s xs b ls rt Root Visit H E)as(bs & tx & msg & fence & first & owns & Tables & Address).
set(call:=set_locals ls(dec_clock s)) in *.
pose proof Tables as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & B & T & _).
assert(Slot:runtime_catalog_slot call bs tx msg tab).
{ destruct field.
- destruct At as(G & Dom & Slot & _);rewrite B in G;injection G as <-.
exists bs,(block_rows++[account_index_table]),account_index_table;split;[auto|split;[apply List.in_or_app;right;now left|exact(conj Dom Slot)]].
- destruct At as(G & Dom & Slot & _);rewrite T in G;injection G as <-.
exists tx,tx_rows,(Build_record_table 8 20 24 32);split;[right;left;auto|split;[cbn;tauto|exact(conj Dom Slot)]].
- destruct At as(G & Dom & Slot & _);rewrite T in G;injection G as <-.
exists tx,tx_rows,(Build_record_table 40 52 56 8);split;[right;left;auto|split;[cbn;tauto|exact(conj Dom Slot)]].
- exists msg,message_access_rows,(Build_record_table 152 20 24 4);split;[right;right;auto|split;[now left|exact(Address h tab key At)]]. }
destruct(catalog_slot_row call bs tx msg fence first owns tab Tables Slot)as(top & r & Ptr & Fit & Id & Ready & _).
exists top,r;auto.
Qed.
End Q7l.

Module QaaD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qeq QPM QRW QPj QhK Qaq Qwi QG QQ QT QN QJ Qav Qak QU QY Qaa Qac Qev QkX Qe2 QCH Qvn Qp2 Qn4 Qpg QPN Q2O QBO QtR QBN Qan QIz QnT QuN QMV QBz QyC Qai QaS Qd3 QbH Qag Qaf QmH QF4 QGk Qah Qcn QNj Qxv.
Import Qab QZ QdO Q3y QQR.
Open Scope N_scope.
Import QAJ Q3y.
Import Q4H QbV QKw QaK Qv5 Qyr Qeq QaHK Qax Qaz Qaq QaNn QhD QbL Qca QoS Qc7.
Example opening_arena_check:arena_check(add_arena_routine opening_routines(strlit "frame_new"))frame_open_body=true.
Proof. vm_compute;reflexivity. Qed.

Theorem preparation_depth_arenas {F}(start prep en:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start preparation prep ->lower<=clock prep ->memory_globals en=memory_globals prep ->guest_arenas en.
Proof.
intros M B U P Site Time Same.
destruct(preparation_open_field_path start prep (proj1 M)Site)as(op & z & msg & ret & Open & _ & _ & _ & Run & End & Clock).
pose proof(opening_uses_clock op z ret Run)as Tick.
pose proof(opening_entry_arenas start op (lower+1) M B U P Open ltac:(lia))as Initial.
pose proof(arena_check_sound _ (extend_arena_env opening_routines (strlit "frame_new") opening_routines_arenas)
frame_open_body opening_arena_check op z _ (path_mapped _ _ _ _ M Open) Initial Run Logic.I)as Finish.
destruct Finish as(hp & fp & sp & Pointers & Place);exists hp,fp,sp;split;[|exact Place].
unfold arena_pointers;rewrite(f_equal snd Same:globals en=globals prep).
change(arena_pointers(state_frame prep)hp fp sp);rewrite End;exact Pointers.
Qed.
End QaaD.

Module QEA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qeq QPM QRW QPj QhK Qaq Qwi QG QQ QT QN QJ Qav Qak QU QY Qaa Qac Qev QkX Qe2 QCH Qvn Qp2 Qn4 Qpg QPN Q2O QBO QtR QBN Qan QIz QnT QuN QMV QBz QyC Qai QaS Qd3 QbH Qag Qaf QmH QF4 QGk Qah Qcn QNj Qxv.
Import Qab QZ QdO Q3y QQR.
Open Scope N_scope.
Import QAJ Q3y.
Import Q4H QbV QKw QaK Qv5 Qyr Qeq QaHK Qax Qaz Qaq QaNn QhD QbL Qca QoS Qc7.
Example opening_arena_check:arena_check(add_arena_routine opening_routines(strlit "frame_new"))frame_open_body=true.
Proof. vm_compute;reflexivity. Qed.

Theorem preparation_depth_arenas {F}(start prep en:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start preparation prep ->lower<=clock prep ->memory_globals en=memory_globals prep ->guest_arenas en.
Proof.
intros M B U P Site Time Same.
destruct(preparation_open_field_path start prep (proj1 M)Site)as(op & z & msg & ret & Open & _ & _ & _ & Run & End & Clock).
pose proof(opening_uses_clock op z ret Run)as Tick.
pose proof(opening_entry_arenas start op (lower+1) M B U P Open ltac:(lia))as Initial.
pose proof(arena_check_sound _ (extend_arena_env opening_routines (strlit "frame_new") opening_routines_arenas)
frame_open_body opening_arena_check op z _ (path_mapped _ _ _ _ M Open) Initial Run Logic.I)as Finish.
destruct Finish as(hp & fp & sp & Pointers & Place);exists hp,fp,sp;split;[|exact Place].
unfold arena_pointers;rewrite(f_equal snd Same:globals en=globals prep).
change(arena_pointers(state_frame prep)hp fp sp);rewrite End;exact Pointers.
Qed.

Import Qjz.
End QEA.

Module QXL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qan Qaf Qcx Qiy QnX Q8v Qh8 Qd3 QnS ProtectedGlobal Ql4 Qd6 QU QgP Qau QbP QiJ Qsr QsG Qay.
Import Qbo Qaa QaP QOd QhL QiC QcM Q1A.
Import panSem.
Import Qae Qat QN QU.
Import QeU QkU QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkn Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Import Qg7 Qau Qez.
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
Import QlO Qmn QhJ.
Import QmI.
Import Ql8 ProtectedGlobal Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlW QaL QjY Qmq Qax.
Import Qny QlE Qnm QnD.
Import QnE QnH QmL QkM.
Import Qay Qbc Qap Qie QbU Qit Qkr QG QcH Qak Qav.
Import QbR Qjl Qjs.
Import QhL Qan QcB Qcx.
Import Qaa Qe9 QnX Qiy QiC QlS Qtt QlA Qih QbP QnS Qah.
Import Qob Qsd Qsr QiJ QaP QgY.
Import Qaf Qbf QbM.
Import Qs0 Qai Qsl QbN.
Import QtG Quh QuP.
Import SourceSemantics.
Import QT QN QU QaT Qaj Qat QgS Qau Qbn Qda Qdj QhS Qcs QY QbO.
Import Qn7.
Import QlF QaM QcY.
Import QkI QaI QaC Qhz QoE Qfn QhX Qaq Qa6.
Import Qvx Qe5 QxS.
Import MessageFields QgP QZ QaB.
Import alignment.
Import QF2 Qi4.
Import Qzo QqD.
Import QQ.
Import Qax Qae.
Import QOL.
Import extra.
Import finite_map alist.
Import QJ Qaf.
Import Qay Qbm.
Import QFL QaV.
Import QGe QG Qc4 Qb1 Qbr.
Import QJL.
Import Qd3 QaS.
Import QOl Qck.
Import Qa8 QGE QT Qat QU QZ Qau Qaq QaB QN QQ Qdj Qaj QaC QaI Qba.
Import QaF QaO QhC QaT QaD QY Qa6 Qty QeB QPR QPX QEI Qc0.
Import QiG QbO Qgy Qpy QgT.

Import QjU Qdy Q8P QSe QaU QiC.
Open Scope N_scope.
Local Opaque evaluate guest_table.

 
Definition fp_unsafe(p:prog 64):bool:=match p with
|panLang.Call _ f _|panLang.DecCall _ _ f _ _ =>bool_decide(f=strlit "mem_init" \/ f=strlit "frame_mem_release")
|_=>false end.
 
Definition fp_family:=outside_names(map strlit ["finish_child";"run_frames";"process_message";"process_message_call";"process_create_message";"process_unchecked_system_transaction"]++QOl.above_system).
Example fp_family_table:forallb(excluded_entry fp_unsafe fp_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example fp_dispatch_root:excludes_site fp_unsafe fp_family frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.

 
Definition alloc_site(p:prog 64):bool:=match p with
|panLang.Call _ f _|panLang.DecCall _ _ f _ _ =>bool_decide(f=strlit "frame_mem_alloc")
|_=>false end.
Example alloc_site_checks:
forallb(excluded_entry alloc_site arena_family)(functions guestAst)=true /\
forallb(excluded_entry alloc_site init_only)(functions guestAst)=true /\
excludes_site alloc_site init_only first_initializer=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem alloc_arenas {F}(s u:state 64 F) p lower:
mapped s ->base_addr s=n2w sourceBase ->
unpaired_releases_from QG.entry_call s lower ->saved_pair_words QG.entry_call s lower ->
alloc_site p=true ->reached QG.entry_call s p u ->lower<=clock u ->guest_arenas u.
Proof.
destruct alloc_site_checks as(A & B & C).
apply(paired_source_arena alloc_site s u p lower A B).
- reflexivity.
- reflexivity.
- exact C.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;destruct tail;reflexivity.
Qed.

Definition fp_floor(floor:N)(gs:fmap mlstring(panSem.v 64)):=exists fp,FLOOKUP gs(strlit "frame_mem_ptr")=Some(ValWord fp) /\floor<=w2n fp.
Lemma fp_floor_same floor g h:FLOOKUP h(strlit "frame_mem_ptr")=FLOOKUP g(strlit "frame_mem_ptr") ->fp_floor floor g ->fp_floor floor h.
Proof. intros E(fp & Fp & L);exists fp;rewrite E;auto. Qed.
Lemma fp_floor_agrees floor g h:(forall k,List.In k arena_fields ->FLOOKUP h k=FLOOKUP g k) ->fp_floor floor g ->fp_floor floor h.
Proof. intros Eq;apply fp_floor_same,Eq;right;left;reflexivity. Qed.

Section FrameFloor.
Context {F:Type}(root:prog 64)(en:state 64 F).
Hypothesis Code:code en=guest_table.
Hypothesis RootExcl:excludes_site fp_unsafe fp_family root=true.
Hypothesis RootSafe:directly_safe root.
Variable floor lower:N.
Hypothesis Arenas:forall p s args,reached root en p s ->calls_here p(strlit "frame_mem_alloc")args ->lower<=clock s ->guest_arenas s.
Lemma fp_no_reset(s:state 64 F) p f args:reached root en p s ->calls_here p f args ->f=strlit "mem_init" \/f=strlit "frame_mem_release" ->False.
Proof.
intros At Here Bad;pose proof(excluded_reach fp_unsafe fp_family fp_family_table root en p s Code RootExcl At)as Good.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[fp_unsafe]in Good;
rewrite(proj2(bool_decide_spec _)Bad)in Good;discriminate Good.
Qed.
Lemma fp_writer_order p s q u:reached root en p s ->enters_arena_writer p s q u ->global_post(fp_floor floor)lower q u.
Proof.
intros Site(f & args & ls & sh & In & Here & Enter & ->)r t Run Ok Low Ord.
pose proof(path_code _ _ Code _ _ Site)as Cs;pose proof Enter as(vs & Args & Look & Tick);rewrite Cs in Look.
pose proof Look as Raw;unfold lookup_code in Raw;destruct(FLOOKUP guest_table f)as[[ps[b rt]]|]eqn:D;[|discriminate].
destruct(_ && _)%bool in Raw;[injection Raw as <- _ _|discriminate].
pose proof checked_writer_exits as Ex;apply forallb_forall with(x:=f)in Ex;[|exact In].
unfold all_writer_exits in Ex;rewrite D in Ex;pose proof(writer_exit_sound _ false Ex _ _ _ Run)as Exit.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock t<=clock s-1)in Tk.
destruct r as[[| | | |v|tag x|evt]|];try contradiction;try discriminate Exit.
2:{ apply(fp_floor_same floor(globals s));[|exact Ord].
pose proof writer_exceptions_checked as All;apply forallb_forall with(x:=f)in All;[|exact In].
unfold exception_fields in All;rewrite D in All;rewrite forallb_forall in All.
assert(A:List.In(strlit "frame_mem_ptr")arena_fields)by(right;left;reflexivity).
exact(before_exception_sound 8 _ _(All _ A)(set_locals ls(dec_clock s))t tag x Cs Run). }
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]].
- exfalso;exact(fp_no_reset s p _ args Site Here(or_introl eq_refl)).
- apply(fp_floor_same floor(globals s));[|exact Ord].
refine(routine_keeps_global_sound _ 6 _ _ vs _ ls sh Look(set_locals ls(dec_clock s))t _ Cs Run);vm_compute;reflexivity.
- apply(fp_floor_same floor(globals s));[|exact Ord].
refine(routine_keeps_global_sound _ 6 _ _ vs _ ls sh Look(set_locals ls(dec_clock s))t _ Cs Run);vm_compute;reflexivity.
- destruct(unary_entry_value _ _ _ _ _ _ _ _ scratch_lookup_sized Look)as(n & _ & N & ->).
destruct(scratch_sized_return n(set_locals ls(dec_clock s))t v Cs N Run)as(old & low & S & Fp & Above & Room & _ & _ & G).
apply(fp_floor_same floor(globals s));[|exact Ord].
rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|reflexivity].
- destruct(unary_entry_value _ _ _ _ _ _ _ _ Qau.release_lookup Look)as(w & -> & W & ->).
destruct(release_result _ _ _ s t w v Look Run)as(G & _).
apply(fp_floor_same floor(globals s));[|exact Ord].
rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|reflexivity].
- assert(Dl:FLOOKUP guest_table(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(function_body guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Dl Look)as(n & _ & Arg & ->).
destruct(Arenas p s args Site Here ltac:(lia))as(hp & fp & sp & (Hp & Fp & Sp) & (O1 & O2 & O3 & O4 & O5 & _)).
destruct(frame_allocation_end(set_locals ls(dec_clock s))t fp sp n v Cs Fp Sp O4 O5 Arg Run)as(_ & _ & G & Le & _).
destruct Ord as(fp0 & F0 & L0);change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp0))in F0;rewrite Fp in F0;injection F0 as <-.
exists(heap_next fp n);rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[split;[reflexivity|lia]|exfalso;exact(Ne eq_refl)].
- exfalso;exact(fp_no_reset s p _ args Site Here(or_intror eq_refl)).
Qed.
Lemma fp_post x:reached root en(fst x)(snd x) ->directly_safe(fst x) ->global_post(fp_floor floor)lower(fst x)(snd x).
Proof.
induction x as[[p s] IH] using(well_founded_induction eval_lt_wf);cbn[fst snd];intros Site Safe.
refine(global_step_post arena_fields(fp_floor floor) _ lower p s(path_code _ _ Code _ _ Site)Safe _).
- intros g h Eq;apply fp_floor_agrees;intros k In;apply Eq;exact In.
- intros q u Edge;destruct(arena_child_class p s q u Edge(path_code _ _ Code _ _ Site)Safe)as[Child|Writer].
+ exact(IH(q,u)(child_decreases _ _ _ _ Edge)(reached_child _ _ _ _ _ _ Site Edge)Child).
+ exact(fp_writer_order _ _ _ _ Site Writer).
Qed.
Theorem fp_mono_run r t:evaluate(root,en)=(r,t) ->heap_resumes r ->lower<=clock t ->fp_floor floor(globals en) ->fp_floor floor(globals t).
Proof. intros Run Ok Low Init;exact(fp_post(root,en)(reached_root _ _)RootSafe r t Run Ok Low Init). Qed.
End FrameFloor.

Example dispatch_directly_safe:directly_safe frame_dispatch_call.
Proof. intros k In;vm_compute;reflexivity. Qed.

 
Theorem dispatch_fp_mono {F}(en t:state 64 F) floor lower r:
code en=guest_table ->
(forall p s args,reached frame_dispatch_call en p s ->calls_here p(strlit "frame_mem_alloc")args ->lower<=clock s ->guest_arenas s) ->
evaluate(frame_dispatch_call,en)=(r,t) ->heap_resumes r ->lower<=clock t ->fp_floor floor(globals en) ->fp_floor floor(globals t).
Proof.
intros C Ar;exact(fp_mono_run frame_dispatch_call en C fp_dispatch_root dispatch_directly_safe floor lower Ar r t).
Qed.
End QXL.

Module Q9b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Import Parameters.
Import QiH Qaw Qcm Qbk QQ Qah ProtectedGlobal QbH Qad Qae Qaa.
Import QeP Qfd.
Import Qaj QeB Qim Qiw QiD Qej QY QZ.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qa4 Qab QhH Qe5.
Import QdV Qir Qee QbL QaU Qjf QaO QaF QbC Qag.
Import Qii QiR QdN Qhp.
Import Qvw.
Import QB6 Qk4.
Import Quq Qok QsI.
Import Qr0 QbS QaC QfH Qcn Qlu Qcu QwF Qca QbA.
Import Qnx QCV Qfs Qc5 Qa6.
Import QHN Qv7 QnN.
Import Qi0 Qnl Qdo QqU Qj4 QbD QcW Qjy Qfg QEw QFz.
Import QhB Qqi Qij Qdy Qai QeE Qb4 QG Qaf Qav QbB Qak QdL Qax QbM.
Import SourceSemantics.
Import QxJ Quz QeS Qpk QuQ Qs5 QvL Qdm.
Import panSem.
Import QFr QbE QvL Qs5 QcW Qax Qj8 Qd6 QdN Qnx Qaq QZ QY QbD QaC Qac.
Import QEw Qcu.
Import lemmas.
Import SourceSemantics Parameters.
Import QT QN QU Qlk Qng QQ QBk QyT Qa0 Qa1 Qm1 Qmh QgB.
Import asm.
Import QD6 Qli Qhx QtE QqZ Qrz Qvi QbV.
Import QvQ QcG QrL QrO QgF QaF QaO QdG.
Import QaT Qat Qfn Qaj QaC.
Import QaI Qa6.
Import Qhz.
Import Qmy.

Import QhG.
Import QY QZ QgP Qax QgO QgS QaM QfG.
Import alignment.


Import QlY Qcn.
Import QwC QjA QlA QbH Qne.
Import Qc2.

Import QIf QI3 QdN Qt8 QjJ QeP.
Import QED QNX Qvw Q3e QMN QjL Qfs.
Import QqX Qg1 Qcs Qel QbC Qba Qmd Qyn.
Import QLb.
Import QNF QtP QsD Qnz Q3V Ql7.
Import QIP Qbo Qnu QZm.
Import Q5N QK6 Q5p QQa QLR Qwf QMU Q5w Qvg Qug Qm2.
Import QgK QRE.
Import QpV QPC Q5x Qf2 QZy.

Import QEv.

Import Qqj Qg0 Qa1.
Import QhG Qc0 QbD Qq2 QuC.
Import Qkf Qhf QaI QaC Qa6 Qa0 QaM.
Import Qo3 Qrr QmZ QaT Qfn QrD.
Import Qlm Qr2 Qb7 Qcc QuK Qk1 Qa5 Qbs Qat Qez Qcv Qem QlU.
Import Qti.
Import Qu7 Qvv QvI QbE QdT Qft Qak Qg8 Qjo Qqe.
Import Qu8 Qtn.
Import Qt1 Qw6 Qwd Qvr Qad.
Import QaW QcY Qqw Qkq Qbi Qbg QqE Qvl Qv6 Qf8 Qc6 Qi7 Qv1 Qah ProtectedGlobal Qar QaX Qef Qb0.
Import Qyo Qt3 Qy5 Qhb.
Import Qzy QfC.
Import QmQ Qzq.
Import QrT.

Import Qzr QmY Qjp.
Import Qur Qp7 QmM QaL Qbu Qqr.
Import Qxn Qb5 Qre Qxd Qbt.
Import QwA QEC.
Import QJl QGY.
Import QIc Qic.
Import QXc.

Import QJp.

Import QG QT QN QQ QbL QY Qeq Qc7 QoP QaK Qco QaS QJ Qaf Qaa QhT QaF QaO QbB Qca QbA Qlu QBb Qac QaA Qau Qao QU.
Import Qaw.
Import Qk4 QaU Qhp Qea Qaq QZ Qab Qmk Qc5 Qbf QiO QaB QDJ Qag QbO QdV.
Import QDQ Qmt Qeg QgV QDo Qok Qrk QpI Qcu QaH.
Import Qks.
Import Qya Qna QJ3 Qaj.
Import QB7 QT6.
Import QUe Qae.
Import QNG.
Import QeE Qai Qan Qax QdL.
Import QCW QJC.
Import QvL QWz Quz Qj4 QE6 QbM QeS QBz QYx Qdy Qdm Qec QNT Q2I QPs Qxx Qv4 QRZ Qe6 QhV QiW Qdk Qfb QPz.
Import Q62 QjF QrS Qku.
Import QTp Q2p Qss QbS Q63 Q6y Q6T QLT Q6U Q64.
Import QH4 QE1 Qql.
Import Q0P Qxv QJi Qct.
Import QNj Qtw QaP.
Import QgR QMV Qb4.
Import QiE.
Import QkG QxJ Qi0.
Import finite_map alist.
Import extra.
Import QN QT QJ Qaf QU.
Import QpL.
Import QaM.
Import QbR.
Import Ql7 QcX.
Import QDA QcB.
Import QDv QG.
Import QlS Qru QEr.
Import QjK Qan QlA.
Import QiQ Qbn QEj QaB QY.
Import Qda Qaq QEM Qao.
Import QrH Qhb Qag QbS.
Import list.
Import QQ QyZ QGI QbL.
Import Qc2.
Import QlY QcY Qbo QbH Qne.
Import Qxm Qsg.
Import Qj4 QKI QjA QwC.
Import QeX Qbc Qaa QbM Qbf QoB.
Import QmT Qab.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qo0 QG Qax QS9 Qxl QE5 QzH QKQ.
Import QGQ QwY Qb3 QEJ QtO QWx QJw.
Import QHX QrV Qr3 QHY.
Import QuY QAX.
Import QXD QRY QSn QzD Qpc.
Import QYH Qyj.
Import QZw Q0h QJA QPy Qao.
Import QgF QZC Q0I QOz QIO.
Import QbM Qbf QpO QrM QY QdG QbB QfG.
Import Qtz.
Import QiW QbD.
Import QeQ Qoc QMc QKR.
Import Qdm Qf4 Qxo QIj QtU.
Import Qx8 QmT Q0i.

Import QhK QRW Qqi QkG QH4 QuN QBz QcW QeS Qak Qav QhB Qxv QcZ Qpk.
Import Q8C QOR.
Import QNj.
Import Qan Qaf Qcx Qiy QnX Q8v Qh8 Qd3 QnS ProtectedGlobal Ql4 Qd6 QiJ Qsr QsG Qay.
Import Qbo Qaa QaP QOd QhL QiC QcM Q1A.
Import Qae Qat QN QU.
Import QeU QkU QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkn Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Import Qg7 Qau Qez.
Import Qda Qgb Qj6.
Import alist.
Import panProps.
Import QiY QlD Qkp QeR QdQ.
Import QkV.
Import Ql5 Qmv.
Import Qgt Qa1 Qig Qd0 Qci QjD Qag Qjh.

Import Qer QlZ QlT Qld.
Import Qk5 Qmj Qmi QmW Qml.
Import Qmr.
Import QlO Qmn QhJ.
Import QmI.
Import Ql8 ProtectedGlobal Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlW QaL QjY Qmq.
Import Qny QlE Qnm QnD.
Import QnE QnH QmL QkM.
Import Qbc Qap Qie QbU Qit Qkr QcH Qak Qav.
Import QbR Qjl Qjs.
Import QhL Qan QcB Qcx.
Import Qe9 QnX Qiy QlS Qtt QlA Qih QbP QnS Qah.
Import Qob Qsd Qsr QiJ QaP QgY.
Import QbM.
Import Qs0 Qsl QbN.
Import QtG Quh QuP.
Import QgS Qbn Qda QhS.
Import Qn7.
Import QlF QaM QcY.
Import QkI Qhz QoE Qfn QhX.
Import Qvx Qe5 QxS.
Import MessageFields QgP.
Import QF2 Qi4.
Import Qzo QqD.

Import Qae.
Import QOL.
Import Qaf.
Import Qay Qbm.
Import QFL QaV.
Import QGe QG Qc4 Qb1 Qbr.
Import QJL.
Import Qd3 QaS.
Import QOl Qck.
Import Qa8 QGE QT Qat QU QZ Qau Qaq QaB QN QQ Qdj Qaj QaC QaI.
Import QaF QaO QhC QaT QaD QY Qa6 Qty QeB QPR QPX QEI Qc0.
Import QiG QbO Qgy Qpy QgT.
Import QjU Q8P QSe QiC.
Import QaU QHa Qcs.
Import Qe6 Qac.
Import Qc5 QLm Qa0.
Import Qbf QmT.
Import QJ Qaa QbQ Qba.
Import QAS.
Import Qai QaY Qax.

Import QFI QXL Qmk Qdy QeE QiO.

Open Scope N_scope.
Local Opaque evaluate.

Lemma bb_tick {F}(start s:state 64 F):banked_buffer_head start s ->banked_buffer_head start(dec_clock s).
Proof.
intros(ev & rec & tail & root & stack & Live & Nest & Spill & L & Banks & Buf & Ch).
destruct(preserve_driver_chains start s(dec_clock s)root stack ev rec tail Nest Spill L
ltac:(change(clock s-1<=clock s);lia)ltac:(intros;reflexivity))as(Sp & La).
exists ev,rec,tail,root,stack;split;[exact Live|split;[exact Nest|split;[exact Sp|split;[exact La|split;[exact Banks|split;[exact Buf|exact Ch]]]]]].
Qed.

 




Import QB7.
 
End Q9b.

Module Q9V.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Import Parameters.
Import QiH Qaw Qcm Qbk QQ Qah ProtectedGlobal QbH Qad Qae Qaa.
Import QeP Qfd.
Import Qaj QeB Qim Qiw QiD Qej QY QZ.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qa4 Qab QhH Qe5.
Import QdV Qir Qee QbL QaU Qjf QaO QaF QbC Qag.
Import Qii QiR QdN Qhp.
Import Qvw.
Import QB6 Qk4.
Import Quq Qok QsI.
Import Qr0 QbS QaC QfH Qcn Qlu Qcu QwF Qca QbA.
Import Qnx QCV Qfs Qc5 Qa6.
Import QHN Qv7 QnN.
Import Qi0 Qnl Qdo QqU Qj4 QbD QcW Qjy Qfg QEw QFz.
Import QhB Qqi Qij Qdy Qai QeE Qb4 QG Qaf Qav QbB Qak QdL Qax QbM.
Import SourceSemantics.
Import QxJ Quz QeS Qpk QuQ Qs5 QvL Qdm.
Import panSem.
Import QFr QbE QvL Qs5 QcW Qax Qj8 Qd6 QdN Qnx Qaq QZ QY QbD QaC Qac.
Import QEw Qcu.
Import lemmas.
Import SourceSemantics Parameters.
Import QT QN QU Qlk Qng QQ QBk QyT Qa0 Qa1 Qm1 Qmh QgB.
Import asm.
Import QD6 Qli Qhx QtE QqZ Qrz Qvi QbV.
Import QvQ QcG QrL QrO QgF QaF QaO QdG.
Import QaT Qat Qfn Qaj QaC.
Import QaI Qa6.
Import Qhz.
Import Qmy.

Import QhG.
Import QY QZ QgP Qax QgO QgS QaM QfG.
Import alignment.


Import QlY Qcn.
Import QwC QjA QlA QbH Qne.
Import Qc2.

Import QIf QI3 QdN Qt8 QjJ QeP.
Import QED QNX Qvw Q3e QMN QjL Qfs.
Import QqX Qg1 Qcs Qel QbC Qba Qmd Qyn.
Import QLb.
Import QNF QtP QsD Qnz Q3V Ql7.
Import QIP Qbo Qnu QZm.
Import Q5N QK6 Q5p QQa QLR Qwf QMU Q5w Qvg Qug Qm2.
Import QgK QRE.
Import QpV QPC Q5x Qf2 QZy.

Import QEv.

Import Qqj Qg0 Qa1.
Import QhG Qc0 QbD Qq2 QuC.
Import Qkf Qhf QaI QaC Qa6 Qa0 QaM.
Import Qo3 Qrr QmZ QaT Qfn QrD.
Import Qlm Qr2 Qb7 Qcc QuK Qk1 Qa5 Qbs Qat Qez Qcv Qem QlU.
Import Qti.
Import Qu7 Qvv QvI QbE QdT Qft Qak Qg8 Qjo Qqe.
Import Qu8 Qtn.
Import Qt1 Qw6 Qwd Qvr Qad.
Import QaW QcY Qqw Qkq Qbi Qbg QqE Qvl Qv6 Qf8 Qc6 Qi7 Qv1 Qah ProtectedGlobal Qar QaX Qef Qb0.
Import Qyo Qt3 Qy5 Qhb.
Import Qzy QfC.
Import QmQ Qzq.
Import QrT.

Import Qzr QmY Qjp.
Import Qur Qp7 QmM QaL Qbu Qqr.
Import Qxn Qb5 Qre Qxd Qbt.
Import QwA QEC.
Import QJl QGY.
Import QIc Qic.
Import QXc.

Import QJp.

Import QG QT QN QQ QbL QY Qeq Qc7 QoP QaK Qco QaS QJ Qaf Qaa QhT QaF QaO QbB Qca QbA Qlu QBb Qac QaA Qau Qao QU.
Import Qaw.
Import Qk4 QaU Qhp Qea Qaq QZ Qab Qmk Qc5 Qbf QiO QaB QDJ Qag QbO QdV.
Import QDQ Qmt Qeg QgV QDo Qok Qrk QpI Qcu QaH.
Import Qks.
Import Qya Qna QJ3 Qaj.
Import QB7 QT6.
Import QUe Qae.
Import QNG.
Import QeE Qai Qan Qax QdL.
Import QCW QJC.
Import QvL QWz Quz Qj4 QE6 QbM QeS QBz QYx Qdy Qdm Qec QNT Q2I QPs Qxx Qv4 QRZ Qe6 QhV QiW Qdk Qfb QPz.
Import Q62 QjF QrS Qku.
Import QTp Q2p Qss QbS Q63 Q6y Q6T QLT Q6U Q64.
Import QH4 QE1 Qql.
Import Q0P Qxv QJi Qct.
Import QNj Qtw QaP.
Import QgR QMV Qb4.
Import QiE.
Import QkG QxJ Qi0.
Import finite_map alist.
Import extra.
Import QN QT QJ Qaf QU.
Import QpL.
Import QaM.
Import QbR.
Import Ql7 QcX.
Import QDA QcB.
Import QDv QG.
Import QlS Qru QEr.
Import QjK Qan QlA.
Import QiQ Qbn QEj QaB QY.
Import Qda Qaq QEM Qao.
Import QrH Qhb Qag QbS.
Import list.
Import QQ QyZ QGI QbL.
Import Qc2.
Import QlY QcY Qbo QbH Qne.
Import Qxm Qsg.
Import Qj4 QKI QjA QwC.
Import QeX Qbc Qaa QbM Qbf QoB.
Import QmT Qab.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qo0 QG Qax QS9 Qxl QE5 QzH QKQ.
Import QGQ QwY Qb3 QEJ QtO QWx QJw.
Import QHX QrV Qr3 QHY.
Import QuY QAX.
Import QXD QRY QSn QzD Qpc.
Import QYH Qyj.
Import QZw Q0h QJA QPy Qao.
Import QgF QZC Q0I QOz QIO.
Import QbM Qbf QpO QrM QY QdG QbB QfG.
Import Qtz.
Import QiW QbD.
Import QeQ Qoc QMc QKR.
Import Qdm Qf4 Qxo QIj QtU.
Import Qx8 QmT Q0i.

Import QhK QRW Qqi QkG QH4 QuN QBz QcW QeS Qak Qav QhB Qxv QcZ Qpk.
Import Q8C QOR.
Import QNj.
Import Qan Qaf Qcx Qiy QnX Q8v Qh8 Qd3 QnS ProtectedGlobal Ql4 Qd6 QiJ Qsr QsG Qay.
Import Qbo Qaa QaP QOd QhL QiC QcM Q1A.
Import Qae Qat QN QU.
Import QeU QkU QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkn Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Import Qg7 Qau Qez.
Import Qda Qgb Qj6.
Import alist.
Import panProps.
Import QiY QlD Qkp QeR QdQ.
Import QkV.
Import Ql5 Qmv.
Import Qgt Qa1 Qig Qd0 Qci QjD Qag Qjh.

Import Qer QlZ QlT Qld.
Import Qk5 Qmj Qmi QmW Qml.
Import Qmr.
Import QlO Qmn QhJ.
Import QmI.
Import Ql8 ProtectedGlobal Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlW QaL QjY Qmq.
Import Qny QlE Qnm QnD.
Import QnE QnH QmL QkM.
Import Qbc Qap Qie QbU Qit Qkr QcH Qak Qav.
Import QbR Qjl Qjs.
Import QhL Qan QcB Qcx.
Import Qe9 QnX Qiy QlS Qtt QlA Qih QbP QnS Qah.
Import Qob Qsd Qsr QiJ QaP QgY.
Import QbM.
Import Qs0 Qsl QbN.
Import QtG Quh QuP.
Import QgS Qbn Qda QhS.
Import Qn7.
Import QlF QaM QcY.
Import QkI Qhz QoE Qfn QhX.
Import Qvx Qe5 QxS.
Import MessageFields QgP.
Import QF2 Qi4.
Import Qzo QqD.

Import Qae.
Import QOL.
Import Qaf.
Import Qay Qbm.
Import QFL QaV.
Import QGe QG Qc4 Qb1 Qbr.
Import QJL.
Import Qd3 QaS.
Import QOl Qck.
Import Qa8 QGE QT Qat QU QZ Qau Qaq QaB QN QQ Qdj Qaj QaC QaI.
Import QaF QaO QhC QaT QaD QY Qa6 Qty QeB QPR QPX QEI Qc0.
Import QiG QbO Qgy Qpy QgT.
Import QjU Q8P QSe QiC.
Import QaU QHa Qcs.
Import Qe6 Qac.
Import Qc5 QLm Qa0.
Import Qbf QmT.
Import QJ Qaa QbQ Qba.
Import QAS.
Import Qai QaY Qax.
Import QFI QXL Qmk Qdy QeE QiO.
Import QB7.
Import QkG QLn Qql QiE.
Import QLv QGa QE1 QEm QsJ QrG.
Import QH4 QMh QJi Qct.
Import Qxv QMV QuL QCm QAb.
Import QKv QkY QbE QdT.
Import Base.
Import QkG QhK QuN QG Qai QBz Qak Qav QQ QT QN.
Import QaK Qag Q2C QCx Qsx Qaj Qbf Qc5 Qec QaU Qfs QhB Qdo QaS QaF QaO Qaq Qfg Qax QbO.
Import QIA QxP QFF Qql Qjw Qm2 QEx QpI.

Import Q9b QE1 QH4 Qxv QMV QyC Qwi QNj QiE.
Open Scope N_scope.
Local Opaque evaluate.

 
Lemma bb_observed_step {F}(start s t:state 64 F):
banked_buffer_head start s ->evaluate(frame_iteration,s)=(None,t) ->
(forall ev rec,executing_stack_state s ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->bank_words s t ev rec) ->
(forall ev,active_child t ev ->placed_frame_buffer t ev) ->
(forall fp fp',FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->
banked_buffer_head start t.
Proof.
intros(ev & rec & tail & root & stack & Live & Nest & Spill & Launch & Banks & Buf & fp & Fp & Chk)Run Obs BufT Mono.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(Obs ev rec Live Fr Gap)as(Next & Keep).
destruct(preserve_driver_chains start s t root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Run)Keep)as(Sp & La).
assert(Old:parked_banks(memory t)tail=true).
{ rewrite(parked_banks_observed s t root stack ev rec tail Nest);[exact Banks|].
intros a A;apply Keep;split;[now right|];intro Eq;rewrite Eq,frame_slot_offset in A by(pose proof(w2n_lt ev);lia);lia. }
pose proof(BufT ev(proj1(proj1 Next)))as Bt;pose proof Bt as(fp' & Fp' & _).
exists ev,rec,tail,root,stack;split;[exact Next|split;[exact Nest|split;[exact Sp|split;[exact La|split;[exact Old|split;[exact Bt|]]]]]].
exists fp';split;[exact Fp'|exact(parked_buffers_observed s t root stack ev rec tail fp fp' Nest Keep(Mono fp fp' Fp Fp')Chk)].
Qed.

Lemma cleanup_short {F}(s t:state 64 F)j:cleanup_step s t j ->after_short_cases s t j.
Proof. intro C;unfold after_short_cases,after_store_cases,after_byte_store_cases,QMV.after_mload_cases,after_arithmetic_cases;repeat split;left;exact C. Qed.

 
Theorem bb_families input ctxt s0 k x y j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_iteration(dec_clock x) ->mapped(dec_clock x) ->
banked_buffer_head start(dec_clock x) ->guest_arenas(dec_clock x) ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
(forall ev,active_child y ev ->placed_frame_buffer y ev) ->
(forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->
unplaced_iteration(dec_clock x)y j ->
(after_short_cases(dec_clock x)y j ->banked_buffer_head start y) ->
banked_buffer_head start y.
Proof.
intros D start Iter M Bh Arena Run W P1 P2 Un Res.
set(s:=dec_clock x)in *.
assert(T:(forall ev rec,executing_stack_state s ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->bank_words s y ev rec) ->banked_buffer_head start y)
by(intros O;exact(bb_observed_step start s y Bh Run O P1 P2)).
destruct(classic(after_jump_bank_cases s y j))as[AJ|NJ].
2:{ apply T;intros ev rec L Fr Gap;destruct(jump_step_observations s y ev rec j M Fr Gap L Run W Un)as[A|B];[contradiction|exact B]. }
destruct(classic(cleanup_step s y j))as[Cl|NC];[exact(Res(cleanup_short s y j Cl))|].
destruct(classic(arithmetic_fetch s))as[Af|NAf].
{ apply T;intros ev rec L Fr Gap;destruct(arithmetic_step_observations input ctxt s0 k s y ev rec j D Iter M Fr Gap L Run W Af)as[C|B];[contradiction|exact B]. }
assert(A1:after_arithmetic_cases s y j)by(right;exact(conj AJ NAf)).
destruct(classic(prepared_mload s))as[PM|NPM].
{ apply T;intros ev rec L Fr Gap;exact(mload_step_observations s y ev rec j M Fr Gap L Run W NC Arena PM). }
assert(NMF:~mload_fetch s).
{ intro MF;apply NPM;apply(mload_ready_from_buffer s);[|exact MF].
exact(active_buffer_transfer(dec_clock s)s eq_refl(proj2(bb_live_of_head start s Bh))). }
destruct(classic(prepared_byte_store s))as[PB|NPB].
{ apply T;intros ev rec L Fr Gap;exact(store_step_observations false s y ev rec j M Fr Gap L Run W NC Arena PB). }
destruct(classic(prepared_store_for true s))as[PW|NPW].
{ apply T;intros ev rec L Fr Gap;exact(store_step_observations true s y ev rec j M Fr Gap L Run W NC Arena PW). }
destruct(classic(short_operand_fetch s))as[SF|NSF].
{ apply T;intros ev rec L Fr Gap;exact(short_step_observations s y ev rec j M Fr Gap L Run W NC Arena SF). }
apply Res;split;[split;[split;[split;[exact A1|right;exact NMF]|right;exact NPB]|right;exact NPW]|right;exact NSF].
Qed.

 



Import Qss.
 
End Q9V.

Module BBPc.
Import QY.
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
Import Qmz Qwb QdL QbS Qav QeX QaS QbM Qbf.
Import QnN Qpk QbB Qb4 QE6.
Import Qqi QGS QqV QGm Qnx Qcu Qdy Qax Qwy Qj8 QeE Qu0 QgC QgN QdN QbA QKw Qbm QaI.
Import QFA QaF QaO Qlu Qjy QpP Qag QfC Qau QEs.
Import QrK QeY QbC Qbp Qcc QaP Qbt QmR.
Import Q4P.
Import QU.
Import QHT Qhb QnL QaC QZ Qa4 QbL QaK Qa9 QcZ Qaa QFD QpQ QcY.
Import QGU QKu QEy Qjx Qah Qcn QbH Qdb.
Import QsT QgH Qao QUH QOv.
Import QfH.
Import QI8.
Import QY QT Qfg Qaq Qaj Qyc Qai Qev QHz QjI Qaf QJ Qac Qco Qof QN QG QoS QQ0 QoU Q3x.
Import Q3Z QPM QYB QeS QkX Qd3 Qca Qo9 QpK QhD QhK QSz Qe2 QQ Qak Qab Qan QBz.
Import Qrw QqP QCk.
Import Qpm Qd6.
Import Base.
Import SourceSemantics.
Import QH1 QT Qym QU Qap Qak Q1i Q29 Qrg QaE QQ QcZ Qa7 QeK Qab Qai QeM Q0k Qaf Qan QJ Qbt Qaa QN Qhr QG Qaz Qbv Qao QUI.
Import Qp6 Q3h QY Qaq QbA QaK Qev QOv Qpm Qe6 QdO Qd6 QQX Qb6 Qag.
Import Parameters.
Import extra.
Import QKV QWb Qbg.
Import QjI QhK QBz.
Import QQR QUp QPj QGk QF4 QdO QbH Qn4 QmH Qvn QCH Qa6 Qav.

Import QxC.
Import Qjz QQ0 QLN.
Import QeM Q6x Q3t Q5O Qr5 Qfg QoU QqF QeK Qkj QcM Qay QoS Q5y Qai Qfb Qco Qof Qd6 QeS.
Import Qac QcZ.
Import Qo9 Qa9.
Import QXq QUH QSB QrK QpK QZ Qpm QaK QQ.
Import QsT QfH QbL Qcj QaC QaY QaF.
Import QeY Qbt Qag Qev QN3 QG QJ Qaf QN QT Qan Qaa Qa4 QbC Qjx QKu Qyc Qaq Qah Qcn.
Import Qaj QqP QY Q1D.
Import QGZ Q6A.
Import QEy.
Import list.
Import Q0M Qjx QiV QtV Qq3 QTS Q0C Q3u Q3v Q3w Q3g Q4g Qr5 QqF Qlv Qg9 Qdb Qkj SiteEm.
Import QKu QGZ Q5B Q5S Q6a Q6l Q6z.
Import Qyc.
Import QHz QHT QMm QMa Qpm QxC QoS QpK.
Import QFA.
Import QsG QXq QgK Qmz QLe.

Import Qeq QoP Qco QhT QBb QaA Qau.

Import Qmk QiO QaB QDJ.
Import QDQ Qmt Qeg QgV QDo Qrk QpI QaH.
Import Qks.
Import Qya Qna QJ3.
Import QB7 QT6.
Import QUe.
Import QNG.

Import QRW QcZ Qpk.
Import Q8C QOR.
Import QyC.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qaq QaK QhP QaS Qbf QJ Qac.
Import QiH Qaw Qcm Qbk QQ Qah ProtectedGlobal QbH Qad Qae Qaa.
Import QeP Qfd.
Import Qaj QeB Qim Qiw QiD Qej QY QZ.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qa4 Qab QhH Qe5.
Import QdV Qir Qee QbL QaU Qjf QaO QaF QbC Qag.
Import Qii QiR QdN Qhp.
Import Qvw.
Import QB6 Qk4.
Import Quq Qok QsI.
Import Qr0 QaC QfH Qcn Qlu Qcu QwF Qca QbA.
Import Qnx QCV Qfs Qc5 Qa6.
Import QHN Qv7 QnN.
Import Qi0 Qnl Qdo QqU QbD QcW Qjy Qfg QEw QFz.
Import QhB Qqi Qij QeE Qb4 QG Qaf Qav QbB Qak QdL Qax.
Import QCW QJC.
Import QvL QWz Quz Qj4 QE6 QbM QeS QkG QBz QYx Qdy Qdm Qec QNT Q2I QPs Qxx Qv4 QRZ Qe6 QhV QiW Qdk Qfb QPz.
Import Q62 QjF QrS QxJ Qku.
Import QTp Q2p Qss QbS Q63 Q6y Q6T QLT Q6U Q64.
Import QH4 QE1 Qql QiE.
Import Q0P QJi Qct.
Import Qtw QaP.
Import Q9T QCx QIa QYb QMV.
Import QVU.
Import QOf.
Import Qy3 Q3y Q0p QkC Q7l.
Import QhK Qai QuN QNj Qxv.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QCc QzC QuQ QnN Qfb Qpk Qxx QxC QjI QUp QaaC Qaan QeS Qaao QAz Qqi QkG Q9U QlN Qoq Qow Qo0 QoD QyO QgQ Qb1 Qdk.
Import QaaD.
Import Qjz QEA Qxr.

Import QQR Qeq QPM QRW QPj QdO QhK QG QQ QT QN QJ QZ Qav Qak QU QY Qaa Qac Qev QkX Qe2 QCH Qvn Qp2 Qn4 Qpg QPN Q2O QBO QtR QBN Qan QIz QnT QuN QMV QBz QyC Qai Qd3 QbH Qaf QmH QF4 QGk Qah Qcn QNj Qxv.
Import QaK Qag Q2C QCx Qsx Qaj Qbf Qc5 Qec QaU Qfs QiE QhB Qdo QaS QaF QaO Qaq Qfg Qax QbO.
Import QAJ Qwi QkC.

Import Relations.
Import Ql1 QKv Qb4 Qwi Qai Qfb QaP QeE Qtw QbM Qbf QU QaK QZ QbE QiW Qec QbD Qaa Qab QYb QY QbB QdL QbS QAJ QMc Qqz QaS.
Import Qy3.
Import QxJ Quz QeS Qpk QuQ Qs5 QvL Qdm.
Import panSem.
Import QFr QbE QvL Qs5 QcW Qax Qj8 Qd6 QdN Qnx Qaq QZ QY QbD QaC Qac.
Import QEw Qcu.
Import lemmas.
Import QT QN QU Qlk Qng QQ QBk QyT Qa0 Qa1 Qm1 Qmh QgB.
Import asm.
Import QD6 Qli Qhx QtE QqZ Qrz Qvi QbV.
Import QvQ QcG QrL QrO QgF QaF QaO QdG.
Import QaT Qat Qfn Qaj QaC.
Import QaI Qa6.
Import Qhz.
Import Qmy.

Import QhG.
Import QY QZ QgP Qax QgO QgS QaM QfG.
Import alignment.


Import QlY Qcn.
Import QwC QjA QlA QbH Qne.
Import Qc2.

Import QIf QI3 QdN Qt8 QjJ QaK QeP.
Import QED QNX Qvw Q3e QMN Qmt QjL QiW Qbf Qfs.
Import QqX Qg1 Qea Qcs Qel QdV QbC QaB Qba Qmd Qyn.
Import QLb.
Import QNF QtP QsD Qnz Q3V Ql7.
Import QIP Qbo Qnu QZm.
Import Q5N QK6 Q5p QQa QLR Qwf QMU Q5w Qvg Qug Qm2.
Import QgK QRE.
Import QpV QPC Q5x Qf2 QZy.

Import QEv.
Import Qna Qai.
Import QaF QaO QT QN Qqj Qg0 Qaj Qa1.
Import QU QQ QY QhG Qc0 Qaq QbD Qq2 QuC.
Import Qkf Qhf QaI QaC Qa6 Qa0 QaM.
Import Qo3 Qrr QmZ QaT Qau Qfn QrD.
Import Qlm Qr2 Qb7 Qcc QuK Qk1 QbA Qa5 Qbs Qat Qez Qcv Qem QlU Qao.
Import Qti.
Import Qu7 Qvv QvI Qaf Qab Qaa Qax QbE QdT Qft Qak QZ Qg8 Qjo QbL Qqe QG QbS QJ.
Import Qu8 Qtn.
Import Qt1 Qw6 Qwd Qvr Qad Qca.
Import QaW QcY Qqw Qkq Qcu Qbi Qbg QqE Qvl Qv6 Qeg Qf8 Qc6 Qi7 Qv1 Qah ProtectedGlobal Qar QaX Qef Qb0.
Import Qyo QgV Qt3 Qy5 Qhb.
Import Qzy QfC.
Import QmQ Qzq Qks.
Import QrT.
Import Qac Qag.
Import Qzr QmY Qjp.
Import Qur Qp7 QmM QaL Qbu Qqr.
Import Qxn Qb5 Qre Qxd Qan Qbt.
Import QwA QEC.
Import QJl QGY.
Import QIc Qic.
Import QXc.

Import QJp.
Import Quz Qct.
Import QgR QMV Qb4.
Import QiE.
Import QkG QxJ Qi0.
Import finite_map alist.
Import QN QT QJ Qaf QU.
Import QpL.
Import QaM.
Import QbR.
Import Ql7 QcX.
Import QDA QcB.
Import QDv QG.
Import QlS Qru QEr.
Import QjK Qan QlA.
Import QiQ Qbn QEj QaB QY.
Import Qda Qaq QEM Qao.
Import QrH Qhb Qag QbS.
Import QQ QyZ QGI QbL.
Import Qc2.
Import QlY QcY Qbo QbH Qne.
Import Qxm Qsg.
Import Qj4 QKI QjA QwC.
Import QeX Qbc Qaa QbM Qbf QoB.
Import QmT Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qo0 QG Qax QS9 Qxl QE5 QzH QKQ.
Import QGQ QwY Qb3 QEJ QtO QWx QJw.
Import QHX QrV Qr3 QHY.
Import QuY QAX.
Import QXD QRY QSn QzD Qpc.
Import QYH Qyj.
Import QZw Q0h QJA QPy Qao.
Import QgF QZC Q0I QOz QIO.
Import QbM Qbf QpO QrM QY QdG QbB QfG.
Import Qtz.
Import QiW QbD.
Import QeQ Qoc QMc QKR.
Import Qdm Qf4 Qxo QIj QtU.
Import Qx8 QmT Q0i.
Import QeS QhB.
Import QNj.
Import QFI.
Import Qan Qaf Qcx Qiy QnX Q8v Qh8 Qd3 QnS ProtectedGlobal Ql4 Qd6 QiJ Qsr QsG Qay.
Import Qbo Qaa QaP QOd QhL QiC QcM Q1A.
Import Qae Qat QN QU.
Import QeU QkU QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkn Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Import Qg7 Qau Qez.
Import Qda Qgb Qj6.
Import alist.
Import panProps.
Import QiY QlD Qkp QeR QdQ.
Import QkV.
Import Ql5 Qmv.
Import Qgt Qa1 Qig Qd0 Qci QjD Qag Qjh.

Import Qer QlZ QlT Qld.
Import Qk5 Qmj Qmi QmW Qml.
Import Qmr.
Import QlO Qmn QhJ.
Import QmI.
Import Ql8 ProtectedGlobal Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlW QaL QjY Qmq.
Import Qny QlE Qnm QnD.
Import QnE QnH QmL QkM.
Import Qbc Qap Qie QbU Qit Qkr QcH Qak Qav.
Import QbR Qjl Qjs.
Import QhL Qan QcB Qcx.
Import Qe9 QnX Qiy QlS Qtt QlA Qih QbP QnS Qah.
Import Qob Qsd Qsr QiJ QaP QgY.
Import QbM.
Import Qs0 Qsl QbN.
Import QtG Quh QuP.
Import QgS Qbn Qda QhS.
Import Qn7.
Import QlF QaM QcY.
Import QkI Qhz QoE Qfn QhX.
Import Qvx Qe5 QxS.
Import MessageFields QgP.
Import QF2 Qi4.
Import Qzo QqD.

Import Qae.
Import QOL.
Import Qaf.
Import Qay Qbm.
Import QFL QaV.
Import QGe QG Qc4 Qb1 Qbr.
Import QJL.
Import Qd3 QaS.
Import QOl Qck.
Import Qa8 QGE QT Qat QU QZ Qau Qaq QaB QN QQ Qdj Qaj QaC QaI.
Import QaF QaO QhC QaT QaD QY Qa6 Qty QeB QPR QPX QEI Qc0.
Import QiG QbO Qgy Qpy QgT.
Import QjU Q8P QSe QiC.
Import QaU QHa Qcs.
Import Qe6 Qac.
Import Qc5 QLm Qa0.
Import Qbf QmT.
Import QJ Qaa QbQ Qba.
Import QAS.
Import Qai QaY Qax.
Import QFI QXL Qdy QeE QiO.
Import QB7.
Import QkG QLn.
Import QLv QGa QEm QsJ QrG.
Import QMh QJi Qct.
Import QuL QCm QAb.
Import QKv QkY QbE QdT.
Import QIA QxP QFF Qql Qjw Qm2 QEx QpI.
Import Q9b QE1 QH4 Qxv QMV QyC Qwi QNj QiE.


Import Q9V Qmk Qss.
Open Scope N_scope.
Local Opaque evaluate.

 
Theorem iteration_launch_results_pc {F} root (start s t:state 64 F):
panSem.code s=guest_table ->reached root start frame_iteration s ->evaluate(frame_iteration,s)=(None,t) ->
(exists mid fin,reached root start frame_finish_select mid /\evaluate(frame_step_select,before_selection s)=(None,mid) /\
has_word mid(strlit "done")(n2w 1) /\state_frame mid=state_frame s /\evaluate(frame_finish_select,mid)=(None,fin) /\t=leave_local s fin(strlit "done")) \/
(exists pc u,let call:=frame_call_state(before_selection s)pc in eval s(gas_load(strlit "ev")0)=Some pc /\reached root start frame_dispatch_call call /\
evaluate(frame_dispatch_call,call)=(None,u) /\t=leave_dispatch s u pc).
Proof.
intros C At E;destruct(step_decl_path _ _ _ _ _ _ _ _ At E) as(x & fin & [= <-] & Sq & B & ->).
destruct(seq_done _ _ _ _ B) as(mid & Left & Right).
assert(Visit:reached root start frame_step_select(before_selection s)) by(eapply reached_child;[exact Sq|apply seq_left_run]).
destruct(selector_launch_path _ _ _ _ Visit Left) as [(D & Data)|(pc & u & Pc & Path & Call & ->)].
- left;exists mid,fin;split;[eapply reached_child;[exact Sq|eapply seq_right_run;exact Left]|auto 8].
- right;destruct(source_work_total statement_steps frame_dispatch_call(frame_call_state(before_selection s)pc)) as(n & N).
assert(D:has_word u(strlit "done")(n2w 0)).
{ unfold has_word;rewrite(frame_call_preserves_done (frame_call_state(before_selection s)pc) u n C Call N);
unfold frame_call_state,before_selection;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Right with evaluate(_,?st)=_=>set(last:=st) in * end.
assert(Dl:has_word last(strlit "done")(n2w 0)).
{ unfold last,leave_local,has_word;cbn [set_locals set_var locals res_var];repeat match goal with |-context[match ?x with Some _=>_ |None=>_ end]=>destruct x end;rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D. }
destruct(source_work_total statement_steps frame_finish_select last) as(j & J);destruct(finish_skipped _ _ _ Dl Right J) as (-> & _).
exists pc,u;split;[exact Pc|auto].
Qed.

Theorem bb_dispatch_step5 input ctxt s0 k lower head x y j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start driver head ->Qb4.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
(forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached QG.entry_call start frame_dispatch_call a ->evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->~after_short_cases(dec_clock x)y j ->
~(buffer_opcode_case a op \/ 95<=w2n op<=127 \/ 144<=w2n op<=159) ->active_buffered_frame a ->active_buffered_frame u) ->
(after_short_cases(dec_clock x)y j ->banked_buffer_head start y) ->
banked_buffer_head start y.
Proof.
intros D start U P At Past On Run Cut Bx W OtherB ShortRes.
pose proof(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)as C1.
pose proof(Qak.declaration_domain guestAst(set_structs ctxt(sourceInitialState input))s0 D)as C2.
assert(M:mapped start)by(split;[exact C1|exact C2]).
pose proof(Qaa.reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))as Visit.
destruct(QdL.frame_loop_enter x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
destruct(classic(after_short_cases(dec_clock x)y j))as[AS|NAS];[exact(ShortRes AS)|].
assert(NC:~cleanup_step(dec_clock x)y j)by(intro C;exact(NAS(cleanup_short _ _ _ C))).
destruct(iteration_launch_results_pc _ start(dec_clock x)y(proj1 Mi)Inside Run)as[Fin|(pc & u & Pc & Site & Body & Ey)].
{ exfalso;apply NC;destruct Fin as(mid & fin & Reach & Sel & Done & Fm & FinRun & ->).
destruct(source_work_total statement_steps frame_finish_select mid)as(j' & J').
apply(cleanup_actual_cost(dec_clock x)_ j(12+j')(proj1 Mi)Run W).
exists mid,fin,j';split;[exact Sel|split;[exact Done|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
pose proof(consumer_arenas start x frame_loop lower M(declaration_base _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
assert(P1:forall ev,active_child y ev ->placed_frame_buffer y ev).
{ assert(Live:active_buffered_frame(dec_clock x))by exact(proj2(bb_live_of_head start x Bx)).
assert(Cu0:lower<=clock u)by(subst y;exact Cut).
assert(By:active_buffered_frame y).
{ subst y;set(a:=frame_call_state(before_selection(dec_clock x))pc)in *.
pose proof(active_buffer_transfer(dec_clock x)a eq_refl Live)as La.
destruct(frame_fetch_byte a u Body)as(op & Fetch);apply(active_buffer_transfer u);[reflexivity|].
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(classic(buffer_opcode_case a op))as[C|Bad];[exact(checked_buffer_step a u op C Fetch Ma La Body)|].
destruct(classic(95<=w2n op<=127 \/ 144<=w2n op<=159))as[Rg|OtherByte];[|exact(OtherB pc u op Pc Site Body eq_refl Fetch NAS ltac:(tauto)La)].
destruct La as(ev & rec & Fr & Gap & Stack);exists ev,rec;split;[exact Fr|split;[exact Gap|]].
apply(buffered_handler_frame_call a u ev rec(w2w op)Fetch Ma Fr Gap Stack);[|exact Body].
intros z r Call Flow;destruct Rg as[Pu|Sw].
- destruct Arena as(hp & fp & sp & (Hp & _) & _ & Hi & _).
exact(immediate_dispatch_buffered(w2n op)(dispatch_entry a(w2w op))z ev rec hp r Pu eq_refl Ma Fr Hp Hi(buffered_frame_transfer a _ ev rec eq_refl Stack)Call Flow).
- exact(swap_dispatch_buffer(w2n op)(dispatch_entry a(w2w op))z ev rec r Sw eq_refl Ma Fr(buffered_frame_transfer a _ ev rec eq_refl Stack)Call Flow). }
intros ev Ev;destruct By as(ev' & rec' & _ & _ & (Sy & Bf)).
unfold active_child in Ev;pose proof(proj1 Sy)as Ev';unfold active_child in Ev';rewrite Ev in Ev';injection Ev' as <-;exact Bf. }
assert(P2:forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp').
{ intros fp fp' Fs Ft.
assert(Cu:lower<=clock u)by(subst y;exact Cut).
assert(Init:fp_floor(w2n fp)(globals(frame_call_state(before_selection(dec_clock x))pc)))by(exists fp;split;[exact Fs|lia]).
assert(Ar:forall p s args,reached frame_dispatch_call(frame_call_state(before_selection(dec_clock x))pc)p s ->
calls_here p(strlit "frame_mem_alloc")args ->lower<=clock s ->guest_arenas s).
{ intros p s args Sub Here Low.
assert(Al:alloc_site p=true)by(destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(alloc_arenas start s p lower M(declaration_base _ _ _ D)U P Al(Qaa.reached_trans _ _ _ _ _ _ Site Sub)Low). }
destruct(dispatch_fp_mono _ u(w2n fp)lower None(path_code _ _(proj1 M)_ _ Site)Ar Body Logic.I Cu Init)as(fp'' & F2 & L2).
subst y;change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Ft;rewrite F2 in Ft;injection Ft as <-;exact L2.
}
exact(bb_same_step start(dec_clock x)y j Mi(bb_tick start x Bx)Arena Run W P1 P2
(fun Un=>bb_families input ctxt s0 k x y j D Inside Mi(bb_tick start x Bx)Arena Run W P1 P2 Un(fun AS=>False_rect _(NAS AS)))).
Qed.

 
Definition bb_residuals3 {F}(start:state 64 F) lower:=
(forall head x y j pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
reached QG.entry_call start driver head ->Qb4.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached QG.entry_call start frame_dispatch_call a ->evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->~after_short_cases(dec_clock x)y j ->
~(buffer_opcode_case a op \/ 95<=w2n op<=127 \/ 144<=w2n op<=159) ->active_buffered_frame a ->active_buffered_frame u) /\
(forall head x y j,reached QG.entry_call start driver head ->Qb4.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
after_short_cases(dec_clock x)y j ->banked_buffer_head start y).

Theorem bb_steps_of_residuals3 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
bb_residuals3 start lower ->bb_steps start lower.
Proof.
intros D start U P(OtherB & Short)head x y j At Past On Run Next Cut Bx W.
exact(bb_dispatch_step5 input ctxt s0 k lower head x y j D U P At Past On Run Cut Bx W
(fun pc u op=>OtherB head x y j pc u op At Past On Run Next Cut Bx W)(Short head x y j At Past On Run Next Cut Bx W)).
Qed.
End BBPc.

Module QPp.
Import QY.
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
Import Qmz Qwb QdL QbS Qav QeX QaS QbM Qbf.
Import QnN Qpk QbB Qb4 QE6.
Import Qqi QGS QqV QGm Qnx Qcu Qdy Qax Qwy Qj8 QeE Qu0 QgC QgN QdN QbA QKw Qbm QaI.
Import QFA QaF QaO Qlu Qjy QpP Qag QfC Qau QEs.
Import QrK QeY QbC Qbp Qcc QaP Qbt QmR.
Import Q4P.
Import QU.
Import QHT Qhb QnL QaC QZ Qa4 QbL QaK Qa9 QcZ Qaa QFD QpQ QcY.
Import QGU QKu QEy Qjx Qah Qcn QbH Qdb.
Import QsT QgH Qao QUH QOv.
Import QfH.
Import QI8.
Import QY QT Qfg Qaq Qaj Qyc Qai Qev QHz QjI Qaf QJ Qac Qco Qof QN QG QoS QQ0 QoU Q3x.
Import Q3Z QPM QYB QeS QkX Qd3 Qca Qo9 QpK QhD QhK QSz Qe2 QQ Qak Qab Qan QBz.
Import Qrw QqP QCk.
Import Qpm Qd6.
Import Base.
Import SourceSemantics.
Import QH1 QT Qym QU Qap Qak Q1i Q29 Qrg QaE QQ QcZ Qa7 QeK Qab Qai QeM Q0k Qaf Qan QJ Qbt Qaa QN Qhr QG Qaz Qbv Qao QUI.
Import Qp6 Q3h QY Qaq QbA QaK Qev QOv Qpm Qe6 QdO Qd6 QQX Qb6 Qag.
Import Parameters.
Import extra.
Import QKV QWb Qbg.
Import QjI QhK QBz.
Import QQR QUp QPj QGk QF4 QdO QbH Qn4 QmH Qvn QCH Qa6 Qav.

Import QxC.
Import Qjz QQ0 QLN.
Import QeM Q6x Q3t Q5O Qr5 Qfg QoU QqF QeK Qkj QcM Qay QoS Q5y Qai Qfb Qco Qof Qd6 QeS.
Import Qac QcZ.
Import Qo9 Qa9.
Import QXq QUH QSB QrK QpK QZ Qpm QaK QQ.
Import QsT QfH QbL Qcj QaC QaY QaF.
Import QeY Qbt Qag Qev QN3 QG QJ Qaf QN QT Qan Qaa Qa4 QbC Qjx QKu Qyc Qaq Qah Qcn.
Import Qaj QqP QY Q1D.
Import QGZ Q6A.
Import QEy.
Import list.
Import Q0M Qjx QiV QtV Qq3 QTS Q0C Q3u Q3v Q3w Q3g Q4g Qr5 QqF Qlv Qg9 Qdb Qkj SiteEm.
Import QKu QGZ Q5B Q5S Q6a Q6l Q6z.
Import Qyc.
Import QHz QHT QMm QMa Qpm QxC QoS QpK.
Import QFA.
Import QsG QXq QgK Qmz QLe.

Import Qeq QoP Qco QhT QBb QaA Qau.

Import Qmk QiO QaB QDJ.
Import QDQ Qmt Qeg QgV QDo Qrk QpI QaH.
Import Qks.
Import Qya Qna QJ3.
Import QB7 QT6.
Import QUe.
Import QNG.

Import QRW QcZ Qpk.
Import Q8C QOR.
Import QyC.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qaq QaK QhP QaS Qbf QJ Qac.
Import QiH Qaw Qcm Qbk QQ Qah ProtectedGlobal QbH Qad Qae Qaa.
Import QeP Qfd.
Import Qaj QeB Qim Qiw QiD Qej QY QZ.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qa4 Qab QhH Qe5.
Import QdV Qir Qee QbL QaU Qjf QaO QaF QbC Qag.
Import Qii QiR QdN Qhp.
Import Qvw.
Import QB6 Qk4.
Import Quq Qok QsI.
Import Qr0 QaC QfH Qcn Qlu Qcu QwF Qca QbA.
Import Qnx QCV Qfs Qc5 Qa6.
Import QHN Qv7 QnN.
Import Qi0 Qnl Qdo QqU QbD QcW Qjy Qfg QEw QFz.
Import QhB Qqi Qij QeE Qb4 QG Qaf Qav QbB Qak QdL Qax.
Import QCW QJC.
Import QvL QWz Quz Qj4 QE6 QbM QeS QkG QBz QYx Qdy Qdm Qec QNT Q2I QPs Qxx Qv4 QRZ Qe6 QhV QiW Qdk Qfb QPz.
Import Q62 QjF QrS QxJ Qku.
Import QTp Q2p Qss QbS Q63 Q6y Q6T QLT Q6U Q64.
Import QH4 QE1 Qql QiE.
Import Q0P QJi Qct.
Import Qtw QaP.
Import Q9T QCx QIa QYb QMV.
Import QVU.
Import QOf.
Import Qy3 Q3y Q0p QkC Q7l.
Import QhK Qai QuN QNj Qxv.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QCc QzC QuQ QnN Qfb Qpk Qxx QxC QjI QUp QaaC Qaan QeS Qaao QAz Qqi QkG Q9U QlN Qoq Qow Qo0 QoD QyO QgQ Qb1 Qdk.
Import QaaD.
Import Qjz QEA Qxr.

Import QQR Qeq QPM QRW QPj QdO QhK QG QQ QT QN QJ QZ Qav Qak QU QY Qaa Qac Qev QkX Qe2 QCH Qvn Qp2 Qn4 Qpg QPN Q2O QBO QtR QBN Qan QIz QnT QuN QMV QBz QyC Qai Qd3 QbH Qaf QmH QF4 QGk Qah Qcn QNj Qxv.
Import QaK Qag Q2C QCx Qsx Qaj Qbf Qc5 Qec QaU Qfs QiE QhB Qdo QaS QaF QaO Qaq Qfg Qax QbO.
Import QAJ Qwi QkC.

Import Relations.
Import Ql1 QKv Qb4 Qwi Qai Qfb QaP QeE Qtw QbM Qbf QU QaK QZ QbE QiW Qec QbD Qaa Qab QYb QY QbB QdL QbS QAJ QMc Qqz QaS.
Import Qy3.
Import QxJ Quz QeS Qpk QuQ Qs5 QvL Qdm.
Import panSem.
Import QFr QbE QvL Qs5 QcW Qax Qj8 Qd6 QdN Qnx Qaq QZ QY QbD QaC Qac.
Import QEw Qcu.
Import lemmas.
Import QT QN QU Qlk Qng QQ QBk QyT Qa0 Qa1 Qm1 Qmh QgB.
Import asm.
Import QD6 Qli Qhx QtE QqZ Qrz Qvi QbV.
Import QvQ QcG QrL QrO QgF QaF QaO QdG.
Import QaT Qat Qfn Qaj QaC.
Import QaI Qa6.
Import Qhz.
Import Qmy.

Import QhG.
Import QY QZ QgP Qax QgO QgS QaM QfG.
Import alignment.


Import QlY Qcn.
Import QwC QjA QlA QbH Qne.
Import Qc2.

Import QIf QI3 QdN Qt8 QjJ QaK QeP.
Import QED QNX Qvw Q3e QMN Qmt QjL QiW Qbf Qfs.
Import QqX Qg1 Qea Qcs Qel QdV QbC QaB Qba Qmd Qyn.
Import QLb.
Import QNF QtP QsD Qnz Q3V Ql7.
Import QIP Qbo Qnu QZm.
Import Q5N QK6 Q5p QQa QLR Qwf QMU Q5w Qvg Qug Qm2.
Import QgK QRE.
Import QpV QPC Q5x Qf2 QZy.

Import QEv.
Import Qna Qai.
Import QaF QaO QT QN Qqj Qg0 Qaj Qa1.
Import QU QQ QY QhG Qc0 Qaq QbD Qq2 QuC.
Import Qkf Qhf QaI QaC Qa6 Qa0 QaM.
Import Qo3 Qrr QmZ QaT Qau Qfn QrD.
Import Qlm Qr2 Qb7 Qcc QuK Qk1 QbA Qa5 Qbs Qat Qez Qcv Qem QlU Qao.
Import Qti.
Import Qu7 Qvv QvI Qaf Qab Qaa Qax QbE QdT Qft Qak QZ Qg8 Qjo QbL Qqe QG QbS QJ.
Import Qu8 Qtn.
Import Qt1 Qw6 Qwd Qvr Qad Qca.
Import QaW QcY Qqw Qkq Qcu Qbi Qbg QqE Qvl Qv6 Qeg Qf8 Qc6 Qi7 Qv1 Qah ProtectedGlobal Qar QaX Qef Qb0.
Import Qyo QgV Qt3 Qy5 Qhb.
Import Qzy QfC.
Import QmQ Qzq Qks.
Import QrT.
Import Qac Qag.
Import Qzr QmY Qjp.
Import Qur Qp7 QmM QaL Qbu Qqr.
Import Qxn Qb5 Qre Qxd Qan Qbt.
Import QwA QEC.
Import QJl QGY.
Import QIc Qic.
Import QXc.

Import QJp.
Import Quz Qct.
Import QgR QMV Qb4.
Import QiE.
Import QkG QxJ Qi0.
Import finite_map alist.
Import QN QT QJ Qaf QU.
Import QpL.
Import QaM.
Import QbR.
Import Ql7 QcX.
Import QDA QcB.
Import QDv QG.
Import QlS Qru QEr.
Import QjK Qan QlA.
Import QiQ Qbn QEj QaB QY.
Import Qda Qaq QEM Qao.
Import QrH Qhb Qag QbS.
Import QQ QyZ QGI QbL.
Import Qc2.
Import QlY QcY Qbo QbH Qne.
Import Qxm Qsg.
Import Qj4 QKI QjA QwC.
Import QeX Qbc Qaa QbM Qbf QoB.
Import QmT Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qo0 QG Qax QS9 Qxl QE5 QzH QKQ.
Import QGQ QwY Qb3 QEJ QtO QWx QJw.
Import QHX QrV Qr3 QHY.
Import QuY QAX.
Import QXD QRY QSn QzD Qpc.
Import QYH Qyj.
Import QZw Q0h QJA QPy Qao.
Import QgF QZC Q0I QOz QIO.
Import QbM Qbf QpO QrM QY QdG QbB QfG.
Import Qtz.
Import QiW QbD.
Import QeQ Qoc QMc QKR.
Import Qdm Qf4 Qxo QIj QtU.
Import Qx8 QmT Q0i.
Import QeS QhB.
Import QNj.
Import QFI.
Import Qan Qaf Qcx Qiy QnX Q8v Qh8 Qd3 QnS ProtectedGlobal Ql4 Qd6 QiJ Qsr QsG Qay.
Import Qbo Qaa QaP QOd QhL QiC QcM Q1A.
Import Qae Qat QN QU.
Import QeU QkU QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkn Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Import Qg7 Qau Qez.
Import Qda Qgb Qj6.
Import alist.
Import panProps.
Import QiY QlD Qkp QeR QdQ.
Import QkV.
Import Ql5 Qmv.
Import Qgt Qig Qd0 Qci QjD Qag Qjh.

Import Qer QlZ QlT Qld.
Import Qk5 Qmj Qmi QmW Qml.
Import Qmr.
Import QlO Qmn QhJ.
Import QmI.
Import Ql8 ProtectedGlobal Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlW QaL QjY Qmq.
Import Qny QlE Qnm QnD.
Import QnE QnH QmL QkM.
Import Qbc Qap Qie QbU Qit Qkr QcH Qak Qav.
Import QbR Qjl Qjs.
Import QhL Qan QcB Qcx.
Import Qe9 QnX Qiy QlS Qtt QlA Qih QbP QnS Qah.
Import Qob Qsd Qsr QiJ QaP QgY.
Import QbM.
Import Qs0 Qsl QbN.
Import QtG Quh QuP.
Import QgS Qbn Qda.
Import Qn7.
Import QlF QaM QcY.
Import QkI Qhz QoE Qfn QhX.
Import Qvx Qe5 QxS.
Import MessageFields QgP.
Import QF2 Qi4.
Import Qzo QqD.


Import QOL.
Import Qaf.
Import Qay Qbm.
Import QFL QaV.
Import QGe QG Qc4 Qb1 Qbr.
Import QJL.
Import Qd3 QaS.
Import QOl Qck.
Import QGE QT Qat QU QZ Qau Qaq QaB QN QQ Qdj QaC QaI.
Import QaF QaO QhC QaT QaD QY Qty QeB QPR QPX QEI Qc0.
Import QiG QbO Qgy Qpy QgT.
Import QjU Q8P QSe QiC.
Import QHa Qcs.
Import Qe6 Qac.
Import Qc5 QLm Qa0.
Import Qbf QmT.
Import QJ Qaa QbQ Qba.
Import QAS.
Import Qai QaY Qax.
Import QFI QXL Qdy QeE QiO.
Import QB7.
Import QkG QLn.
Import QLv QGa QEm QsJ QrG.
Import QMh QJi Qct.
Import QuL QCm QAb.
Import QKv QkY QbE QdT.
Import QIA QFF Qjw Qm2 QEx.
Import Q9b QE1 QH4 Qxv QMV QyC Qwi QNj.

Import Q9V Qmk Qss.
Import Qcu Q2l Q2m Qae Qad Qel.
Import QG7 Qql Q2z.
Import QJ3 Qaj QNI Qt4 Q5M Q5v.
Import Qsx.
Import QaQ QeI Qhl QpZ Qbk Qlj QaU.
Import QiE QxP QpI Q9m QJS QiN Qnl Qi0 QhB Qip Ql3 QcW Qq8 Qij Qdo QiZ.
Import Qk4.
Import QDW QD1 QDn QE7 Qm9 QcX Qa8 QET Qa6 Qj7.
Import Qa1 QhS QPY QSc QSy.
Import Q87 QLd Quq.


Import BBPc QwH Quq QpI QiE.
Open Scope N_scope.
Local Opaque evaluate.

 
Lemma extended_split(op:word 8):extended_bank_byte(w2n op)=true ->
~(opcode_effect_check stack_effect 3(w2w op)=true \/ 95<=w2n op<=127 \/ 144<=w2n op<=159) ->w2n op=231 \/w2n op=232.
Proof.
intros C Not;unfold extended_bank_byte in C;apply orb_true_iff in C as[Ext|Old].
- apply orb_true_iff in Ext as[A|A];apply N.eqb_eq in A;[left|right];exact A.
- exfalso;apply Not;unfold swap_byte_check in Old;apply orb_true_iff in Old as[Swap|Placed].
+ apply andb_true_iff in Swap as(Lo & Up);apply N.leb_le in Lo,Up;right;right;lia.
+ unfold placed_byte_check in Placed;apply orb_true_iff in Placed as[Imm|Static].
* apply andb_true_iff in Imm as(A & B);apply N.leb_le in A,B;right;left;lia.
* left;exact Static.
Qed.

 
Lemma otherb_cases {F}(s y:state 64 F)j pc(op:word 8):
eval s(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w op)) ->~after_short_cases s y j ->
~(buffer_opcode_case(frame_call_state(before_selection s)pc)op \/ 95<=w2n op<=127 \/ 144<=w2n op<=159) ->
(w2n op=231 \/w2n op=232) \/(w2n op=86 \/w2n op=87) \/arithmetic_fetch s \/mload_fetch s \/
prepared_byte_store s \/prepared_store_for true s \/short_operand_fetch s.
Proof.
intros Pc Fetch NAS NB.
destruct(classic(arithmetic_fetch s))as[A|NA];[right;right;left;exact A|].
destruct(classic(mload_fetch s))as[Mf|NMf];[right;right;right;left;exact Mf|].
destruct(classic(prepared_byte_store s))as[Pb|NPb];[right;right;right;right;left;exact Pb|].
destruct(classic(prepared_store_for true s))as[Pw|NPw];[right;right;right;right;right;left;exact Pw|].
destruct(classic(short_operand_fetch s))as[Sf|NSf];[right;right;right;right;right;right;exact Sf|].
assert(NAJ:~after_jump_bank_cases s y j).
{ intro AJ;apply NAS;split;[split;[split;[split;[right;exact(conj AJ NA)|right;exact NMf]|right;exact NPb]|right;exact NPw]|right;exact NSf]. }
destruct(extended_bank_byte(w2n op))eqn:E.
- left;apply(extended_split op E);intros[S|R];apply NB;[left;left;exact S|right;exact R].
- right;left;destruct(N.eq_dec(w2n op)86)as[->|N86];[left;reflexivity|].
destruct(N.eq_dec(w2n op)87)as[->|N87];[right;reflexivity|].
exfalso;apply NAJ;right;exists pc,op;auto.
Qed.

Import QOR Qxv Qdy QeE.

 
Definition fam_buffer {F}(start:state 64 F) lower(C:state 64 F->word 8->Prop):=
forall head x y j pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
reached QG.entry_call start driver head ->Qb4.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached QG.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->~after_short_cases(dec_clock x)y j ->
C(dec_clock x)op ->active_buffered_frame a ->active_buffered_frame u.

Definition bb_residuals5 {F}(start:state 64 F) lower:=
fam_buffer start lower(fun _ op=>w2n op=231 \/w2n op=232) /\fam_buffer start lower(fun _ op=>w2n op=86 \/w2n op=87) /\
fam_buffer start lower(fun s _=>arithmetic_fetch s) /\fam_buffer start lower(fun s _=>prepared_byte_store s) /\
fam_buffer start lower(fun s _=>prepared_store_for true s) /\fam_buffer start lower(fun s _=>short_operand_fetch s) /\
(forall head x y j,reached QG.entry_call start driver head ->Qb4.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
after_short_cases(dec_clock x)y j ->banked_buffer_head start y).

 
Theorem residuals3_of_families input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
bb_residuals5 start lower ->bb_residuals3 start lower.
Proof.
intros D start U P(Ext & Jmp & Ari & Byt & Wid & Sho & Short);split;[|exact Short].
intros head x y j pc u op a At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS NB La.
destruct(otherb_cases(dec_clock x)y j pc op Pc Fetch NAS NB)as[E|[Jm|[Ar|[Mf|[Pb|[Pw|Sf]]]]]].
- exact(Ext head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS E La).
- exact(Jmp head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Jm La).
- exact(Ari head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Ar La).
- assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qak.declaration_domain guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct Mf as(pc' & Pc' & F81);rewrite Pc in Pc';injection Pc' as <-.
pose proof(Qaa.reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
pose proof(consumer_arenas start x frame_loop lower M(declaration_base _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
exact(mload_keeps_buffer a u(path_mapped _ _ _ _ M Site)Arena F81 Body La).
- exact(Byt head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Pb La).
- exact(Wid head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Pw La).
- exact(Sho head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Sf La).
Qed.

 
End QPp.

Module QaaE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Import Parameters.
Import QiH Qaw Qcm Qbk QQ Qah ProtectedGlobal QbH Qad Qae Qaa.
Import QeP Qfd.
Import Qaj QeB Qim Qiw QiD QY QZ.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qa4 Qab QhH Qe5 Qaf.
Import QdV Qir Qee QbL QaU Qjf QaO QaF QbC Qag.
Import Qii QiR Qhp.
Import Qk4.
Import QDW QD1 QDn QE7 Qm9 QcX QET Qa6 Qj7.
Import Qej QBf Qhz QgS QAv QdN QaI QaB Qa8.
Import asm.
Import lemmas.
Import QgV Qeg Q7f.
Import QanR Qaoh QanS QeY QKS Qbq Qay QalQ Qb5.
Import QX8 QNI Qan3 Qw3 Qlj.
Import QiE QQ1 Qbp Qfb.
Import Qvw.
Import QB6 Qk4.
Import Quq Qok QsI.
Import Qr0 QbS QaC QfH Qcn Qlu Qcu QwF Qca QbA.
Import Qnx QCV Qfs Qc5 Qa6.
Import QHN Qv7 QnN.
Import Qi0 Qnl Qdo QqU Qj4 QbD QcW Qjy Qfg QEw QFz.
Import QhB Qqi Qij Qdy Qai QeE Qb4 QG Qaf Qav QbB Qak QdL Qax QbM.
Import SourceSemantics.
Import QCW QJC.
Import QIA QxP QFF Qjw Qm2 QEx QpI.
Import QiE Qql QX8.
Import Qeg QIF QKi Qcu.
Import QmQ QgV.
Import Qr0 Qnx QMS QNb.
Import QKs QNg QKl QnN QuQ Qv7.
Import Qku QjF QrS QbD Qfg QbA.
Import QHs Qnl QqU Qmu Qwm Q00 QAM Qg0.
Import Qq8 QSU QIg Qip Qqb QiZ QGh Qo6 QcW Qw3 Qlj QeP Qir Qwk QzT.
Import Q5z QLn Qqt.
Local Opaque guest_table guestAst evaluate dispatcher.
Open Scope N_scope.


Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qaq QaK QhP Qec QaS Qbf QJ Qac.
Import QiH Qaw Qcm Qbk QQ Qah ProtectedGlobal QbH Qad Qae Qaa.
Import QeP Qfd.
Import Qaj QeB Qim Qiw QiD Qej QY QZ.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qa4 Qab QhH Qe5 Qaf.
Import QdV Qir Qee QbL QaU Qjf QaO QaF QbC Qag.
Import Qii QiR QdN Qhp.
Import Qk4 Qj7.
Import Qct Qcu.
Import QlI Qna QgK Qya QB7 Qql QOR.

 
Lemma buffered_writer {F} stmt (s:state 64 F) ev rec:mapped s ->frame_record ev ->
forall site f args,stack_effect f=true ->calls_here site f args ->preserves_invocation stmt s (fun x=>buffered_stack x ev rec) site f args.
Proof.
intros M Fr;set(P:=fun x:state 64 F=>buffered_stack x ev rec).
intros site f args Check Here x body ls rt o z Visit ((Ex & Cur & Empty & Sx) & Gx) Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
assert(Keys:forall key,List.In key handler_global_keys ->FLOOKUP(globals z)key=FLOOKUP(globals x)key).
{ intros key I;pose proof((proj1(forallb_forall _ _))effect_handler_keys key I)as A.
pose proof((proj1(forallb_forall _ _))A f (effect_member f Check))as K.
exact(preserves_key_sound key 7 f K vs body ls rt L (set_locals ls(dec_clock x)) z o (proj1 Mx) Body). }
assert(Global:active_child z ev /\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\empty_word z).
{ split;[unfold active_child;rewrite Keys by(left;reflexivity);exact Ex|split;[rewrite Keys by(right;left;reflexivity);exact Cur|destruct Empty as(w & Val);exists w;rewrite Keys by(right;right;left;reflexivity);exact Val]]. }
assert(Finish:placed_stack z ev ->placed_frame_buffer z ev ->P z)by(intros St Buf;split;[unfold startup_stack;tauto|exact Buf]).
unfold stack_effect in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+ apply Finish;[exact(slot_helper_placed x z f args body ls rt ev o Slot Mx Ex Sx Enter Body)|exact(slot_buffer x z f args body ls rt ev o Slot Mx Ex Enter Body Gx)].
+ apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(_vs & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) D Look)as ->.
apply Finish;[exact(stack_pop_placed (set_locals ls(dec_clock x)) z ev o Mx Fr Ex Sx Body Good)|exact(pop_buffer (set_locals ls(dec_clock x)) z ev o Mx Fr Ex Body Good (buffer_data_transfer x _ ev eq_refl Gx))].
+ apply bool_decide_spec in Push;subst f;destruct(stack_push_entry_width x args body ls rt (proj1 Mx) Enter)as(-> & Width).
apply Finish;[exact(stack_push_placed (set_locals ls(dec_clock x)) z ev o Mx Fr Ex Sx Width Body Good)|].
exact(push_buffer (set_locals ls(dec_clock x)) z ev o Mx Fr Ex Sx Width Body Good (buffer_data_transfer x _ ev eq_refl Gx)).
Qed.

 
Theorem jump_body_buffered {F} conditional(s t:state 64 F)ev rec r:
mapped s ->frame_record ev ->buffered_stack s ev rec ->evaluate(jump_body conditional,s)=(r,t) ->launch_flow r ->buffered_stack t ev rec.
Proof.
intros M Fr Live Run Flow.
set(P:=fun x:state 64 F=>buffered_stack x ev rec).
assert(T:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y Eq _ _;exact(buffered_same_data x y ev rec Eq)).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Pres:preserves_phrase(jump_body conditional)s P(jump_body conditional)).
{ refine(framed_invariant_check(jump_body conditional)s P T _ _ _ _ M(jump_body conditional)(jump_checked_dest conditional)).
- intros q H;apply orb_true_iff in H as[Chosen|Old].
+ intros x res y At L E Good;pose proof(jump_mark_shape q Chosen)as ->.
pose proof L as((Ev & Cur & Empty & St) & Buf).
assert(A:eval x(gas_addr(strlit "ev")0)=Some(ValWord(ev+n2w 0)%w))by exact(gas_address_eval x _ ev 0 Ev).
assert(Width:forall v0,eval x(RField 0(Var Local(strlit "dest")))=Some v0 ->exists w,v0=ValWord w)
by exact(scoped_projection_stores jump_dest_write jump_dest_helpers jump_helpers_exclude_dest(jump_body conditional)FEMPTY(jump_scoped_dest conditional)s x _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Chosen).
destruct(bounded_store_effect _ _ x y res(ev+n2w 0)%w 8 A ltac:(rewrite Off by lia;change(dimword 64)with 18446744073709551616;lia)
ltac:(intros v0 Read;destruct(Width v0 Read)as(w & ->);cbn;lia)E)as(Gl & Keep).
assert(Fields:forall i,8<=i<=232 ->gas_cell y ev i=gas_cell x ev i)by(intros i Hi;apply Keep;right;rewrite !Off by lia;lia).
split.
* split;[unfold active_child in *;rewrite Gl;exact Ev|split;[rewrite Gl;exact Cur|split;[unfold empty_word in *;rewrite Gl;exact Empty|]]].
destruct St as(base & sp & cap & fp & top & B8 & B16 & B232 & Rest);exists base,sp,cap,fp,top.
rewrite(Fields 8)by lia;rewrite(Fields 16)by lia;rewrite(Fields 232)by lia;rewrite Gl;tauto.
* apply(buffer_fields_transfer x y ev);[rewrite Gl;reflexivity|intros i I;apply Fields;unfold buffer_offset in I;lia|exact Buf].
+ intros x res y At L E Good;exact(buffered_phrase q x y ev rec 2 res Old(path_mapped _ _ _ _ M At)Fr L E Good).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+ intros x body ls rt r0 z At L Enter E Fl;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs & A0 & Look & _);rewrite(proj1 Mx)in Look;pose proof(arithmetic_reader_sound 5 f Read vs body ls rt Look(set_locals ls(dec_clock x))z r0(proj1 Mx)E)as Eq.
exact(buffered_same_data x z ev rec Eq L).
+ exact(checked_function_invocation(jump_body conditional)s P T stack_effect(buffered_writer(jump_body conditional)s ev rec M Fr)M 2 site f args Write Here). }
exact(Pres s r t(reached_root _ _)Live Run Flow).
Qed.

 
Theorem jump_keeps_buffer {F} conditional(s t:state 64 F):
mapped s ->eval s frame_opcode_fetch=Some(ValWord(n2w(jump_byte conditional))) ->
evaluate(frame_dispatch_call,s)=(None,t) ->active_buffered_frame s ->active_buffered_frame t.
Proof.
intros M Fetch Call (ev & rec & Fr & Gap & L);exists ev,rec;split;[exact Fr|split;[exact Gap|]].
apply(buffered_handler_frame_call s t ev rec(n2w(jump_byte conditional))Fetch M Fr Gap L);[|exact Call].
set(en:=dispatch_entry s(n2w(jump_byte conditional)));intros z r Run Good.
destruct(jump_route_entry conditional)as(Route & Look).
apply(nullary_catalog_dispatch en z _ _ _(fun x=>buffered_stack x ev rec)r Route Look eq_refl M(fun x y=>buffered_same_data x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(jump_body_buffered conditional(set_locals FEMPTY(dec_clock en))y ev rec o M Fr L Body);
destruct o as[[| | | |v|tag ex|evt]|];exact Flow || contradiction.
Qed.
End QaaE.

Module BBJump.
Import QY.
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
Import Qmz Qwb QdL QbS Qav QeX QaS QbM Qbf.
Import QnN Qpk QbB Qb4 QE6.
Import Qqi QGS QqV QGm Qnx Qcu Qdy Qax Qwy Qj8 QeE Qu0 QgC QgN QdN QbA QKw Qbm QaI.
Import QFA QaF QaO Qlu Qjy QpP Qag QfC Qau QEs.
Import QrK QeY QbC Qbp Qcc QaP Qbt QmR.
Import Q4P.
Import QU.
Import QHT Qhb QnL QaC QZ Qa4 QbL QaK Qa9 QcZ Qaa QFD QpQ QcY.
Import QGU QKu QEy Qjx Qah Qcn QbH Qdb.
Import QsT QgH Qao QUH QOv.
Import QfH.
Import QI8.
Import QY QT Qfg Qaq Qaj Qyc Qai Qev QHz QjI Qaf QJ Qac Qco Qof QN QG QoS QQ0 QoU Q3x.
Import Q3Z QPM QYB QeS QkX Qd3 Qca Qo9 QpK QhD QhK QSz Qe2 QQ Qak Qab Qan QBz.
Import Qrw QqP QCk.
Import Qpm Qd6.
Import Base.
Import SourceSemantics.
Import QH1 QT Qym QU Qap Qak Q1i Q29 Qrg QaE QQ QcZ Qa7 QeK Qab Qai QeM Q0k Qaf Qan QJ Qbt Qaa QN Qhr QG Qaz Qbv Qao QUI.
Import Qp6 Q3h QY Qaq QbA QaK Qev QOv Qpm Qe6 QdO Qd6 QQX Qb6 Qag.
Import Parameters.
Import extra.
Import QKV QWb Qbg.
Import QjI QhK QBz.
Import QQR QUp QPj QGk QF4 QdO QbH Qn4 QmH Qvn QCH Qa6 Qav.

Import QxC.
Import Qjz QQ0 QLN.
Import QeM Q6x Q3t Q5O Qr5 Qfg QoU QqF QeK Qkj QcM Qay QoS Q5y Qai Qfb Qco Qof Qd6 QeS.
Import Qac QcZ.
Import Qo9 Qa9.
Import QXq QUH QSB QrK QpK QZ Qpm QaK QQ.
Import QsT QfH QbL Qcj QaC QaY QaF.
Import QeY Qbt Qag Qev QN3 QG QJ Qaf QN QT Qan Qaa Qa4 QbC Qjx QKu Qyc Qaq Qah Qcn.
Import Qaj QqP QY Q1D.
Import QGZ Q6A.
Import QEy.
Import list.
Import Q0M Qjx QiV QtV Qq3 QTS Q0C Q3u Q3v Q3w Q3g Q4g Qr5 QqF Qlv Qg9 Qdb Qkj SiteEm.
Import QKu QGZ Q5B Q5S Q6a Q6l Q6z.
Import Qyc.
Import QHz QHT QMm QMa Qpm QxC QoS QpK.
Import QFA.
Import QsG QXq QgK Qmz QLe.

Import Qeq QoP Qco QhT QBb QaA Qau.

Import Qmk QiO QaB QDJ.
Import QDQ Qmt Qeg QgV QDo Qrk QpI QaH.
Import Qks.
Import Qya Qna QJ3.
Import QB7 QT6.
Import QUe.
Import QNG.

Import QRW QcZ Qpk.
Import Q8C QOR.
Import QyC.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qaq QaK QhP QaS Qbf QJ Qac.
Import QiH Qaw Qcm Qbk QQ Qah ProtectedGlobal QbH Qad Qae Qaa.
Import QeP Qfd.
Import Qaj QeB Qim Qiw QiD Qej QY QZ.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qa4 Qab QhH Qe5.
Import QdV Qir Qee QbL QaU Qjf QaO QaF QbC Qag.
Import Qii QiR QdN Qhp.
Import Qvw.
Import QB6 Qk4.
Import Quq Qok QsI.
Import Qr0 QaC QfH Qcn Qlu Qcu QwF Qca QbA.
Import Qnx QCV Qfs Qc5 Qa6.
Import QHN Qv7 QnN.
Import Qi0 Qnl Qdo QqU QbD QcW Qjy Qfg QEw QFz.
Import QhB Qqi Qij QeE Qb4 QG Qaf Qav QbB Qak QdL Qax.
Import QCW QJC.
Import QvL QWz Quz Qj4 QE6 QbM QeS QkG QBz QYx Qdy Qdm Qec QNT Q2I QPs Qxx Qv4 QRZ Qe6 QhV QiW Qdk Qfb QPz.
Import Q62 QjF QrS QxJ Qku.
Import QTp Q2p Qss QbS Q63 Q6y Q6T QLT Q6U Q64.
Import QH4 QE1 Qql QiE.
Import Q0P QJi Qct.
Import Qtw QaP.
Import Q9T QCx QIa QYb QMV.
Import QVU.
Import QOf.
Import Qy3 Q3y Q0p QkC Q7l.
Import QhK Qai QuN QNj Qxv.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QCc QzC QuQ QnN Qfb Qpk Qxx QxC QjI QUp QaaC Qaan QeS Qaao QAz Qqi QkG Q9U QlN Qoq Qow Qo0 QoD QyO QgQ Qb1 Qdk.
Import QaaD.
Import Qjz QEA Qxr.

Import QQR Qeq QPM QRW QPj QdO QhK QG QQ QT QN QJ QZ Qav Qak QU QY Qaa Qac Qev QkX Qe2 QCH Qvn Qp2 Qn4 Qpg QPN Q2O QBO QtR QBN Qan QIz QnT QuN QMV QBz QyC Qai Qd3 QbH Qaf QmH QF4 QGk Qah Qcn QNj Qxv.
Import QaK Qag Q2C QCx Qsx Qaj Qbf Qc5 Qec QaU Qfs QiE QhB Qdo QaS QaF QaO Qaq Qfg Qax QbO.
Import QAJ Qwi QkC.

Import Relations.
Import Ql1 QKv Qb4 Qwi Qai Qfb QaP QeE Qtw QbM Qbf QU QaK QZ QbE QiW Qec QbD Qaa Qab QYb QY QbB QdL QbS QAJ QMc Qqz QaS.
Import Qy3.
Import QxJ Quz QeS Qpk QuQ Qs5 QvL Qdm.
Import panSem.
Import QFr QbE QvL Qs5 QcW Qax Qj8 Qd6 QdN Qnx Qaq QZ QY QbD QaC Qac.
Import QEw Qcu.
Import lemmas.
Import QT QN QU Qlk Qng QQ QBk QyT Qa0 Qa1 Qm1 Qmh QgB.
Import asm.
Import QD6 Qli Qhx QtE QqZ Qrz Qvi QbV.
Import QvQ QcG QrL QrO QgF QaF QaO QdG.
Import QaT Qat Qfn Qaj QaC.
Import QaI Qa6.
Import Qhz.
Import Qmy.

Import QhG.
Import QY QZ QgP Qax QgO QgS QaM QfG.
Import alignment.


Import QlY Qcn.
Import QwC QjA QlA QbH Qne.
Import Qc2.

Import QIf QI3 QdN Qt8 QjJ QaK QeP.
Import QED QNX Qvw Q3e QMN Qmt QjL QiW Qbf Qfs.
Import QqX Qg1 Qea Qcs Qel QdV QbC QaB Qba Qmd Qyn.
Import QLb.
Import QNF QtP QsD Qnz Q3V Ql7.
Import QIP Qbo Qnu QZm.
Import Q5N QK6 Q5p QQa QLR Qwf QMU Q5w Qvg Qug Qm2.
Import QgK QRE.
Import QpV QPC Q5x Qf2 QZy.

Import QEv.
Import Qna Qai.
Import QaF QaO QT QN Qqj Qg0 Qaj Qa1.
Import QU QQ QY QhG Qc0 Qaq QbD Qq2 QuC.
Import Qkf Qhf QaI QaC Qa6 Qa0 QaM.
Import Qo3 Qrr QmZ QaT Qau Qfn QrD.
Import Qlm Qr2 Qb7 Qcc QuK Qk1 QbA Qa5 Qbs Qat Qez Qcv Qem QlU Qao.
Import Qti.
Import Qu7 Qvv QvI Qaf Qab Qaa Qax QbE QdT Qft Qak QZ Qg8 Qjo QbL Qqe QG QbS QJ.
Import Qu8 Qtn.
Import Qt1 Qw6 Qwd Qvr Qad Qca.
Import QaW QcY Qqw Qkq Qcu Qbi Qbg QqE Qvl Qv6 Qeg Qf8 Qc6 Qi7 Qv1 Qah ProtectedGlobal Qar QaX Qef Qb0.
Import Qyo QgV Qt3 Qy5 Qhb.
Import Qzy QfC.
Import QmQ Qzq Qks.
Import QrT.
Import Qac Qag.
Import Qzr QmY Qjp.
Import Qur Qp7 QmM QaL Qbu Qqr.
Import Qxn Qb5 Qre Qxd Qan Qbt.
Import QwA QEC.
Import QJl QGY.
Import QIc Qic.
Import QXc.

Import QJp.
Import Quz Qct.
Import QgR QMV Qb4.
Import QiE.
Import QkG QxJ Qi0.
Import finite_map alist.
Import QN QT QJ Qaf QU.
Import QpL.
Import QaM.
Import QbR.
Import Ql7 QcX.
Import QDA QcB.
Import QDv QG.
Import QlS Qru QEr.
Import QjK Qan QlA.
Import QiQ Qbn QEj QaB QY.
Import Qda Qaq QEM Qao.
Import QrH Qhb Qag QbS.
Import QQ QyZ QGI QbL.
Import Qc2.
Import QlY QcY Qbo QbH Qne.
Import Qxm Qsg.
Import Qj4 QKI QjA QwC.
Import QeX Qbc Qaa QbM Qbf QoB.
Import QmT Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qo0 QG Qax QS9 Qxl QE5 QzH QKQ.
Import QGQ QwY Qb3 QEJ QtO QWx QJw.
Import QHX QrV Qr3 QHY.
Import QuY QAX.
Import QXD QRY QSn QzD Qpc.
Import QYH Qyj.
Import QZw Q0h QJA QPy Qao.
Import QgF QZC Q0I QOz QIO.
Import QbM Qbf QpO QrM QY QdG QbB QfG.
Import Qtz.
Import QiW QbD.
Import QeQ Qoc QMc QKR.
Import Qdm Qf4 Qxo QIj QtU.
Import Qx8 QmT Q0i.
Import QeS QhB.
Import QNj.
Import QFI.
Import Qan Qaf Qcx Qiy QnX Q8v Qh8 Qd3 QnS ProtectedGlobal Ql4 Qd6 QiJ Qsr QsG Qay.
Import Qbo Qaa QaP QOd QhL QiC QcM Q1A.
Import Qae Qat QN QU.
Import QeU QkU QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkn Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Import Qg7 Qau Qez.
Import Qda Qgb Qj6.
Import alist.
Import panProps.
Import QiY QlD Qkp QeR QdQ.
Import QkV.
Import Ql5 Qmv.
Import Qgt Qig Qd0 Qci QjD Qag Qjh.

Import Qer QlZ QlT Qld.
Import Qk5 Qmj Qmi QmW Qml.
Import Qmr.
Import QlO Qmn QhJ.
Import QmI.
Import Ql8 ProtectedGlobal Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlW QaL QjY Qmq.
Import Qny QlE Qnm QnD.
Import QnE QnH QmL QkM.
Import Qbc Qap Qie QbU Qit Qkr QcH Qak Qav.
Import QbR Qjl Qjs.
Import QhL Qan QcB Qcx.
Import Qe9 QnX Qiy QlS Qtt QlA Qih QbP QnS Qah.
Import Qob Qsd Qsr QiJ QaP QgY.
Import QbM.
Import Qs0 Qsl QbN.
Import QtG Quh QuP.
Import QgS Qbn Qda.
Import Qn7.
Import QlF QaM QcY.
Import QkI Qhz QoE Qfn QhX.
Import Qvx Qe5 QxS.
Import MessageFields QgP.
Import QF2 Qi4.
Import Qzo QqD.


Import QOL.
Import Qaf.
Import Qay Qbm.
Import QFL QaV.
Import QGe QG Qc4 Qb1 Qbr.
Import QJL.
Import Qd3 QaS.
Import QOl Qck.
Import QGE QT Qat QU QZ Qau Qaq QaB QN QQ Qdj QaC QaI.
Import QaF QaO QhC QaT QaD QY Qty QeB QPR QPX QEI Qc0.
Import QiG QbO Qgy Qpy QgT.
Import QjU Q8P QSe QiC.
Import QHa Qcs.
Import Qe6 Qac.
Import Qc5 QLm Qa0.
Import Qbf QmT.
Import QJ Qaa QbQ Qba.
Import QAS.
Import Qai QaY Qax.
Import QFI QXL Qdy QeE QiO.
Import QB7.
Import QkG QLn.
Import QLv QGa QEm QsJ QrG.
Import QMh QJi Qct.
Import QuL QCm QAb.
Import QKv QkY QbE QdT.
Import QIA QFF Qjw Qm2 QEx.
Import Q9b QE1 QH4 Qxv QMV QyC Qwi QNj.

Import Q9V Qmk Qss.
Import Qcu Q2l Q2m Qae Qad Qel.
Import QG7 Qql Q2z.
Import QJ3 Qaj QNI Qt4 Q5M Q5v.
Import Qsx.
Import QaQ QeI Qhl QpZ Qbk Qlj QaU.
Import QiE QxP QpI Q9m QJS QiN Qnl Qi0 QhB Qip Ql3 QcW Qq8 Qij Qdo QiZ.
Import Qk4.
Import QDW QD1 QDn QE7 Qm9 QcX Qa8 QET Qa6 Qj7.
Import Qa1 QhS QPY QSc QSy.
Import Q87 QLd Quq.

Import BBPc QwH Quq QpI QiE.
Import QOR Qxv Qdy QeE.


Import QPp QaaE Qql.
Open Scope N_scope.
Local Opaque evaluate.

 
Definition bb_residuals6 {F}(start:state 64 F) lower:=
fam_buffer start lower(fun _ op=>w2n op=231 \/w2n op=232) /\
fam_buffer start lower(fun s _=>arithmetic_fetch s) /\fam_buffer start lower(fun s _=>prepared_byte_store s) /\
fam_buffer start lower(fun s _=>prepared_store_for true s) /\fam_buffer start lower(fun s _=>short_operand_fetch s) /\
(forall head x y j,reached QG.entry_call start driver head ->Qb4.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
after_short_cases(dec_clock x)y j ->banked_buffer_head start y).

Theorem residuals5_of_6 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
bb_residuals6 start lower ->bb_residuals5 start lower.
Proof.
intros D start U P(Ext & Ari & Byt & Wid & Sho & Short).
split;[exact Ext|split;[|exact(conj Ari(conj Byt(conj Wid(conj Sho Short))))]].
intros head x y j pc u op a At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Jm La.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qak.declaration_domain guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
unfold w2w in Fetch;destruct Jm as[E|E];rewrite E in Fetch.
- exact(jump_keeps_buffer false a u(path_mapped _ _ _ _ M Site)Fetch Body La).
- exact(jump_keeps_buffer true a u(path_mapped _ _ _ _ M Site)Fetch Body La).
Qed.

 
End BBJump.

Module Qabi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qcm Qbk QQ Qah ProtectedGlobal QbH Qad Qae Qaa.
Import QeP Qfd.
Import Qaj QeB Qim Qiw QiD Qej QY QZ.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qa4 Qab QhH Qe5 Qaf.
Import QdV Qir Qee QbL QaU Qjf QaO QaF QbC Qag.
Import Qii QiR QdN Qhp.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qvw.
Import QB6 Qk4.
Import Quq Qok QsI.
Import Qr0 QbS QaC QfH Qcn Qlu Qcu QwF Qca QbA.
Import Qnx QCV Qfs Qc5 Qa6.
Import QHN Qv7 QnN.
Import Qi0 Qnl Qdo QqU Qj4 QbD QcW Qjy Qfg QEw QFz.
Import QhB Qqi Qij Qdy Qai QeE Qb4 QG Qaf Qav QbB Qak QdL Qax QbM.
Import SourceSemantics.

Import QCW QJC.
Import QIA QxP QFF Qql Qjw Qm2 QEx QpI.
Import Qk4.
Import QDW QD1 QDn QE7 Qm9 QcX QET Qa6 Qj7.
Import Qej QBf Qhz QgS QAv QdN QaI QaB Qa8.
Import asm.
Import lemmas.

Import Qjw Qm2 Qa1.
Import Qbrs QbBR QLd QB7.
Import Q3T QaT Qba.
Import Qb06 QgV.
Import Qya Qna.
Import QgK Qct.
Import Qii QdN Qcu Qac Qag QQ QG Qbp Qaf QT QN Qaq QZ QY QbL QaK Qej QbC Qa4 Qea Qel QdV Qc5 QU Qao QJ Qpo Q9w QbKJ QbPz QbKL QbKK QbVd QbVc QbPA QbGe Qbu5 QZQ QDn QbO QeQ QaU QB6 Q7f QcX Qaj Qhp QaB Qc0 Qan QzN.
Import Qbn QbjD QbA.
Import extra.
Import QQ QG Qa4 Qag.
Import Qb9k QX8 QNI QG7 Qcu Qlj QhS.
Import QFF.

Import QiE QbBR QT6 Qna QgK Qya QB7 Qacv QxP Qql Q9w.

 
Lemma buffered_positioned_call {F}(s t:state 64 F)ev rec left_arg right_arg i j sp r:
mapped s ->frame_record ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->gas_cell s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
buffered_stack s ev rec ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->launch_flow r ->
buffered_stack t ev rec.
Proof.
intros M Fr Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP guest_table(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(function_body guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as <- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;injection E as <- <-;[contradiction|].
apply(buffered_frame_transfer u(set_locals(locals s)u)ev rec eq_refl).
exact(stack_swap_buffered_return en u ev rec i j sp v M Fr eq_refl eq_refl Height FitsI FitsJ(buffered_frame_transfer s en ev rec eq_refl Live)Body).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(evm_error_free_sound (fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (function_body guestFn_stack_swap_positions) eq_refl en u _ (proj1 M) Body).
Qed.

 
Theorem extended_swap_keeps_buffer {F} exchange(s t:state 64 F):
mapped s ->eval s frame_opcode_fetch=Some(ValWord(n2w(extended_swap_byte exchange))) ->
evaluate(frame_dispatch_call,s)=(None,t) ->active_buffered_frame s ->active_buffered_frame t.
Proof.
intros M Fetch Call (ev & rec & Fr & Gap & L);exists ev,rec;split;[exact Fr|split;[exact Gap|]].
apply(buffered_handler_frame_call s t ev rec(n2w(extended_swap_byte exchange))Fetch M Fr Gap L);[|exact Call].
set(en:=dispatch_entry s(n2w(extended_swap_byte exchange)));intros z r Run Good.
destruct(extended_swap_route exchange)as(Route & Look).
apply(nullary_catalog_dispatch en z _ _ _(fun x=>buffered_stack x ev rec)r Route Look eq_refl M(fun x y=>buffered_same_data x y ev rec));[|exact Run|exact Good].
intros y o Body Flow.
assert(Pos:forall(x u:state 64 F)a b i j sp r0,mapped x ->frame_record ev ->eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->gas_cell x ev 16=panSem.Word sp ->
w2n i<w2n sp ->w2n j<w2n sp ->buffered_stack x ev rec ->evaluate(positioned_swap_call a b,x)=(r0,u) ->launch_flow r0 ->buffered_stack u ev rec)
by(intros x u a b i j sp r0 Mx Fx A B H Li Lj Lx E Fl;exact(buffered_positioned_call x u ev rec a b i j sp r0 Mx Fx A B H Li Lj Lx E Fl)).
assert(Ck:forall stmt(x u:state 64 F)fuel r0,checked_effects(effect_function stack_effect fuel)stmt=true ->mapped x ->frame_record ev ->
buffered_stack x ev rec ->evaluate(stmt,x)=(r0,u) ->launch_flow r0 ->buffered_stack u ev rec)
by(intros stmt x u fuel r0 C Mx Fx Lx E Fw;exact(buffered_phrase stmt x u ev rec fuel r0 C Mx Fx Lx E Fw)).
assert(St:forall x:state 64 F,buffered_stack x ev rec ->startup_stack x ev rec)by(intros x Bx;exact(proj1 Bx)).
assert(Dt:forall x u:state 64 F,memory_globals u=memory_globals x ->memaddrs u=memaddrs x ->buffered_stack x ev rec ->buffered_stack u ev rec)
by(intros x u E _;exact(buffered_same_data x u ev rec E)).
assert(Le:buffered_stack(set_locals FEMPTY(dec_clock en))ev rec)by exact(buffered_frame_transfer s _ ev rec eq_refl L).
destruct exchange.
- exact(op_exchange_preserves_mem ev rec(fun x=>buffered_stack x ev rec)St Dt Ck Pos(set_locals FEMPTY(dec_clock en))y o M Fr Le Body Flow).
- exact(op_swapn_preserves_mem ev rec(fun x=>buffered_stack x ev rec)St Dt Ck Pos(set_locals FEMPTY(dec_clock en))y o M Fr Le Body Flow).
Qed.
End Qabi.

Module BBSwap.
Import QY.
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
Import Qmz Qwb QdL QbS Qav QeX QaS QbM Qbf.
Import QnN Qpk QbB Qb4 QE6.
Import Qqi QGS QqV QGm Qnx Qcu Qdy Qax Qwy Qj8 QeE Qu0 QgC QgN QdN QbA QKw Qbm QaI.
Import QFA QaF QaO Qlu Qjy QpP Qag QfC Qau QEs.
Import QrK QeY QbC Qbp Qcc QaP Qbt QmR.
Import Q4P.
Import QU.
Import QHT Qhb QnL QaC QZ Qa4 QbL QaK Qa9 QcZ Qaa QFD QpQ QcY.
Import QGU QKu QEy Qjx Qah Qcn QbH Qdb.
Import QsT QgH Qao QUH QOv.
Import QfH.
Import QI8.
Import QY QT Qfg Qaq Qaj Qyc Qai Qev QHz QjI Qaf QJ Qac Qco Qof QN QG QoS QQ0 QoU Q3x.
Import Q3Z QPM QYB QeS QkX Qd3 Qca Qo9 QpK QhD QhK QSz Qe2 QQ Qak Qab Qan QBz.
Import Qrw QqP QCk.
Import Qpm Qd6.
Import Base.
Import SourceSemantics.
Import QH1 QT Qym QU Qap Qak Q1i Q29 Qrg QaE QQ QcZ Qa7 QeK Qab Qai QeM Q0k Qaf Qan QJ Qbt Qaa QN Qhr QG Qaz Qbv Qao QUI.
Import Qp6 Q3h QY Qaq QbA QaK Qev QOv Qpm Qe6 QdO Qd6 QQX Qb6 Qag.
Import Parameters.
Import extra.
Import QKV QWb Qbg.
Import QjI QhK QBz.
Import QQR QUp QPj QGk QF4 QdO QbH Qn4 QmH Qvn QCH Qa6 Qav.

Import QxC.
Import Qjz QQ0 QLN.
Import QeM Q6x Q3t Q5O Qr5 Qfg QoU QqF QeK Qkj QcM Qay QoS Q5y Qai Qfb Qco Qof Qd6 QeS.
Import Qac QcZ.
Import Qo9 Qa9.
Import QXq QUH QSB QrK QpK QZ Qpm QaK QQ.
Import QsT QfH QbL Qcj QaC QaY QaF.
Import QeY Qbt Qag Qev QN3 QG QJ Qaf QN QT Qan Qaa Qa4 QbC Qjx QKu Qyc Qaq Qah Qcn.
Import Qaj QqP QY Q1D.
Import QGZ Q6A.
Import QEy.
Import list.
Import Q0M Qjx QiV QtV Qq3 QTS Q0C Q3u Q3v Q3w Q3g Q4g Qr5 QqF Qlv Qg9 Qdb Qkj SiteEm.
Import QKu QGZ Q5B Q5S Q6a Q6l Q6z.
Import Qyc.
Import QHz QHT QMm QMa Qpm QxC QoS QpK.
Import QFA.
Import QsG QXq QgK Qmz QLe.

Import Qeq QoP Qco QhT QBb QaA Qau.

Import Qmk QiO QaB QDJ.
Import QDQ Qmt Qeg QgV QDo Qrk QpI QaH.
Import Qks.
Import Qya Qna QJ3.
Import QB7 QT6.
Import QUe.
Import QNG.

Import QRW QcZ Qpk.
Import Q8C QOR.
Import QyC.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qaq QaK QhP QaS Qbf QJ Qac.
Import QiH Qaw Qcm Qbk QQ Qah ProtectedGlobal QbH Qad Qae Qaa.
Import QeP Qfd.
Import Qaj QeB Qim Qiw QiD Qej QY QZ.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qa4 Qab QhH Qe5.
Import QdV Qir Qee QbL QaU Qjf QaO QaF QbC Qag.
Import Qii QiR QdN Qhp.
Import Qvw.
Import QB6 Qk4.
Import Quq Qok QsI.
Import Qr0 QaC QfH Qcn Qlu Qcu QwF Qca QbA.
Import Qnx QCV Qfs Qc5 Qa6.
Import QHN Qv7 QnN.
Import Qi0 Qnl Qdo QqU QbD QcW Qjy Qfg QEw QFz.
Import QhB Qqi Qij QeE Qb4 QG Qaf Qav QbB Qak QdL Qax.
Import QCW QJC.
Import QvL QWz Quz Qj4 QE6 QbM QeS QkG QBz QYx Qdy Qdm Qec QNT Q2I QPs Qxx Qv4 QRZ Qe6 QhV QiW Qdk Qfb QPz.
Import Q62 QjF QrS QxJ Qku.
Import QTp Q2p Qss QbS Q63 Q6y Q6T QLT Q6U Q64.
Import QH4 QE1 Qql QiE.
Import Q0P QJi Qct.
Import Qtw QaP.
Import Q9T QCx QIa QYb QMV.
Import QVU.
Import QOf.
Import Qy3 Q3y Q0p QkC Q7l.
Import QhK Qai QuN QNj Qxv.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QCc QzC QuQ QnN Qfb Qpk Qxx QxC QjI QUp QaaC Qaan QeS Qaao QAz Qqi QkG Q9U QlN Qoq Qow Qo0 QoD QyO QgQ Qb1 Qdk.
Import QaaD.
Import Qjz QEA Qxr.

Import QQR Qeq QPM QRW QPj QdO QhK QG QQ QT QN QJ QZ Qav Qak QU QY Qaa Qac Qev QkX Qe2 QCH Qvn Qp2 Qn4 Qpg QPN Q2O QBO QtR QBN Qan QIz QnT QuN QMV QBz QyC Qai Qd3 QbH Qaf QmH QF4 QGk Qah Qcn QNj Qxv.
Import QaK Qag Q2C QCx Qsx Qaj Qbf Qc5 Qec QaU Qfs QiE QhB Qdo QaS QaF QaO Qaq Qfg Qax QbO.
Import QAJ Qwi QkC.

Import Relations.
Import Ql1 QKv Qb4 Qwi Qai Qfb QaP QeE Qtw QbM Qbf QU QaK QZ QbE QiW Qec QbD Qaa Qab QYb QY QbB QdL QbS QAJ QMc Qqz QaS.
Import Qy3.
Import QxJ Quz QeS Qpk QuQ Qs5 QvL Qdm.
Import panSem.
Import QFr QbE QvL Qs5 QcW Qax Qj8 Qd6 QdN Qnx Qaq QZ QY QbD QaC Qac.
Import QEw Qcu.
Import lemmas.
Import QT QN QU Qlk Qng QQ QBk QyT Qa0 Qa1 Qm1 Qmh QgB.
Import asm.
Import QD6 Qli Qhx QtE QqZ Qrz Qvi QbV.
Import QvQ QcG QrL QrO QgF QaF QaO QdG.
Import QaT Qat Qfn Qaj QaC.
Import QaI Qa6.
Import Qhz.
Import Qmy.

Import QhG.
Import QY QZ QgP Qax QgO QgS QaM QfG.
Import alignment.


Import QlY Qcn.
Import QwC QjA QlA QbH Qne.
Import Qc2.

Import QIf QI3 QdN Qt8 QjJ QaK QeP.
Import QED QNX Qvw Q3e QMN Qmt QjL QiW Qbf Qfs.
Import QqX Qg1 Qea Qcs Qel QdV QbC QaB Qba Qmd Qyn.
Import QLb.
Import QNF QtP QsD Qnz Q3V Ql7.
Import QIP Qbo Qnu QZm.
Import Q5N QK6 Q5p QQa QLR Qwf QMU Q5w Qvg Qug Qm2.
Import QgK QRE.
Import QpV QPC Q5x Qf2 QZy.

Import QEv.
Import Qna Qai.
Import QaF QaO QT QN Qqj Qg0 Qaj Qa1.
Import QU QQ QY QhG Qc0 Qaq QbD Qq2 QuC.
Import Qkf Qhf QaI QaC Qa6 Qa0 QaM.
Import Qo3 Qrr QmZ QaT Qau Qfn QrD.
Import Qlm Qr2 Qb7 Qcc QuK Qk1 QbA Qa5 Qbs Qat Qez Qcv Qem QlU Qao.
Import Qti.
Import Qu7 Qvv QvI Qaf Qab Qaa Qax QbE QdT Qft Qak QZ Qg8 Qjo QbL Qqe QG QbS QJ.
Import Qu8 Qtn.
Import Qt1 Qw6 Qwd Qvr Qad Qca.
Import QaW QcY Qqw Qkq Qcu Qbi Qbg QqE Qvl Qv6 Qeg Qf8 Qc6 Qi7 Qv1 Qah ProtectedGlobal Qar QaX Qef Qb0.
Import Qyo QgV Qt3 Qy5 Qhb.
Import Qzy QfC.
Import QmQ Qzq Qks.
Import QrT.
Import Qac Qag.
Import Qzr QmY Qjp.
Import Qur Qp7 QmM QaL Qbu Qqr.
Import Qxn Qb5 Qre Qxd Qan Qbt.
Import QwA QEC.
Import QJl QGY.
Import QIc Qic.
Import QXc.

Import QJp.
Import Quz Qct.
Import QgR QMV Qb4.
Import QiE.
Import QkG QxJ Qi0.
Import finite_map alist.
Import QN QT QJ Qaf QU.
Import QpL.
Import QaM.
Import QbR.
Import Ql7 QcX.
Import QDA QcB.
Import QDv QG.
Import QlS Qru QEr.
Import QjK Qan QlA.
Import QiQ Qbn QEj QaB QY.
Import Qda Qaq QEM Qao.
Import QrH Qhb Qag QbS.
Import QQ QyZ QGI QbL.
Import Qc2.
Import QlY QcY Qbo QbH Qne.
Import Qxm Qsg.
Import Qj4 QKI QjA QwC.
Import QeX Qbc Qaa QbM Qbf QoB.
Import QmT Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qo0 QG Qax QS9 Qxl QE5 QzH QKQ.
Import QGQ QwY Qb3 QEJ QtO QWx QJw.
Import QHX QrV Qr3 QHY.
Import QuY QAX.
Import QXD QRY QSn QzD Qpc.
Import QYH Qyj.
Import QZw Q0h QJA QPy Qao.
Import QgF QZC Q0I QOz QIO.
Import QbM Qbf QpO QrM QY QdG QbB QfG.
Import Qtz.
Import QiW QbD.
Import QeQ Qoc QMc QKR.
Import Qdm Qf4 Qxo QIj QtU.
Import Qx8 QmT Q0i.
Import QeS QhB.
Import QNj.
Import QFI.
Import Qan Qaf Qcx Qiy QnX Q8v Qh8 Qd3 QnS ProtectedGlobal Ql4 Qd6 QiJ Qsr QsG Qay.
Import Qbo Qaa QaP QOd QhL QiC QcM Q1A.
Import Qae Qat QN QU.
Import QeU QkU QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkn Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Import Qg7 Qau Qez.
Import Qda Qgb Qj6.
Import alist.
Import panProps.
Import QiY QlD Qkp QeR QdQ.
Import QkV.
Import Ql5 Qmv.
Import Qgt Qig Qd0 Qci QjD Qag Qjh.

Import Qer QlZ QlT Qld.
Import Qk5 Qmj Qmi QmW Qml.
Import Qmr.
Import QlO Qmn QhJ.
Import QmI.
Import Ql8 ProtectedGlobal Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlW QaL QjY Qmq.
Import Qny QlE Qnm QnD.
Import QnE QnH QmL QkM.
Import Qbc Qap Qie QbU Qit Qkr QcH Qak Qav.
Import QbR Qjl Qjs.
Import QhL Qan QcB Qcx.
Import Qe9 QnX Qiy QlS Qtt QlA Qih QbP QnS Qah.
Import Qob Qsd Qsr QiJ QaP QgY.
Import QbM.
Import Qs0 Qsl QbN.
Import QtG Quh QuP.
Import QgS Qbn Qda.
Import Qn7.
Import QlF QaM QcY.
Import QkI Qhz QoE Qfn QhX.
Import Qvx Qe5 QxS.
Import MessageFields QgP.
Import QF2 Qi4.
Import Qzo QqD.


Import QOL.
Import Qaf.
Import Qay Qbm.
Import QFL QaV.
Import QGe QG Qc4 Qb1 Qbr.
Import QJL.
Import Qd3 QaS.
Import QOl Qck.
Import QGE QT Qat QU QZ Qau Qaq QaB QN QQ Qdj QaC QaI.
Import QaF QaO QhC QaT QaD QY Qty QeB QPR QPX QEI Qc0.
Import QiG QbO Qgy Qpy QgT.
Import QjU Q8P QSe QiC.
Import QHa Qcs.
Import Qe6 Qac.
Import Qc5 QLm Qa0.
Import Qbf QmT.
Import QJ Qaa QbQ Qba.
Import QAS.
Import Qai QaY Qax.
Import QFI QXL Qdy QeE QiO.
Import QB7.
Import QkG QLn.
Import QLv QGa QEm QsJ QrG.
Import QMh QJi Qct.
Import QuL QCm QAb.
Import QKv QkY QbE QdT.
Import QIA QFF Qjw Qm2 QEx.
Import Q9b QE1 QH4 Qxv QMV QyC Qwi QNj.

Import Q9V Qmk Qss.
Import Qcu Q2l Q2m Qae Qad Qel.
Import QG7 Qql Q2z.
Import QJ3 Qaj QNI Qt4 Q5M Q5v.
Import Qsx.
Import QaQ QeI Qhl QpZ Qbk Qlj QaU.
Import QiE QxP QpI Q9m QJS QiN Qnl Qi0 QhB Qip Ql3 QcW Qq8 Qij Qdo QiZ.
Import Qk4.
Import QDW QD1 QDn QE7 Qm9 QcX Qa8 QET Qa6 Qj7.
Import Qa1 QhS QPY QSc QSy.
Import Q87 QLd Quq.

Import BBPc QwH Quq QpI QiE.
Import QOR Qxv Qdy QeE.

Import QPp QaaE Qql.

Import BBJump Qabi QxP.
Open Scope N_scope.
Local Opaque evaluate.

 
Definition bb_residuals7 {F}(start:state 64 F) lower:=
fam_buffer start lower(fun s _=>arithmetic_fetch s) /\fam_buffer start lower(fun s _=>prepared_byte_store s) /\
fam_buffer start lower(fun s _=>prepared_store_for true s) /\fam_buffer start lower(fun s _=>short_operand_fetch s) /\
(forall head x y j,reached QG.entry_call start driver head ->Qb4.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
after_short_cases(dec_clock x)y j ->banked_buffer_head start y).

Theorem residuals6_of_7 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
bb_residuals7 start lower ->bb_residuals6 start lower.
Proof.
intros D start U P Rest;split;[|exact Rest].
intros head x y j pc u op a At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Ex La.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qak.declaration_domain guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
unfold w2w in Fetch;destruct Ex as[E|E];rewrite E in Fetch.
- exact(extended_swap_keeps_buffer false a u(path_mapped _ _ _ _ M Site)Fetch Body La).
- exact(extended_swap_keeps_buffer true a u(path_mapped _ _ _ _ M Site)Fetch Body La).
Qed.

 
End BBSwap.

Module Qabz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Import Parameters.
Import QiH Qaw Qcm Qbk QQ Qah ProtectedGlobal QbH Qad Qae Qaa.
Import QeP Qfd.
Import Qaj QeB Qim Qiw QiD Qej QY QZ.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qa4 Qab QhH Qe5.
Import QdV Qir Qee QbL QaU Qjf QaO QaF QbC Qag.
Import Qii QiR QdN Qhp.
Import Qvw.
Import QB6 Qk4.
Import Quq Qok QsI.
Import Qr0 QbS QaC QfH Qcn Qlu Qcu QwF Qca QbA.
Import Qnx QCV Qfs Qc5 Qa6.
Import QHN Qv7 QnN.
Import Qi0 Qnl Qdo QqU Qj4 QbD QcW Qjy Qfg QEw QFz.
Import QhB Qqi Qij Qdy Qai QeE Qb4 QG Qaf Qav QbB Qak QdL Qax QbM.
Import SourceSemantics.
Import QCW QJC.
Import QIA QxP QFF Qjw Qm2 QEx QpI.
Import Qql QX8.
Import QEm QmR.
Import QsJ QahH Qt4 QE9.
Import QGa QbVE.
Import Qk4.
Import QDW QD1 QDn QE7 Qm9 QcX QET Qa6 Qj7.
Import Qw3 Qlj Qcu.
Import Qrm QahB.
Import QrQ Q0N Qav Qak QcT QhN Qno Q3W QPe QhV QbD.
Import QaiN Qbp QJx Qa0 QmZ Qty Qaia QLT QahG Q5z Qbf QhS.
Import QqU Qnl QhB QFz QiE QeY Qafp Qea Qel Qais.
Import QHy QcwZ Qb13 QaLh Qmg Qa9 Qm5 Qag Qbq.
Import Qbt.
Import Qej QBf Qhz QgS QAv QdN QaI QaB Qa8.
Import asm.
Import lemmas.
Import QgV Qeg Q7f.
Import QanR Qaoh QanS QeY QKS Qbq Qay QalQ Qb5.
Import QX8 QNI Qan3 Qw3 Qcu Qlj.
Import QqU Qnl QhB QnN Qnx QQ1 Qbp Qfb.
Import QcOL Qaqy Qak Qav Qdo.
Import QxJ Quz QeS Qpk QuQ Qs5 QvL Qdm.
Import QkG QLn Qql QiE.
Import QGa QEm QsJ QrG.
Import QE1 QbD QhV Q5z.
Import QLv QH4.

Import QaaE Qabi Qna QgK Qya QB7 Q3W.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.

 
Lemma scratch_buffered {F}(s t:state 64 F)ev rec:
frame_record ev ->globals t=globals s ->(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->
buffered_stack s ev rec ->buffered_stack t ev rec.
Proof.
intros Fr G Keep((V & Cur & Empty & Stack) & Buf).
pose proof(scratch_frame_slots s t ev Fr Keep)as Fields.
split.
- unfold startup_stack,active_child,empty_word in *;rewrite G;split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Fields by lia;now rewrite G.
- apply(buffer_fields_transfer s t ev);[rewrite G;reflexivity|intros i I;apply Fields;unfold buffer_offset in I;lia|exact Buf].
Qed.

Lemma buffered_checked_phrase {F} root(start:state 64 F)ev rec fuel p:
mapped start ->frame_record ev ->checked_effects(effect_function stack_effect fuel)p=true ->
preserves_phrase root start(fun x=>buffered_stack x ev rec)p.
Proof. intros M Fr Ch x r y At L E Fl;exact(buffered_phrase p x y ev rec fuel r Ch(path_mapped _ _ _ _ M At)Fr L E Fl). Qed.

Lemma tload_buffered_body input ctxt s0 k ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
frame_record ev ->
preserves_phrase QG.entry_call start(fun x=>buffered_stack x ev rec)(function_body guestFn_op_tload).
Proof.
intros D start Fr;set(P:=fun x=>buffered_stack x ev rec).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
apply preserves_bound_call;[exact(fun s t=>buffered_same_data s t ev rec)| |].
- apply(buffered_writer _ start ev rec M Fr);[vm_compute;reflexivity|split;reflexivity].
- apply preserves_seq.
+ apply(buffered_checked_phrase _ start ev rec 2 _ M Fr);vm_compute;reflexivity.
+ refine(transient_tail_rule input ctxt s0 k P D (fun x y=>buffered_same_data x y ev rec) _ _).
* intros x y (G & H);exact(scratch_buffered x y ev rec Fr G H).
* intros x Mx site f args Sel Here;apply existsb_exists in Sel as(key & Member & Id);apply bool_decide_spec in Id;subst key.
apply(buffered_writer _ x ev rec Mx Fr site f args);[destruct Member as[<-|[<-|[<-|[]]]];vm_compute;reflexivity|exact Here].
Qed.

Lemma calldata_buffered_body input ctxt s0 k ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
frame_record ev ->
preserves_phrase QG.entry_call start(fun x=>buffered_stack x ev rec)(function_body guestFn_op_calldataload).
Proof.
intros D start Fr;set(P:=fun x=>buffered_stack x ev rec).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
apply preserves_bound_call;[exact(fun s t=>buffered_same_data s t ev rec)| |].
- apply(buffered_writer _ start ev rec M Fr);[vm_compute;reflexivity|split;reflexivity].
- apply preserves_seq.
+ apply(buffered_checked_phrase _ start ev rec 2 _ M Fr);vm_compute;reflexivity.
+ refine(calldata_after_rule input ctxt s0 k P D (fun x y=>buffered_same_data x y ev rec) (fun x y G H=>scratch_buffered x y ev rec Fr G H) _).
intros u z r Mu Seen Push Good;refine(buffered_phrase calldata_push_end u z ev rec 2 r _ Mu Fr Seen Push _);[vm_compute;reflexivity|].
destruct r;exact Good ||contradiction.
Qed.

Theorem nullary_buffered input ctxt s0 k s t ev rec (op:word 64) f body:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(exists cost,dispatch_route op dispatcher=Some(cost,Some(nullary_leaf f))) ->
FLOOKUP guest_table f=Some([],(body,One)) ->
preserves_phrase QG.entry_call start(fun x=>buffered_stack x ev rec)body ->
reached QG.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord op) ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->buffered_stack s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->buffered_stack t ev rec.
Proof.
intros D start (cost & R) Fn Keep Root Fetch M Fr Gap Live Call.
set(en:=dispatch_entry s op).
pose proof(reached_dispatch_entry _ start s t _ (proj1 M) Root Fetch Call)as Dispatch.
apply(buffered_handler_frame_call s t ev rec op Fetch M Fr Gap Live);[|exact Call].
intros z r Run Good;fold en in Run.
pose proof(reached_dispatch_route _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(nullary_lookup _ _ Fn)as Lookup.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Eq & _);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en f [] body FEMPTY One).
{ exists [];split;[reflexivity|split;[rewrite (proj1 (M:mapped en));exact Lookup|exact(nullary_leaf_clock en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start body (set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(nullary_catalog_dispatch en z _ _ _(fun x=>buffered_stack x ev rec)r (ex_intro _ cost R) Lookup eq_refl M (fun x y=>buffered_same_data x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep _ o y Inside(buffered_frame_transfer s _ ev rec eq_refl Live)Body);destruct o;exact Flow ||contradiction.
Qed.

Theorem arithmetic_buffer_dispatch input ctxt s0 k s z ev rec op r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start dispatcher s ->priced_arithmetic_byte op=true ->has_word s(strlit "op")op ->
frame_record ev ->buffered_stack s ev rec ->
evaluate(dispatcher,s)=(r,z) ->finish_or_error r ->buffered_stack z ev rec.
Proof.
intros D start At Check Arg Fr Live Run Good.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(P:=fun x:state 64 HostMemory.HostMemory=>buffered_stack x ev rec).
assert(T:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y Eq _ _;exact(buffered_same_data x y ev rec Eq)).
refine(checked_opcode_effects dispatcher s P T arithmetic_bank_call _ Ms 5 op s z r Check Arg (reached_root _ _) Live Run Good).
intros site f args Ch Here;apply orb_true_iff in Ch as[Eff|Ws].
- exact(buffered_writer dispatcher s ev rec Ms Fr site f args Eff Here).
- exact(workspace_call_frame input ctxt s0 k dispatcher s P D At (fun x y G H=>scratch_buffered x y ev rec Fr G H) site f args Ws Here).
Qed.

 
Theorem arithmetic_family_keeps_buffer input ctxt s0 k s t(b:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(w2w b)) ->
In(w2n b)buffer_or_arithmetic_bytes ->mapped s ->
evaluate(frame_dispatch_call,s)=(None,t) ->active_buffered_frame s ->active_buffered_frame t.
Proof.
intros D start Root Fetch Member M Call(ev & rec & Fr & Gap & L);exists ev,rec;split;[exact Fr|split;[exact Gap|]].
destruct Member as[B|[B|Arith]].
- change(eval s frame_opcode_fetch=Some(ValWord(n2w(w2n b))))in Fetch;rewrite <-B in Fetch.
destruct tload_nullary_route as(R & Fn).
exact(nullary_buffered input ctxt s0 k s t ev rec _ _ _ D R Fn(tload_buffered_body input ctxt s0 k ev rec D Fr)Root Fetch M Fr Gap L Call).
- change(eval s frame_opcode_fetch=Some(ValWord(n2w(w2n b))))in Fetch;rewrite <-B in Fetch.
destruct calldata_nullary_route as(R & Fn).
exact(nullary_buffered input ctxt s0 k s t ev rec _ _ _ D R Fn(calldata_buffered_body input ctxt s0 k ev rec D Fr)Root Fetch M Fr Gap L Call).
- assert(C:priced_arithmetic_byte(w2w b)=true)by(exact(proj1(forallb_forall _ _) arithmetic_bank_bytes (w2n b) Arith)).
pose proof(reached_dispatch_entry _ start s t _ (proj1 M) Root Fetch Call)as Reach.
apply(buffered_handler_frame_call s t ev rec(w2w b)Fetch M Fr Gap L);[|exact Call].
intros z r Run Good;exact(arithmetic_buffer_dispatch input ctxt s0 k _ z ev rec(w2w b)r D Reach C eq_refl Fr(buffered_frame_transfer s _ ev rec eq_refl L)Run Good).
Qed.
End Qabz.

Module QP1.
Import QY.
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
Import Qmz Qwb QdL QbS Qav QeX QaS QbM Qbf.
Import QnN Qpk QbB Qb4 QE6.
Import Qqi QGS QqV QGm Qnx Qcu Qdy Qax Qwy Qj8 QeE Qu0 QgC QgN QdN QbA QKw Qbm QaI.
Import QFA QaF QaO Qlu Qjy QpP Qag QfC Qau QEs.
Import QrK QeY QbC Qbp Qcc QaP Qbt QmR.
Import Q4P.
Import QU.
Import QHT Qhb QnL QaC QZ Qa4 QbL QaK Qa9 QcZ Qaa QFD QpQ QcY.
Import QGU QKu QEy Qjx Qah Qcn QbH Qdb.
Import QsT QgH Qao QUH QOv.
Import QfH.
Import QI8.
Import QY QT Qfg Qaq Qaj Qyc Qai Qev QHz QjI Qaf QJ Qac Qco Qof QN QG QoS QQ0 QoU Q3x.
Import Q3Z QPM QYB QeS QkX Qd3 Qca Qo9 QpK QhD QhK QSz Qe2 QQ Qak Qab Qan QBz.
Import Qrw QqP QCk.
Import Qpm Qd6.
Import Base.
Import SourceSemantics.
Import QH1 QT Qym QU Qap Qak Q1i Q29 Qrg QaE QQ QcZ Qa7 QeK Qab Qai QeM Q0k Qaf Qan QJ Qbt Qaa QN Qhr QG Qaz Qbv Qao QUI.
Import Qp6 Q3h QY Qaq QbA QaK Qev QOv Qpm Qe6 QdO Qd6 QQX Qb6 Qag.
Import Parameters.
Import extra.
Import QKV QWb Qbg.
Import QjI QhK QBz.
Import QQR QUp QPj QGk QF4 QdO QbH Qn4 QmH Qvn QCH Qa6 Qav.

Import QxC.
Import Qjz QQ0 QLN.
Import QeM Q6x Q3t Q5O Qr5 Qfg QoU QqF QeK Qkj QcM Qay QoS Q5y Qai Qfb Qco Qof Qd6 QeS.
Import Qac QcZ.
Import Qo9 Qa9.
Import QXq QUH QSB QrK QpK QZ Qpm QaK QQ.
Import QsT QfH QbL Qcj QaC QaY QaF.
Import QeY Qbt Qag Qev QN3 QG QJ Qaf QN QT Qan Qaa Qa4 QbC Qjx QKu Qyc Qaq Qah Qcn.
Import Qaj QqP QY Q1D.
Import QGZ Q6A.
Import QEy.
Import list.
Import Q0M Qjx QiV QtV Qq3 QTS Q0C Q3u Q3v Q3w Q3g Q4g Qr5 QqF Qlv Qg9 Qdb Qkj SiteEm.
Import QKu QGZ Q5B Q5S Q6a Q6l Q6z.
Import Qyc.
Import QHz QHT QMm QMa Qpm QxC QoS QpK.
Import QFA.
Import QsG QXq QgK Qmz QLe.

Import Qeq QoP Qco QhT QBb QaA Qau.

Import Qmk QiO QaB QDJ.
Import QDQ Qmt Qeg QgV QDo Qrk QpI QaH.
Import Qks.
Import Qya Qna QJ3.
Import QB7 QT6.
Import QUe.
Import QNG.

Import QRW QcZ Qpk.
Import Q8C QOR.
Import QyC.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qaq QaK QhP QaS Qbf QJ Qac.
Import QiH Qaw Qcm Qbk QQ Qah ProtectedGlobal QbH Qad Qae Qaa.
Import QeP Qfd.
Import Qaj QeB Qim Qiw QiD Qej QY QZ.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qa4 Qab QhH Qe5.
Import QdV Qir Qee QbL QaU Qjf QaO QaF QbC Qag.
Import Qii QiR QdN Qhp.
Import Qvw.
Import QB6 Qk4.
Import Quq Qok QsI.
Import Qr0 QaC QfH Qcn Qlu Qcu QwF Qca QbA.
Import Qnx QCV Qfs Qc5 Qa6.
Import QHN Qv7 QnN.
Import Qi0 Qnl Qdo QqU QbD QcW Qjy Qfg QEw QFz.
Import QhB Qqi Qij QeE Qb4 QG Qaf Qav QbB Qak QdL Qax.
Import QCW QJC.
Import QvL QWz Quz Qj4 QE6 QbM QeS QkG QBz QYx Qdy Qdm Qec QNT Q2I QPs Qxx Qv4 QRZ Qe6 QhV QiW Qdk Qfb QPz.
Import Q62 QjF QrS QxJ Qku.
Import QTp Q2p Qss QbS Q63 Q6y Q6T QLT Q6U Q64.
Import QH4 QE1 Qql QiE.
Import Q0P QJi Qct.
Import Qtw QaP.
Import Q9T QCx QIa QYb QMV.
Import QVU.
Import QOf.
Import Qy3 Q3y Q0p QkC Q7l.
Import QhK Qai QuN QNj Qxv.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QCc QzC QuQ QnN Qfb Qpk Qxx QxC QjI QUp QaaC Qaan QeS Qaao QAz Qqi QkG Q9U QlN Qoq Qow Qo0 QoD QyO QgQ Qb1 Qdk.
Import QaaD.
Import Qjz QEA Qxr.

Import QQR Qeq QPM QRW QPj QdO QhK QG QQ QT QN QJ QZ Qav Qak QU QY Qaa Qac Qev QkX Qe2 QCH Qvn Qp2 Qn4 Qpg QPN Q2O QBO QtR QBN Qan QIz QnT QuN QMV QBz QyC Qai Qd3 QbH Qaf QmH QF4 QGk Qah Qcn QNj Qxv.
Import QaK Qag Q2C QCx Qsx Qaj Qbf Qc5 Qec QaU Qfs QiE QhB Qdo QaS QaF QaO Qaq Qfg Qax QbO.
Import QAJ Qwi QkC.

Import Relations.
Import Ql1 QKv Qb4 Qwi Qai Qfb QaP QeE Qtw QbM Qbf QU QaK QZ QbE QiW Qec QbD Qaa Qab QYb QY QbB QdL QbS QAJ QMc Qqz QaS.
Import Qy3.
Import QxJ Quz QeS Qpk QuQ Qs5 QvL Qdm.
Import panSem.
Import QFr QbE QvL Qs5 QcW Qax Qj8 Qd6 QdN Qnx Qaq QZ QY QbD QaC Qac.
Import QEw Qcu.
Import lemmas.
Import QT QN QU Qlk Qng QQ QBk QyT Qa0 Qa1 Qm1 Qmh QgB.
Import asm.
Import QD6 Qli Qhx QtE QqZ Qrz Qvi QbV.
Import QvQ QcG QrL QrO QgF QaF QaO QdG.
Import QaT Qat Qfn Qaj QaC.
Import QaI Qa6.
Import Qhz.
Import Qmy.

Import QhG.
Import QY QZ QgP Qax QgO QgS QaM QfG.
Import alignment.


Import QlY Qcn.
Import QwC QjA QlA QbH Qne.
Import Qc2.

Import QIf QI3 QdN Qt8 QjJ QaK QeP.
Import QED QNX Qvw Q3e QMN Qmt QjL QiW Qbf Qfs.
Import QqX Qg1 Qea Qcs Qel QdV QbC QaB Qba Qmd Qyn.
Import QLb.
Import QNF QtP QsD Qnz Q3V Ql7.
Import QIP Qbo Qnu QZm.
Import Q5N QK6 Q5p QQa QLR Qwf QMU Q5w Qvg Qug Qm2.
Import QgK QRE.
Import QpV QPC Q5x Qf2 QZy.

Import QEv.
Import Qna Qai.
Import QaF QaO QT QN Qqj Qg0 Qaj Qa1.
Import QU QQ QY QhG Qc0 Qaq QbD Qq2 QuC.
Import Qkf Qhf QaI QaC Qa6 Qa0 QaM.
Import Qo3 Qrr QmZ QaT Qau Qfn QrD.
Import Qlm Qr2 Qb7 Qcc QuK Qk1 QbA Qa5 Qbs Qat Qez Qcv Qem QlU Qao.
Import Qti.
Import Qu7 Qvv QvI Qaf Qab Qaa Qax QbE QdT Qft Qak QZ Qg8 Qjo QbL Qqe QG QbS QJ.
Import Qu8 Qtn.
Import Qt1 Qw6 Qwd Qvr Qad Qca.
Import QaW QcY Qqw Qkq Qcu Qbi Qbg QqE Qvl Qv6 Qeg Qf8 Qc6 Qi7 Qv1 Qah ProtectedGlobal Qar QaX Qef Qb0.
Import Qyo QgV Qt3 Qy5 Qhb.
Import Qzy QfC.
Import QmQ Qzq Qks.
Import QrT.
Import Qac Qag.
Import Qzr QmY Qjp.
Import Qur Qp7 QmM QaL Qbu Qqr.
Import Qxn Qb5 Qre Qxd Qan Qbt.
Import QwA QEC.
Import QJl QGY.
Import QIc Qic.
Import QXc.

Import QJp.
Import Quz Qct.
Import QgR QMV Qb4.
Import QiE.
Import QkG QxJ Qi0.
Import finite_map alist.
Import QN QT QJ Qaf QU.
Import QpL.
Import QaM.
Import QbR.
Import Ql7 QcX.
Import QDA QcB.
Import QDv QG.
Import QlS Qru QEr.
Import QjK Qan QlA.
Import QiQ Qbn QEj QaB QY.
Import Qda Qaq QEM Qao.
Import QrH Qhb Qag QbS.
Import QQ QyZ QGI QbL.
Import Qc2.
Import QlY QcY Qbo QbH Qne.
Import Qxm Qsg.
Import Qj4 QKI QjA QwC.
Import QeX Qbc Qaa QbM Qbf QoB.
Import QmT Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qo0 QG Qax QS9 Qxl QE5 QzH QKQ.
Import QGQ QwY Qb3 QEJ QtO QWx QJw.
Import QHX QrV Qr3 QHY.
Import QuY QAX.
Import QXD QRY QSn QzD Qpc.
Import QYH Qyj.
Import QZw Q0h QJA QPy Qao.
Import QgF QZC Q0I QOz QIO.
Import QbM Qbf QpO QrM QY QdG QbB QfG.
Import Qtz.
Import QiW QbD.
Import QeQ Qoc QMc QKR.
Import Qdm Qf4 Qxo QIj QtU.
Import Qx8 QmT Q0i.
Import QeS QhB.
Import QNj.
Import QFI.
Import Qan Qaf Qcx Qiy QnX Q8v Qh8 Qd3 QnS ProtectedGlobal Ql4 Qd6 QiJ Qsr QsG Qay.
Import Qbo Qaa QaP QOd QhL QiC QcM Q1A.
Import Qae Qat QN QU.
Import QeU QkU QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkn Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Import Qg7 Qau Qez.
Import Qda Qgb Qj6.
Import alist.
Import panProps.
Import QiY QlD Qkp QeR QdQ.
Import QkV.
Import Ql5 Qmv.
Import Qgt Qig Qd0 Qci QjD Qag Qjh.

Import Qer QlZ QlT Qld.
Import Qk5 Qmj Qmi QmW Qml.
Import Qmr.
Import QlO Qmn QhJ.
Import QmI.
Import Ql8 ProtectedGlobal Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlW QaL QjY Qmq.
Import Qny QlE Qnm QnD.
Import QnE QnH QmL QkM.
Import Qbc Qap Qie QbU Qit Qkr QcH Qak Qav.
Import QbR Qjl Qjs.
Import QhL Qan QcB Qcx.
Import Qe9 QnX Qiy QlS Qtt QlA Qih QbP QnS Qah.
Import Qob Qsd Qsr QiJ QaP QgY.
Import QbM.
Import Qs0 Qsl QbN.
Import QtG Quh QuP.
Import QgS Qbn Qda.
Import Qn7.
Import QlF QaM QcY.
Import QkI Qhz QoE Qfn QhX.
Import Qvx Qe5 QxS.
Import MessageFields QgP.
Import QF2 Qi4.
Import Qzo QqD.


Import QOL.
Import Qaf.
Import Qay Qbm.
Import QFL QaV.
Import QGe QG Qc4 Qb1 Qbr.
Import QJL.
Import Qd3 QaS.
Import QOl Qck.
Import QGE QT Qat QU QZ Qau Qaq QaB QN QQ Qdj QaC QaI.
Import QaF QaO QhC QaT QaD QY Qty QeB QPR QPX QEI Qc0.
Import QiG QbO Qgy Qpy QgT.
Import QjU Q8P QSe QiC.
Import QHa Qcs.
Import Qe6 Qac.
Import Qc5 QLm Qa0.
Import Qbf QmT.
Import QJ Qaa QbQ Qba.
Import QAS.
Import Qai QaY Qax.
Import QFI QXL Qdy QeE QiO.
Import QB7.
Import QkG QLn.
Import QLv QGa QEm QsJ QrG.
Import QMh QJi Qct.
Import QuL QCm QAb.
Import QKv QkY QbE QdT.
Import QIA QFF Qjw Qm2 QEx.
Import Q9b QE1 QH4 Qxv QMV QyC Qwi QNj.

Import Q9V Qmk Qss.
Import Qcu Q2l Q2m Qae Qad Qel.
Import QG7 Qql Q2z.
Import QJ3 Qaj QNI Qt4 Q5M Q5v.
Import Qsx.
Import QaQ QeI Qhl QpZ Qbk Qlj QaU.
Import QiE QxP QpI Q9m QJS QiN Qnl Qi0 QhB Qip Ql3 QcW Qq8 Qij Qdo QiZ.
Import Qk4.
Import QDW QD1 QDn QE7 Qm9 QcX Qa8 QET Qa6 Qj7.
Import Qa1 QhS QPY QSc QSy.
Import Q87 QLd Quq.

Import BBPc QwH Quq QpI QiE.
Import QOR Qxv Qdy QeE.

Import QPp QaaE Qql.
Import BBJump Qabi QxP.

Import BBSwap Qabz.
Open Scope N_scope.
Local Opaque evaluate.

 
Definition bb_residuals8 {F}(start:state 64 F) lower:=
fam_buffer start lower(fun s _=>prepared_byte_store s) /\
fam_buffer start lower(fun s _=>prepared_store_for true s) /\fam_buffer start lower(fun s _=>short_operand_fetch s) /\
(forall head x y j,reached QG.entry_call start driver head ->Qb4.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
after_short_cases(dec_clock x)y j ->banked_buffer_head start y).

Theorem residuals7_of_8 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
bb_residuals8 start lower ->bb_residuals7 start lower.
Proof.
intros D start U P Rest;split;[|exact Rest].
intros head x y j pc u op a At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Ar La.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qak.declaration_domain guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct Ar as(pc' & b & Pc' & Fb & Member);rewrite Pc in Pc';injection Pc' as <-.
exact(arithmetic_family_keeps_buffer input ctxt s0 k a u b D Site Fb Member(path_mapped _ _ _ _ M Site)Body La).
Qed.

 
End QP1.

Module QabX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qcm Qbk QQ Qah ProtectedGlobal QbH Qad Qae Qaa.
Import QeP Qfd.
Import Qaj QeB Qim Qiw QiD Qej QY QZ.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qa4 Qab QhH Qe5 Qaf.
Import QdV Qir Qee QbL QaU Qjf QaO QaF QbC Qag.
Import Qii QiR QdN Qhp.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qk4 Qj7.
Import Qeg QIF QKi Qcu.
Import QeY Qbp Qar QgV QQ1.
Import Qmd QapH QGJ.
Import QRR Qty QbD Qq2 QdN QbPU.
Import Qjw Qm2 QVo Qt8 QiG QjJ.
Import Qw3 QNI QG7 Qlj QCx QiH.

Import Qfg QBY QeB Qim.


Import Q9T QiE QhB Qi0 Qnl QnN Qdo QNg Qnx QbE QsJ Qbf Qfs Qc5 Qxv QyC Qb4.


Import Q2C Qbyx Qsx QaaE Qna QgK Qya QB7.

 
Lemma operand_binding_buffered {F}(s:state 64 F) ev rec site f args cost p ls rt r z:
operand_binding_price f=Some cost ->mapped s ->frame_record ev ->calls_here site f args ->buffered_stack s ev rec ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->finish_or_error r ->
buffered_stack z ev rec.
Proof.
intros Price M Fr Here L Entry Run Good;pose proof Entry as(vs & Args & Look & _).
unfold operand_binding_price in Price.
destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f.
exact(buffered_writer site s ev rec M Fr site(strlit "stack_pop")args ltac:(vm_compute;reflexivity)Here s p ls rt r z(reached_root _ _)L Entry Run Good).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
set(en:=set_locals ls(dec_clock s))in *.
pose proof L as((Ev & _) & _).
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst;rewrite(proj1 M)in Look;exfalso;exact(evm_safe_callee_sound 4 (strlit "to_address_masked") ltac:(vm_compute;reflexivity) vs p ls rt Look en z ex (proj1 M) Run). }
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
assert(Fit:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
destruct(to_address_masked_writes en z ev v (proj1 M) Ev ltac:(lia) Run)as(G & Words).
assert(Keep:forall i,i<=232 ->gas_cell z ev i=gas_cell s ev i)by(intros;unfold gas_cell;apply Words;left;rewrite frame_slot_offset by lia;lia).
destruct L as((V & Cur & Empty & St) & Buf);split.
+ unfold startup_stack,active_child,empty_word in *;rewrite G;split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct St as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Keep by lia;now rewrite G.
+ apply(buffer_fields_transfer s z ev);[rewrite G;reflexivity|intros i I;apply Keep;unfold buffer_offset in I;lia|exact Buf].
Qed.

 
Theorem short_keeps_buffer {F}(s t:state 64 F)(b:word 8):
mapped s ->short_stack_at s b ->eval s frame_opcode_fetch=Some(ValWord(w2w b)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->active_buffered_frame s ->active_buffered_frame t.
Proof.
intros M(ev' & Act & Short)Fetch Run(ev & rec & Fr & Gap & L);exists ev,rec;split;[exact Fr|split;[exact Gap|]].
pose proof L as((V & _) & _);unfold active_child in Act,V;rewrite V in Act;injection Act as <-.
apply(buffered_handler_frame_call s t ev rec(w2w b)Fetch M Fr Gap L);[|exact Run].
intros z r Step Flow.
assert(Calls:forall site(x:state 64 F)f args cost,operand_binding_price f=Some cost ->mapped x ->frame_record ev ->calls_here site f args ->
forall p ls rt r0 y,buffered_stack x ev rec ->QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r0,y) ->finish_or_error r0 ->buffered_stack y ev rec)
by(intros site x f args cost Price Mx Fx Here p ls rt r0 y Lx Entry Call Good;exact(operand_binding_buffered x ev rec site f args cost p ls rt r0 y Price Mx Fx Here Lx Entry Call Good)).
exact(short_operand_dispatch ev rec(fun x=>buffered_stack x ev rec)(fun x H=>proj1 H)(fun x y E=>buffered_same_data x y ev rec E)Calls
(dispatch_entry s(w2w b))z(w2w b)r Short eq_refl M Fr(buffered_frame_transfer s _ ev rec eq_refl L)Step Flow).
Qed.
End QabX.

Module QQc.
Import QY.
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
Import Qmz Qwb QdL QbS Qav QeX QaS QbM Qbf.
Import QnN Qpk QbB Qb4 QE6.
Import Qqi QGS QqV QGm Qnx Qcu Qdy Qax Qwy Qj8 QeE Qu0 QgC QgN QdN QbA QKw Qbm QaI.
Import QFA QaF QaO Qlu Qjy QpP Qag QfC Qau QEs.
Import QrK QeY QbC Qbp Qcc QaP Qbt QmR.
Import Q4P.
Import QU.
Import QHT Qhb QnL QaC QZ Qa4 QbL QaK Qa9 QcZ Qaa QFD QpQ QcY.
Import QGU QKu QEy Qjx Qah Qcn QbH Qdb.
Import QsT QgH Qao QUH QOv.
Import QfH.
Import QI8.
Import QY QT Qfg Qaq Qaj Qyc Qai Qev QHz QjI Qaf QJ Qac Qco Qof QN QG QoS QQ0 QoU Q3x.
Import Q3Z QPM QYB QeS QkX Qd3 Qca Qo9 QpK QhD QhK QSz Qe2 QQ Qak Qab Qan QBz.
Import Qrw QqP QCk.
Import Qpm Qd6.
Import Base.
Import SourceSemantics.
Import QH1 QT Qym QU Qap Qak Q1i Q29 Qrg QaE QQ QcZ Qa7 QeK Qab Qai QeM Q0k Qaf Qan QJ Qbt Qaa QN Qhr QG Qaz Qbv Qao QUI.
Import Qp6 Q3h QY Qaq QbA QaK Qev QOv Qpm Qe6 QdO Qd6 QQX Qb6 Qag.
Import Parameters.
Import extra.
Import QKV QWb Qbg.
Import QjI QhK QBz.
Import QQR QUp QPj QGk QF4 QdO QbH Qn4 QmH Qvn QCH Qa6 Qav.

Import QxC.
Import Qjz QQ0 QLN.
Import QeM Q6x Q3t Q5O Qr5 Qfg QoU QqF QeK Qkj QcM Qay QoS Q5y Qai Qfb Qco Qof Qd6 QeS.
Import Qac QcZ.
Import Qo9 Qa9.
Import QXq QUH QSB QrK QpK QZ Qpm QaK QQ.
Import QsT QfH QbL Qcj QaC QaY QaF.
Import QeY Qbt Qag Qev QN3 QG QJ Qaf QN QT Qan Qaa Qa4 QbC Qjx QKu Qyc Qaq Qah Qcn.
Import Qaj QqP QY Q1D.
Import QGZ Q6A.
Import QEy.
Import list.
Import Q0M Qjx QiV QtV Qq3 QTS Q0C Q3u Q3v Q3w Q3g Q4g Qr5 QqF Qlv Qg9 Qdb Qkj SiteEm.
Import QKu QGZ Q5B Q5S Q6a Q6l Q6z.
Import Qyc.
Import QHz QHT QMm QMa Qpm QxC QoS QpK.
Import QFA.
Import QsG QXq QgK Qmz QLe.

Import Qeq QoP Qco QhT QBb QaA Qau.

Import Qmk QiO QaB QDJ.
Import QDQ Qmt Qeg QgV QDo Qrk QpI QaH.
Import Qks.
Import Qya Qna QJ3.
Import QB7 QT6.
Import QUe.
Import QNG.

Import QRW QcZ Qpk.
Import Q8C QOR.
Import QyC.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qaq QaK QhP QaS Qbf QJ Qac.
Import QiH Qaw Qcm Qbk QQ Qah ProtectedGlobal QbH Qad Qae Qaa.
Import QeP Qfd.
Import Qaj QeB Qim Qiw QiD Qej QY QZ.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qa4 Qab QhH Qe5.
Import QdV Qir Qee QbL QaU Qjf QaO QaF QbC Qag.
Import Qii QiR QdN Qhp.
Import Qvw.
Import QB6 Qk4.
Import Quq Qok QsI.
Import Qr0 QaC QfH Qcn Qlu Qcu QwF Qca QbA.
Import Qnx QCV Qfs Qc5 Qa6.
Import QHN Qv7 QnN.
Import Qi0 Qnl Qdo QqU QbD QcW Qjy Qfg QEw QFz.
Import QhB Qqi Qij QeE Qb4 QG Qaf Qav QbB Qak QdL Qax.
Import QCW QJC.
Import QvL QWz Quz Qj4 QE6 QbM QeS QkG QBz QYx Qdy Qdm Qec QNT Q2I QPs Qxx Qv4 QRZ Qe6 QhV QiW Qdk Qfb QPz.
Import Q62 QjF QrS QxJ Qku.
Import QTp Q2p Qss QbS Q63 Q6y Q6T QLT Q6U Q64.
Import QH4 QE1 Qql QiE.
Import Q0P QJi Qct.
Import Qtw QaP.
Import Q9T QCx QIa QYb QMV.
Import QVU.
Import QOf.
Import Qy3 Q3y Q0p QkC Q7l.
Import QhK Qai QuN QNj Qxv.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QCc QzC QuQ QnN Qfb Qpk Qxx QxC QjI QUp QaaC Qaan QeS Qaao QAz Qqi QkG Q9U QlN Qoq Qow Qo0 QoD QyO QgQ Qb1 Qdk.
Import QaaD.
Import Qjz QEA Qxr.

Import QQR Qeq QPM QRW QPj QdO QhK QG QQ QT QN QJ QZ Qav Qak QU QY Qaa Qac Qev QkX Qe2 QCH Qvn Qp2 Qn4 Qpg QPN Q2O QBO QtR QBN Qan QIz QnT QuN QMV QBz QyC Qai Qd3 QbH Qaf QmH QF4 QGk Qah Qcn QNj Qxv.
Import QaK Qag Q2C QCx Qsx Qaj Qbf Qc5 Qec QaU Qfs QiE QhB Qdo QaS QaF QaO Qaq Qfg Qax QbO.
Import QAJ Qwi QkC.

Import Relations.
Import Ql1 QKv Qb4 Qwi Qai Qfb QaP QeE Qtw QbM Qbf QU QaK QZ QbE QiW Qec QbD Qaa Qab QYb QY QbB QdL QbS QAJ QMc Qqz QaS.
Import Qy3.
Import QxJ Quz QeS Qpk QuQ Qs5 QvL Qdm.
Import panSem.
Import QFr QbE QvL Qs5 QcW Qax Qj8 Qd6 QdN Qnx Qaq QZ QY QbD QaC Qac.
Import QEw Qcu.
Import lemmas.
Import QT QN QU Qlk Qng QQ QBk QyT Qa0 Qa1 Qm1 Qmh QgB.
Import asm.
Import QD6 Qli Qhx QtE QqZ Qrz Qvi QbV.
Import QvQ QcG QrL QrO QgF QaF QaO QdG.
Import QaT Qat Qfn Qaj QaC.
Import QaI Qa6.
Import Qhz.
Import Qmy.

Import QhG.
Import QY QZ QgP Qax QgO QgS QaM QfG.
Import alignment.


Import QlY Qcn.
Import QwC QjA QlA QbH Qne.
Import Qc2.

Import QIf QI3 QdN Qt8 QjJ QaK QeP.
Import QED QNX Qvw Q3e QMN Qmt QjL QiW Qbf Qfs.
Import QqX Qg1 Qea Qcs Qel QdV QbC QaB Qba Qmd Qyn.
Import QLb.
Import QNF QtP QsD Qnz Q3V Ql7.
Import QIP Qbo Qnu QZm.
Import Q5N QK6 Q5p QQa QLR Qwf QMU Q5w Qvg Qug Qm2.
Import QgK QRE.
Import QpV QPC Q5x Qf2 QZy.

Import QEv.
Import Qna Qai.
Import QaF QaO QT QN Qqj Qg0 Qaj Qa1.
Import QU QQ QY QhG Qc0 Qaq QbD Qq2 QuC.
Import Qkf Qhf QaI QaC Qa6 Qa0 QaM.
Import Qo3 Qrr QmZ QaT Qau Qfn QrD.
Import Qlm Qr2 Qb7 Qcc QuK Qk1 QbA Qa5 Qbs Qat Qez Qcv Qem QlU Qao.
Import Qti.
Import Qu7 Qvv QvI Qaf Qab Qaa Qax QbE QdT Qft Qak QZ Qg8 Qjo QbL Qqe QG QbS QJ.
Import Qu8 Qtn.
Import Qt1 Qw6 Qwd Qvr Qad Qca.
Import QaW QcY Qqw Qkq Qcu Qbi Qbg QqE Qvl Qv6 Qeg Qf8 Qc6 Qi7 Qv1 Qah ProtectedGlobal Qar QaX Qef Qb0.
Import Qyo QgV Qt3 Qy5 Qhb.
Import Qzy QfC.
Import QmQ Qzq Qks.
Import QrT.
Import Qac Qag.
Import Qzr QmY Qjp.
Import Qur Qp7 QmM QaL Qbu Qqr.
Import Qxn Qb5 Qre Qxd Qan Qbt.
Import QwA QEC.
Import QJl QGY.
Import QIc Qic.
Import QXc.

Import QJp.
Import Quz Qct.
Import QgR QMV Qb4.
Import QiE.
Import QkG QxJ Qi0.
Import finite_map alist.
Import QN QT QJ Qaf QU.
Import QpL.
Import QaM.
Import QbR.
Import Ql7 QcX.
Import QDA QcB.
Import QDv QG.
Import QlS Qru QEr.
Import QjK Qan QlA.
Import QiQ Qbn QEj QaB QY.
Import Qda Qaq QEM Qao.
Import QrH Qhb Qag QbS.
Import QQ QyZ QGI QbL.
Import Qc2.
Import QlY QcY Qbo QbH Qne.
Import Qxm Qsg.
Import Qj4 QKI QjA QwC.
Import QeX Qbc Qaa QbM Qbf QoB.
Import QmT Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qo0 QG Qax QS9 Qxl QE5 QzH QKQ.
Import QGQ QwY Qb3 QEJ QtO QWx QJw.
Import QHX QrV Qr3 QHY.
Import QuY QAX.
Import QXD QRY QSn QzD Qpc.
Import QYH Qyj.
Import QZw Q0h QJA QPy Qao.
Import QgF QZC Q0I QOz QIO.
Import QbM Qbf QpO QrM QY QdG QbB QfG.
Import Qtz.
Import QiW QbD.
Import QeQ Qoc QMc QKR.
Import Qdm Qf4 Qxo QIj QtU.
Import Qx8 QmT Q0i.
Import QeS QhB.
Import QNj.
Import QFI.
Import Qan Qaf Qcx Qiy QnX Q8v Qh8 Qd3 QnS ProtectedGlobal Ql4 Qd6 QiJ Qsr QsG Qay.
Import Qbo Qaa QaP QOd QhL QiC QcM Q1A.
Import Qae Qat QN QU.
Import QeU QkU QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkn Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Import Qg7 Qau Qez.
Import Qda Qgb Qj6.
Import alist.
Import panProps.
Import QiY QlD Qkp QeR QdQ.
Import QkV.
Import Ql5 Qmv.
Import Qgt Qig Qd0 Qci QjD Qag Qjh.

Import Qer QlZ QlT Qld.
Import Qk5 Qmj Qmi QmW Qml.
Import Qmr.
Import QlO Qmn QhJ.
Import QmI.
Import Ql8 ProtectedGlobal Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlW QaL QjY Qmq.
Import Qny QlE Qnm QnD.
Import QnE QnH QmL QkM.
Import Qbc Qap Qie QbU Qit Qkr QcH Qak Qav.
Import QbR Qjl Qjs.
Import QhL Qan QcB Qcx.
Import Qe9 QnX Qiy QlS Qtt QlA Qih QbP QnS Qah.
Import Qob Qsd Qsr QiJ QaP QgY.
Import QbM.
Import Qs0 Qsl QbN.
Import QtG Quh QuP.
Import QgS Qbn Qda.
Import Qn7.
Import QlF QaM QcY.
Import QkI Qhz QoE Qfn QhX.
Import Qvx Qe5 QxS.
Import MessageFields QgP.
Import QF2 Qi4.
Import Qzo QqD.


Import QOL.
Import Qaf.
Import Qay Qbm.
Import QFL QaV.
Import QGe QG Qc4 Qb1 Qbr.
Import QJL.
Import Qd3 QaS.
Import QOl Qck.
Import QGE QT Qat QU QZ Qau Qaq QaB QN QQ Qdj QaC QaI.
Import QaF QaO QhC QaT QaD QY Qty QeB QPR QPX QEI Qc0.
Import QiG QbO Qgy Qpy QgT.
Import QjU Q8P QSe QiC.
Import QHa Qcs.
Import Qe6 Qac.
Import Qc5 QLm Qa0.
Import Qbf QmT.
Import QJ Qaa QbQ Qba.
Import QAS.
Import Qai QaY Qax.
Import QFI QXL Qdy QeE QiO.
Import QB7.
Import QkG QLn.
Import QLv QGa QEm QsJ QrG.
Import QMh QJi Qct.
Import QuL QCm QAb.
Import QKv QkY QbE QdT.
Import QIA QFF Qjw Qm2 QEx.
Import Q9b QE1 QH4 Qxv QMV QyC Qwi QNj.

Import Q9V Qmk Qss.
Import Qcu Q2l Q2m Qae Qad Qel.
Import QG7 Qql Q2z.
Import QJ3 Qaj QNI Qt4 Q5M Q5v.
Import Qsx.
Import QaQ QeI Qhl QpZ Qbk Qlj QaU.
Import QiE QxP QpI Q9m QJS QiN Qnl Qi0 QhB Qip Ql3 QcW Qq8 Qij Qdo QiZ.
Import Qk4.
Import QDW QD1 QDn QE7 Qm9 QcX Qa8 QET Qa6 Qj7.
Import Qa1 QhS QPY QSc QSy.
Import Q87 QLd Quq.

Import BBPc QwH Quq QpI QiE.
Import QOR Qxv Qdy QeE.

Import QPp QaaE Qql.
Import BBJump Qabi QxP.
Import BBSwap Qabz.

Import QP1 QabX Qwi Qsx.
Open Scope N_scope.
Local Opaque evaluate.

 
Definition bb_residuals9 {F}(start:state 64 F) lower:=
fam_buffer start lower(fun s _=>prepared_byte_store s) /\fam_buffer start lower(fun s _=>prepared_store_for true s) /\
(forall head x y j,reached QG.entry_call start driver head ->Qb4.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
after_short_cases(dec_clock x)y j ->banked_buffer_head start y).

Theorem residuals8_of_9 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
bb_residuals9 start lower ->bb_residuals8 start lower.
Proof.
intros D start U P(Byt & Wid & Short);split;[exact Byt|split;[exact Wid|split;[|exact Short]]].
intros head x y j pc u op a At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Sf La.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qak.declaration_domain guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct Sf as(pc' & b & Pc' & Fb & (ev' & Act & Cell));rewrite Pc in Pc';injection Pc' as <-.
assert(Sa:short_stack_at a b)by(exists ev';exact(conj Act Cell)).
exact(short_keeps_buffer a u b(path_mapped _ _ _ _ M Site)Sa Fb Body La).
Qed.

 
End QQc.

Module QacX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qcm Qbk QQ Qah ProtectedGlobal QbH Qad Qae Qaa.
Import QeP Qfd.
Import Qaj QeB Qim Qiw QiD Qej QY QZ.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qa4 Qab QhH Qe5 Qaf.
Import QdV Qir Qee QbL QaU Qjf QaO QaF QbC Qag.
Import Qii QiR QdN Qhp.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qvw.
Import QB6 Qk4.
Import Quq Qok QsI.
Import Qr0 QbS QaC QfH Qcn Qlu Qcu QwF Qca QbA.
Import Qnx QCV Qfs Qc5 Qa6.
Import QHN Qv7 QnN.
Import Qi0 Qnl Qdo QqU Qj4 QbD QcW Qjy Qfg QEw QFz.
Import QhB Qqi Qij Qdy Qai QeE Qb4 QG Qaf Qav QbB Qak QdL Qax QbM.
Import SourceSemantics.

Import QxJ Quz QeS Qpk QuQ Qs5 QvL Qdm.
Import QkG QLn Qql QiE.
Import QLv QGa QE1 QEm QsJ QrG.

Import QH4 QMh QJi Qct.
Import Qxv QMV QuL QAb.
Import QKv QkY QbE QdT.

Import QyC QCm QB7 Qna.

 
Theorem prepared_store_keeps_buffer {F} wide(s t:state 64 F) ev rec:
eval s frame_opcode_fetch=Some(ValWord(n2w(memory_store_byte wide))) ->mapped s ->guest_arenas s ->
executing_stack_state s ev rec ->placed_frame_buffer s ev /\store_range_check(memory s)ev=true ->
evaluate(frame_dispatch_call,s)=(None,t) ->active_buffered_frame s ->active_buffered_frame t.
Proof.
intros Fetch M Arena L(Buf & Check)Call(ev' & rec' & Fr & Gap & (St' & _)).
pose proof L as((V & Cur & _) & _);destruct St' as(V' & Cur' & _).
unfold active_child in V,V';rewrite V in V';injection V' as <-;rewrite Cur in Cur';injection Cur' as <-.
apply andb_true_iff in Check as(Al & Low).
assert(Aligned:len_aligned s ev)by(exists(load_table(memory s)ev 32);split;[apply load_cell_word|now apply N.eqb_eq]).
assert(Safe:bank_store_ready wide s(load_table(memory s)ev 32)(load_table(memory s)ev 64))by(left;now apply N.ltb_lt).
destruct(in_range_store_fields wide s ev rec Fr(proj1 L)Buf Aligned Safe)as(cur & gas & Len & Gas & Cap & Align & Roof).
destruct(store_op_dispatch_bank_in_range wide s t ev rec cur gas Fetch M Fr Gap L Buf Arena Len Gas Cap Align Roof Call)as((Lt & _) & Bt).
exists ev,rec;split;[exact Fr|split;[exact Gap|split;[exact(proj1 Lt)|exact Bt]]].
Qed.
End QacX.

Module QQd.
Import QY.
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
Import Qmz Qwb QdL QbS Qav QeX QaS QbM Qbf.
Import QnN Qpk QbB Qb4 QE6.
Import Qqi QGS QqV QGm Qnx Qcu Qdy Qax Qwy Qj8 QeE Qu0 QgC QgN QdN QbA QKw Qbm QaI.
Import QFA QaF QaO Qlu Qjy QpP Qag QfC Qau QEs.
Import QrK QeY QbC Qbp Qcc QaP Qbt QmR.
Import Q4P.
Import QU.
Import QHT Qhb QnL QaC QZ Qa4 QbL QaK Qa9 QcZ Qaa QFD QpQ QcY.
Import QGU QKu QEy Qjx Qah Qcn QbH Qdb.
Import QsT QgH Qao QUH QOv.
Import QfH.
Import QI8.
Import QY QT Qfg Qaq Qaj Qyc Qai Qev QHz QjI Qaf QJ Qac Qco Qof QN QG QoS QQ0 QoU Q3x.
Import Q3Z QPM QYB QeS QkX Qd3 Qca Qo9 QpK QhD QhK QSz Qe2 QQ Qak Qab Qan QBz.
Import Qrw QqP QCk.
Import Qpm Qd6.
Import Base.
Import SourceSemantics.
Import QH1 QT Qym QU Qap Qak Q1i Q29 Qrg QaE QQ QcZ Qa7 QeK Qab Qai QeM Q0k Qaf Qan QJ Qbt Qaa QN Qhr QG Qaz Qbv Qao QUI.
Import Qp6 Q3h QY Qaq QbA QaK Qev QOv Qpm Qe6 QdO Qd6 QQX Qb6 Qag.
Import Parameters.
Import extra.
Import QKV QWb Qbg.
Import QjI QhK QBz.
Import QQR QUp QPj QGk QF4 QdO QbH Qn4 QmH Qvn QCH Qa6 Qav.

Import QxC.
Import Qjz QQ0 QLN.
Import QeM Q6x Q3t Q5O Qr5 Qfg QoU QqF QeK Qkj QcM Qay QoS Q5y Qai Qfb Qco Qof Qd6 QeS.
Import Qac QcZ.
Import Qo9 Qa9.
Import QXq QUH QSB QrK QpK QZ Qpm QaK QQ.
Import QsT QfH QbL Qcj QaC QaY QaF.
Import QeY Qbt Qag Qev QN3 QG QJ Qaf QN QT Qan Qaa Qa4 QbC Qjx QKu Qyc Qaq Qah Qcn.
Import Qaj QqP QY Q1D.
Import QGZ Q6A.
Import QEy.
Import list.
Import Q0M Qjx QiV QtV Qq3 QTS Q0C Q3u Q3v Q3w Q3g Q4g Qr5 QqF Qlv Qg9 Qdb Qkj SiteEm.
Import QKu QGZ Q5B Q5S Q6a Q6l Q6z.
Import Qyc.
Import QHz QHT QMm QMa Qpm QxC QoS QpK.
Import QFA.
Import QsG QXq QgK Qmz QLe.

Import Qeq QoP Qco QhT QBb QaA Qau.

Import Qmk QiO QaB QDJ.
Import QDQ Qmt Qeg QgV QDo Qrk QpI QaH.
Import Qks.
Import Qya Qna QJ3.
Import QB7 QT6.
Import QUe.
Import QNG.

Import QRW QcZ Qpk.
Import Q8C QOR.
Import QyC.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qaq QaK QhP QaS Qbf QJ Qac.
Import QiH Qaw Qcm Qbk QQ Qah ProtectedGlobal QbH Qad Qae Qaa.
Import QeP Qfd.
Import Qaj QeB Qim Qiw QiD Qej QY QZ.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qa4 Qab QhH Qe5.
Import QdV Qir Qee QbL QaU Qjf QaO QaF QbC Qag.
Import Qii QiR QdN Qhp.
Import Qvw.
Import QB6 Qk4.
Import Quq Qok QsI.
Import Qr0 QaC QfH Qcn Qlu Qcu QwF Qca QbA.
Import Qnx QCV Qfs Qc5 Qa6.
Import QHN Qv7 QnN.
Import Qi0 Qnl Qdo QqU QbD QcW Qjy Qfg QEw QFz.
Import QhB Qqi Qij QeE Qb4 QG Qaf Qav QbB Qak QdL Qax.
Import QCW QJC.
Import QvL QWz Quz Qj4 QE6 QbM QeS QkG QBz QYx Qdy Qdm Qec QNT Q2I QPs Qxx Qv4 QRZ Qe6 QhV QiW Qdk Qfb QPz.
Import Q62 QjF QrS QxJ Qku.
Import QTp Q2p Qss QbS Q63 Q6y Q6T QLT Q6U Q64.
Import QH4 QE1 Qql QiE.
Import Q0P QJi Qct.
Import Qtw QaP.
Import Q9T QCx QIa QYb QMV.
Import QVU.
Import QOf.
Import Qy3 Q3y Q0p QkC Q7l.
Import QhK Qai QuN QNj Qxv.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QCc QzC QuQ QnN Qfb Qpk Qxx QxC QjI QUp QaaC Qaan QeS Qaao QAz Qqi QkG Q9U QlN Qoq Qow Qo0 QoD QyO QgQ Qb1 Qdk.
Import QaaD.
Import Qjz QEA Qxr.

Import QQR Qeq QPM QRW QPj QdO QhK QG QQ QT QN QJ QZ Qav Qak QU QY Qaa Qac Qev QkX Qe2 QCH Qvn Qp2 Qn4 Qpg QPN Q2O QBO QtR QBN Qan QIz QnT QuN QMV QBz QyC Qai Qd3 QbH Qaf QmH QF4 QGk Qah Qcn QNj Qxv.
Import QaK Qag Q2C QCx Qsx Qaj Qbf Qc5 Qec QaU Qfs QiE QhB Qdo QaS QaF QaO Qaq Qfg Qax QbO.
Import QAJ Qwi QkC.

Import Relations.
Import Ql1 QKv Qb4 Qwi Qai Qfb QaP QeE Qtw QbM Qbf QU QaK QZ QbE QiW Qec QbD Qaa Qab QYb QY QbB QdL QbS QAJ QMc Qqz QaS.
Import Qy3.
Import QxJ Quz QeS Qpk QuQ Qs5 QvL Qdm.
Import panSem.
Import QFr QbE QvL Qs5 QcW Qax Qj8 Qd6 QdN Qnx Qaq QZ QY QbD QaC Qac.
Import QEw Qcu.
Import lemmas.
Import QT QN QU Qlk Qng QQ QBk QyT Qa0 Qa1 Qm1 Qmh QgB.
Import asm.
Import QD6 Qli Qhx QtE QqZ Qrz Qvi QbV.
Import QvQ QcG QrL QrO QgF QaF QaO QdG.
Import QaT Qat Qfn Qaj QaC.
Import QaI Qa6.
Import Qhz.
Import Qmy.

Import QhG.
Import QY QZ QgP Qax QgO QgS QaM QfG.
Import alignment.


Import QlY Qcn.
Import QwC QjA QlA QbH Qne.
Import Qc2.

Import QIf QI3 QdN Qt8 QjJ QaK QeP.
Import QED QNX Qvw Q3e QMN Qmt QjL QiW Qbf Qfs.
Import QqX Qg1 Qea Qcs Qel QdV QbC QaB Qba Qmd Qyn.
Import QLb.
Import QNF QtP QsD Qnz Q3V Ql7.
Import QIP Qbo Qnu QZm.
Import Q5N QK6 Q5p QQa QLR Qwf QMU Q5w Qvg Qug Qm2.
Import QgK QRE.
Import QpV QPC Q5x Qf2 QZy.

Import QEv.
Import Qna Qai.
Import QaF QaO QT QN Qqj Qg0 Qaj Qa1.
Import QU QQ QY QhG Qc0 Qaq QbD Qq2 QuC.
Import Qkf Qhf QaI QaC Qa6 Qa0 QaM.
Import Qo3 Qrr QmZ QaT Qau Qfn QrD.
Import Qlm Qr2 Qb7 Qcc QuK Qk1 QbA Qa5 Qbs Qat Qez Qcv Qem QlU Qao.
Import Qti.
Import Qu7 Qvv QvI Qaf Qab Qaa Qax QbE QdT Qft Qak QZ Qg8 Qjo QbL Qqe QG QbS QJ.
Import Qu8 Qtn.
Import Qt1 Qw6 Qwd Qvr Qad Qca.
Import QaW QcY Qqw Qkq Qcu Qbi Qbg QqE Qvl Qv6 Qeg Qf8 Qc6 Qi7 Qv1 Qah ProtectedGlobal Qar QaX Qef Qb0.
Import Qyo QgV Qt3 Qy5 Qhb.
Import Qzy QfC.
Import QmQ Qzq Qks.
Import QrT.
Import Qac Qag.
Import Qzr QmY Qjp.
Import Qur Qp7 QmM QaL Qbu Qqr.
Import Qxn Qb5 Qre Qxd Qan Qbt.
Import QwA QEC.
Import QJl QGY.
Import QIc Qic.
Import QXc.

Import QJp.
Import Quz Qct.
Import QgR QMV Qb4.
Import QiE.
Import QkG QxJ Qi0.
Import finite_map alist.
Import QN QT QJ Qaf QU.
Import QpL.
Import QaM.
Import QbR.
Import Ql7 QcX.
Import QDA QcB.
Import QDv QG.
Import QlS Qru QEr.
Import QjK Qan QlA.
Import QiQ Qbn QEj QaB QY.
Import Qda Qaq QEM Qao.
Import QrH Qhb Qag QbS.
Import QQ QyZ QGI QbL.
Import Qc2.
Import QlY QcY Qbo QbH Qne.
Import Qxm Qsg.
Import Qj4 QKI QjA QwC.
Import QeX Qbc Qaa QbM Qbf QoB.
Import QmT Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qo0 QG Qax QS9 Qxl QE5 QzH QKQ.
Import QGQ QwY Qb3 QEJ QtO QWx QJw.
Import QHX QrV Qr3 QHY.
Import QuY QAX.
Import QXD QRY QSn QzD Qpc.
Import QYH Qyj.
Import QZw Q0h QJA QPy Qao.
Import QgF QZC Q0I QOz QIO.
Import QbM Qbf QpO QrM QY QdG QbB QfG.
Import Qtz.
Import QiW QbD.
Import QeQ Qoc QMc QKR.
Import Qdm Qf4 Qxo QIj QtU.
Import Qx8 QmT Q0i.
Import QeS QhB.
Import QNj.
Import QFI.
Import Qan Qaf Qcx Qiy QnX Q8v Qh8 Qd3 QnS ProtectedGlobal Ql4 Qd6 QiJ Qsr QsG Qay.
Import Qbo Qaa QaP QOd QhL QiC QcM Q1A.
Import Qae Qat QN QU.
Import QeU QkU QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkn Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Import Qg7 Qau Qez.
Import Qda Qgb Qj6.
Import alist.
Import panProps.
Import QiY QlD Qkp QeR QdQ.
Import QkV.
Import Ql5 Qmv.
Import Qgt Qig Qd0 Qci QjD Qag Qjh.

Import Qer QlZ QlT Qld.
Import Qk5 Qmj Qmi QmW Qml.
Import Qmr.
Import QlO Qmn QhJ.
Import QmI.
Import Ql8 ProtectedGlobal Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlW QaL QjY Qmq.
Import Qny QlE Qnm QnD.
Import QnE QnH QmL QkM.
Import Qbc Qap Qie QbU Qit Qkr QcH Qak Qav.
Import QbR Qjl Qjs.
Import QhL Qan QcB Qcx.
Import Qe9 QnX Qiy QlS Qtt QlA Qih QbP QnS Qah.
Import Qob Qsd Qsr QiJ QaP QgY.
Import QbM.
Import Qs0 Qsl QbN.
Import QtG Quh QuP.
Import QgS Qbn Qda.
Import Qn7.
Import QlF QaM QcY.
Import QkI Qhz QoE Qfn QhX.
Import Qvx Qe5 QxS.
Import MessageFields QgP.
Import QF2 Qi4.
Import Qzo QqD.


Import QOL.
Import Qaf.
Import Qay Qbm.
Import QFL QaV.
Import QGe QG Qc4 Qb1 Qbr.
Import QJL.
Import Qd3 QaS.
Import QOl Qck.
Import QGE QT Qat QU QZ Qau Qaq QaB QN QQ Qdj QaC QaI.
Import QaF QaO QhC QaT QaD QY Qty QeB QPR QPX QEI Qc0.
Import QiG QbO Qgy Qpy QgT.
Import QjU Q8P QSe QiC.
Import QHa Qcs.
Import Qe6 Qac.
Import Qc5 QLm Qa0.
Import Qbf QmT.
Import QJ Qaa QbQ Qba.
Import QAS.
Import Qai QaY Qax.
Import QFI QXL Qdy QeE QiO.
Import QB7.
Import QkG QLn.
Import QLv QGa QEm QsJ QrG.
Import QMh QJi Qct.
Import QuL QCm QAb.
Import QKv QkY QbE QdT.
Import QIA QFF Qjw Qm2 QEx.
Import Q9b QE1 QH4 Qxv QMV QyC Qwi QNj.

Import Q9V Qmk Qss.
Import Qcu Q2l Q2m Qae Qad Qel.
Import QG7 Qql Q2z.
Import QJ3 Qaj QNI Qt4 Q5M Q5v.
Import Qsx.
Import QaQ QeI Qhl QpZ Qbk Qlj QaU.
Import QiE QxP QpI Q9m QJS QiN Qnl Qi0 QhB Qip Ql3 QcW Qq8 Qij Qdo QiZ.
Import Qk4.
Import QDW QD1 QDn QE7 Qm9 QcX Qa8 QET Qa6 Qj7.
Import Qa1 QhS QPY QSc QSy.
Import Q87 QLd Quq.

Import BBPc QwH Quq QpI QiE.
Import QOR Qxv Qdy QeE.

Import QPp QaaE Qql.
Import BBJump Qabi QxP.
Import BBSwap Qabz.
Import QP1 QabX Qwi Qsx.

Import QQc QacX QyC.
Open Scope N_scope.
Local Opaque evaluate.

 
Definition bb_residuals10 {F}(start:state 64 F) lower:=
forall head x y j,reached QG.entry_call start driver head ->Qb4.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
after_short_cases(dec_clock x)y j ->banked_buffer_head start y.

Lemma store_family input ctxt s0 k lower wide:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
fam_buffer start lower(fun s _=>prepared_store_for wide s).
Proof.
intros D start U P head x y j pc u op a At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Pw La.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qak.declaration_domain guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct Pw as((pc' & Pc' & Fs) & Fields);rewrite Pc in Pc';injection Pc' as <-.
pose proof(Qaa.reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
pose proof(consumer_arenas start x frame_loop lower M(declaration_base _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
destruct Bx as(ev & rec & tail & root & stack & L & _).
exact(prepared_store_keeps_buffer wide a u ev rec Fs(path_mapped _ _ _ _ M Site)Arena(executing_stack_data x a ev rec eq_refl L)(Fields ev(proj1(proj1 L)))Body La).
Qed.

Theorem residuals9_of_10 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
bb_residuals10 start lower ->bb_residuals9 start lower.
Proof.
intros D start U P Short;split;[exact(store_family input ctxt s0 k lower false D U P)|split;[exact(store_family input ctxt s0 k lower true D U P)|exact Short]].
Qed.

 
End QQd.

Module QNk.
Import QY.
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
Import Qmz Qwb QdL QbS Qav QeX QaS QbM Qbf.
Import QnN Qpk QbB Qb4 QE6.
Import Qqi QGS QqV QGm Qnx Qcu Qdy Qax Qwy Qj8 QeE Qu0 QgC QgN QdN QbA QKw Qbm QaI.
Import QFA QaF QaO Qlu Qjy QpP Qag QfC Qau QEs.
Import QrK QeY QbC Qbp Qcc QaP Qbt QmR.
Import Q4P.
Import QU.
Import QHT Qhb QnL QaC QZ Qa4 QbL QaK Qa9 QcZ Qaa QFD QpQ QcY.
Import QGU QKu QEy Qjx Qah Qcn QbH Qdb.
Import QsT QgH Qao QUH QOv.
Import QfH.
Import QI8.
Import QY QT Qfg Qaq Qaj Qyc Qai Qev QHz QjI Qaf QJ Qac Qco Qof QN QG QoS QQ0 QoU Q3x.
Import Q3Z QPM QYB QeS QkX Qd3 Qca Qo9 QpK QhD QhK QSz Qe2 QQ Qak Qab Qan QBz.
Import Qrw QqP QCk.
Import Qpm Qd6.
Import Base.
Import SourceSemantics.
Import QH1 QT Qym QU Qap Qak Q1i Q29 Qrg QaE QQ QcZ Qa7 QeK Qab Qai QeM Q0k Qaf Qan QJ Qbt Qaa QN Qhr QG Qaz Qbv Qao QUI.
Import Qp6 Q3h QY Qaq QbA QaK Qev QOv Qpm Qe6 QdO Qd6 QQX Qb6 Qag.
Import Parameters.
Import extra.
Import QKV QWb Qbg.
Import QjI QhK QBz.
Import QQR QUp QPj QGk QF4 QdO QbH Qn4 QmH Qvn QCH Qa6 Qav.

Import QxC.
Import Qjz QQ0 QLN.
Import QeM Q6x Q3t Q5O Qr5 Qfg QoU QqF QeK Qkj QcM Qay QoS Q5y Qai Qfb Qco Qof Qd6 QeS.
Import Qac QcZ.
Import Qo9 Qa9.
Import QXq QUH QSB QrK QpK QZ Qpm QaK QQ.
Import QsT QfH QbL Qcj QaC QaY QaF.
Import QeY Qbt Qag Qev QN3 QG QJ Qaf QN QT Qan Qaa Qa4 QbC Qjx QKu Qyc Qaq Qah Qcn.
Import Qaj QqP QY Q1D.
Import QGZ Q6A.
Import QEy.
Import list.
Import Q0M Qjx QiV QtV Qq3 QTS Q0C Q3u Q3v Q3w Q3g Q4g Qr5 QqF Qlv Qg9 Qdb Qkj SiteEm.
Import QKu QGZ Q5B Q5S Q6a Q6l Q6z.
Import Qyc.
Import QHz QHT QMm QMa Qpm QxC QoS QpK.
Import QFA.
Import QsG QXq QgK Qmz QLe.

Import Qeq QoP Qco QhT QBb QaA Qau.

Import Qmk QiO QaB QDJ.
Import QDQ Qmt Qeg QgV QDo Qrk QpI QaH.
Import Qks.
Import Qya Qna QJ3.
Import QB7 QT6.
Import QUe.
Import QNG.

Import QRW QcZ Qpk.
Import Q8C QOR.
Import QyC.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qaq QaK QhP QaS Qbf QJ Qac.
Import QiH Qaw Qcm Qbk QQ Qah ProtectedGlobal QbH Qad Qae Qaa.
Import QeP Qfd.
Import Qaj QeB Qim Qiw QiD Qej QY QZ.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qa4 Qab QhH Qe5.
Import QdV Qir Qee QbL QaU Qjf QaO QaF QbC Qag.
Import Qii QiR QdN Qhp.
Import Qvw.
Import QB6 Qk4.
Import Quq Qok QsI.
Import Qr0 QaC QfH Qcn Qlu Qcu QwF Qca QbA.
Import Qnx QCV Qfs Qc5 Qa6.
Import QHN Qv7 QnN.
Import Qi0 Qnl Qdo QqU QbD QcW Qjy Qfg QEw QFz.
Import QhB Qqi Qij QeE Qb4 QG Qaf Qav QbB Qak QdL Qax.
Import QCW QJC.
Import QvL QWz Quz Qj4 QE6 QbM QeS QkG QBz QYx Qdy Qdm Qec QNT Q2I QPs Qxx Qv4 QRZ Qe6 QhV QiW Qdk Qfb QPz.
Import Q62 QjF QrS QxJ Qku.
Import QTp Q2p Qss QbS Q63 Q6y Q6T QLT Q6U Q64.
Import QH4 QE1 Qql QiE.
Import Q0P QJi Qct.
Import Qtw QaP.
Import Q9T QCx QIa QYb QMV.
Import QVU.
Import QOf.
Import Qy3 Q3y Q0p QkC Q7l.
Import QhK Qai QuN QNj Qxv.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QCc QzC QuQ QnN Qfb Qpk Qxx QxC QjI QUp QaaC Qaan QeS Qaao QAz Qqi QkG Q9U QlN Qoq Qow Qo0 QoD QyO QgQ Qb1 Qdk.
Import QaaD.
Import Qjz QEA Qxr.

Import QQR Qeq QPM QRW QPj QdO QhK QG QQ QT QN QJ QZ Qav Qak QU QY Qaa Qac Qev QkX Qe2 QCH Qvn Qp2 Qn4 Qpg QPN Q2O QBO QtR QBN Qan QIz QnT QuN QMV QBz QyC Qai Qd3 QbH Qaf QmH QF4 QGk Qah Qcn QNj Qxv.
Import QaK Qag Q2C QCx Qsx Qaj Qbf Qc5 Qec QaU Qfs QiE QhB Qdo QaS QaF QaO Qaq Qfg Qax QbO.
Import QAJ Qwi QkC.

Import Relations.
Import Ql1 QKv Qb4 Qwi Qai Qfb QaP QeE Qtw QbM Qbf QU QaK QZ QbE QiW Qec QbD Qaa Qab QYb QY QbB QdL QbS QAJ QMc Qqz QaS.
Import Qy3.
Import QxJ Quz QeS Qpk QuQ Qs5 QvL Qdm.
Import panSem.
Import QFr QbE QvL Qs5 QcW Qax Qj8 Qd6 QdN Qnx Qaq QZ QY QbD QaC Qac.
Import QEw Qcu.
Import lemmas.
Import QT QN QU Qlk Qng QQ QBk QyT Qa0 Qa1 Qm1 Qmh QgB.
Import asm.
Import QD6 Qli Qhx QtE QqZ Qrz Qvi QbV.
Import QvQ QcG QrL QrO QgF QaF QaO QdG.
Import QaT Qat Qfn Qaj QaC.
Import QaI Qa6.
Import Qhz.
Import Qmy.

Import QhG.
Import QY QZ QgP Qax QgO QgS QaM QfG.
Import alignment.


Import QlY Qcn.
Import QwC QjA QlA QbH Qne.
Import Qc2.

Import QIf QI3 QdN Qt8 QjJ QaK QeP.
Import QED QNX Qvw Q3e QMN Qmt QjL QiW Qbf Qfs.
Import QqX Qg1 Qea Qcs Qel QdV QbC QaB Qba Qmd Qyn.
Import QLb.
Import QNF QtP QsD Qnz Q3V Ql7.
Import QIP Qbo Qnu QZm.
Import Q5N QK6 Q5p QQa QLR Qwf QMU Q5w Qvg Qug Qm2.
Import QgK QRE.
Import QpV QPC Q5x Qf2 QZy.

Import QEv.
Import Qna Qai.
Import QaF QaO QT QN Qqj Qg0 Qaj Qa1.
Import QU QQ QY QhG Qc0 Qaq QbD Qq2 QuC.
Import Qkf Qhf QaI QaC Qa6 Qa0 QaM.
Import Qo3 Qrr QmZ QaT Qau Qfn QrD.
Import Qlm Qr2 Qb7 Qcc QuK Qk1 QbA Qa5 Qbs Qat Qez Qcv Qem QlU Qao.
Import Qti.
Import Qu7 Qvv QvI Qaf Qab Qaa Qax QbE QdT Qft Qak QZ Qg8 Qjo QbL Qqe QG QbS QJ.
Import Qu8 Qtn.
Import Qt1 Qw6 Qwd Qvr Qad Qca.
Import QaW QcY Qqw Qkq Qcu Qbi Qbg QqE Qvl Qv6 Qeg Qf8 Qc6 Qi7 Qv1 Qah ProtectedGlobal Qar QaX Qef Qb0.
Import Qyo QgV Qt3 Qy5 Qhb.
Import Qzy QfC.
Import QmQ Qzq Qks.
Import QrT.
Import Qac Qag.
Import Qzr QmY Qjp.
Import Qur Qp7 QmM QaL Qbu Qqr.
Import Qxn Qb5 Qre Qxd Qan Qbt.
Import QwA QEC.
Import QJl QGY.
Import QIc Qic.
Import QXc.

Import QJp.
Import Quz Qct.
Import QgR QMV Qb4.
Import QiE.
Import QkG QxJ Qi0.
Import finite_map alist.
Import QN QT QJ Qaf QU.
Import QpL.
Import QaM.
Import QbR.
Import Ql7 QcX.
Import QDA QcB.
Import QDv QG.
Import QlS Qru QEr.
Import QjK Qan QlA.
Import QiQ Qbn QEj QaB QY.
Import Qda Qaq QEM Qao.
Import QrH Qhb Qag QbS.
Import QQ QyZ QGI QbL.
Import Qc2.
Import QlY QcY Qbo QbH Qne.
Import Qxm Qsg.
Import Qj4 QKI QjA QwC.
Import QeX Qbc Qaa QbM Qbf QoB.
Import QmT Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qo0 QG Qax QS9 Qxl QE5 QzH QKQ.
Import QGQ QwY Qb3 QEJ QtO QWx QJw.
Import QHX QrV Qr3 QHY.
Import QuY QAX.
Import QXD QRY QSn QzD Qpc.
Import QYH Qyj.
Import QZw Q0h QJA QPy Qao.
Import QgF QZC Q0I QOz QIO.
Import QbM Qbf QpO QrM QY QdG QbB QfG.
Import Qtz.
Import QiW QbD.
Import QeQ Qoc QMc QKR.
Import Qdm Qf4 Qxo QIj QtU.
Import Qx8 QmT Q0i.
Import QeS QhB.
Import QNj.
Import QFI.
Import Qan Qaf Qcx Qiy QnX Q8v Qh8 Qd3 QnS ProtectedGlobal Ql4 Qd6 QiJ Qsr QsG Qay.
Import Qbo Qaa QaP QOd QhL QiC QcM Q1A.
Import Qae Qat QN QU.
Import QeU QkU QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkn Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Import Qg7 Qau Qez.
Import Qda Qgb Qj6.
Import alist.
Import panProps.
Import QiY QlD Qkp QeR QdQ.
Import QkV.
Import Ql5 Qmv.
Import Qgt Qig Qd0 Qci QjD Qag Qjh.

Import Qer QlZ QlT Qld.
Import Qk5 Qmj Qmi QmW Qml.
Import Qmr.
Import QlO Qmn QhJ.
Import QmI.
Import Ql8 ProtectedGlobal Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlW QaL QjY Qmq.
Import Qny QlE Qnm QnD.
Import QnE QnH QmL QkM.
Import Qbc Qap Qie QbU Qit Qkr QcH Qak Qav.
Import QbR Qjl Qjs.
Import QhL Qan QcB Qcx.
Import Qe9 QnX Qiy QlS Qtt QlA Qih QbP QnS Qah.
Import Qob Qsd Qsr QiJ QaP QgY.
Import QbM.
Import Qs0 Qsl QbN.
Import QtG Quh QuP.
Import QgS Qbn Qda.
Import Qn7.
Import QlF QaM QcY.
Import QkI Qhz QoE Qfn QhX.
Import Qvx Qe5 QxS.
Import MessageFields QgP.
Import QF2 Qi4.
Import Qzo QqD.


Import QOL.
Import Qaf.
Import Qay Qbm.
Import QFL QaV.
Import QGe QG Qc4 Qb1 Qbr.
Import QJL.
Import Qd3 QaS.
Import QOl Qck.
Import QGE QT Qat QU QZ Qau Qaq QaB QN QQ Qdj QaC QaI.
Import QaF QaO QhC QaT QaD QY Qty QeB QPR QPX QEI Qc0.
Import QiG QbO Qgy Qpy QgT.
Import QjU Q8P QSe QiC.
Import QHa Qcs.
Import Qe6 Qac.
Import Qc5 QLm Qa0.
Import Qbf QmT.
Import QJ Qaa QbQ Qba.
Import QAS.
Import Qai QaY Qax.
Import QFI QXL Qdy QeE QiO.
Import QB7.
Import QkG QLn.
Import QLv QGa QEm QsJ QrG.
Import QMh QJi Qct.
Import QuL QCm QAb.
Import QKv QkY QbE QdT.
Import QIA QFF Qjw Qm2 QEx.
Import Q9b QE1 QH4 Qxv QMV QyC Qwi QNj.

Import Q9V Qmk Qss.
Import Qcu Q2l Q2m Qae Qad Qel.
Import QG7 Qql Q2z.
Import QJ3 Qaj QNI Qt4 Q5M Q5v.
Import Qsx.
Import QaQ QeI Qhl QpZ Qbk Qlj QaU.
Import QiE QxP QpI Q9m QJS QiN Qnl Qi0 QhB Qip Ql3 QcW Qq8 Qij Qdo QiZ.
Import Qk4.
Import QDW QD1 QDn QE7 Qm9 QcX Qa8 QET Qa6 Qj7.
Import Qa1 QhS QPY QSc QSy.
Import Q87 QLd Quq.

Import BBPc QwH Quq QpI QiE.
Import QOR Qxv Qdy QeE.

Import QPp QaaE Qql.
Import BBJump Qabi QxP.
Import BBSwap Qabz.
Import QP1 QabX Qwi Qsx.
Import QQc QacX QyC.

Import QQd BBPc.
Open Scope N_scope.
Local Opaque evaluate.

 
Definition bb_clean_res {F}(start:state 64 F) lower:=
forall head x y j,reached QG.entry_call start driver head ->Qb4.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
cleanup_step(dec_clock x)y j ->banked_buffer_head start y.
Definition bb_disp_res {F}(start:state 64 F) lower:=
forall head x y j,reached QG.entry_call start driver head ->Qb4.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached QG.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
(forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->
guest_arenas(dec_clock x) ->banked_buffer_head start y.
Definition bb_residuals11 {F}(start:state 64 F) lower:=bb_clean_res start lower /\bb_disp_res start lower.

Theorem residuals10_of_11 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
bb_residuals11 start lower ->bb_residuals10 start lower.
Proof.
intros D start U P(Clean & Disp)head x y j At Past On Run Next Cut Bx W AS.
pose proof(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)as C1.
pose proof(Qak.declaration_domain guestAst(set_structs ctxt(sourceInitialState input))s0 D)as C2.
assert(M:mapped start)by(split;[exact C1|exact C2]).
pose proof(Qaa.reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))as Visit.
destruct(QdL.frame_loop_enter x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
destruct(classic(cleanup_step(dec_clock x)y j))as[Cln|NC];[exact(Clean head x y j At Past On Run Next Cut Bx W Cln)|].
destruct(iteration_launch_results_pc _ start(dec_clock x)y(proj1 Mi)Inside Run)as[Fin|(pc & u & Pc & Site & Body & Ey)].
{ exfalso;apply NC;destruct Fin as(mid & fin & Reach & Sel & Done & Fm & FinRun & ->).
destruct(source_work_total statement_steps frame_finish_select mid)as(j' & J').
apply(cleanup_actual_cost(dec_clock x)_ j(12+j')(proj1 Mi)Run W).
exists mid,fin,j';split;[exact Sel|split;[exact Done|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
pose proof(consumer_arenas start x frame_loop lower M(declaration_base _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
assert(P2:forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp').
{ intros fp fp' Fs Ft.
assert(Cu:lower<=clock u)by(subst y;exact Cut).
assert(Init:fp_floor(w2n fp)(globals(frame_call_state(before_selection(dec_clock x))pc)))by(exists fp;split;[exact Fs|lia]).
assert(Ar:forall p s args,reached frame_dispatch_call(frame_call_state(before_selection(dec_clock x))pc)p s ->
calls_here p(strlit "frame_mem_alloc")args ->lower<=clock s ->guest_arenas s).
{ intros p s args Sub Here Low.
assert(Al:alloc_site p=true)by(destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(alloc_arenas start s p lower M(declaration_base _ _ _ D)U P Al(Qaa.reached_trans _ _ _ _ _ _ Site Sub)Low). }
destruct(dispatch_fp_mono _ u(w2n fp)lower None(path_code _ _(proj1 M)_ _ Site)Ar Body Logic.I Cu Init)as(fp'' & F2 & L2).
subst y;change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Ft;rewrite F2 in Ft;injection Ft as <-;exact L2.
}
destruct(frame_fetch_byte(frame_call_state(before_selection(dec_clock x))pc)u Body)as(op & Fetch).
exact(Disp head x y j At Past On Run Next Cut Bx W pc u op AS NC Pc Site Body Ey Fetch P2 Arena).
Qed.

 
End QNk.

Module Qacy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Import Parameters.
Import QiH Qaw Qcm Qbk QQ Qah ProtectedGlobal QbH Qad Qae Qaa.
Import QeP Qfd.
Import Qaj QeB Qim Qiw QiD Qej QY QZ.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qa4 Qab QhH Qe5 Qaf.
Import QdV Qir Qee QbL QaU Qjf QaO QaF QbC Qag.
Import Qii QiR QdN Qhp.
Import Qk4.
Import QDW QD1 QDn QE7 Qm9 QcX Qa8 QET Qa6 Qj7.
Import Qw3 Qlj Qcu.
Import Qrm QahB.
Import SourceSemantics.
Import QrQ Q0N QcT QhN Qno.
Import QaiN Qbp QJx Qa0 QmZ Qty Qaia QahG.
Import Qea Qel Qais.

Import QB6 Qk4.
Import Quq Qok QsI.
Import Qr0 QbS QfH Qcn Qlu QwF Qca.
Import QCV Qfs.
Import QHN Qv7.
Import Qj4 QcW Qjy QEw QFz.
Import Qqi Qij Qdy Qai QeE Qb4 QG Qav QbB Qak QdL QbM.
Import QCW QJC.
Import QIA QxP QFF Qm2 QEx QpI.
Import QX8.
Import QEm QmR.
Import QsJ QahH Qt4 QE9.
Import Qbt.
Import QGa Q3W.
Import Qwm Qg0 Qbo ProtectedGlobal.
Import Qahl QQv Qim Qjw.
Import Qaj QhS Qac9 QsZ Qbf Qc5 Qec Qdj.
Import QLT Qat QBY QLd Qpo.
Import QaB.
Import QsH.
Import QaaS QPe QeB.
Import QafI Qafp QJi Q5z QHy QeY.
Import QIJ Qait Qagl Qaib QaiO Qaji Qqt QlI QqU Qw3 Qlj QG7 Qql Qvw.
Import QzB Qagm QAb QajG QCm QyS.
Import QN QT QU Qhm Q4v QZ QY Qaq QQ QUW Qlc Qct QdN QbE QhV Qax Qcu QbL QaT Qa6 QhI QaC QaK.
Import QiE QhB Qi0 Qnl QnN Qdo Qnx Qfg.
Import QgK Qa8 QbD.
Import QaiL QV9 QYy Q2L QJ Qaf Qab QdT QaI QbA QhG Qc0.
Import QKv Qakr.
Import words alignment.
Import lemmas.
Import asm.
Import extra.
Import Qagm Qpz QKV.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qoq Qow QlN QoB QVn Q3U Q5j QDw Q1n QZ4 Qo0 QCY QZT QB5.
Import Q6i QoD QyO QgQ Qb1.
Import Qabe.

Import Q5a.
Import QG QT QN QY Qeq Qc7 QoP QaK Qco QaS QJ Qaf Qaa QhT QbM QdL QaF QaO QbB Qca QbA Qlu QBb Qac QaA Qau Qao QU.
Import Qaw.
Import Qk4 QaU Qea Qaq QZ Qab Qmk Qbf QiO QaB QDJ Qag QbO QdV.
Import QDQ Qmt Qeg QgV QDo Qok Qrk QpI Qcu QaH.
Import Qks.
Import QbX QaV Qck QbN Qb4.
Import Qtw.
Import Qay QaZ QcU QKj Qc2 QeX QHJ QbI.
Import Qqq QKU Qf8 Qu9.
Import Qg1 Qe6 Qc5.
Import Qq0 QAd QdK QeT Qdg QyL Qah Qcn.
Import QIp QxK QjA Qbs Qbg.
Import QtJ Qfb Qdk Qob Qai.


Import Q89.
Import QMf Qabf Qak Qav Qc1 QQ.
Import Qabx Qwu.
Import QabG QabH.
Import Qade Qacw QacU Qic QJp Qct Qaby Qax Qk1 QbE.
Import Qadw.
Import QadN Qadx Qpz Qa4 Qbt Qan.
Import QVE QyS Q6R QgK Qakq.
Import Qabg Qya Qna Qbp Qj7 Qir Qhp QiR QdN QaW Qii ProtectedGlobal QbL.
Import QBT Qagl Qro Q7D Qafg QbbY Qa8j Qa5A Qbaa Q4v QIc Qai5 QhI Qjg.
Import QEH QPv QAb.
Import Qrp.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.

 
Lemma output_body_rule_banks {F}(start e y:state 64 F)(rev:bool)(ev rec:word 64)(P:state 64 F->Prop) o:
panSem.code start=guest_table ->reached QG.entry_call start(output_body rev)e ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->
(forall x z,memory_globals z=memory_globals x ->P x ->P z) ->
(forall site f args,stack_effect f=true ->calls_here site f args ->preserves_invocation(output_body rev)e P site f args) ->
(forall u z amount rv,mapped u ->P u ->executing_stack_state u ev rec ->placed_frame_buffer u ev ->guest_arenas u ->
has_word u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(expand_body,u)=(Some(panSem.Return rv),z) ->P z) ->
(forall x z,out_kept x z ev ->P x ->P z) ->
P e ->executing_stack_state e ev rec ->placed_frame_buffer e ev ->guest_arenas e ->
evaluate(output_body rev,e)=(o,y) ->launch_flow o ->P y /\store_banks e y ev rec.
Proof.
intros Cs Root M Fr Gap Same HS HE HK Pe Se Be Ae Run Flow.
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x /\store_banks e x ev rec).
assert(T:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z D _ _(Px & Bx);exact(conj(Same x z D Px)(store_banks_data e x z ev rec D Bx))).
assert(ObsOut:forall a,observed_link ev rec a ->forall i,List.In i five_out ->outside_interval(w2n ev+i)8 a).
{ intros a([(off & L & ->)|Hi] & _)i I;unfold outside_interval;cbn in I.
- left;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);repeat destruct I as[<-|I];try contradiction;lia.
- right;repeat destruct I as[<-|I];try contradiction;lia. }
assert(KQ:forall x z,out_kept x z ev ->Q x ->Q z).
{ intros x z K(Px & (Bk & Bf & Ba)).
split;[exact(HK x z K Px)|split;[split;[exact(out_kept_exec x z ev rec Fr Gap K(proj1 Bk))|]|split;[exact(out_kept_buffer x z ev Fr K Bf)|exact(out_kept_arenas x z ev K Ba)]]].
intros a A;rewrite(proj2 K a(ObsOut a A));exact(proj2 Bk a A). }
refine((checked_extra_effects_sound(output_body rev)e Q T _(checked_function_invocation _ _ Q T out_bnd _ M 5)M output_mark _(output_body rev)(out_bnd_checked rev)e o y(reached_root _ _)
(conj Pe(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px & (Bk & Bf & Ba))Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold out_bnd in B;repeat rewrite orb_true_iff in B;destruct B as[[[Pop|Chg]|Trap]|Grow].
+ apply bool_decide_spec in Pop;subst f.
pose proof(pop_charge_keys x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
* exact(banked_stack_invocation(output_body rev)e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(buffer_fields_transfer x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)stack_lookup Look)as ->.
exact(pop_buffer_word(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Sp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold arena_pointers;rewrite !K by(cbn;auto);auto.
+ apply bool_decide_spec in Chg;subst f.
pose proof(pop_charge_keys x z _ args p ls rt r(or_intror eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
* exact(banked_stack_invocation(output_body rev)e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(buffer_fields_transfer x z ev);[apply K;cbn;tauto| |exact Bf].
exact(slot_buffer_word x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Sp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold arena_pointers;rewrite !K by(cbn;auto);auto.
+ apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs & _ & Found & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)trap_lookup Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
* exact(trap_excludes_return _ _ _ Body).
* change(tag=strlit "EvmErr")in Fl;subst tag.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 1)(function_body guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+ apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start expand_body u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
* destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz & Bz & Az & Kz & Hz & Lz).
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[exact Sz|]|exact(conj Bz Az)]].
intros a A;rewrite(Hz a).
-- exact(proj2 Bk a A).
-- destruct A as([(off & L & ->)|Hi] & _);[rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
-- intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 4)expand_body ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
- intros q Mark x r z At(Px & (Bk & Bf & Ba))Body Fl.
destruct q;try discriminate Mark.
destruct(output_slot_address _ Mark)as(i & Off & ->).
destruct(output_slot_effect e x z rev ev i _ r M Fr(proj1(proj1(proj1 Bk)))Off At Body)as(G & W).
apply(KQ x z);[|exact(conj Px(conj Bk(conj Bf Ba)))].
split;[exact G|intros a A;apply W].
assert(Ii:List.In i five_out)by(cbn;destruct Off as[->|[->| ->]];tauto).
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;destruct Off as[->|[->| ->]];lia);exact(A i Ii).
Qed.

Import Qya Qna QgK QAb.

 
Lemma output_store_banks_run {F}(start e y:state 64 F)(rev:bool) ev rec o:
panSem.code start=guest_table ->reached QG.entry_call start(output_body rev)e ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state e ev rec ->placed_frame_buffer e ev ->guest_arenas e ->
evaluate(output_body rev,e)=(o,y) ->launch_flow o ->store_banks e y ev rec.
Proof.
intros Cs Root M Fr Gap Se Be Ae Run Flow.
refine(proj2(output_body_rule_banks start e y rev ev rec(fun _=>True)o Cs Root M Fr Gap _ _ _ _ Logic.I Se Be Ae Run Flow));repeat intro;exact Logic.I.
Qed.

 
Theorem output_dispatch_banks input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(rev:bool) ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w(output_byte rev))) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->placed_frame_buffer s ev ->guest_arenas s ->evaluate(frame_dispatch_call,s)=(None,t) ->
bank_words s t ev rec /\placed_frame_buffer t ev.
Proof.
intros D start Root Fetch M Fr Gap Sx Buf Arena Call;split;[exact(output_dispatch_bank input ctxt s0 k s t rev ev rec D Root Fetch M Fr Gap Sx Buf Arena Call)|].
set(en:=dispatch_entry s(n2w(output_byte rev))).
pose proof(reached_dispatch_entry _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
refine(proj2(buffered_handler_frame_call s t ev rec _ Fetch M Fr Gap(conj(proj1 Sx)Buf)_ Call)).
intros z r Run Good;change(evaluate(dispatcher,en)=(r,z))in Run;destruct(output_nullary rev)as(cost & R);pose proof(output_code rev)as Fn.
pose proof(reached_dispatch_route _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(nullary_lookup _ _ Fn)as Lookup.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Eq & _);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(output_name rev)[](output_body rev)FEMPTY One).
{ exists [];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(nullary_leaf_clock en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start(output_body rev)(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(nullary_catalog_dispatch en z _ _ _(fun x=>buffered_stack x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>buffered_same_data x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;assert(Fo:launch_flow o)by(destruct o;exact Flow ||contradiction).
destruct(output_store_banks_run start(set_locals FEMPTY(dec_clock en))y rev ev rec o Cs Inside M Fr Gap Sx Buf Arena Body Fo)as((Ly & _) & By & _).
exact(conj(proj1 Ly)By).
Qed.
End Qacy.

Module QIL.
Import QY.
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
Import Qmz Qwb QdL QbS Qav QeX QaS QbM Qbf.
Import QnN Qpk QbB Qb4 QE6.
Import Qqi QGS QqV QGm Qnx Qcu Qdy Qax Qwy Qj8 QeE Qu0 QgC QgN QdN QbA QKw Qbm QaI.
Import QFA QaF QaO Qlu Qjy QpP Qag QfC Qau QEs.
Import QrK QeY QbC Qbp Qcc QaP Qbt QmR.
Import Q4P.
Import QU.
Import QHT Qhb QnL QaC QZ Qa4 QbL QaK Qa9 QcZ Qaa QFD QpQ QcY.
Import QGU QKu QEy Qjx Qah Qcn QbH Qdb.
Import QsT QgH Qao QUH QOv.
Import QfH.
Import QI8.
Import QY QT Qfg Qaq Qaj Qyc Qai Qev QHz QjI Qaf QJ Qac Qco Qof QN QG QoS QQ0 QoU Q3x.
Import Q3Z QPM QYB QeS QkX Qd3 Qca Qo9 QpK QhD QhK QSz Qe2 QQ Qak Qab Qan QBz.
Import Qrw QqP QCk.
Import Qpm Qd6.
Import Base.
Import SourceSemantics.
Import QH1 QT Qym QU Qap Qak Q1i Q29 Qrg QaE QQ QcZ Qa7 QeK Qab Qai QeM Q0k Qaf Qan QJ Qbt Qaa QN Qhr QG Qaz Qbv Qao QUI.
Import Qp6 Q3h QY Qaq QbA QaK Qev QOv Qpm Qe6 QdO Qd6 QQX Qb6 Qag.
Import Parameters.
Import extra.
Import QKV QWb Qbg.
Import QjI QhK QBz.
Import QQR QUp QPj QGk QF4 QdO QbH Qn4 QmH Qvn QCH Qa6 Qav.

Import QxC.
Import Qjz QQ0 QLN.
Import QeM Q6x Q3t Q5O Qr5 Qfg QoU QqF QeK Qkj QcM Qay QoS Q5y Qai Qfb Qco Qof Qd6 QeS.
Import Qac QcZ.
Import Qo9 Qa9.
Import QXq QUH QSB QrK QpK QZ Qpm QaK QQ.
Import QsT QfH QbL Qcj QaC QaY QaF.
Import QeY Qbt Qag Qev QN3 QG QJ Qaf QN QT Qan Qaa Qa4 QbC Qjx QKu Qyc Qaq Qah Qcn.
Import Qaj QqP QY Q1D.
Import QGZ Q6A.
Import QEy.
Import list.
Import Q0M Qjx QiV QtV Qq3 QTS Q0C Q3u Q3v Q3w Q3g Q4g Qr5 QqF Qlv Qg9 Qdb Qkj SiteEm.
Import QKu QGZ Q5B Q5S Q6a Q6l Q6z.
Import Qyc.
Import QHz QHT QMm QMa Qpm QxC QoS QpK.
Import QFA.
Import QsG QXq QgK Qmz QLe.

Import Qeq QoP Qco QhT QBb QaA Qau.

Import Qmk QiO QaB QDJ.
Import QDQ Qmt Qeg QgV QDo Qrk QpI QaH.
Import Qks.
Import Qya Qna QJ3.
Import QB7 QT6.
Import QUe.
Import QNG.

Import QRW QcZ Qpk.
Import Q8C QOR.
Import QyC.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qaq QaK QhP QaS Qbf QJ Qac.
Import QiH Qaw Qcm Qbk QQ Qah ProtectedGlobal QbH Qad Qae Qaa.
Import QeP Qfd.
Import Qaj QeB Qim Qiw QiD Qej QY QZ.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qa4 Qab QhH Qe5.
Import QdV Qir Qee QbL QaU Qjf QaO QaF QbC Qag.
Import Qii QiR QdN Qhp.
Import Qvw.
Import QB6 Qk4.
Import Quq Qok QsI.
Import Qr0 QaC QfH Qcn Qlu Qcu QwF Qca QbA.
Import Qnx QCV Qfs Qc5 Qa6.
Import QHN Qv7 QnN.
Import Qi0 Qnl Qdo QqU QbD QcW Qjy Qfg QEw QFz.
Import QhB Qqi Qij QeE Qb4 QG Qaf Qav QbB Qak QdL Qax.
Import QCW QJC.
Import QvL QWz Quz Qj4 QE6 QbM QeS QkG QBz QYx Qdy Qdm Qec QNT Q2I QPs Qxx Qv4 QRZ Qe6 QhV QiW Qdk Qfb QPz.
Import Q62 QjF QrS QxJ Qku.
Import QTp Q2p Qss QbS Q63 Q6y Q6T QLT Q6U Q64.
Import QH4 QE1 Qql QiE.
Import Q0P QJi Qct.
Import Qtw QaP.
Import Q9T QCx QIa QYb QMV.
Import QVU.
Import QOf.
Import Qy3 Q3y Q0p QkC Q7l.
Import QhK Qai QuN QNj Qxv.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QCc QzC QuQ QnN Qfb Qpk Qxx QxC QjI QUp QaaC Qaan QeS Qaao QAz Qqi QkG Q9U QlN Qoq Qow Qo0 QoD QyO QgQ Qb1 Qdk.
Import QaaD.
Import Qjz QEA Qxr.

Import QQR Qeq QPM QRW QPj QdO QhK QG QQ QT QN QJ QZ Qav Qak QU QY Qaa Qac Qev QkX Qe2 QCH Qvn Qp2 Qn4 Qpg QPN Q2O QBO QtR QBN Qan QIz QnT QuN QMV QBz QyC Qai Qd3 QbH Qaf QmH QF4 QGk Qah Qcn QNj Qxv.
Import QaK Qag Q2C QCx Qsx Qaj Qbf Qc5 Qec QaU Qfs QiE QhB Qdo QaS QaF QaO Qaq Qfg Qax QbO.
Import QAJ Qwi QkC.

Import Relations.
Import Ql1 QKv Qb4 Qwi Qai Qfb QaP QeE Qtw QbM Qbf QU QaK QZ QbE QiW Qec QbD Qaa Qab QYb QY QbB QdL QbS QAJ QMc Qqz QaS.
Import Qy3.
Import QxJ Quz QeS Qpk QuQ Qs5 QvL Qdm.
Import panSem.
Import QFr QbE QvL Qs5 QcW Qax Qj8 Qd6 QdN Qnx Qaq QZ QY QbD QaC Qac.
Import QEw Qcu.
Import lemmas.
Import QT QN QU Qlk Qng QQ QBk QyT Qa0 Qa1 Qm1 Qmh QgB.
Import asm.
Import QD6 Qli Qhx QtE QqZ Qrz Qvi QbV.
Import QvQ QcG QrL QrO QgF QaF QaO QdG.
Import QaT Qat Qfn Qaj QaC.
Import QaI Qa6.
Import Qhz.
Import Qmy.

Import QhG.
Import QY QZ QgP Qax QgO QgS QaM QfG.
Import alignment.


Import QlY Qcn.
Import QwC QjA QlA QbH Qne.
Import Qc2.

Import QIf QI3 QdN Qt8 QjJ QaK QeP.
Import QED QNX Qvw Q3e QMN Qmt QjL QiW Qbf Qfs.
Import QqX Qg1 Qea Qcs Qel QdV QbC QaB Qba Qmd Qyn.
Import QLb.
Import QNF QtP QsD Qnz Q3V Ql7.
Import QIP Qbo Qnu QZm.
Import Q5N QK6 Q5p QQa QLR Qwf QMU Q5w Qvg Qug Qm2.
Import QgK QRE.
Import QpV QPC Q5x Qf2 QZy.

Import QEv.
Import Qna Qai.
Import QaF QaO QT QN Qqj Qg0 Qaj Qa1.
Import QU QQ QY QhG Qc0 Qaq QbD Qq2 QuC.
Import Qkf Qhf QaI QaC Qa6 Qa0 QaM.
Import Qo3 Qrr QmZ QaT Qau Qfn QrD.
Import Qlm Qr2 Qb7 Qcc QuK Qk1 QbA Qa5 Qbs Qat Qez Qcv Qem QlU Qao.
Import Qti.
Import Qu7 Qvv QvI Qaf Qab Qaa Qax QbE QdT Qft Qak QZ Qg8 Qjo QbL Qqe QG QbS QJ.
Import Qu8 Qtn.
Import Qt1 Qw6 Qwd Qvr Qad Qca.
Import QaW QcY Qqw Qkq Qcu Qbi Qbg QqE Qvl Qv6 Qeg Qf8 Qc6 Qi7 Qv1 Qah ProtectedGlobal Qar QaX Qef Qb0.
Import Qyo QgV Qt3 Qy5 Qhb.
Import Qzy QfC.
Import QmQ Qzq Qks.
Import QrT.
Import Qac Qag.
Import Qzr QmY Qjp.
Import Qur Qp7 QmM QaL Qbu Qqr.
Import Qxn Qb5 Qre Qxd Qan Qbt.
Import QwA QEC.
Import QJl QGY.
Import QIc Qic.
Import QXc.

Import QJp.
Import Quz Qct.
Import QgR QMV Qb4.
Import QiE.
Import QkG QxJ Qi0.
Import finite_map alist.
Import QN QT QJ Qaf QU.
Import QpL.
Import QaM.
Import QbR.
Import Ql7 QcX.
Import QDA QcB.
Import QDv QG.
Import QlS Qru QEr.
Import QjK Qan QlA.
Import QiQ Qbn QEj QaB QY.
Import Qda Qaq QEM Qao.
Import QrH Qhb Qag QbS.
Import QQ QyZ QGI QbL.
Import Qc2.
Import QlY QcY Qbo QbH Qne.
Import Qxm Qsg.
Import Qj4 QKI QjA QwC.
Import QeX Qbc Qaa QbM Qbf QoB.
Import QmT Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qo0 QG Qax QS9 Qxl QE5 QzH QKQ.
Import QGQ QwY Qb3 QEJ QtO QWx QJw.
Import QHX QrV Qr3 QHY.
Import QuY QAX.
Import QXD QRY QSn QzD Qpc.
Import QYH Qyj.
Import QZw Q0h QJA QPy Qao.
Import QgF QZC Q0I QOz QIO.
Import QbM Qbf QpO QrM QY QdG QbB QfG.
Import Qtz.
Import QiW QbD.
Import QeQ Qoc QMc QKR.
Import Qdm Qf4 Qxo QIj QtU.
Import Qx8 QmT Q0i.
Import QeS QhB.
Import QNj.
Import QFI.
Import Qan Qaf Qcx Qiy QnX Q8v Qh8 Qd3 QnS ProtectedGlobal Ql4 Qd6 QiJ Qsr QsG Qay.
Import Qbo Qaa QaP QOd QhL QiC QcM Q1A.
Import Qae Qat QN QU.
Import QeU QkU QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkn Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Import Qg7 Qau Qez.
Import Qda Qgb Qj6.
Import alist.
Import panProps.
Import QiY QlD Qkp QeR QdQ.
Import QkV.
Import Ql5 Qmv.
Import Qgt Qig Qd0 Qci QjD Qag Qjh.

Import Qer QlZ QlT Qld.
Import Qk5 Qmj Qmi QmW Qml.
Import Qmr.
Import QlO Qmn QhJ.
Import QmI.
Import Ql8 ProtectedGlobal Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlW QaL QjY Qmq.
Import Qny QlE Qnm QnD.
Import QnE QnH QmL QkM.
Import Qbc Qap Qie QbU Qit Qkr QcH Qak Qav.
Import QbR Qjl Qjs.
Import QhL Qan QcB Qcx.
Import Qe9 QnX Qiy QlS Qtt QlA Qih QbP QnS Qah.
Import Qob Qsd Qsr QiJ QaP QgY.
Import QbM.
Import Qs0 Qsl QbN.
Import QtG Quh QuP.
Import QgS Qbn Qda.
Import Qn7.
Import QlF QaM QcY.
Import QkI Qhz QoE Qfn QhX.
Import Qvx Qe5 QxS.
Import MessageFields QgP.
Import QF2 Qi4.
Import Qzo QqD.


Import QOL.
Import Qaf.
Import Qay Qbm.
Import QFL QaV.
Import QGe QG Qc4 Qb1 Qbr.
Import QJL.
Import Qd3 QaS.
Import QOl Qck.
Import QGE QT Qat QU QZ Qau Qaq QaB QN QQ Qdj QaC QaI.
Import QaF QaO QhC QaT QaD QY Qty QeB QPR QPX QEI Qc0.
Import QiG QbO Qgy Qpy QgT.
Import QjU Q8P QSe QiC.
Import QHa Qcs.
Import Qe6 Qac.
Import Qc5 QLm Qa0.
Import Qbf QmT.
Import QJ Qaa QbQ Qba.
Import QAS.
Import Qai QaY Qax.
Import QFI QXL Qdy QeE QiO.
Import QB7.
Import QkG QLn.
Import QLv QGa QEm QsJ QrG.
Import QMh QJi Qct.
Import QuL QCm QAb.
Import QKv QkY QbE QdT.
Import QIA QFF Qjw Qm2 QEx.
Import Q9b QE1 QH4 Qxv QMV QyC Qwi QNj.

Import Q9V Qmk Qss.
Import Qcu Q2l Q2m Qae Qad Qel.
Import QG7 Qql Q2z.
Import QJ3 Qaj QNI Qt4 Q5M Q5v.
Import Qsx.
Import QaQ QeI Qhl QpZ Qbk Qlj QaU.
Import QiE QxP QpI Q9m QJS QiN Qnl Qi0 QhB Qip Ql3 QcW Qq8 Qij Qdo QiZ.
Import Qk4.
Import QDW QD1 QDn QE7 Qm9 QcX Qa8 QET Qa6 Qj7.
Import Qa1 QhS QPY QSc QSy.
Import Q87 QLd Quq.

Import BBPc QwH Quq QpI QiE.
Import QOR Qxv Qdy QeE.

Import QPp QaaE Qql.
Import BBJump Qabi QxP.
Import BBSwap Qabz.
Import QP1 QabX Qwi Qsx.
Import QQc QacX QyC.
Import QQd BBPc.

Import QNk Qacy Qro.
Open Scope N_scope.
Local Opaque evaluate.

 
Lemma disp_observed_lift {F}(start x y u:state 64 F) pc:
banked_buffer_head start x ->evaluate(frame_iteration,dec_clock x)=(None,y) ->y=leave_dispatch(dec_clock x)u pc ->
(forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->
(forall ev rec,executing_stack_state(frame_call_state(before_selection(dec_clock x))pc)ev rec ->
placed_frame_buffer(frame_call_state(before_selection(dec_clock x))pc)ev ->frame_record ev ->w2n rec+104<=w2n ev ->
bank_words(frame_call_state(before_selection(dec_clock x))pc)u ev rec /\placed_frame_buffer u ev) ->
banked_buffer_head start y.
Proof.
intros Bx Run Ey P2 Loc.
pose proof Bx as(ev0 & rec0 & tail & root & stack & L0 & _ & _ & _ & _ & Buf0 & _).
pose proof L0 as((V0 & Cur0 & _) & _ & (e & c & E & C & Fe & Low & G & _)).
pose proof(eq_trans(eq_sym E)V0)as Q;injection Q as ->.
pose proof(eq_trans(eq_sym C)Cur0)as Q;injection Q as ->.
destruct(Loc ev0 rec0 L0 Buf0 Fe G)as(Bk & Bu).
apply(bb_observed_step start(dec_clock x)y(bb_tick start x Bx)Run).
- intros ev rec L Fr Gap;pose proof L as((V & Cu & _) & _).
pose proof(eq_trans(eq_sym V)V0)as Q;injection Q as ->.
pose proof(eq_trans(eq_sym Cu)Cur0)as Q;injection Q as ->.
subst y;exact Bk.
- intros ev Act;subst y;pose proof Bk as(((Vu & _) & _) & _).
pose proof(eq_trans(eq_sym Act)Vu)as Q;injection Q as ->;exact Bu.
- exact P2.
Qed.

 
Definition bb_disp_res2 {F}(start:state 64 F) lower:=
forall head x y j,reached QG.entry_call start driver head ->Qb4.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached QG.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
(forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->
guest_arenas(dec_clock x) ->banked_buffer_head start y.
Definition bb_residuals12 {F}(start:state 64 F) lower:=bb_clean_res start lower /\bb_disp_res2 start lower.

Theorem residuals11_of_12 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
bb_residuals12 start lower ->bb_residuals11 start lower.
Proof.
intros D start U P(Clean & Disp);split;[exact Clean|].
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC Pc Site Body Ey Fetch P2 Arena.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qak.declaration_domain guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
assert(Out:forall rev,w2n op=output_byte rev ->banked_buffer_head start y).
{ intros rev E;unfold w2w in Fetch;rewrite E in Fetch.
apply(disp_observed_lift start x y u pc Bx Run Ey P2).
intros ev rec L Buf Fr Gap.
exact(output_dispatch_banks input ctxt s0 k a u rev ev rec D Site Fetch(path_mapped _ _ _ _ M Site)Fr Gap L Buf Arena Body). }
destruct(N.eq_dec(w2n op)243)as[E|N1];[exact(Out false E)|].
destruct(N.eq_dec(w2n op)253)as[E|N2];[exact(Out true E)|].
exact(Disp head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Pc Site Body Ey Fetch P2 Arena).
Qed.

 
End QIL.

Module QacY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Import Parameters.
Import QiH Qaw Qcm Qbk QQ Qah ProtectedGlobal QbH Qad Qae Qaa.
Import QeP Qfd.
Import Qaj QeB Qim Qiw QiD Qej QY QZ.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qa4 Qab QhH Qe5 Qaf.
Import QdV Qir Qee QbL QaU Qjf QaO QaF QbC Qag.
Import Qii QiR QdN Qhp.
Import Qk4.
Import QDW QD1 QDn QE7 Qm9 QcX Qa8 QET Qa6 Qj7.
Import Qw3 Qlj Qcu.
Import Qrm QahB.
Import SourceSemantics.
Import QrQ Q0N QcT QhN Qno.
Import QaiN Qbp QJx Qa0 QmZ Qty Qaia QahG.
Import Qea Qel Qais.

Import QB6 Qk4.
Import Quq Qok QsI.
Import Qr0 QbS QfH Qcn Qlu QwF Qca.
Import QCV Qfs.
Import QHN Qv7.
Import Qj4 QcW Qjy QEw QFz.
Import Qqi Qij Qdy Qai QeE Qb4 QG Qav QbB Qak QdL QbM.
Import QCW QJC.
Import QIA QxP QFF Qm2 QEx QpI.
Import QX8.
Import QEm QmR.
Import QsJ QahH Qt4 QE9.
Import Qbt.
Import QGa Q3W.
Import Qwm Qg0 Qbo ProtectedGlobal.
Import Qahl QQv Qim Qjw.
Import Qaj QhS Qac9 QsZ Qbf Qc5 Qec Qdj.
Import QLT Qat QBY QLd Qpo.
Import QaB.
Import QsH.
Import QaaS QPe QeB.
Import QafI Qafp QJi Q5z QHy QeY.
Import QIJ Qait Qagl Qaib QaiO Qaji Qqt QlI QqU Qw3 Qlj QG7 Qql Qvw.
Import QzB Qagm QAb QajG QCm QyS.
Import QN QT QU Qhm Q4v QZ QY Qaq QQ QUW Qlc Qct QdN QbE QhV Qax Qcu QbL QaT Qa6 QhI QaC QaK.
Import QiE QhB Qi0 Qnl QnN Qdo Qnx Qfg.
Import QgK Qa8 QbD.
Import QaiL QV9 QYy Q2L QJ Qaf Qab QdT QaI QbA QhG Qc0.
Import QKv Qakr.
Import words alignment.
Import lemmas.
Import asm.
Import extra.
Import Qagm Qpz QKV.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qoq Qow QlN QoB QVn Q3U Q5j QDw Q1n QZ4 Qo0 QCY QZT QB5.
Import Q6i QoD QyO QgQ.
Import Qabe.

Import Q5a.
Import Qeq Qc7 QoP Qco QaS QhT QbM QdL QaF QaO QbB Qca Qlu QBb.

Import Qk4 QaU Qea Qmk Qbf QiO QaB QDJ QbO QdV.
Import QDQ Qmt QDo Qok Qrk QpI Qcu.
Import Qks.
Import QbX Qck Qb4.
Import Qtw.
Import QcU QKj Qc2 QeX QHJ.
Import Qqq QKU Qf8 Qu9.
Import Qg1 Qe6 Qc5.
Import Qq0 QAd QdK QeT Qdg QyL Qcn.
Import QIp QxK QjA Qbs Qbg.
Import QtJ Qfb Qdk Qob.


Import Q89.
Import QMf Qabf.
Import Qabx Qwu.
Import QabG QabH.
Import Qade Qacw QacU Qic QJp Qaby Qk1.
Import Qadw Qro.
Import QadN Qadx Qpz Qa4 Qbt.
Import QVE Q6R Qakq.
Import Qbp Qj7 Qir Qhp QiR QdN QaW Qii QbL.
Import Qaq QgV QhC Qm9 Qct Qeg QaK.
Import QmR QXE Qabg Qafg Q7D QyS Qya Qna QgK.
Import Qaf4 Qjv QhH Qe5 Qaiq Qajh Qf3 Qa0 Qt4 QbA Qc0 QdT QhG QOq QhS Qpo QBY QEx QE9 QV9 QYy QIc QbE QkY.
Import QdR Qa9 Qh8.
Import QBT QlC QcP Qan4 Qair QMg.
Import QEH QPv QAb Qjg QhI Qai5.
Import QsJ QEm QIJ Qq8 QHS Ql3 Qip QGh QzT QiZ Qqb Qhl QiN Qij QcW.

Import Qbd.
Import QaY.
Import Qfp.
Import Qai QeA QfV QfN.
Import QN QT QJ Qaf QaL Qdx Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Import Qbb Qfa QbN QeG Qa1 QQ.
Import Qaa Qcz Qew Qfc QcI QdX Qbq QaZ Qa5 Qad Qae Qan QbR.
Import Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QG Qcr.
Import Qdh QdP Qb9.
Import QdA.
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
Import QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO QaX.
Import Qbe QaH Qaw Qbi QfB Qaz Qa8 Qi9.
Import Qni.
Import Qaip Qam Qb8 QaQ QzB QWR.
Import Qrp.
Import list.
Import alist.
Import Qamb Qm9 QaoS QaoT QaoU QLp.
Import Qyx.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.

 
Lemma copy_body_rule_banks {F}(start e y:state 64 F)(body:prog 64)(mark:prog 64->bool)(ev rec:word 64)(P:state 64 F->Prop) o:
checked_extra_effects mark(effect_function copy_bnd 5)body=true ->
panSem.code start=guest_table ->reached QG.entry_call start body e ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->
(forall x z,memory_globals z=memory_globals x ->P x ->P z) ->
(forall site f args,stack_effect f=true ->calls_here site f args ->preserves_invocation body e P site f args) ->
(forall u z amount rv,mapped u ->P u ->executing_stack_state u ev rec ->placed_frame_buffer u ev ->guest_arenas u ->
has_word u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(expand_body,u)=(Some(panSem.Return rv),z) ->P z) ->
(forall q,mark q=true ->forall x r z,reached body e q x ->store_banks e x ev rec ->evaluate(q,x)=(r,z) ->launch_flow r ->
globals z=globals x /\unchanged_around_bytes x z(w2n(load_table(memory x)ev 24))(w2n(load_table(memory x)ev 32))) ->
(forall x z,globals z=globals x ->unchanged_around_bytes x z(w2n(load_table(memory x)ev 24))(w2n(load_table(memory x)ev 32)) ->
placed_frame_buffer x ev ->executing_stack_state x ev rec ->executing_stack_state z ev rec ->P x ->P z) ->
P e ->executing_stack_state e ev rec ->placed_frame_buffer e ev ->guest_arenas e ->
evaluate(body,e)=(o,y) ->launch_flow o ->P y /\store_banks e y ev rec.
Proof.
intros Check Cs Root M Fr Gap Same HS HE HM HB Pe Se Be Ae Run Flow.
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x /\store_banks e x ev rec).
assert(T:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z D _ _(Px & Bx);exact(conj(Same x z D Px)(store_banks_data e x z ev rec D Bx))).
refine((checked_extra_effects_sound body e Q T _(checked_function_invocation _ _ Q T copy_bnd _ M 5)M mark _ body Check e o y(reached_root _ _)
(conj Pe(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px & (Bk & Bf & Ba))Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold copy_bnd in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Pop|Chg]|Pca]|Trap]|Grow].
+ apply bool_decide_spec in Pop;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
* exact(banked_stack_invocation body e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(buffer_fields_transfer x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)stack_lookup Look)as ->.
exact(pop_buffer_word(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Sp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold arena_pointers;rewrite !K by(cbn;auto);auto.
+ apply bool_decide_spec in Chg;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_introl eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
* exact(banked_stack_invocation body e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(buffer_fields_transfer x z ev);[apply K;cbn;tauto| |exact Bf].
exact(slot_buffer_word x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Sp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold arena_pointers;rewrite !K by(cbn;auto);auto.
+ apply bool_decide_spec in Pca;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_intror eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "pc_add")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
* exact(banked_stack_invocation body e e ev rec site(strlit "pc_add")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(buffer_fields_transfer x z ev);[apply K;cbn;tauto| |exact Bf].
exact(slot_buffer_word x z(strlit "pc_add")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Sp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold arena_pointers;rewrite !K by(cbn;auto);auto.
+ apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs & _ & Found & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)trap_lookup Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
* exact(trap_excludes_return _ _ _ Body).
* change(tag=strlit "EvmErr")in Fl;subst tag.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 1)(function_body guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+ apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start expand_body u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
* destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz & Bz & Az & Kz & Hz & Lz).
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[exact Sz|]|exact(conj Bz Az)]].
intros a A;rewrite(Hz a).
-- exact(proj2 Bk a A).
-- destruct A as([(off & L & ->)|Hi] & _);[rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
-- intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 4)expand_body ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
- intros q Mark x r z At(Px & Bx)Body Fl.
destruct(HM q Mark x r z At Bx Body Fl)as(G & W).
pose proof Bx as(Bk & Bf & Ba).
destruct(buffer_below_rec x ev rec Bf(proj1 Bk))as(Lo & Hi).
assert(Bz:store_banks e z ev rec)by(apply(hi_kept_banks e x z ev rec Fr Gap G);[intros a A;apply W;right;lia|exact Bx]).
split;[exact(HB x z G W Bf(proj1 Bk)(proj1(proj1 Bz))Px)|exact Bz].
Qed.

Import Qya Qna QgK QAb.

Lemma rdc_store_banks_run {F}(start e y:state 64 F) ev rec cur gas o:
panSem.code start=guest_table ->reached QG.entry_call start rdc_body e ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state e ev rec ->placed_frame_buffer e ev ->guest_arenas e ->
gas_cell e ev 32=Word cur ->gas_cell e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
evaluate(rdc_body,e)=(o,y) ->launch_flow o ->store_banks e y ev rec.
Proof.
intros Cs Root M Fr Gap Se Buf Arena Lc Gc Gc2 Alc Rfc Run Flow.
refine(proj2(copy_body_rule_banks start e y rdc_body rdc_mark ev rec(fun _=>True)o rdc_copy_checked Cs Root M Fr Gap _ _ _ _ _ Logic.I Se Buf Arena Run Flow)).
all:try(repeat intro;exact Logic.I).
intros q Mark x r z At Bx Body Fl;exact(rdc_writer e ev cur gas M Fr(proj1(proj1 Se))Lc Gc Gc2 Alc Rfc q Mark x r z At(proj1(proj2 Bx))Body Fl).
Qed.

 
Theorem rdc_dispatch_banks input ctxt s0 k(s t:state 64 HostMemory.HostMemory) ev rec cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 62)) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->placed_frame_buffer s ev ->guest_arenas s ->gas_cell s ev 32=Word cur ->gas_cell s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
evaluate(frame_dispatch_call,s)=(None,t) ->bank_words s t ev rec /\placed_frame_buffer t ev.
Proof.
intros D start Root Fetch M Fr Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call.
split;[exact(rdc_dispatch_bank input ctxt s0 k s t ev rec cur gas D Root Fetch M Fr Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)|].
set(en:=dispatch_entry s(n2w 62)).
pose proof(reached_dispatch_entry _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
refine(proj2(buffered_handler_frame_call s t ev rec _ Fetch M Fr Gap(conj(proj1 Sx)Buf)_ Call)).
intros z r Run Good;change(evaluate(dispatcher,en)=(r,z))in Run;destruct rdc_nullary as(cost & R);pose proof rdc_lookup as Fn.
pose proof(reached_dispatch_route _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(nullary_lookup _ _ Fn)as Lookup.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Eq & _);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(strlit "op_returndatacopy")[]rdc_body FEMPTY One).
{ exists [];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(nullary_leaf_clock en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start rdc_body(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(nullary_catalog_dispatch en z _ _ _(fun x=>buffered_stack x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>buffered_same_data x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;assert(Fo:launch_flow o)by(destruct o;exact Flow ||contradiction).
destruct(rdc_store_banks_run start(set_locals FEMPTY(dec_clock en))y ev rec cur gas o Cs Inside M Fr Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Body Fo)as((Ly & _) & By & _).
exact(conj(proj1 Ly)By).
Qed.

 
Lemma copy_call_rule_banks {F}(start e y:state 64 F)(body:prog 64)(mark:prog 64->bool)(w:mlstring)(ev rec:word 64)(P:state 64 F->Prop) o:
checked_extra_effects mark(effect_function(copy_bnd_w w)5)body=true ->
panSem.code start=guest_table ->reached QG.entry_call start body e ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->
(forall x z,memory_globals z=memory_globals x ->P x ->P z) ->
(forall site f args,stack_effect f=true ->calls_here site f args ->preserves_invocation body e P site f args) ->
(forall u z amount rv,mapped u ->P u ->executing_stack_state u ev rec ->placed_frame_buffer u ev ->guest_arenas u ->
has_word u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(expand_body,u)=(Some(panSem.Return rv),z) ->P z) ->
(forall q,mark q=true ->forall x r z,reached body e q x ->store_banks e x ev rec ->evaluate(q,x)=(r,z) ->launch_flow r ->
globals z=globals x /\unchanged_around_bytes x z(w2n(load_table(memory x)ev 24))(w2n(load_table(memory x)ev 32))) ->
(forall site args x p ls rt r z,reached body e site x ->calls_here site w args ->store_banks e x ev rec ->
QJ.entry_call x w args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
globals z=globals x /\unchanged_around_bytes x z(w2n(load_table(memory x)ev 24))(w2n(load_table(memory x)ev 32))) ->
(forall x z,globals z=globals x ->unchanged_around_bytes x z(w2n(load_table(memory x)ev 24))(w2n(load_table(memory x)ev 32)) ->
placed_frame_buffer x ev ->executing_stack_state x ev rec ->executing_stack_state z ev rec ->P x ->P z) ->
P e ->executing_stack_state e ev rec ->placed_frame_buffer e ev ->guest_arenas e ->
evaluate(body,e)=(o,y) ->launch_flow o ->P y /\store_banks e y ev rec.
Proof.
intros Check Cs Root M Fr Gap Same HS HE HM HW HB Pe Se Be Ae Run Flow.
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x /\store_banks e x ev rec).
assert(T:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z D _ _(Px & Bx);exact(conj(Same x z D Px)(store_banks_data e x z ev rec D Bx))).
refine((checked_extra_effects_sound body e Q T _(checked_function_invocation _ _ Q T(copy_bnd_w w)_ M 5)M mark _ body Check e o y(reached_root _ _)
(conj Pe(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px & (Bk & Bf & Ba))Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold copy_bnd_w,copy_bnd in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Pop|Chg]|Pca]|Trap]|Grow]|Wr].
+ apply bool_decide_spec in Pop;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
* exact(banked_stack_invocation body e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(buffer_fields_transfer x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)stack_lookup Look)as ->.
exact(pop_buffer_word(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Sp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold arena_pointers;rewrite !K by(cbn;auto);auto.
+ apply bool_decide_spec in Chg;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_introl eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
* exact(banked_stack_invocation body e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(buffer_fields_transfer x z ev);[apply K;cbn;tauto| |exact Bf].
exact(slot_buffer_word x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Sp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold arena_pointers;rewrite !K by(cbn;auto);auto.
+ apply bool_decide_spec in Pca;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_intror eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "pc_add")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
* exact(banked_stack_invocation body e e ev rec site(strlit "pc_add")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(buffer_fields_transfer x z ev);[apply K;cbn;tauto| |exact Bf].
exact(slot_buffer_word x z(strlit "pc_add")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Sp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold arena_pointers;rewrite !K by(cbn;auto);auto.
+ apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs & _ & Found & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)trap_lookup Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
* exact(trap_excludes_return _ _ _ Body).
* change(tag=strlit "EvmErr")in Fl;subst tag.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 1)(function_body guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+ apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start expand_body u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
* destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz & Bz & Az & Kz & Hz & Lz).
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[exact Sz|]|exact(conj Bz Az)]].
intros a A;rewrite(Hz a).
-- exact(proj2 Bk a A).
-- destruct A as([(off & L & ->)|Hi] & _);[rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
-- intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 4)expand_body ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
+ apply bool_decide_spec in Wr;subst f.
destruct(HW site args x p ls rt r z At Here(conj Bk(conj Bf Ba))Enter Body Fl)as(G & W).
destruct(buffer_below_rec x ev rec Bf(proj1 Bk))as(Lo & Hi).
assert(Bz:store_banks e z ev rec)by(apply(hi_kept_banks e x z ev rec Fr Gap G);[intros a A;apply W;right;lia|exact(conj Bk(conj Bf Ba))]).
split;[exact(HB x z G W Bf(proj1 Bk)(proj1(proj1 Bz))Px)|exact Bz].
- intros q Mark x r z At(Px & Bx)Body Fl.
destruct(HM q Mark x r z At Bx Body Fl)as(G & W).
pose proof Bx as(Bk & Bf & Ba).
destruct(buffer_below_rec x ev rec Bf(proj1 Bk))as(Lo & Hi).
assert(Bz:store_banks e z ev rec)by(apply(hi_kept_banks e x z ev rec Fr Gap G);[intros a A;apply W;right;lia|exact Bx]).
split;[exact(HB x z G W Bf(proj1 Bk)(proj1(proj1 Bz))Px)|exact Bz].
Qed.

Lemma reader_store_banks_run {F}(start e y:state 64 F) ev rec cur gas bs o:
panSem.code start=guest_table ->reached QG.entry_call start reader_body e ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->placed_frame_buffer e ev ->guest_arenas e ->gas_cell e ev 32=Word cur ->gas_cell e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->FLOOKUP(locals e)(strlit "base")=Some(ValWord bs) ->
executing_stack_state e ev rec ->evaluate(reader_body,e)=(o,y) ->launch_flow o ->store_banks e y ev rec.
Proof.
intros Cs Root M Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Base Se Run Flow.
refine(proj2(copy_call_rule_banks start e y reader_body(fun _=>false)(strlit "buffer_read")ev rec(fun _=>True)o reader_checked Cs Root M Fr Gap _ _ _ _ _ _ Logic.I Se Buf Arena Run Flow)).
all:try(repeat intro;exact Logic.I).
- intros q Mark;discriminate Mark.
- intros site args x p ls rt r z At Here Bx Enter Body Fl;exact(reader_call_footprint e ev cur gas bs M Fr(proj1(proj1 Se))Lc Gc Gc2 Alc Rfc Base site args x p ls rt r z At Here(proj1(proj2 Bx))Enter Body Fl).
Qed.

 
Theorem copy_dispatch_banks input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(data:bool) ev rec cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(copy_code data)) ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->placed_frame_buffer s ev ->guest_arenas s ->
gas_cell s ev 32=Word cur ->gas_cell s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
evaluate(frame_dispatch_call,s)=(None,t) ->bank_words s t ev rec /\placed_frame_buffer t ev.
Proof.
intros D start Root Fetch M Fr Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call.
split;[exact(copy_dispatch_bank input ctxt s0 k s t data ev rec cur gas D Root Fetch M Fr Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)|].
assert(Cs:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
refine(proj2(buffered_handler_frame_call s t ev rec _ Fetch M Fr Gap(conj(proj1 Sx)Buf)_ Call)).
intros z r Step Flow.
apply(copy_dispatcher_action s t data _ z r M Fetch Call(fun x y E=>buffered_same_data x y ev rec(f_equal(@memory_globals _)E)));[|exact Step|exact Flow].
intros e o y Same Hit Base Body Good.
copy_entry_facts s e ev Same Buf Arena.
assert(Fl:launch_flow o)by(destruct o;exact Good ||contradiction).
destruct(reader_store_banks_run start e y ev rec cur gas(n2w 3)o Cs(reached_trans _ _ _ _ _ _ Root Hit)(path_mapped _ _ _ _ M Hit)Fr Gap Be Ae
ltac:(rewrite Gs;exact Lc)ltac:(rewrite Gs;exact Gc)Gc2 Alc Rfc Base(executing_stack_data s e ev rec MG Sx)Body Fl)as((Ly & _) & By & _).
exact(conj(proj1 Ly)By).
Qed.
End QacY.

Module QacZ.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qak Qoq Qow QlN Qdk QoB QVn Q3U Q5j Qu9 QDw Q1n QZ4 Qo0 QCY QZT QB5.
Import Q6i QoD QyO QgQ Qb1.
Import Qabe.

Import Q5a.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import QG QT QN QQ QbL QY Qeq Qc7 QoP QaK Qco QaS QJ Qaf Qaa QhT QbM QdL QaF QaO QbB Qca QbA Qlu QBb Qac QaA Qau Qao QU.
Import Qaw.
Import Qk4 QaU Qhp Qea Qaq QZ Qab Qmk Qc5 Qbf QiO QaB QDJ Qag QbO QdV.
Import Parameters.
Import QDQ Qmt Qeg QgV QDo Qok Qrk QpI Qcu QaH.
Import Qks.
Import QbX QaV Qck QbN Qb4.
Import Qtw.
Import Qan Qay QaZ QcU QKj Qc2 QeX QHJ QbI.
Import Qqq QKU Qf8 Qu9.
Import Qg1 Qe6 Qc5.
Import Qq0 QAd QdK QeT Qdg QyL Qah Qcn.
Import QIp QxK QjA Qbs Qbg QtJ.
Import SourceSemantics.
Import QtJ Qfb Qdk Qob Qai.


Import Q89.
Import QMf Qabf Qak Qav Qc1 QQ.
Import Qabx Q6R Qwu.
Import QabG QabH.
Import Qade Qacw QEH QacU Qic QJp Qct Qaby Qax Qk1 QbE.
Import Qadw Qro.
Import HostMemory.
Import QadN Qadx Qpz Qa4 Qbt Qan.
Import QmR QXE Qabg Qafg Q7D QyS Qya Qna QgK.
Import lemmas.
Import Qjv Qaiq Qajh Qf3 QOq QIc QkY.
Import QdR Qa9 Qh8.
Import QaFK QaII QaIH Qtw QeK Qnc.
Import QeT QKy.
Import Qb16 QaGi.
Import QbCk.
Import Qyx QbP3 QaIJ Qb17 Qb18 QmA.
Import Qb5 QbO Qc7 QhE QaG QhP QaS.
Import QiH Qcm Qbk QbH.
Import QeP Qfd.
Import Qiw QiD Qej.
Import Qf2 Qbg Qa7 Qa4 QhH Qe5.
Import QdV Qee QaU Qjf QaO QaF QbC.


Import QDW QD1 QDn QE7 QcX QET.

Import Qrm QahB.
Import QrQ Q0N QhN Qno.
Import QaiN QJx Qa0 QmZ Qty Qaia QahG.
Import Qea Qel Qais.

Import QB6 Qk4.
Import Quq Qok QsI.
Import Qr0 QbS QfH Qcn Qlu QwF Qca.
Import QCV Qfs.
Import QHN Qv7.
Import Qj4 Qjy QEw QFz.
Import Qqi Qdy QeE Qb4 QbB QdL QbM.
Import QCW QJC.
Import QIA QxP QFF Qm2 QEx QpI.
Import QX8.
Import QmR.
Import QahH Qt4 QE9.
Import Qbt.
Import QGa Q3W.
Import Qwm Qg0 Qbo.
Import Qahl QQv Qim Qjw.
Import QhS Qac9 QsZ Qbf Qc5 Qec Qdj.
Import QLT QBY QLd Qpo.
Import QaB.
Import QsH.
Import QaaS QPe QeB.
Import QafI Qafp QJi Q5z QHy QeY.
Import Qait Qagl Qaib QaiO Qaji Qqt QlI QqU Qw3 Qlj QG7 Qql Qvw.
Import QajG QCm.
Import Qhm Q4v QUW Qlc QhV Qcu QaT Qa6 QaC.
Import QiE QhB Qi0 Qnl QnN Qdo Qnx Qfg.
Import QbD.
Import QaiL QV9 QYy Q2L QaI QbA QhG Qc0.
Import QKv Qakr.
Import Qagm Qpz QKV.
Import QVE QyS Q6R QgK Qakq Q7D.
Import Qabg Qya Qna Qbp Qj7 Qir Qhp QiR QdN QaW Qii QbL.
Import Qaq Qaf4 QgV QhC Qct Qeg QaK QbE QdT.
Import QBT QlC QcP Qan4 Qair QMg.
Import QEH QPv QAb Qjg QhI Qai5.
Import QsJ QEm QIJ Qq8 QHS Ql3 Qip QGh QzT QiZ Qqb Qhl QiN Qij QcW.

Import Qbd.
Import QaY.
Import Qfp.
Import Qai QeA QfV QfN.
Import QN QT QJ Qaf QaL Qdx Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Import Qbb Qfa QbN QeG Qa1 QQ.
Import Qaa Qcz Qew Qfc QcI QdX Qbq QaZ Qa5 Qad Qae Qan QbR.
Import Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QG Qcr.
Import Qdh QdP Qb9.
Import QdA.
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
Import QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO QaX.
Import Qbe QaH Qaw Qbi QfB Qaz Qa8 Qi9.
Import Qni.
Import Qaip Qam Qb8 QaQ QzB QWR.
Import Qrp.
Import Qamb Qm9 QaoS QaoT QaoU QLp.
Import list.
Import alist.
Import extra.
Import QIW.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.

 
Lemma mcopy_body_rule_banks {F}(start e y:state 64 F)(ev rec hp0 cur gas:word 64)(P:state 64 F->Prop) o:
panSem.code start=guest_table ->reached QG.entry_call start mcopy_body e ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
(forall x z,memory_globals z=memory_globals x ->P x ->P z) ->
(forall site f args,stack_effect f=true ->calls_here site f args ->preserves_invocation mcopy_body e P site f args) ->
(forall u z amount rv,mapped u ->P u ->executing_stack_state u ev rec ->placed_frame_buffer u ev ->guest_arenas u ->
has_word u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(expand_body,u)=(Some(panSem.Return rv),z) ->P z) ->
(forall x z,globals z=globals x ->(forall a,(w2n a+8<=w2n hp0 \/w2n rec<=w2n a) ->memory z a=memory x a) ->
executing_stack_state x ev rec ->executing_stack_state z ev rec ->P x ->P z) ->
gas_cell e ev 32=Word cur ->gas_cell e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
heap_ptr_at e hp0 ->w2n hp0<=scratchStart ->
P e ->executing_stack_state e ev rec ->placed_frame_buffer e ev ->guest_arenas e ->
evaluate(mcopy_body,e)=(o,y) ->launch_flow o ->P y /\store_banks e y ev rec.
Proof.
intros Cs Root M Fr Gap Rlo Same HS HE HT L G G2 Al Lim He High Pe Se Be Ae Run Flow.
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x /\store_banks e x ev rec /\heap_ptr_at x hp0).
assert(T2:forall x z,memory_globals z=memory_globals x ->Q x ->Q z).
{ intros x z D(Px & Bx & Hx);split;[exact(Same x z D Px)|split;[exact(store_banks_data e x z ev rec D Bx)|unfold heap_ptr_at in *;rewrite(f_equal snd D:globals z=globals x);exact Hx]]. }
assert(T:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z D _ _;exact(T2 x z D)).
refine((fun q=>conj(proj1 q)(proj1(proj2 q)))(checked_extra_effects_sound mcopy_body e Q T _(checked_function_invocation _ _ Q T mcp_bnd _ M 5)M mcopy_temporary_site _ mcopy_body mcopy_rule_checked e o y(reached_root _ _)
(conj Pe(conj(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae))He))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px & (Bk & Bf & Ba) & Hx)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold mcp_bnd,copy_bnd in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Pop|Chg]|Pca]|Trap]|Grow]|Cost].
+ apply bool_decide_spec in Pop;subst f.
pose proof(copy_keys x z _ args p ls rt r (or_introl eq_refl) Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
* exact(banked_stack_invocation mcopy_body e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(buffer_fields_transfer x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)stack_lookup Look)as ->.
exact(pop_buffer_word(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Sp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold arena_pointers;rewrite !K by(cbn;auto);auto.
* unfold heap_ptr_at in *;rewrite K by(cbn;tauto);exact Hx.
+ apply bool_decide_spec in Chg;subst f.
pose proof(copy_keys x z _ args p ls rt r (or_intror(or_introl eq_refl)) Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
* exact(banked_stack_invocation mcopy_body e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(buffer_fields_transfer x z ev);[apply K;cbn;tauto| |exact Bf].
exact(slot_buffer_word x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Sp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold arena_pointers;rewrite !K by(cbn;auto);auto.
* unfold heap_ptr_at in *;rewrite K by(cbn;tauto);exact Hx.
+ apply bool_decide_spec in Pca;subst f.
pose proof(copy_keys x z _ args p ls rt r (or_intror(or_intror eq_refl)) Mx Enter Body)as K.
split;[exact(HS site(strlit "pc_add")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
* exact(banked_stack_invocation mcopy_body e e ev rec site(strlit "pc_add")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(buffer_fields_transfer x z ev);[apply K;cbn;tauto| |exact Bf].
exact(slot_buffer_word x z(strlit "pc_add")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Sp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold arena_pointers;rewrite !K by(cbn;auto);auto.
* unfold heap_ptr_at in *;rewrite K by(cbn;tauto);exact Hx.
+ apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs & _ & Found & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)trap_lookup Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
* exact(trap_excludes_return _ _ _ Body).
* change(tag=strlit "EvmErr")in Fl;subst tag.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 1)(function_body guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+ apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start expand_body u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
* destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz & Bz & Az & Kz & Hz & Lz).
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[split;[exact Sz|]|exact(conj Bz Az)]|]].
-- intros a A;rewrite(Hz a);[exact(proj2 Bk a A)|..].
++ destruct A as([(off & L0 & ->)|Hi] & _);[rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
++ intro E;destruct A as([(off & L0 & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
++ intro E;destruct A as([(off & L0 & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- unfold heap_ptr_at in *;rewrite Kz by(vm_compute;tauto);exact Hx.
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 4)expand_body ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
+ apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs & _ & Found & _).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
* assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(function_body guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(cost2_keep(set_locals ls(dec_clock x))z ev(load_table(memory x)ev 32)rv(proj1 Mx)Vx(load_cell_word _ _ _)Body)as(Mf & Gf).
apply(T2 x z);[unfold memory_globals;rewrite Mf,Gf;reflexivity|exact(conj Px(conj(conj Bk(conj Bf Ba))Hx))].
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(evm_free_sound(p,set_locals ls(dec_clock x))(proj1 Mx)(quiet_callee x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
- intros q Check x r z At(Px & Bx & Hx)Body Fl;apply mcopy_temporary_site_exact in Check;subst q.
pose proof(path_mapped _ _ _ _ M At)as Mx;pose proof(proj1 Mx)as Cx.
pose proof(temporary_scope_flow x z r Cx Body Fl)as ->.
destruct(temporary_scope_restores_heap x z hp0 Cx Hx Body)as(Hz & Ko).
assert(Gz:globals z=globals x).
{ apply fmap_eq_flookup;intro key;destruct(decide(key=strlit "heap_ptr"))as[->|Nk];[|exact(Ko key Nk)].
unfold heap_ptr_at in Hz,Hx;rewrite Hz,Hx;reflexivity. }
pose proof Bx as(Bk & Bf & Ba).
pose proof(proj1(proj2(proj1 Bk)))as(bb & cc & tp & _ & _ & Tp & Tr & _).
assert(Keep:forall a,(w2n a+8<=w2n hp0 \/w2n rec<=w2n a) ->memory z a=memory x a).
{ intros a Prot.
refine(temporary_record_cell x ev rec hp0 tp Mx Fr Gap Tp _ z None a Body Fl(conj(proj1(proj1 Bk))Bf)Prot).
intros q args x' AtQ Mark Here' Stack Spx a' Prot'.
destruct mcopy_scope as(Outside & Closed & RootS).
pose proof(reached_mark_is_lexical _ _ _ _ _ _ Outside Closed RootS(proj1 M)(reached_trans _ _ _ _ _ _ At AtQ)Mark)as Lex.
exact(mcopy_record_word e x' q args ev rec _ cur _ gas _ hp0 a' tp M Fr(proj1(proj1 Se))(load_cell_word _ _ _)(load_cell_word _ _ _)L(load_cell_word _ _ _)
G G2 Al Lim He High Lex Here'(proj2 Stack)(proj2(proj2(proj2(proj1 Stack))))Spx Tr Rlo Prot'). }
assert(Bz:store_banks e z ev rec)by(apply(hi_kept_banks e x z ev rec Fr Gap Gz);[intros a A;apply Keep;right;exact A|exact Bx]).
split;[exact(HT x z Gz Keep(proj1 Bk)(proj1(proj1 Bz))Px)|split;[exact Bz|exact Hz]].
Qed.

Import Qya Qna QgK QAb.

Lemma mcopy_store_banks_run {F}(start e y:state 64 F) ev rec cur gas o:
panSem.code start=guest_table ->reached QG.entry_call start mcopy_body e ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->executing_stack_state e ev rec ->placed_frame_buffer e ev ->guest_arenas e ->
gas_cell e ev 32=Word cur ->gas_cell e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
evaluate(mcopy_body,e)=(o,y) ->launch_flow o ->store_banks e y ev rec.
Proof.
intros Cs Root M Fr Gap Rlo Se Buf Arena Lc Gc Gc2 Alc Rfc Run Flow.
pose proof Arena as(hp0 & fp0 & sp0 & (Ptr & _ & _) & (_ & High & _)).
refine(proj2(mcopy_body_rule_banks start e y ev rec hp0 cur gas(fun _=>True)o Cs Root M Fr Gap Rlo _ _ _ _ Lc Gc Gc2 Alc Rfc Ptr High Logic.I Se Buf Arena Run Flow)).
all:repeat intro;exact Logic.I.
Qed.

 
Theorem mcopy_dispatch_banks input ctxt s0 k(s t:state 64 HostMemory.HostMemory) ev rec cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 94)) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
executing_stack_state s ev rec ->placed_frame_buffer s ev ->guest_arenas s ->gas_cell s ev 32=Word cur ->gas_cell s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
evaluate(frame_dispatch_call,s)=(None,t) ->bank_words s t ev rec /\placed_frame_buffer t ev.
Proof.
intros D start Root Fetch M Fr Gap Rlo Sx Buf Arena Lc Gc Gc2 Alc Rfc Call.
split;[exact(mcopy_dispatch_bank input ctxt s0 k s t ev rec cur gas D Root Fetch M Fr Gap Rlo Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)|].
set(en:=dispatch_entry s(n2w 94)).
pose proof(reached_dispatch_entry _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
refine(proj2(buffered_handler_frame_call s t ev rec _ Fetch M Fr Gap(conj(proj1 Sx)Buf)_ Call)).
intros z r Run Good;change(evaluate(dispatcher,en)=(r,z))in Run;destruct mcopy_nullary as(cost & R);pose proof mcopy_lookup as Fn.
pose proof(reached_dispatch_route _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(nullary_lookup _ _ Fn)as Lookup.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Eq & _);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(strlit "op_mcopy")[]mcopy_body FEMPTY One).
{ exists [];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(nullary_leaf_clock en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start mcopy_body(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(nullary_catalog_dispatch en z _ _ _(fun x=>buffered_stack x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>buffered_same_data x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;assert(Fo:launch_flow o)by(destruct o;exact Flow ||contradiction).
destruct(mcopy_store_banks_run start(set_locals FEMPTY(dec_clock en))y ev rec cur gas o Cs Inside M Fr Gap Rlo Sx Buf Arena Lc Gc Gc2 Alc Rfc Body Fo)as((Ly & _) & By & _).
exact(conj(proj1 Ly)By).
Qed.
End QacZ.

Module Qac0.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qak Qoq Qow QlN Qdk QoB QVn Q3U Q5j Qu9 QDw Q1n QZ4 Qo0 QCY QZT QB5.
Import Q6i QoD QyO QgQ Qb1.
Import Qabe.

Import Q5a.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import QG QT QN QQ QbL QY Qeq Qc7 QoP QaK Qco QaS QJ Qaf Qaa QhT QbM QdL QaF QaO QbB Qca QbA Qlu QBb Qac QaA Qau Qao QU.
Import Qaw.
Import Qk4 QaU Qhp Qea Qaq QZ Qab Qmk Qc5 Qbf QiO QaB QDJ Qag QbO QdV.
Import Parameters.
Import QDQ Qmt Qeg QgV QDo Qok Qrk QpI Qcu QaH.
Import Qks.
Import QbX QaV Qck QbN Qb4.
Import Qtw.
Import Qan Qay QaZ QcU QKj Qc2 QeX QHJ QbI.
Import Qqq QKU Qf8 Qu9.
Import Qg1 Qe6 Qc5.
Import Qq0 QAd QdK QeT Qdg QyL Qah Qcn.
Import QIp QxK QjA Qbs Qbg QtJ.
Import SourceSemantics.
Import QtJ Qfb Qdk Qob Qai.


Import Q89.
Import QMf Qabf Qak Qav Qc1 QQ.
Import Qabx Q6R Qwu.
Import QabG QabH.
Import Qade Qacw QEH QacU Qic QJp Qct Qaby Qax Qk1 QbE.
Import Qadw Qro.
Import HostMemory.
Import QadN Qadx Qpz Qa4 Qbt Qan.
Import QmR QXE Qabg Qafg Q7D QyS Qya Qna QgK.
Import lemmas.
Import Qaf4 Qjv QhH Qe5 Qaiq Qajh Qf3 Qt4 QbA Qc0 QdT QhG QOq QhS Qpo QBY QEx QE9 QV9 QYy QIc QbE QkY.
Import QMg QdR Qa9 Qh8 Qair.
Import QaFK QaGi QaII QaIH Qdy QbM QdL Qtw Qad QmA QeK Qnc Qaf.
Import QaIJ QbC QdN Qbo QeT QKy.
Import QnC QT QU.
Import QBk Qa0 Qa1 QaM QaC QgZ QfG QaB QbQ QaT Qdj Qcs QaA QaL QQ.
Import QaK7 QyT Qau Qg7 Qyi.
Import QaLQ QlC Qa8 Qly Qci.
Import QdD QJj Qawe QazK ProtectedGlobal QaW QGE Qaj QaI QZ.
Import QeF Qat.
Import QaPF QN.
Import Qoy Qvb Qyz QcX Qes Qao Qux QGn QaG Qae QgO QcP.
Import QsM.
Import alignment.
Import QadT QbU QsM QeF.
Import Qes QbP Qoh Qy7 QdR.


Import Qf3.


Import QbV QkZ.
Import Qic.
Import Qb16 QaGi.
Import QbCk.
Import Qyx QbP3 QaIJ Qb17 Qb18 QmA.
Import Qb5 QbO Qc7 QhE QaG QhP QaS.
Import QiH Qcm Qbk QbH.
Import QeP Qfd.
Import Qiw QiD Qej.
Import Qf2 Qbg Qa7 Qa4 QhH Qe5.
Import QdV Qee QaU Qjf QaO QaF QbC.


Import QDW QD1 QDn QE7 QcX QET.

Import Qrm QahB.
Import QrQ Q0N QhN Qno.
Import QaiN QJx Qa0 QmZ Qty Qaia QahG.
Import Qea Qel Qais.

Import QB6 Qk4.
Import Quq Qok QsI.
Import Qr0 QbS QfH Qcn Qlu QwF Qca.
Import QCV Qfs.
Import QHN Qv7.
Import Qj4 Qjy QEw QFz.
Import Qqi Qdy QeE Qb4 QbB QdL QbM.
Import QCW QJC.
Import QIA QxP QFF Qm2 QEx QpI.
Import QX8.
Import QmR.
Import QahH Qt4 QE9.
Import Qbt.
Import QGa Q3W.
Import Qwm Qg0 Qbo.
Import Qahl QQv Qim Qjw.
Import QhS Qac9 QsZ Qbf Qc5 Qec Qdj.
Import QLT QBY QLd Qpo.
Import QaB.
Import QsH.
Import QaaS QPe QeB.
Import QafI Qafp QJi Q5z QHy QeY.
Import Qait Qagl Qaib QaiO Qaji Qqt QlI QqU Qw3 Qlj QG7 Qql Qvw.
Import QajG QCm.
Import Qhm Q4v QUW Qlc QhV Qcu QaT Qa6 QaC.
Import QiE QhB Qi0 Qnl QnN Qdo Qnx Qfg.
Import QbD.
Import QaiL QV9 QYy Q2L QaI QbA QhG Qc0.
Import QKv Qakr.
Import Qagm Qpz QKV.
Import QVE QyS Q6R QgK Qakq Q7D.
Import Qabg Qya Qna Qbp Qj7 Qir Qhp QiR QdN QaW Qii QbL.
Import Qaq Qaf4 QgV QhC Qct Qeg QaK QbE QdT.
Import Qrp QBT QlC QcP Qan4 Qair QMg.
Import QEH QPv QAb Qjg QhI Qai5.
Import QsJ QEm QIJ Qq8 QHS Ql3 Qip QGh QzT QiZ Qqb Qhl QiN Qij QcW.

Import Qbd.
Import QaY.
Import Qfp.
Import Qai QeA QfV QfN.
Import QN QT QJ Qaf QaL Qdx Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Import Qbb Qfa QbN QeG Qa1 QQ.
Import Qaa Qcz Qew Qfc QcI QdX Qbq QaZ Qa5 Qad Qae Qan QbR.
Import Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QG Qcr.
Import Qdh QdP Qb9.
Import QdA.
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
Import QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO QaX.
Import Qbe QaH Qaw Qbi QfB Qaz Qa8 Qi9.
Import Qni.
Import Qaip Qam Qb8 QaQ QzB QWR.
Import Qamb Qm9 QaoS QaoT QaoU QLp.
Import list.
Import alist.
Import extra.

Import QIW QauG QawN QbU Qap.
Import QIK QQb QJe.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.

 
Lemma keccak_body_rule_banks {F}(start e y:state 64 F)(ev rec hp0 st pad:word 64)(P:state 64 F->Prop) o:
panSem.code start=guest_table ->reached QG.entry_call start keccak_body e ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
(forall x z,memory_globals z=memory_globals x ->P x ->P z) ->
(forall site f args,stack_effect f=true ->calls_here site f args ->preserves_invocation keccak_body e P site f args) ->
(forall u z amount rv,mapped u ->P u ->executing_stack_state u ev rec ->placed_frame_buffer u ev ->guest_arenas u ->
has_word u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(expand_body,u)=(Some(panSem.Return rv),z) ->P z) ->
(forall x z,w2n hp0+32<=w2n heap_limit ->globals z=globals x ->(forall a,kkept hp0 a ->memory z a=memory x a) ->
executing_stack_state x ev rec ->executing_stack_state z ev rec ->P x ->P z) ->
heap_ptr_at e hp0 ->w2n sponge_frontier<=w2n hp0 ->w2n hp0<=w2n heap_limit ->
FLOOKUP(globals e)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals e)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n pad ->w2n pad+136<=w2n sponge_frontier ->
P e ->executing_stack_state e ev rec ->placed_frame_buffer e ev ->guest_arenas e ->
evaluate(keccak_body,e)=(o,y) ->launch_flow o ->P y /\store_banks e y ev rec.
Proof.
intros Cs Root M Fr Gap Rlo Same HS HE HT He Hf Hlim Ste Pde As Ap Sp Pf Pe Se Be Ae Run Flow.
pose proof Fr as(Pf0 & Roof & _);change(scratchStart<=w2n ev)in Pf0;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x /\store_banks e x ev rec /\heap_ptr_at x hp0 /\
FLOOKUP(globals x)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals x)(strlit "keccak_pad")=Some(ValWord pad)).
assert(T2:forall x z,memory_globals z=memory_globals x ->Q x ->Q z).
{ intros x z D(Px & Bx & Hx & Sx & Dx);pose proof(f_equal snd D:globals z=globals x)as G.
split;[exact(Same x z D Px)|split;[exact(store_banks_data e x z ev rec D Bx)|]].
unfold heap_ptr_at in *;rewrite G;exact(conj Hx(conj Sx Dx)). }
assert(T:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z D _ _;exact(T2 x z D)).
refine((fun q=>conj(proj1 q)(proj1(proj2 q)))(checked_extra_effects_sound keccak_body e Q T _(checked_function_invocation _ _ Q T out_bnd _ M 5)M keccak_tail_site _ keccak_body keccak_rule_checked e o y(reached_root _ _)
(conj Pe(conj(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae))(conj He(conj Ste Pde))))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px & (Bk & Bf & Ba) & Hx & Sx & Dx)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold out_bnd in B;repeat rewrite orb_true_iff in B;destruct B as[[[Pop|Chg]|Trap]|Grow].
+ apply bool_decide_spec in Pop;subst f.
pose proof(kkeys_kept x z _ args p ls rt r(or_introl eq_refl)(proj1 Mx)Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
* exact(banked_stack_invocation keccak_body e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(buffer_fields_transfer x z ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
pose proof Enter as(vv & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)stack_lookup Look)as ->.
exact(pop_buffer_word(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Spp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold arena_pointers;rewrite !K by(unfold kkeys;cbn;tauto);auto.
* unfold heap_ptr_at in *;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hx(conj Sx Dx)).
+ apply bool_decide_spec in Chg;subst f.
pose proof(kkeys_kept x z _ args p ls rt r(or_intror(or_introl eq_refl))(proj1 Mx)Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
* exact(banked_stack_invocation keccak_body e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(buffer_fields_transfer x z ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
exact(slot_buffer_word x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Spp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold arena_pointers;rewrite !K by(unfold kkeys;cbn;tauto);auto.
* unfold heap_ptr_at in *;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hx(conj Sx Dx)).
+ apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs & _ & Found & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)trap_lookup Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
* exact(trap_excludes_return _ _ _ Body).
* change(tag=strlit "EvmErr")in Fl;subst tag.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 1)(function_body guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+ apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof(expand_sponge_kept x z args expand_body ls rt r(proj1 Mx)Enter Body)as Ks.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start expand_body u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
* destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz & Bz & Az & Kz & Hz & Lz).
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[split;[exact Sz|]|exact(conj Bz Az)]|]].
-- intros a A;rewrite(Hz a);[exact(proj2 Bk a A)|..].
++ destruct A as([(off & L0 & ->)|Hi] & _);[rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
++ intro E;destruct A as([(off & L0 & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
++ intro E;destruct A as([(off & L0 & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- unfold heap_ptr_at in *;rewrite Kz by(vm_compute;tauto);rewrite !Ks by(cbn;tauto);exact(conj Hx(conj Sx Dx)).
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 4)expand_body ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
- intros q Check x r z At(Px & Bx & Hx & Sx & Dx)Body Fl;apply keccak_tail_site_exact in Check;subst q.
pose proof(path_mapped _ _ _ _ M At)as Mx;pose proof(proj1 Mx)as Cx.
assert(HLv:w2n heap_limit=2952790016)by reflexivity.
change scratchStart with 2952790016 in Rlo.
assert(RB:forall y',w2n hp0+32<=w2n heap_limit ->globals y'=globals x ->(forall a,kkept hp0 a ->memory y' a=memory x a) ->Q y').
{ intros y' L32 Gy Ky.
assert(Bz:store_banks e y' ev rec)by(apply(hi_kept_banks e x y' ev rec Fr Gap Gy);[intros a A;apply Ky;right;lia|exact Bx]).
split;[exact(HT x y' L32 Gy Ky(proj1(proj1 Bx))(proj1(proj1 Bz))Px)|split;[exact Bz|]].
unfold heap_ptr_at in *;rewrite Gy;exact(conj Hx(conj Sx Dx)). }
assert(RPush:kt_call_ok keccak_body e Q(strlit "stack_push")).
{ unfold kt_call_ok;intros y0 args b ls sh o0 u Qy AtP Enter Body0 Fl0.
destruct Qy as(Py & (Bk & Bf & Ba) & Hy & Sy & Dy).
pose proof(path_mapped _ _ _ _ M AtP)as My.
assert(Here:calls_here(panLang.Call(Some(None,None))(strlit "stack_push")args)(strlit "stack_push")args)by exact(conj eq_refl eq_refl).
pose proof(HS _(strlit "stack_push")args eq_refl Here y0 b ls sh o0 u AtP Py Enter Body0 Fl0)as Pu.
pose proof(banked_stack_invocation keccak_body e e ev rec _(strlit "stack_push")args M Fr Gap eq_refl Here y0 b ls sh o0 u AtP Bk Enter Body0 Fl0)as Bku.
pose proof(push_keys_kept y0 u args b ls sh o0(proj1 My)Enter Body0)as K.
assert(Kf:FLOOKUP(globals u)(strlit "frame_mem_ptr")=FLOOKUP(globals y0)(strlit "frame_mem_ptr")).
{ pose proof Enter as(vs & _ & L & _);rewrite(proj1 My)in L.
assert(Kc:preserves_key(strlit "frame_mem_ptr")8(strlit "stack_push")=true)by(vm_compute;reflexivity).
exact(preserves_key_sound(strlit "frame_mem_ptr")8(strlit "stack_push")Kc vs b ls sh L(set_locals ls(dec_clock y0))u o0(proj1 My)Body0). }
destruct(stack_push_entry_width y0 args b ls sh(proj1 My)Enter)as(-> & Width).
pose proof(proj1(proj1 Bk))as(Vy & _ & _ & Sty).
pose proof(push_buffer(set_locals ls(dec_clock y0))u ev o0 My Fr Vy Sty Width Body0 Fl0 Bf)as Bfu.
destruct o0 as[[| | | |rv|tag ex|evt]|];try contradiction Fl0.
- split;[exact Pu|split;[split;[exact Bku|split;[exact Bfu|exact(push_arenas(set_locals ls(dec_clock y0))u rv My Ba Body0)]]|]].
unfold heap_ptr_at in *;rewrite !K by(cbn;tauto);exact(conj Hy(conj Sy Dy)).
- change(tag=strlit "EvmErr")in Fl0;subst tag.
destruct Sty as(base & sp & cap & fp & top & B8 & S16 & C232 & Le & (Pos & Le1024) & _).
destruct(caught_stack_push(set_locals ls(dec_clock y0))u ev sp cap ex My Fr Vy S16 C232 Le Le1024 Body0)as(_ & _ & Eq).
exact(T2 y0 u Eq(conj Py(conj(conj Bk(conj Bf Ba))(conj Hy(conj Sy Dy))))). }
assert(RPc:kt_call_ok keccak_body e Q(strlit "pc_add")).
{ unfold kt_call_ok;intros y0 args b ls sh o0 u Qy AtP Enter Body0 Fl0.
destruct Qy as(Py & (Bk & Bf & Ba) & Hy & Sy & Dy).
pose proof(path_mapped _ _ _ _ M AtP)as My.
assert(Here:calls_here(panLang.Call(Some(None,None))(strlit "pc_add")args)(strlit "pc_add")args)by exact(conj eq_refl eq_refl).
pose proof(kkeys_kept y0 u _ args b ls sh o0(or_intror(or_intror eq_refl))(proj1 My)Enter Body0)as K.
split;[exact(HS _(strlit "pc_add")args eq_refl Here y0 b ls sh o0 u AtP Py Enter Body0 Fl0)|split;[split;[|split]|]].
- exact(banked_stack_invocation keccak_body e e ev rec _(strlit "pc_add")args M Fr Gap eq_refl Here y0 b ls sh o0 u AtP Bk Enter Body0 Fl0).
- apply(buffer_fields_transfer y0 u ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
exact(slot_buffer_word y0 u(strlit "pc_add")args b ls sh ev o0 ltac:(vm_compute;reflexivity)My(proj1(proj1(proj1 Bk)))Enter Body0).
- destruct Ba as(hp & fp & sp & (Hp & Fp & Spp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold arena_pointers;rewrite !K by(unfold kkeys;cbn;tauto);auto.
- unfold heap_ptr_at in *;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hy(conj Sy Dy)). }
exact(keccak_tail_rule x z r Q keccak_body e hp0 st pad Cx Hx Hf Hlim Sx Dx As Ap Sp Pf RB T2 RPush RPc At Body Fl).
Qed.

Import Qya Qna QgK QAb.

Lemma keccak_store_banks_run {F}(start e y:state 64 F) ev rec o:
panSem.code start=guest_table ->reached QG.entry_call start keccak_body e ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->executing_stack_state e ev rec ->placed_frame_buffer e ev ->guest_arenas e ->keccak_ready e ->
evaluate(keccak_body,e)=(o,y) ->launch_flow o ->store_banks e y ev rec.
Proof.
intros Cs Root M Fr Gap Rlo Se Buf Arena((Ste & Pde & As & Ap & Sp & Pf) & Fl) Run Flow.
pose proof Arena as(hp0 & fp0 & sp0 & (Ptr & _ & _) & (_ & High & _)).
assert(Hlim:w2n hp0<=w2n heap_limit)by(change(w2n heap_limit)with scratchStart;exact High).
pose proof(Fl hp0 Ptr)as Hf.
refine(proj2(keccak_body_rule_banks start e y ev rec hp0 sponge_state_address sponge_pad_address(fun _=>True)o Cs Root M Fr Gap Rlo _ _ _ _ Ptr Hf Hlim Ste Pde As Ap Sp Pf Logic.I Se Buf Arena Run Flow)).
all:repeat intro;exact Logic.I.
Qed.

 
Theorem keccak_dispatch_banks input ctxt s0 k(s t:state 64 HostMemory.HostMemory) ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 32)) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
executing_stack_state s ev rec ->placed_frame_buffer s ev ->guest_arenas s ->keccak_ready s ->
evaluate(frame_dispatch_call,s)=(None,t) ->bank_words s t ev rec /\placed_frame_buffer t ev.
Proof.
intros D start Root Fetch M Fr Gap Rlo Sx Buf Arena Rdy Call.
split;[exact(keccak_dispatch_bank input ctxt s0 k s t ev rec D Root Fetch M Fr Gap Rlo Sx Buf Arena Rdy Call)|].
set(en:=dispatch_entry s(n2w 32)).
pose proof(reached_dispatch_entry _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
refine(proj2(buffered_handler_frame_call s t ev rec _ Fetch M Fr Gap(conj(proj1 Sx)Buf)_ Call)).
intros z r Run Good;change(evaluate(dispatcher,en)=(r,z))in Run;destruct keccak_nullary as(cost & R);pose proof keccak_lookup as Fn.
pose proof(reached_dispatch_route _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(nullary_lookup _ _ Fn)as Lookup.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Eq & _);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(strlit "op_keccak")[]keccak_body FEMPTY One).
{ exists [];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(nullary_leaf_clock en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start keccak_body(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(nullary_catalog_dispatch en z _ _ _(fun x=>buffered_stack x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>buffered_same_data x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;assert(Fo:launch_flow o)by(destruct o;exact Flow ||contradiction).
destruct(keccak_store_banks_run start(set_locals FEMPTY(dec_clock en))y ev rec o Cs Inside M Fr Gap Rlo Sx Buf Arena Rdy Body Fo)as((Ly & _) & By & _).
exact(conj(proj1 Ly)By).
Qed.
End Qac0.

Module BBCopy.
Import QY.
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
Import Qmz Qwb QdL QbS Qav QeX QaS QbM Qbf.
Import QnN Qpk QbB Qb4 QE6.
Import Qqi QGS QqV QGm Qnx Qcu Qdy Qax Qwy Qj8 QeE Qu0 QgC QgN QdN QbA QKw Qbm QaI.
Import QFA QaF QaO Qlu Qjy QpP Qag QfC Qau QEs.
Import QrK QeY QbC Qbp Qcc QaP Qbt QmR.
Import Q4P.
Import QU.
Import QHT Qhb QnL QaC QZ Qa4 QbL QaK Qa9 QcZ Qaa QFD QpQ QcY.
Import QGU QKu QEy Qjx Qah Qcn QbH Qdb.
Import QsT QgH Qao QUH QOv.
Import QfH.
Import QI8.
Import QY QT Qfg Qaq Qaj Qyc Qai Qev QHz QjI Qaf QJ Qac Qco Qof QN QG QoS QQ0 QoU Q3x.
Import Q3Z QPM QYB QeS QkX Qd3 Qca Qo9 QpK QhD QhK QSz Qe2 QQ Qak Qab Qan QBz.
Import Qrw QqP QCk.
Import Qpm Qd6.
Import Base.
Import SourceSemantics.
Import QH1 QT Qym QU Qap Qak Q1i Q29 Qrg QaE QQ QcZ Qa7 QeK Qab Qai QeM Q0k Qaf Qan QJ Qbt Qaa QN Qhr QG Qaz Qbv Qao QUI.
Import Qp6 Q3h QY Qaq QbA QaK Qev QOv Qpm Qe6 QdO Qd6 QQX Qb6 Qag.
Import Parameters.
Import extra.
Import QKV QWb Qbg.
Import QjI QhK QBz.
Import QQR QUp QPj QGk QF4 QdO QbH Qn4 QmH Qvn QCH Qa6 Qav.

Import QxC.
Import Qjz QQ0 QLN.
Import QeM Q6x Q3t Q5O Qr5 Qfg QoU QqF QeK Qkj QcM Qay QoS Q5y Qai Qfb Qco Qof Qd6 QeS.
Import Qac QcZ.
Import Qo9 Qa9.
Import QXq QUH QSB QrK QpK QZ Qpm QaK QQ.
Import QsT QfH QbL Qcj QaC QaY QaF.
Import QeY Qbt Qag Qev QN3 QG QJ Qaf QN QT Qan Qaa Qa4 QbC Qjx QKu Qyc Qaq Qah Qcn.
Import Qaj QqP QY Q1D.
Import QGZ Q6A.
Import QEy.
Import list.
Import Q0M Qjx QiV QtV Qq3 QTS Q0C Q3u Q3v Q3w Q3g Q4g Qr5 QqF Qlv Qg9 Qdb Qkj SiteEm.
Import QKu QGZ Q5B Q5S Q6a Q6l Q6z.
Import Qyc.
Import QHz QHT QMm QMa Qpm QxC QoS QpK.
Import QFA.
Import QsG QXq QgK Qmz QLe.

Import Qeq QoP Qco QhT QBb QaA Qau.

Import Qmk QiO QaB QDJ.
Import QDQ Qmt Qeg QgV QDo Qrk QpI QaH.
Import Qks.
Import Qya Qna QJ3.
Import QB7 QT6.
Import QUe.
Import QNG.

Import QRW QcZ Qpk.
Import Q8C QOR.
Import QyC.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qaq QaK QhP QaS Qbf QJ Qac.
Import QiH Qaw Qcm Qbk QQ Qah ProtectedGlobal QbH Qad Qae Qaa.
Import QeP Qfd.
Import Qaj QeB Qim Qiw QiD Qej QY QZ.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qa4 Qab QhH Qe5.
Import QdV Qir Qee QbL QaU Qjf QaO QaF QbC Qag.
Import Qii QiR QdN Qhp.
Import Qvw.
Import QB6 Qk4.
Import Quq Qok QsI.
Import Qr0 QaC QfH Qcn Qlu Qcu QwF Qca QbA.
Import Qnx QCV Qfs Qc5 Qa6.
Import QHN Qv7 QnN.
Import Qi0 Qnl Qdo QqU QbD QcW Qjy Qfg QEw QFz.
Import QhB Qqi Qij QeE Qb4 QG Qaf Qav QbB Qak QdL Qax.
Import QCW QJC.
Import QvL QWz Quz Qj4 QE6 QbM QeS QkG QBz QYx Qdy Qdm Qec QNT Q2I QPs Qxx Qv4 QRZ Qe6 QhV QiW Qdk Qfb QPz.
Import Q62 QjF QrS QxJ Qku.
Import QTp Q2p Qss QbS Q63 Q6y Q6T QLT Q6U Q64.
Import QH4 QE1 Qql QiE.
Import Q0P QJi Qct.
Import Qtw QaP.
Import Q9T QCx QIa QYb QMV.
Import QVU.
Import QOf.
Import Qy3 Q3y Q0p QkC Q7l.
Import QhK Qai QuN QNj Qxv.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QCc QzC QuQ QnN Qfb Qpk Qxx QxC QjI QUp QaaC Qaan QeS Qaao QAz Qqi QkG Q9U QlN Qoq Qow Qo0 QoD QyO QgQ Qb1 Qdk.
Import QaaD.
Import Qjz QEA Qxr.

Import QQR Qeq QPM QRW QPj QdO QhK QG QQ QT QN QJ QZ Qav Qak QU QY Qaa Qac Qev QkX Qe2 QCH Qvn Qp2 Qn4 Qpg QPN Q2O QBO QtR QBN Qan QIz QnT QuN QMV QBz QyC Qai Qd3 QbH Qaf QmH QF4 QGk Qah Qcn QNj Qxv.
Import QaK Qag Q2C QCx Qsx Qaj Qbf Qc5 Qec QaU Qfs QiE QhB Qdo QaS QaF QaO Qaq Qfg Qax QbO.
Import QAJ Qwi QkC.

Import Relations.
Import Ql1 QKv Qb4 Qwi Qai Qfb QaP QeE Qtw QbM Qbf QU QaK QZ QbE QiW Qec QbD Qaa Qab QYb QY QbB QdL QbS QAJ QMc Qqz QaS.
Import Qy3.
Import QxJ Quz QeS Qpk QuQ Qs5 QvL Qdm.
Import panSem.
Import QFr QbE QvL Qs5 QcW Qax Qj8 Qd6 QdN Qnx Qaq QZ QY QbD QaC Qac.
Import QEw Qcu.
Import lemmas.
Import QT QN QU Qlk Qng QQ QBk QyT Qa0 Qa1 Qm1 Qmh QgB.
Import asm.
Import QD6 Qli Qhx QtE QqZ Qrz Qvi QbV.
Import QvQ QcG QrL QrO QgF QaF QaO QdG.
Import QaT Qat Qfn Qaj QaC.
Import QaI Qa6.
Import Qhz.
Import Qmy.

Import QhG.
Import QY QZ QgP Qax QgO QgS QaM QfG.
Import alignment.


Import QlY Qcn.
Import QwC QjA QlA QbH Qne.
Import Qc2.

Import QIf QI3 QdN Qt8 QjJ QaK QeP.
Import QED QNX Qvw Q3e QMN Qmt QjL QiW Qbf Qfs.
Import QqX Qg1 Qea Qcs Qel QdV QbC QaB Qba Qmd Qyn.
Import QLb.
Import QNF QtP QsD Qnz Q3V Ql7.
Import QIP Qbo Qnu QZm.
Import Q5N QK6 Q5p QQa QLR Qwf QMU Q5w Qvg Qug Qm2.
Import QgK QRE.
Import QpV QPC Q5x Qf2 QZy.

Import QEv.
Import Qna Qai.
Import QaF QaO QT QN Qqj Qg0 Qaj Qa1.
Import QU QQ QY QhG Qc0 Qaq QbD Qq2 QuC.
Import Qkf Qhf QaI QaC Qa6 Qa0 QaM.
Import Qo3 Qrr QmZ QaT Qau Qfn QrD.
Import Qlm Qr2 Qb7 Qcc QuK Qk1 QbA Qa5 Qbs Qat Qez Qcv Qem QlU Qao.
Import Qti.
Import Qu7 Qvv QvI Qaf Qab Qaa Qax QbE QdT Qft Qak QZ Qg8 Qjo QbL Qqe QG QbS QJ.
Import Qu8 Qtn.
Import Qt1 Qw6 Qwd Qvr Qad Qca.
Import QaW QcY Qqw Qkq Qcu Qbi Qbg QqE Qvl Qv6 Qeg Qf8 Qc6 Qi7 Qv1 Qah ProtectedGlobal Qar QaX Qef Qb0.
Import Qyo QgV Qt3 Qy5 Qhb.
Import Qzy QfC.
Import QmQ Qzq Qks.
Import QrT.
Import Qac Qag.
Import Qzr QmY Qjp.
Import Qur Qp7 QmM QaL Qbu Qqr.
Import Qxn Qb5 Qre Qxd Qan Qbt.
Import QwA QEC.
Import QJl QGY.
Import QIc Qic.
Import QXc.

Import QJp.
Import Quz Qct.
Import QgR QMV Qb4.
Import QiE.
Import QkG QxJ Qi0.
Import finite_map alist.
Import QN QT QJ Qaf QU.
Import QpL.
Import QaM.
Import QbR.
Import Ql7 QcX.
Import QDA QcB.
Import QDv QG.
Import QlS Qru QEr.
Import QjK Qan QlA.
Import QiQ Qbn QEj QaB QY.
Import Qda Qaq QEM Qao.
Import QrH Qhb Qag QbS.
Import QQ QyZ QGI QbL.
Import Qc2.
Import QlY QcY Qbo QbH Qne.
Import Qxm Qsg.
Import Qj4 QKI QjA QwC.
Import QeX Qbc Qaa QbM Qbf QoB.
Import QmT Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qo0 QG Qax QS9 Qxl QE5 QzH QKQ.
Import QGQ QwY Qb3 QEJ QtO QWx QJw.
Import QHX QrV Qr3 QHY.
Import QuY QAX.
Import QXD QRY QSn QzD Qpc.
Import QYH Qyj.
Import QZw Q0h QJA QPy Qao.
Import QgF QZC Q0I QOz QIO.
Import QbM Qbf QpO QrM QY QdG QbB QfG.
Import Qtz.
Import QiW QbD.
Import QeQ Qoc QMc QKR.
Import Qdm Qf4 Qxo QIj QtU.
Import Qx8 QmT Q0i.
Import QeS QhB.
Import QNj.
Import QFI.
Import Qan Qaf Qcx Qiy QnX Q8v Qh8 Qd3 QnS ProtectedGlobal Ql4 Qd6 QiJ Qsr QsG Qay.
Import Qbo Qaa QaP QOd QhL QiC QcM Q1A.
Import Qae Qat QN QU.
Import QeU QkU QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkn Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Import Qg7 Qau Qez.
Import Qda Qgb Qj6.
Import alist.
Import panProps.
Import QiY QlD Qkp QeR QdQ.
Import QkV.
Import Ql5 Qmv.
Import Qgt Qig Qd0 Qci QjD Qag Qjh.

Import Qer QlZ QlT Qld.
Import Qk5 Qmj Qmi QmW Qml.
Import Qmr.
Import QlO Qmn QhJ.
Import QmI.
Import Ql8 ProtectedGlobal Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlW QaL QjY Qmq.
Import Qny QlE Qnm QnD.
Import QnE QnH QmL QkM.
Import Qbc Qap Qie QbU Qit Qkr QcH Qak Qav.
Import QbR Qjl Qjs.
Import QhL Qan QcB Qcx.
Import Qe9 QnX Qiy QlS Qtt QlA Qih QbP QnS Qah.
Import Qob Qsd Qsr QiJ QaP QgY.
Import QbM.
Import Qs0 Qsl QbN.
Import QtG Quh QuP.
Import QgS Qbn Qda.
Import Qn7.
Import QlF QaM QcY.
Import QkI Qhz QoE Qfn QhX.
Import Qvx Qe5 QxS.
Import MessageFields QgP.
Import QF2 Qi4.
Import Qzo QqD.


Import QOL.
Import Qaf.
Import Qay Qbm.
Import QFL QaV.
Import QGe QG Qc4 Qb1 Qbr.
Import QJL.
Import Qd3 QaS.
Import QOl Qck.
Import QGE QT Qat QU QZ Qau Qaq QaB QN QQ Qdj QaC QaI.
Import QaF QaO QhC QaT QaD QY Qty QeB QPR QPX QEI Qc0.
Import QiG QbO Qgy Qpy QgT.
Import QjU Q8P QSe QiC.
Import QHa Qcs.
Import Qe6 Qac.
Import Qc5 QLm Qa0.
Import Qbf QmT.
Import QJ Qaa QbQ Qba.
Import QAS.
Import Qai QaY Qax.
Import QFI QXL Qdy QeE QiO.
Import QB7.
Import QkG QLn.
Import QLv QGa QEm QsJ QrG.
Import QMh QJi Qct.
Import QuL QCm QAb.
Import QKv QkY QbE QdT.
Import QIA QFF Qjw Qm2 QEx.
Import Q9b QE1 QH4 Qxv QMV QyC Qwi QNj.

Import Q9V Qmk Qss.
Import Qcu Q2l Q2m Qae Qad Qel.
Import QG7 Qql Q2z.
Import QJ3 Qaj QNI Qt4 Q5M Q5v.
Import Qsx.
Import QaQ QeI Qhl QpZ Qbk Qlj QaU.
Import QiE QxP QpI Q9m QJS QiN Qnl Qi0 QhB Qip Ql3 QcW Qq8 Qij Qdo QiZ.
Import Qk4.
Import QDW QD1 QDn QE7 Qm9 QcX Qa8 QET Qa6 Qj7.
Import Qa1 QhS QPY QSc QSy.
Import Q87 QLd Quq.

Import BBPc QwH Quq QpI QiE.
Import QOR Qxv Qdy QeE.

Import QPp QaaE Qql.
Import BBJump Qabi QxP.
Import BBSwap Qabz.
Import QP1 QabX Qwi Qsx.
Import QQc QacX.
Import QQd BBPc.
Import QNk Qacy Qro.

Import QIL QacY QacZ Qac0 QQb QuL QyC QCm QdT QLp.
Open Scope N_scope.
Local Opaque evaluate.

 
Definition copy_range_check(mem:repair_memory)(ev:word 64):bool:=
(w2n(load_table mem ev 32)mod 32=?0) && (w2n(load_table mem ev 64)<=?200000000).
Definition copy_ready {F}(s:state 64 F):=forall ev,active_child s ev ->copy_range_check(memory s)ev=true.

Lemma copy_cells {F}(s:state 64 F) ev:placed_frame_buffer s ev ->guest_arenas s ->copy_range_check(memory s)ev=true ->
gas_cell s ev 32=Word(load_table(memory s)ev 32) /\gas_cell s ev 64=Word(load_table(memory s)ev 64) /\
w2n(load_table(memory s)ev 64)<=200000000 /\w2n(load_table(memory s)ev 32)mod 32=0 /\w2n(load_table(memory s)ev 32)<=scratchEnd.
Proof.
intros Buf(hp & fp' & sp & (Hp & Fp' & Sp) & (_ & _ & _ & FS & SE & _))C.
unfold placed_frame_buffer in Buf;cbv zeta in Buf;destruct Buf as(fp & Fp & Lo & Len & Fit).
unfold copy_range_check in C;apply andb_true_iff in C as(A & G);apply N.eqb_eq in A;apply N.leb_le in G.
rewrite Fp in Fp';injection Fp' as <-.
split;[apply load_cell_word|split;[apply load_cell_word|split;[exact G|split;[exact A|lia]]]].
Qed.

 
Definition bb_disp_res3 {F}(start:state 64 F) lower:=
forall head x y j,reached QG.entry_call start driver head ->Qb4.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->~(w2n op=32 /\keccak_ready(dec_clock x)) ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached QG.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
(forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->
guest_arenas(dec_clock x) ->banked_buffer_head start y.
Definition bb_residuals13 {F}(start:state 64 F) lower:=bb_clean_res start lower /\bb_disp_res3 start lower.

Theorem residuals12_of_13 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
bb_residuals13 start lower ->bb_residuals12 start lower.
Proof.
intros D start U P(Clean & Disp);split;[exact Clean|].
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Pc Site Body Ey Fetch P2 Arena.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qak.declaration_domain guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Rlo:forall ev rec,executing_stack_state a ev rec ->scratchStart<=w2n rec).
{ intros ev rec L;pose proof L as((V & Cu & _) & _ & (e & c & E & C & _ & Low & _)).
pose proof(eq_trans(eq_sym E)V)as Q;injection Q as ->.
pose proof(eq_trans(eq_sym C)Cu)as Q;injection Q as ->;exact Low. }
assert(Lift:(forall ev rec,executing_stack_state a ev rec ->placed_frame_buffer a ev ->frame_record ev ->w2n rec+104<=w2n ev ->
bank_words a u ev rec /\placed_frame_buffer u ev) ->banked_buffer_head start y)by exact(disp_observed_lift start x y u pc Bx Run Ey P2).
assert(Prep:forall wide,(copy_ready(dec_clock x)) ->eval a frame_opcode_fetch=Some(ValWord(n2w(memory_store_byte wide)))->prepared_store_for wide(dec_clock x)).
{ intros wide Ready Fs;split;[exists pc;split;[exact Pc|exact Fs]|].
intros ev Act;pose proof Bx as(ev0 & rec0 & _ & _ & _ & L0 & _ & _ & _ & _ & Buf0 & _).
pose proof(eq_trans(eq_sym Act)(proj1(proj1 L0)))as Q;injection Q as ->.
pose proof(Ready ev0 Act)as C;unfold copy_range_check in C;apply andb_true_iff in C as(A & G);apply N.eqb_eq in A;apply N.leb_le in G.
split;[exact Buf0|apply funded_store_range;[exists(load_table(memory(dec_clock x))ev0 32);split;[apply load_cell_word|exact A]|exact G]]. }
destruct AS as(((AML & Pb) & Pw) & Sh).
destruct(classic(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)))as[(Mem & Ready)|NCp].
- unfold w2w in Fetch.
destruct Mem as[E|[E|[E|[E|[E|[E|[]]]]]]];rewrite <-E in Fetch.
+ apply Lift;intros ev rec L Buf Fr Gap;destruct(copy_cells a ev Buf Arena(Ready ev(proj1(proj1 L))))as(Lc & Gc & Gc2 & Alc & Rfc).
exact(copy_dispatch_banks input ctxt s0 k a u true ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+ apply Lift;intros ev rec L Buf Fr Gap;destruct(copy_cells a ev Buf Arena(Ready ev(proj1(proj1 L))))as(Lc & Gc & Gc2 & Alc & Rfc).
exact(copy_dispatch_banks input ctxt s0 k a u false ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+ apply Lift;intros ev rec L Buf Fr Gap;destruct(copy_cells a ev Buf Arena(Ready ev(proj1(proj1 L))))as(Lc & Gc & Gc2 & Alc & Rfc).
exact(rdc_dispatch_banks input ctxt s0 k a u ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+ apply Lift;intros ev rec L Buf Fr Gap;destruct(copy_cells a ev Buf Arena(Ready ev(proj1(proj1 L))))as(Lc & Gc & Gc2 & Alc & Rfc).
exact(mcopy_dispatch_banks input ctxt s0 k a u ev rec _ _ D Site Fetch Ma Fr Gap(Rlo ev rec L)L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+ exfalso;destruct Pw as[Cl|NPw];[exact(NC Cl)|exact(NPw(Prep true Ready Fetch))].
+ exfalso;destruct Pb as[Cl|NPb];[exact(NC Cl)|exact(NPb(Prep false Ready Fetch))].
- destruct(classic(w2n op=32 /\keccak_ready(dec_clock x)))as[(E & Rd)|NK].
+ unfold w2w in Fetch;rewrite E in Fetch.
apply Lift;intros ev rec L Buf Fr Gap.
exact(keccak_dispatch_banks input ctxt s0 k a u ev rec D Site Fetch Ma Fr Gap(Rlo ev rec L)L Buf Arena Rd Body).
+ exact(Disp head x y j At Past On Run Next Cut Bx W pc u op(conj(conj(conj AML Pb)Pw)Sh)NC N1 N2 NCp NK Pc Site Body Ey Fetch P2 Arena).
Qed.

 
End BBCopy.

Module Q8G.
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
Import QN Qaq Qc6 QpV Qct Qcu.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import QaH Qasr Qf8 QY Qwj QkA QbE QbK Qad Qaw Qar Q2i.
Lemma joint_to_reads {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
joint_live bs pl rows n bo arr tx log builder msg fence first s ->beacon_reads s bs tx msg.
Proof.
intros(((_ & Cache & Idx) & _) & (child & rec & a & b & _ & _ & _ & _ & (hp & old & fresh & warm & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & W & Group & _) & (bound & R) & L) & _).
destruct(rollback_warm_members s hp bound child msg old fresh warm a b _ W Group R L)as(-> & Ta & Tb).
inversion W as[|rw q tl rest Bind Rest];subst;inversion Rest as[|rw1 q1 tl1 rest1 BindB Last];subst.
split;[exact Cache|split;[exact Idx|split;intros h P;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-]].
- exists a;exact(conj(proj2(proj1 Bind))Ta).
- exists b;exact(conj(proj2(proj1 BindB))Tb).
Qed.

Lemma reads_to_joint {F}(s:state 64 F)child rec bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
message_warm_order s msg ->beacon_reads s bs tx msg ->
frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
startup_stack s child rec ->placed_frame_buffer s child ->child_message_links s child msg ->
joint_live bs pl rows n bo arr tx log builder msg fence first s.
Proof.
intros Tables Order (Cache & Idx & Aa & Ak) Fr Low Gap St Buf Links.
pose proof Tables as(hp & old & fresh & warm & H & _ & Limit & Bt & Tf & Fm & _ & _ & _ & _ & _ & _ & W & Group & _).
pose proof Order as(OL & OR).
split;[split;[exact(conj Tables(conj Cache Idx))|unfold ordered_message_handles;split;lia]|].
split;[|exists child,rec;exact(conj Fr(conj Gap(conj St Buf)))].
unfold message_access_rows in W;inversion W as[|rw a tail siblings Bind Rest];subst.
inversion Rest as[|rq b nil items BindB Last];subst;inversion Last;subst.
destruct Bind as((_ & WordA) & Wa & _);change(gas_cell s msg 152=Word(table_address a))in WordA.
destruct BindB as((_ & WordB) & Wb & _);change(gas_cell s msg 160=Word(table_address b))in WordB.
assert(InA:List.In a((old++fresh)++[a;b]))by(apply in_or_app;right;now left).
assert(InB:List.In b((old++fresh)++[a;b]))by(apply in_or_app;right;right;now left).
pose proof(proj1(proj1 Group a InA))as RA;pose proof(proj1(proj1 Group b InB))as RB.
destruct(Aa hp H)as(a' & Sa & Ta);destruct(Ak hp H)as(b' & Sb & Tb).
assert(a'=a)by(apply(reusable_address_unique s hp hp a' a(proj1 Ta)RA);congruence).
assert(b'=b)by(apply(reusable_address_unique s hp hp b' b(proj1 Tb)RB);congruence).
subst a' b'.
assert(A:load_table(memory s)msg 152=table_address a)by(change(theWord(gas_cell s msg 152)=table_address a);now rewrite WordA).
assert(B:load_table(memory s)msg 160=table_address b)by(change(theWord(gas_cell s msg 160)=table_address b);now rewrite WordB).
rewrite A,B in OR.
assert(Floor:w2n hp<=w2n child)by(change(w2n hp<=scratchStart)in Limit;destruct Fr as(L & _);lia).
exists child,rec,a,b;split;[exact Fr|split;[exact Low|split;[exact Gap|split;[exact St|split;[exact Tables|split;[|exact Links]]]]]].
exists hp;split;[rewrite(proj1 Links);symmetry;exact A|split;[rewrite(proj2 Links);symmetry;exact B|]].
exact(conj Wa(conj Wb(conj Ta(conj Tb(conj(proj2 Group a b InA InB ltac:(intro E;rewrite E in OR;lia))
(conj(older_instance_apart_child s hp a child RA Floor)(older_instance_apart_child s hp b child RB Floor))))))).
Qed.
End Q8G.

Module QbQh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaS QJ Qaa QbM Qbf QaF QaO QbB.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qab Qbf.
Import Parameters.
Import SourceSemantics.
Import QMK Qak QeE Qb4.
Import QbO.
Import QQ.
Local Opaque evaluate guest_table dispatcher guestAst.
Import QbM.
Import QgR BBPc QPp QQd Qsx Qwi Qabi QaaE Qabz QOR QabX QH4 Qav Qai Qdy.
 
Theorem local_buffer_step input ctxt s0 k lower head x y j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start driver head ->Qb4.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
(after_short_cases(dec_clock x)y j ->banked_buffer_head start y) ->
banked_buffer_head start y.
Proof.
intros D start U P At Past On Run Next Cut Bx W Short.
apply(bb_dispatch_step5 input ctxt s0 k lower head x y j D U P At Past On Run Cut Bx W);[|exact Short].
intros pc u op a Pc Site Body Ey Fetch NAS NB La.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(otherb_cases(dec_clock x)y j pc op Pc Fetch NAS NB)as[E|[Jm|[Ar|[Mf|[Pb|[Pw|Sf]]]]]].
- unfold w2w in Fetch;destruct E as[Eq|Eq];rewrite Eq in Fetch.
+ exact(extended_swap_keeps_buffer false a u Ma Fetch Body La).
+ exact(extended_swap_keeps_buffer true a u Ma Fetch Body La).
- unfold w2w in Fetch;destruct Jm as[Eq|Eq];rewrite Eq in Fetch.
+ exact(jump_keeps_buffer false a u Ma Fetch Body La).
+ exact(jump_keeps_buffer true a u Ma Fetch Body La).
- destruct Ar as(pc' & b & Pc' & Fb & Member);rewrite Pc in Pc';injection Pc' as <-.
exact(arithmetic_family_keeps_buffer input ctxt s0 k a u b D Site Fb Member Ma Body La).
- destruct Mf as(pc' & Pc' & F81);rewrite Pc in Pc';injection Pc' as <-.
pose proof(Qaa.reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
pose proof(consumer_arenas start x frame_loop lower M(declaration_base guestAst _ s0 D)U P eq_refl Visit ltac:(lia))as Arena.
exact(mload_keeps_buffer a u Ma Arena F81 Body La).
- exact(store_family input ctxt s0 k lower false D U P head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Pb La).
- exact(store_family input ctxt s0 k lower true D U P head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Pw La).
- destruct Sf as(pc' & b & Pc' & Fb & (ev' & Act & Cell));rewrite Pc in Pc';injection Pc' as <-.
assert(Sa:short_stack_at a b)by(exists ev';exact(conj Act Cell)).
exact(short_keeps_buffer a u b Ma Sa Fb Body La).
Qed.

Lemma short_is_lookup_residual {F}(s t:state 64 F) j:
after_short_cases s t j ->after_tload_cases s t j.
Proof.
intros(((([Clean|([Clean|(pc & b & Pc & Fetch & Bad & N86 & N87)] & No)] & _) & _) & _) & _);
try(now left).
right;exists pc,b;split;[exact Pc|split;[exact Fetch|]].
assert(Nin:~List.In(w2n b)buffer_or_arithmetic_bytes).
{ intro I;apply No;exists pc,b;auto. }
unfold buffer_or_arithmetic_bytes,arith_bytes in *;cbn[List.In]in Nin|-*;intuition congruence.
Qed.
End QbQh.

Module QamV.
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
Import QN.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QpG Qar Qad.
Import QyY Qq6 QagI QoH QC6 QaH.
 
Lemma registry_subset (prior all:list table_instance):
exists selected,forall r,List.In r selected <->List.In r all /\registered_storage_table prior(table_address r).
Proof.
induction all as[|a rest (xs & Spec)].
- exists [];cbn;tauto.
- destruct(classic(registered_storage_table prior(table_address a)))as[A|A].
+ exists(a::xs);intro r;cbn;rewrite Spec;split;[intros[<-|H];tauto|tauto].
+ exists xs;intro r;rewrite Spec;cbn;split;[tauto|intros([<-|H] & J);tauto].
Qed.

Definition packet_live {F}(x s:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:=
exists prior,rollback_live_p s bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior /\
pointer_floor lo prior /\
forall hp r,heap_ptr_at s hp ->reusable_instance_ready s hp r ->registered_storage_table prior(table_address r) ->
apart_from(packet_allocations x parent)r.

Lemma packet_live_rows {F}(x s:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:
packet_live x s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->
exists L,floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L /\
forall r,List.In r L ->apart_from(packet_allocations x parent)r.
Proof.
intros(prior & (rn & all & N & Cap & Dir & T & Rt & O & Ext & Cv) & Floor & Apart).
destruct(registry_subset prior all)as(L & Spec).
exists L;split.
- exists prior;split;[|exact Floor].
exists rn;refine(conj N(conj Cap(conj Dir(conj T(conj Rt(conj O(conj _ _))))))).
+ intros hp old fresh warm Lay;destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
split.
* refine(group_sub s hp _ _ _ _ Gr);intros r J;apply in_app_or in J;apply in_or_app.
destruct J as[J|J];[left;exact(proj1(proj1(Spec r)J))|now right].
* intros r q J;exact(Ne r q(proj1(proj1(Spec r)J))).
+ intros p R;destruct(Cv p R)as(q & J & Eq);exists q;split;[apply Spec;now rewrite Eq|exact Eq].
- intros r J;apply Spec in J as(J & Reg).
destruct Rt as(hp & old & fresh & warm & Lay).
pose proof(proj1(Ext hp old fresh warm Lay))as Gr.
exact(Apart hp r (proj1 Lay)(proj1(proj1 Gr r(in_or_app _ _ _(or_introl J))))Reg).
Qed.
End QamV.

Module Qb2p.
Import QcxB.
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
Import QN.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QpG Qar Qad.
Import QyY Qq6 QagI QoH QC6 QaH.
Import QamV Qam.
Definition packet_conflict {F}(s:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:=
exists prior hp r b len c k,
rollback_live_p s bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior /\
pointer_floor lo prior /\heap_ptr_at s hp /\reusable_instance_ready s hp r /\
registered_storage_table prior(table_address r) /\storage_reference s log address (table_address r) /\
packet_allocations s parent b len /\
instance_segments r c k /\w2n b<w2n c+k /\w2n c<w2n b+len.

Lemma packet_live_or_conflict {F}(s:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:
floored_live s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->
packet_live s s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo \/
packet_conflict s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros(prior & Live & Floor).
destruct(classic(packet_conflict s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo))as[Bad|Safe];[now right|left].
destruct(prune_storage s bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior Live)as(xs & Trim & Spec).
exists xs;split;[exact Trim|split].
{ intros p Hp;exact(Floor p(proj1(proj1(Spec p)Hp))). }
intros hp r Hp Ready Reg b len c k Packet Row.
unfold segment_apart;destruct(N.lt_ge_cases(w2n b)(w2n c+k));[|right;lia].
destruct(N.lt_ge_cases(w2n c)(w2n b+len));[|left;lia].
apply Spec in Reg as(Reg0 & Ref).
exfalso;apply Safe;exists prior,hp,r,b,len,c,k.
refine(conj Live(conj Floor(conj Hp(conj Ready(conj Reg0(conj Ref(conj Packet(conj Row _))))))));split;lia.
Qed.
End Qb2p.

Module QbjO.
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

Import QaH QbK.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QiL QaE Qos.
Import QaeL Qq6 QaQ Qbe QaGg.
Import QalS QoH QamV QyY QaFG QKL Qg1 QQ Qaw QagI.
Import QN Qac.
Local Opaque evaluate guest_table.
Lemma packet_journal {F}(x:state 64 F)parent bs pl rows n bo arr tx log address builder msg fence first lo b len:
packet_live x x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
packet_allocations x parent b len ->journal_separated x tx log b len.
Proof.
intros(prior & Rm & Fl & Clear) Old.
intros count i top q Name Lt Slot P R No d m S.
destruct Rm as(rn & inners & N & _ & (_ & outer & _ & _ & _ & Id & (_ & (_ & SlotO) & _) & _) & Hist & _).
rewrite Name in N;injection N as <-.
destruct(Hist i Lt)as(t & key & val & Sl & _ & _ & Known);rewrite Slot in Sl;injection Sl as <-.
destruct Known as[(off & Io & _ & Word)|[Eq|RegQ]].
- exfalso;apply No;exists off;split;[cbn in Io|-*;tauto|exact Word].
- exfalso;apply No;exists 32;split;[cbn;auto|congruence].
- exact(Clear top q P R RegQ b len d m Old S).
Qed.

Lemma packet_replay {F}(x ep en:state 64 F)parent bs pl rows n bo arr tx log address builder msg fence first lo:
mapped x ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->
message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
evaluate(epilogue_call,x)=(None,ep) ->state_frame en=state_frame ep ->group_pass x en log ->
(forall b len,packet_allocations en parent b len ->packet_allocations x parent b len /\
exists owns,runtime_tables_owning x bs tx msg fence first owns /\owns b len) ->
packet_live x x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
packet_live en en parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo.
Proof.
intros M Tx Ord Low Regs Before After Run Frame Pass Back (prior & Rm & Fl & Clear).
exists prior;split.
- apply(rollback_live_p_frame ep en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame).
destruct(epilogue_exit x ep(proj1 M)Run)as[Fr|(e & w & sw & Fe & _ & _ & W & _ & Fw)].
+ exact(rollback_live_p_frame x ep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Rm).
+ apply(rollback_live_p_frame w ep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fw).
destruct(rollback_live_p_frame x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fe Rm)as(rn & L & N & Cap & D & T & R & O & E & Cv).
assert(Me:mapped e)by(split;[rewrite<-(proj1 M);exact(f_equal(@code 64 F)Fe)|rewrite<-(proj2 M);exact(f_equal(@memaddrs 64 F)Fe)]).
exact(restore_head_live_p e w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
Me Tx Ord Low Cap N D T Regs Before After R O E Cv W).
- split;[exact Fl|].
intros hp r Hp Ready Reg b len c k Alloc Seg.
destruct(Back b len Alloc)as(Old & owns & Rt & O).
pose proof Rt as(h & os & fs & ws & Ph & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds b len O)as(Lo & Size & Fit).
assert(Sep:journal_separated x tx log b len).
{ apply(packet_journal x parent bs pl rows n bo arr tx log address builder msg fence first lo b len);[|exact Old].
exists prior;auto. }
pose proof(tracked_from_live x bs pl rows n bo arr tx log address builder msg fence first prior owns b len
(registered_storage_table prior) Rm Rt O Sep (fun _ T=>T) (fun top q P R Q d m S=>Clear top q P R Q b len d m Old S))as G.
assert(FitAll:forall u,heap_ptr_at x u ->w2n b+len<=w2n u).
{ intros u Hu;unfold heap_ptr_at in Ph,Hu;rewrite Ph in Hu;injection Hu as <-;exact Fit. }
exact(tracked_apart en log b len _ hp r (proj1(Pass b len _ Lo Size FitAll G)) Hp Ready Reg c k Seg).
Qed.
End QbjO.

Module Q6V.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qdv QT QU QY QI6 QlY Qckn QpR Qd6 QQ QbA Qaa Qan Qa9 Q27 Qaq QN Qaj Qc0 QdR Qci Qf3 QqX Qab Qls.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation body_finish:=(function_body guestFn_finish_child).

Lemma reached_output_locals {F}(en caller:state 64 F) popped off size:
FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord popped) ->
gas_cell en popped 72=panSem.Word off ->gas_cell en popped 80=panSem.Word size ->
lreach body_finish en cleanup_copy caller ->
has_word caller(strlit "out_start")off /\has_word caller(strlit "out_size")size.
Proof.
intros Current Off Size At;cbn[function_body guestFn_finish_child body]in At.
Ltac next_output_binding At v Read :=
let Path:=fresh "Path" in destruct(lreach_dec _ _ _ _ _ _ _ At)as[(Path & _)|(v & Read & Path)];
[discriminate Path|clear At;rename Path into At].
next_output_binding At rec ReadRec.
change(FLOOKUP(globals en)(strlit "cur_cont")=Some rec)in ReadRec;rewrite Current in ReadRec;injection ReadRec as <-.
do 7 (let v:=fresh "field" in let H:=fresh "read" in next_output_binding At v H;clear H).
next_output_binding At offset ReadOffset.
lazymatch type of ReadOffset with eval ?st _=Some _=>
assert(R:has_word st(strlit "rec")popped)by(unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);
pose proof(record_value st popped 72 off offset R Off ReadOffset)as ->;clear R end.
next_output_binding At count ReadSize.
lazymatch type of ReadSize with eval ?st _=Some _=>
assert(R:has_word st(strlit "rec")popped)by(unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);
pose proof(record_value st popped 80 size count R Size ReadSize)as ->;clear R end.
lazymatch type of At with lreach ?tail ?st _ _=>
split;unfold has_word;
[rewrite(lreach_lkeep(strlit "out_start")tail st _ _ eq_refl At)
|rewrite(lreach_lkeep(strlit "out_size")tail st _ _ eq_refl At)];
cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity end.
Qed.

Theorem reached_parent_output_window {F}(en caller:state 64 F) popped off size parent rec:
mapped caller ->frame_record parent ->
FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord popped) ->
gas_cell en popped 72=panSem.Word off ->gas_cell en popped 80=panSem.Word size ->
lreach body_finish en cleanup_copy caller ->
(size=n2w 0 \/(run_comp parent rec caller /\scratch_order(w2n rec)(globals caller) /\
forall len,gas_cell caller parent 32=panSem.Word len ->w2n off+w2n size<=w2n len)) ->
output_window caller rec.
Proof.
intros M Parent Current Off Size At Fit.
destruct(reached_output_locals en caller popped off size Current Off Size At)as(O & Z).
exists size;split;[exact Z|];destruct Fit as[Zero|(Comp & Order & Req)];[now left|right].
destruct Comp as((mem & len & cap & fp & Mem & Len & Cap & Fp & Upper & Used & _) & _ & Ev & _).
destruct Order as(fp' & sp & Fp' & _ & Ceiling & Floor);rewrite Fp in Fp';injection Fp' as <-.
specialize(Req len Len);exists mem,off;split;[|split;[exact O|]].
- exact(frame_slot_read caller parent 24 mem Ev(scalar_frame_access caller parent 24 M Parent ltac:(lia) eq_refl)Mem).
- pose proof(w2n_lt fp)as Word;rewrite wadd by lia;lia.
Qed.

Theorem finish_bulk_at_parent {F}(en caller:state 64 F) q f args popped off size rec:
mapped en ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord popped) ->
gas_cell en popped 72=panSem.Word off ->gas_cell en popped 80=panSem.Word size ->
(forall s,lreach body_finish en cleanup_copy s ->
size=n2w 0 \/exists parent,frame_record parent /\run_comp parent rec s /\scratch_order(w2n rec)(globals s) /\
forall len,gas_cell s parent 32=panSem.Word len ->w2n off+w2n size<=w2n len) ->
lreach body_finish en q caller ->calls_here q f args ->bulk_f f=true ->bulk_below caller f args rec.
Proof.
intros M Current Off Size Windows At Here Bulk;destruct(bulk_cases f Bulk)as[->| ->].
{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ At Here)as I;vm_compute in I;exact I. }
destruct(finish_to_cleanup _ _ _ _ At Here)as(s & Scope & Copy).
apply(cleanup_bulk s caller q _ args rec(lreach_code _ _ _ _ (proj1 M)Scope));try assumption.
destruct(Windows s Scope)as[Zero|(parent & Record & Rest)].
- destruct(reached_output_locals en s popped off size Current Off Size Scope)as(_ & Z).
exists size;split;[exact Z|now left].
- exact(reached_parent_output_window en s popped off size parent rec(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Scope))
Record Current Off Size Scope(or_intror Rest)).
Qed.
End Q6V.

Module QRe.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QI6 QJQ QlY QqX QU Qmy QaK QZ Qaq QbA QY Qa9 Q6V QJ QQ QT QN Qan Qaa Qab QbE QdT Qc0 Qnz QsD Qah ProtectedGlobal Qcn.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem saved_finish_copy_above {F}(en u:state 64 F) q args rec parent:
mapped en ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->
memory en rec=panSem.Word parent ->frame_record parent ->
let base:=load_table(memory en)parent 24 in
let off:=load_table(memory en)rec 72 in
let size:=load_table(memory en)rec 80 in
(0<w2n size ->scratchStart<=w2n base /\ w2n base+w2n off<dimword 64) ->
(forall ds arm s len,lreach(function_body guestFn_finish_child)en finish_dispatch ds ->
memory ds=memory en ->active_child ds parent ->
(arm=failed_message_arm \/ arm=returned_message_arm) ->evaluate(arm,ds)=(None,s) ->
lreach(function_body guestFn_finish_child)en cleanup_copy s ->
eval s(child_gas_load 128)=Some(ValWord len) ->0<w2n len ->0<w2n size ->
gas_cell s parent 24=gas_cell ds parent 24) ->
lreach(function_body guestFn_finish_child)en q u ->calls_here q(strlit "memcpy")args ->
finish_copy_above u args.
Proof.
intros M Cur Parent Fr base off size Fits Keep Site Here d src n Av.
destruct(finish_copy_arm_parent en u q args Site Here)
as(ds & arm & s & Dispatch & Mem & Active & Which & Run & Scope & Copy).
assert(Word:gas_cell en rec 0=panSem.Word parent)by(unfold gas_cell;rewrite(proj1 WORD_ADD_0);exact Parent).
pose proof(Active rec parent Cur Word)as Ev.
destruct(reached_output_locals en s rec off size Cur (load_cell_word _ _ _) (load_cell_word _ _ _) Scope)as(Off & Size).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Scope))as Ms.
destruct(cleanup_memcpy_operands s u q args size (proj1 Ms) Size Copy Here d src n Av)as(len & Len & Min & Pos & Dst).
assert(Sz:0<w2n size)by lia;assert(Ln:0<w2n len)by lia.
pose proof(Keep ds arm s len Dispatch Mem Ev Which Run Scope Len Ln Sz)as Same.
assert(Es:active_child s parent).
{ assert(K:keeps_key(strlit "ev") leaves_active arm=true)by(destruct Which as[->| ->];vm_compute;reflexivity).
unfold active_child;rewrite(run_keeps_key _ _ (proj1 active_writer_table)(arm,ds)
(lreach_code _ _ _ _ (proj1 M)Dispatch) K None s Run);exact Ev. }
assert(Cell:gas_cell s parent 24=panSem.Word base).
{ rewrite Same;unfold gas_cell;rewrite Mem;apply(load_cell_word en parent 24). }
pose proof(frame_slot_read s parent 24 base Es(scalar_frame_access s parent 24 Ms Fr ltac:(lia) eq_refl) Cell)as Base.
rewrite(Dst base off Base Off);destruct(Fits Sz)as(Low & Fit).
rewrite <-(n2w_w2n off) at 1;rewrite(frame_slot_offset base (w2n off) Fit);lia.
Qed.

Import QaG QDD Qct.
Lemma suspended_copy_address {F}(en:state 64 F) parent rec:
holds(suspended_output parent rec)(memory en) ->placed_frame_buffer en parent ->
0<w2n(load_table(memory en)rec 80) ->
scratchStart<=w2n(load_table(memory en)parent 24) /\
w2n(load_table(memory en)parent 24)+w2n(load_table(memory en)rec 72)<dimword 64.
Proof.
intros(_ & _ & Requested)(fp & Fp & Low & Len & Limit) Pos;split;[exact Low|].
destruct Requested as[Z|Fit];[rewrite Z in Pos;change(0<0)in Pos;lia|pose proof(w2n_lt fp);lia].
Qed.
End QRe.

Module QcPM.
Import QAc.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QI6 Qa9 QzM QlY QjA QY QN QT Ql7 QU.
Open Scope N_scope.
Import QMC.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import QcY QIf Qac Qq0.
Lemma message_dispatch_switch {F}(e ds:state 64 F) rec parent previous kind msg:
FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->frame_link e rec parent previous kind msg ->kind<>n2w 2 ->
lreach(function_body guestFn_finish_child)e finish_dispatch ds ->
state_frame ds=state_frame(switch_parent e parent previous).
Proof.
intros Cur (Par & Prev & Tag & _) Other R.
pose proof(Qa9.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
s1 P R Create. s1 P R SetEv. s1 P R SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(_ & ->)|[Rl|(wz & _ & _ & Rr)]];
[|exfalso;refine(no_reach _ _ _ _ _ Rl);vm_compute;reflexivity|exfalso;refine(no_reach _ _ _ _ _ Rr);vm_compute;reflexivity].
change(FLOOKUP(globals e)(strlit "cur_cont")=Some v)in Ev;rewrite Cur in Ev;injection Ev as <-.
lazymatch type of Ev2 with eval ?sn _=Some ?a =>
assert(T:a=ValWord kind)by(apply(record_value sn rec 16 kind a);[unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Tag|exact Ev2]) end.
assert(P0:gas_cell e rec 0=panSem.Word parent)by(unfold gas_cell;rewrite (proj1 WORD_ADD_0);exact Par).
lazymatch type of Ev1 with eval ?sn _=Some ?a =>
assert(Tp:a=ValWord parent)by(apply(record_value sn rec 0 parent a);[unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact P0|exact Ev1]) end.
subst v1 v2.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>
set(entry:=sn)in *;
assert(W:has_word entry(strlit "kind")kind /\has_word entry(strlit "parent")parent /\has_word entry(strlit "rec")rec)
by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity);
destruct W as(K & Pp & Re);
assert(NK:~has_word entry(strlit "kind")(n2w 2))by(unfold has_word in K|-*;rewrite K;intro Eq;apply Other;now injection Eq);
pose proof(noncreation_finish_skip entry mid NK Create)as Eq;subst mid end.
rewrite evaluate_eqn in SetEv;cbn[evaluate_body eval]in SetEv;rewrite Pp in SetEv;
destruct(is_valid_value _ _ _ _)in SetEv;[injection SetEv as <-|discriminate].
rewrite evaluate_eqn in SetRec;cbn[evaluate_body]in SetRec.
lazymatch type of SetRec with context[eval ?st ?expr]=>destruct(eval st expr)as[val|]eqn:Read in SetRec end;[|discriminate].
pose proof(record_value _ rec 8 previous val Re Prev Read)as ->.
destruct(is_valid_value _ _ _ _)in SetRec;[injection SetRec as <-|discriminate].
reflexivity.
Qed.
End QcPM.

Module QcxO.
Import QAc.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QI6 Qa9 QzM QlY QjA QY QN QT Ql7 QU.
Open Scope N_scope.
Import QMC.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma dispatch_kind_value {F}(e ds:state 64 F) rec kind:
FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->gas_cell e rec 16=panSem.Word kind ->
lreach(function_body guestFn_finish_child)e finish_dispatch ds ->
FLOOKUP(locals ds)(strlit "kind")=Some(ValWord kind).
Proof.
intros Cur Tag R.
pose proof(Qa9.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
s1 P R Create. s1 P R SetEv. s1 P R SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(_ & ->)|[Rl|(wz & _ & _ & Rr)]];
[|exfalso;refine(no_reach _ _ _ _ _ Rl);vm_compute;reflexivity|exfalso;refine(no_reach _ _ _ _ _ Rr);vm_compute;reflexivity].
destruct(global_assign_view _ _ _ _ SetRec)as(_ & Lrec);destruct(global_assign_view _ _ _ _ SetEv)as(_ & Lev).
rewrite Lrec,Lev,(frame_slot_sound(strlit "kind") creation_finish_prefix eq_refl _ _ None Create Logic.I).
change(FLOOKUP(globals e)(strlit "cur_cont")=Some v)in Ev;rewrite Cur in Ev;injection Ev as <-.
lazymatch type of Ev2 with eval ?sn _=Some ?a =>
assert(T:a=ValWord kind)by(apply(record_value sn rec 16 kind a);[unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Tag|exact Ev2]) end.
cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact(f_equal (@Some _) T).
Qed.
Lemma no_creation_dispatch {F}(e:state 64 F)rec kind:
FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->gas_cell e rec 16=panSem.Word kind ->kind<>n2w 2 ->
~(exists ds w,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true).
Proof.
intros Cur Tag Other(ds & w & R & Test & B).
cbn[eval]in Test;rewrite(dispatch_kind_value e ds rec kind Cur Tag R)in Test.
assert(Z:asm.word_cmp asm.Equal kind(n2w 2)=false)by(cbn[asm.word_cmp];unfold bool_decide;destruct(decide _);congruence || reflexivity).
change(Some(ValWord(if asm.word_cmp asm.Equal kind(n2w 2)then n2w 1 else n2w 0))=Some(ValWord w))in Test.
rewrite Z in Test;injection Test as <-;discriminate B.
Qed.
End QcxO.

Module QTZ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QI6 Qy8 QLq QMC Qa9 QxB QdR QzM Qdv QlY QjA Qnz QsD Qnu QtP Qwf QY Qmy Qaq QaK Qan QdN QdV QQ Qcu QbL Qad QN QT QJ Ql7 QU Qab Qaa Qci QbE QgK Qac Qag QcM Qah Qau QkK QnW QnR.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Definition creation_arm:=match finish_dispatch with Seq(If _ c _)_=>c|_=>panLang.Skip end.
Definition creation_returned:=match creation_arm with Dec _ _ _(If _ _ b)=>b|_=>panLang.Skip end.
Definition creation_set_retdata:=match creation_returned with Seq _(Seq r _)=>r|_=>panLang.Skip end.


Example creation_set_retdata_shape:creation_set_retdata=panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)].
Proof. reflexivity. Qed.

Definition creation_push_prefix {F}(x u:state 64 F):=
(exists a b c,evaluate(rollback_child_call,x)=(None,a) /\evaluate(child_merge_call,a)=(None,b) /\
evaluate(refund_if_charged,b)=(None,c) /\evaluate(message_set_retdata,c)=(None,u)) \/
(exists a y args body ls rt val z,evaluate(incorporate_success_call,x)=(None,a) /\evaluate(creation_set_retdata,a)=(None,y) /\
QJ.entry_call y(strlit "address_to_u256")args body ls rt /\
evaluate(body,set_locals ls(dec_clock y))=(Some(panSem.Return val),z) /\u=set_var(strlit "av")val(set_locals(locals y)z)).

Lemma finish_push_creation {F}(e u:state 64 F) q args:
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "stack_push")args ->
(exists ds w,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->
exists sn mid ds v,lreach(function_body guestFn_finish_child)e creation_finish_prefix sn /\state_frame sn=state_frame e /\
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(creation_finish_prefix,sn)=(None,mid) /\
lreach(function_body guestFn_finish_child)e finish_dispatch ds /\memory ds=memory mid /\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals mid)k) /\
creation_push_prefix(set_var(strlit "empty")v ds)u.
Proof.
intros R Here(ds0 & w0z & D0 & T0 & C0).
pose proof(Qa9.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pcr.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[Rl|(wz & _ & _ & Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> & _)|(gwz & Test & Pb & Rb)];[notsite Here|].
lazymatch type of P with lreach _ _ _ ?d=>pose proof(dispatch_unique e ds0 d D0 P)as Same0;subst ds0 end.
rewrite Test in T0;injection T0 as <-;rewrite C0 in Rb,Pb.
destruct(global_assign_view _ _ _ _ SetRec)as(Mrec & Lrec).
destruct(global_assign_view _ _ _ _ SetEv)as(Mev & Lev).
destruct(global_assign_keys _ _ _ _ SetRec)as(_ & Krec).
destruct(global_assign_keys _ _ _ _ SetEv)as(_ & Kev).
pose proof(frame_slot_sound(strlit "parent") creation_finish_prefix eq_refl _ _ None Create Logic.I)as Kp.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>
lazymatch type of P with lreach _ _ _ ?d=>
assert(Front:lreach(function_body guestFn_finish_child)e creation_finish_prefix sn /\state_frame sn=state_frame e /\
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(creation_finish_prefix,sn)=(None,mid) /\
lreach(function_body guestFn_finish_child)e finish_dispatch d /\memory d=memory mid /\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell e rec 0=panSem.Word parent ->FLOOKUP(globals d)(strlit "ev")=Some(ValWord parent)) /\
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals d)k=FLOOKUP(globals mid)k));
[|destruct Front as(F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8);
adv Pb Rb Here;
lazymatch type of Pb with lreach _ _ _(set_var _ ?vv d)=>exists sn,mid,d,vv end;
refine(conj F1(conj F2(conj F3(conj F4(conj F5(conj F6(conj F7(conj F8 _))))))))]
end end.
{ split;[exact Pcr|split;[reflexivity|split;[|split;[exact Create|split;[exact P|split;[now rewrite Mrec,Mev|split]]]]]].
- cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));
change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
- intros rec parent Cur Word.
refine(switch_sets_parent _ _ _ _ parent _ SetEv SetRec).
unfold has_word;rewrite Kp;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(switched_parent_binding e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1);reflexivity. }
destruct(tif _ _ _ _ _ _ _ _ Pb Rb)as[(-> & _)|(aw & ATest & Pa & Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed;unfold creation_push_prefix.
- left.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> & _)|[Rx|(b & Eb & Pa2 & Ra2)]];[notsite Here|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa2 Ra2)as[(-> & _)|[Rx|(c & Ec & Pa3 & Ra3)]];[notsite Here|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa3 Ra3)as[(-> & _)|[Rx|(x & Ex & Pa4 & Ra4)]];[notsite Here|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(call_leaf _ _ _ _ _ _ Ra4 Logic.I)as(_ & ->).
exists a,b,c;split;[exact Ea|split;[exact Eb|split;[exact Ec|exact Ex]]].
- right.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> & _)|[Rx|(y & Ey & Pa2 & Ra2)]];[notsite Here|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tdec _ _ _ _ _ _ _ _ _ _ Pa2 Ra2)as[(-> & _)|(body & ls & rt & val & z & En & Run & _ & Pa3 & Ra3)];[notsite Here|].
destruct(call_leaf _ _ _ _ _ _ Ra3 Logic.I)as(_ & ->).
exists a,y;eexists;exists body,ls,rt,val,z;split;[exact Ea|split;[exact Ey|split;[exact En|split;[exact Run|reflexivity]]]].
Qed.

Import Ql0 Qcc QbV.
 
Definition address_env:=fold_left read_grant(map strlit["bswap64";"u256_from_be";"address_to_u256"])no_reads.
Lemma address_env_sound {F}:@read_env F address_env.
Proof. exact(fold_property read_grant(@read_env F)(@read_grant_sound F)_ _ no_reads_sound). Qed.
Lemma address_call_data {F}(y z:state 64 F) args body ls rt val:code y=guest_table ->
QJ.entry_call y(strlit "address_to_u256")args body ls rt ->
evaluate(body,set_locals ls(dec_clock y))=(Some(panSem.Return val),z) ->memory z=memory y /\globals z=globals y.
Proof.
intros C(vs & _ & Look & _) Run;rewrite C in Look.
assert(A:address_env(strlit "address_to_u256")=true)by(vm_compute;reflexivity).
pose proof(address_env_sound _ A vs body ls rt Look(set_locals ls(dec_clock y)) z _ C Run)as D.
exact(conj(f_equal fst D)(f_equal snd D)).
Qed.

 
Lemma creation_retdata_words {F}(a y:state 64 F)(parent ew:word 64):
code a=guest_table ->active_child a parent ->frame_record parent ->FLOOKUP(globals a)(strlit "evm_empty")=Some(ValWord ew) ->
evaluate(creation_set_retdata,a)=(None,y) ->parent_words a y parent /\keys_kept a y.
Proof.
intros C Ev Fr Emp E.
assert(K:keys_kept a y).
{ intros k I;refine(run_keeps_key k pre_allow _(creation_set_retdata,a) C _ None y E).
- exact(proj1(forallb_forall _ _)(proj1 prefix_closed) k I).
- revert k I;apply(forallb_forall(fun k=>keeps_key k pre_allow creation_set_retdata));vm_compute;reflexivity. }
split;[|exact K].
rewrite creation_set_retdata_shape in E.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & z & Args & Look & Run & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals a)(strlit "empty"))as[ve|]in Args;try discriminate Args.
injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
intros w Hw;change(memory z w=memory a w).
lazymatch type of Run with evaluate(_,?en)=_=>exact(set_retdata_zero_hkeep en z parent ew rv C Ev eq_refl Emp Fr Run w Hw) end.
Qed.

 
Definition cr_names:=Eval vm_compute in call_closure 5000 [] (Qdb.callees creation_finish_prefix).
Definition cr_allow f:=existsb(fun g=>bool_decide(g=f))cr_names.
Lemma creation_empty_kept {F}(sn mid:state 64 F) r:code sn=guest_table ->evaluate(creation_finish_prefix,sn)=(r,mid) ->
FLOOKUP(globals mid)(strlit "evm_empty")=FLOOKUP(globals sn)(strlit "evm_empty").
Proof.
intros C E;refine(run_keeps_key _ cr_allow _(creation_finish_prefix,sn) C _ r mid E);vm_compute;reflexivity.
Qed.

 





 





Theorem creation_push_writable_room {F}(e u:state 64 F) q args(rec parent prev ew:word 64):
mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->gas_cell e rec 0=panSem.Word parent ->
frame_record parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall sn mid,lreach(function_body guestFn_finish_child)e creation_finish_prefix sn ->state_frame sn=state_frame e ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
placed_stack mid parent /\return_room mid parent prev /\exists hp,heap_ptr_at mid hp /\w2n hp<=scratchStart) ->
(forall ds v a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->
evaluate(rollback_child_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall ds v a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->
evaluate(incorporate_success_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "stack_push")args ->
(exists ds w,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->
active_child u parent /\placed_stack u parent /\writable_stack u parent.
Proof.
intros M Cur Word Fr Low Gap Emp Creation Roll Merge Site Here Kind.
destruct(finish_push_creation e u q args Site Here Kind)as(sn & mid & ds & v & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & Prefix).
destruct(Creation sn mid F1 F2 F3 F4)as(Pmid & Room & hp & Hp & Hpl).
set(x:=set_var(strlit "empty")v ds)in *.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ F5))as Ms.
assert(Mx:mapped x)by exact(conj(proj1 Ms)(proj2 Ms)).
assert(Evx:active_child x parent)by exact(F7 rec parent Cur Word).
assert(Kx:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals x)k=FLOOKUP(globals mid)k)by exact F8.
assert(Memx:memory x=memory mid)by exact F6.
assert(Px:placed_stack x parent)
by(apply(placed_stack_frame mid x parent Memx);[apply Kx|apply Kx|exact Pmid];intro X;vm_compute in X;discriminate X).
assert(Roomx:return_room x parent prev)by exact(room_memory mid x parent prev Memx Room).
assert(Csn:code sn=guest_table)by(change(code(state_frame sn)=guest_table);rewrite F2;exact(proj1 M)).
assert(Empx:FLOOKUP(globals x)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite Kx by(intro X;vm_compute in X;discriminate X).
rewrite(creation_empty_kept sn mid None Csn F4);change(FLOOKUP(globals(state_frame sn))(strlit "evm_empty")=Some(ValWord ew));rewrite F2;exact Emp. }
assert(Hpx:heap_ptr_at x hp)by(unfold heap_ptr_at;rewrite Kx;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a & b & c & Ea & Eb & Ec & Ex)|(a & y & cargs & body & ls & rt & val & z & Ea & Ey & En & Run & ->)].
- assert(Acc:evaluate(failed_accounting,a)=(None,c)).
{ unfold failed_accounting;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
destruct(failed_push_entry_room x a c u parent prev hp ew Mx Evx Fr Roomx Hpx Hpl Low Gap Empx Ea(Roll ds v a F5 Ea) Acc Ex)as(W & K).
destruct(push_entry_writable x u parent Px W K)as(Pu & Wu).
exact(conj(kept_active _ _ _ K Evx)(conj Pu Wu)).
- pose proof(Merge ds v a F5 Ea)as Pa.
pose proof(pre_keys incorporate_success_call _ _ _(proj1 Mx) ltac:(cbn;tauto) Ea)as Ka.
pose proof(mapped_preserved _ _ _ _ Ea Mx)as Ma.
destruct(creation_retdata_words a y parent ew(proj1 Ma)(kept_active _ _ _ Ka Evx) Fr(kept_empty _ _ _ Ka Empx) Ey)as(Wy & Ky).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Ey)(proj1 Ma))as Cy.
destruct(address_call_data y z cargs body ls rt val Cy En Run)as(Mz & Gz).
set(w:=set_var(strlit "av")val(set_locals(locals y)z)).
assert(W:parent_words x w parent).
{ intros a0 H0;change(memory z a0=memory x a0);rewrite Mz;exact(words_trans _ _ _ _(words_of_fields _ _ _ Pa) Wy a0 H0). }
assert(K:keys_kept x w).
{ intros k I;change(FLOOKUP(globals z)k=FLOOKUP(globals x)k);rewrite Gz;exact(keys_trans _ _ _ Ka Ky k I). }
destruct(push_entry_writable x w parent Px W K)as(Pu & Wu).
exact(conj(kept_active _ _ _ K Evx)(conj Pu Wu)).
Qed.

Theorem finish_push_writable_room {F}(e u:state 64 F) q args(rec parent prev hp ew:word 64):
mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->gas_cell e rec 0=panSem.Word parent ->
frame_record parent ->placed_stack e parent ->
return_room e parent prev ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
heap_ptr_at e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->memory ds=memory e ->
evaluate(rollback_child_call,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->memory ds=memory e ->
evaluate(incorporate_success_call,ds)=(None,a) ->parent_fields ds a parent /\exists hp',heap_ptr_at a hp' /\w2n hp'<=scratchStart) ->
(forall sn mid,lreach(function_body guestFn_finish_child)e creation_finish_prefix sn ->state_frame sn=state_frame e ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
placed_stack mid parent /\return_room mid parent prev /\exists hp,heap_ptr_at mid hp /\w2n hp<=scratchStart) ->
(forall ds v a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->
evaluate(rollback_child_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall ds v a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->
evaluate(incorporate_success_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "stack_push")args ->
active_child u parent /\placed_stack u parent /\writable_stack u parent.
Proof.
intros M Cur Word Fr Placed Room Low Gap Hp Hpl Emp Roll Merge Creation CRoll CMerge Site Here.
destruct(message_push_writable_room e u q args rec parent prev hp ew M Cur Word Fr Placed Room Low Gap Hp Hpl Emp Roll Merge Site Here)
as[Kind|Done];[|exact Done].
exact(creation_push_writable_room e u q args rec parent prev ew M Cur Word Fr Low Gap Emp Creation CRoll CMerge Site Here Kind).
Qed.
End QTZ.

Module Q6B.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QI6 QKB Qa9 QxB QdR QzM Qdv QlY QjA QqX Qnz QsD Qnu Qwf QY Qmy Qaq QaK Qan QdN QdV QQ Qcu QbL Qad QN QT QJ Ql7 QU Qab Qaa Qci QbE QgK.
Import QMC Qa0 Qy8 QAc Qac.

Import QLq QTZ QtP.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Definition message_retdata_prefix {F}(e ds:state 64 F)(q:prog 64)(u:state 64 F):=
(exists a b c,evaluate(rollback_child_call,ds)=(None,a) /\evaluate(child_merge_call,a)=(None,b) /\
evaluate(refund_if_charged,b)=(None,c) /\u=c /\q=message_set_retdata) \/
(exists a,evaluate(incorporate_success_call,ds)=(None,a) /\lreach(function_body guestFn_finish_child)e cleanup_result a /\u=a /\q=message_set_retdata).

Lemma finish_retdata_message_reach {F}(e u:state 64 F) q args:
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "set_retdata")args ->
(exists ds w,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/
exists ds,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\memory ds=memory e /\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) /\
message_retdata_prefix e ds q u.
Proof.
intros R Here.
pose proof(Qa9.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[Rl|(wz & _ & _ & Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> & _)|(gwz & Test & Pb & Rb)];[notsite Here|].
destruct(negb(bool_decide(gwz=n2w 0)))eqn:Message.
{ left;lazymatch type of P with lreach _ _ _ ?ds=>exists ds,gwz;split;[exact P|split;[exact Test|exact Message]]end. }
right.
destruct(tseq _ _ _ _ _ _ _ Pb Rb)as[(-> & _)|[Rl2|(w3z & Arm & P3 & R3)]];[notsite Here| |].
2:{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ R3 Here)as I;vm_compute in I;exact I. }
destruct(global_assign_view _ _ _ _ SetRec)as(Mrec & Lrec).
destruct(global_assign_view _ _ _ _ SetEv)as(Mev & Lev).
pose proof(frame_slot_sound(strlit "kind") creation_finish_prefix eq_refl _ _ None Create Logic.I)as K.
cbn[eval]in Test;rewrite Lrec,Lev,K in Test.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>
pose proof(skipped_creation_identity sn mid gwz Test Message Create)as Same end.
destruct(global_assign_keys _ _ _ _ SetRec)as(_ & Krec).
destruct(global_assign_keys _ _ _ _ SetEv)as(_ & Kev).
lazymatch type of P with lreach _ _ _ ?ds=>exists ds end.
split;[exact P|split;[now rewrite Mrec,Mev,Same|split;[|split]]].
- intros rec parent Cur Word;rewrite Same in SetEv.
refine(switch_sets_parent _ _ _ _ parent _ SetEv SetRec).
unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(switched_parent_binding e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1),Same;reflexivity.
- pose proof(lrs _ _ _ _ _ _ Pb(l_seql _ _ _))as Pi2.
destruct(tif _ _ _ _ _ _ _ _ Pi2 Rl2)as[(-> & _)|(aw & ATest & Pa & Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed;unfold message_retdata_prefix.
+ left.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> & _)|[Rx|(b & Eb & Pa2 & Ra2)]];[notsite Here|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa2 Ra2)as[(-> & _)|[Rx|(c & Ec & Pa3 & Ra3)]];[notsite Here|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa3 Ra3)as[(-> & _)|[Rx|(x & Ex & Pa4 & Ra4)]];[notsite Here| |exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Ra4 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq & ->).
exists a,b,c;split;[exact Ea|split;[exact Eb|split;[exact Ec|split;[reflexivity|rewrite Eq;reflexivity]]]].
+ right.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> & _)|[Rx|(x & Ex & Pa2 & Ra2)]];[notsite Here| |exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Ra2 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq & ->).
exists a;split;[exact Ea|split;[exact Pa1|split;[reflexivity|rewrite Eq;reflexivity]]].
Qed.

 
Definition creation_retdata_prefix {F}(x:state 64 F)(q:prog 64)(u:state 64 F):=
(exists a b c,evaluate(rollback_child_call,x)=(None,a) /\evaluate(child_merge_call,a)=(None,b) /\
evaluate(refund_if_charged,b)=(None,c) /\u=c /\q=message_set_retdata) \/
(exists a,evaluate(incorporate_success_call,x)=(None,a) /\u=a /\q=creation_set_retdata).

Lemma finish_retdata_creation {F}(e u:state 64 F) q args:
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "set_retdata")args ->
(exists ds w,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->
exists sn mid ds v,lreach(function_body guestFn_finish_child)e creation_finish_prefix sn /\state_frame sn=state_frame e /\
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(creation_finish_prefix,sn)=(None,mid) /\
lreach(function_body guestFn_finish_child)e finish_dispatch ds /\memory ds=memory mid /\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals mid)k) /\
creation_retdata_prefix(set_var(strlit "empty")v ds)q u.
Proof.
intros R Here(ds0 & w0z & D0 & T0 & C0).
pose proof(Qa9.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pcr.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[Rl|(wz & _ & _ & Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> & _)|(gwz & Test & Pb & Rb)];[notsite Here|].
lazymatch type of P with lreach _ _ _ ?d=>pose proof(dispatch_unique e ds0 d D0 P)as Same0;subst ds0 end.
rewrite Test in T0;injection T0 as <-;rewrite C0 in Rb,Pb.
destruct(global_assign_view _ _ _ _ SetRec)as(Mrec & Lrec).
destruct(global_assign_view _ _ _ _ SetEv)as(Mev & Lev).
destruct(global_assign_keys _ _ _ _ SetRec)as(_ & Krec).
destruct(global_assign_keys _ _ _ _ SetEv)as(_ & Kev).
pose proof(frame_slot_sound(strlit "parent") creation_finish_prefix eq_refl _ _ None Create Logic.I)as Kp.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>
lazymatch type of P with lreach _ _ _ ?d=>
assert(Front:lreach(function_body guestFn_finish_child)e creation_finish_prefix sn /\state_frame sn=state_frame e /\
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(creation_finish_prefix,sn)=(None,mid) /\
lreach(function_body guestFn_finish_child)e finish_dispatch d /\memory d=memory mid /\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell e rec 0=panSem.Word parent ->FLOOKUP(globals d)(strlit "ev")=Some(ValWord parent)) /\
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals d)k=FLOOKUP(globals mid)k));
[|destruct Front as(F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8);
adv Pb Rb Here;
lazymatch type of Pb with lreach _ _ _(set_var _ ?vv d)=>exists sn,mid,d,vv end;
refine(conj F1(conj F2(conj F3(conj F4(conj F5(conj F6(conj F7(conj F8 _))))))))]
end end.
{ split;[exact Pcr|split;[reflexivity|split;[|split;[exact Create|split;[exact P|split;[now rewrite Mrec,Mev|split]]]]]].
- cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));
change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
- intros rec parent Cur Word.
refine(switch_sets_parent _ _ _ _ parent _ SetEv SetRec).
unfold has_word;rewrite Kp;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(switched_parent_binding e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1);reflexivity. }
destruct(tif _ _ _ _ _ _ _ _ Pb Rb)as[(-> & _)|(aw & ATest & Pa & Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed;unfold creation_retdata_prefix.
- left.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> & _)|[Rx|(b & Eb & Pa2 & Ra2)]];[notsite Here|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa2 Ra2)as[(-> & _)|[Rx|(c & Ec & Pa3 & Ra3)]];[notsite Here|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa3 Ra3)as[(-> & _)|[Rx|(x & Ex & Pa4 & Ra4)]];[notsite Here| |exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Ra4 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq & ->).
exists a,b,c;split;[exact Ea|split;[exact Eb|split;[exact Ec|split;[reflexivity|rewrite Eq;reflexivity]]]].
- right.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> & _)|[Rx|(y & Ey & Pa2 & Ra2)]];[notsite Here| |exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Ra2 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq & ->).
exists a;split;[exact Ea|split;[reflexivity|rewrite Eq;reflexivity]].
Qed.
End Q6B.

Module QckE.
Import QRe QMC QJQ.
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
Import QN Qaq QQ QaG Qc6 QpV Qmd Qct QpX Qr0 Qas Q43 QY QT Q2B QIf QcY QED Qhl Qip QMP Qcu Qlj QeP Qby.
Import QcPM QcxO QAc Qa9 QLq Qy8 QdN QaK Qan Qnu Qf8 Qab QU Qwj QdV.
Import Qad QlY Qnz Q6B Qwf Q5Q QLR Qpz Qa4 Qb1Q QJ.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Theorem beacon_message_push {F}(head s:state 64 F) child rec parent previous kind message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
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
(forall q t args,lreach(function_body guestFn_finish_child)s q t ->calls_here q(strlit "memcpy")args ->
finish_copy_above t args) /\
(forall q t args,lreach(function_body guestFn_finish_child)s q t ->calls_here q(strlit "stack_push")args ->
active_child t parent /\placed_stack t parent /\writable_stack t parent) /\
(forall q t args body ls rt r z,lreach(function_body guestFn_finish_child)s q t ->calls_here q(strlit "set_retdata")args ->
QJ.entry_call t(strlit "set_retdata")args body ls rt ->evaluate(body,set_locals ls(dec_clock t))=(r,z) ->
finish_or_error r ->handled_child_return(set_locals ls(dec_clock t))body r).
Proof.
intros builder G M Gs Joint Stack Link Kind Above Saved Fr Low Gap Parent Buf SO Pl Bo C Pk Logs Floor.
pose proof Stack as(Ev & Cur & (ew & Empty) & PS).
pose proof Link as(Par & _ & Tag & _).
assert(Word:gas_cell s rec 0=panSem.Word parent)by(unfold gas_cell;rewrite (proj1 WORD_ADD_0);exact Par).
assert(Placed:placed_stack s parent).
{ destruct PS as(b & sp & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & S & T & H & I & J).
destruct Saved as(b' & sp' & cap' & A & B & D & E & F1 & F2 & F3).
exists b',sp',cap',fp,top;repeat split;try tauto;lia. }
assert(Room:return_room s parent previous)by(left;exact(proj1 SO)).
destruct(proj1(proj1 Gs))as(hp & _ & _ & _ & Hp & _ & Limit & _).
change(w2n hp<=scratchStart)in Limit.
assert(R:frame_record child /\rollback_ready s child).
{ destruct Joint as(_ & (ev & rc & a & b & Fc & _ & _ & (V & _) & (h & old & fresh & warm & Ptr & _ & Hi & _ & _ & _ & _ & _ & _ & _ & _ & _ & W & Group & _) & (bound & Rows) & L) & _).
unfold active_child in V,Ev;rewrite Ev in V;injection V as <-.
destruct(rollback_warm_members s h bound child msg old fresh warm a b _ W Group Rows L)as(_ & TA & TB).
split;[exact Fc|right;exists h,a,b;split;[unfold child_access_rows in *;tauto|change(w2n h<=scratchStart)in Hi;exact(N.le_trans _ _ _ Hi(proj1 Fc))]]. }
pose proof(dispatch_roll_frame s child parent M Ev(proj1 R)Fr ltac:(lia)(proj2 R))as Roll.
assert(Merge:forall ds a,lreach(function_body guestFn_finish_child)s finish_dispatch ds ->memory ds=memory s ->
active_child ds parent ->(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals s)k) ->
evaluate(incorporate_success_call,ds)=(None,a) ->parent_fields ds a parent /\exists hp',heap_ptr_at a hp' /\w2n hp'<=scratchStart).
{ intros u v Ds Mem Act Keys0 Run.
pose proof(message_dispatch_switch s u rec parent previous kind message Cur Link Kind Ds)as Frame.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal (@memaddrs _ _) Frame).
assert(Ch:has_word u(strlit "child")child)by(unfold has_word;rewrite(dispatch_child s u Ds);exact Ev).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Ds))as Mu.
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
destruct(beacon_success_merge head u v child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Above Ch Iu Pl Bo Gu Sites Run)as(Gv & _ & Fields).
destruct(proj1(proj1 Gv))as(h & _ & _ & _ & Ptr & _ & Hi & _).
split;[exact Fields|exists h;exact(conj Ptr Hi)].
}
split.
{ intros q t args Reach Here.
refine(saved_finish_copy_above s t q args rec parent M Cur Par Fr (suspended_copy_address s parent rec SO Buf) _ Reach Here).
intros ds arm u len D Mem Evd Which Run Scope Size Pos RoomSize.
exact(saved_keep_keys s rec parent previous hp ew M Cur Word Fr Placed Room Low Gap Hp Limit Empty Roll Merge
ds arm u len parent rec D Mem Evd Which Run Scope Size Pos Cur RoomSize). }
split.
- intros q t args Reach Here.
refine(match message_push_writable_keys s t q args rec parent previous hp ew M Cur Word Fr Placed Room Low Gap Hp Limit Empty Roll Merge Reach Here with
|or_introl Bad=>False_rect _ (no_creation_dispatch s rec kind Cur Tag Kind Bad)
|or_intror Good=>Good end).
- intros q t args body ls rt r z Reach Here Enter Run Flow.
destruct(finish_retdata_message_reach s t q args Reach Here)as[Bad|(ds & Ds & Mem & Act & Keys & Prefix)].
{ exact(False_rect _ (no_creation_dispatch s rec kind Cur Tag Kind Bad)). }
pose proof(Act rec parent Cur Word)as Ed.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Ds))as Md.
assert(Keep:active_child t parent /\parent_fields ds t parent).
{ destruct Prefix as[(a & b & c & Ea & Eb & Ec & -> & _)|(a & Ea & _ & -> & _)].
- assert(Acc:evaluate(failed_accounting,a)=(None,c)).
{ unfold failed_accounting;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
pose proof(mapped_preserved _ _ _ _ Ea Md)as Ma.
pose proof(pre_keys rollback_child_call _ _ _ (proj1 Md) ltac:(cbn;tauto) Ea)as Ka.
pose proof(pre_keys failed_accounting _ _ _ (proj1 Ma) ltac:(cbn;tauto) Acc)as Kc.
pose proof(kept_active _ _ _ Ka Ed)as Ae.
exact(conj(kept_active _ _ _ Kc Ae)(fields_trans _ _ _ _ (Roll ds a Ds Mem Ed Keys Ea)
(accounting_parent_fields a c parent None(proj1 Ma) Ae Fr Acc))).
- exact(conj(kept_active _ _ _ (pre_keys incorporate_success_call _ _ _(proj1 Md)ltac:(cbn;tauto) Ea) Ed)
(proj1(Merge ds a Ds Mem Ed Keys Ea))). }
destruct Keep as(Et & Ft).
assert(Zero:gas_cell t parent 216=panSem.Word(n2w 0)).
{ rewrite(Ft 216 ltac:(cbn;tauto));unfold gas_cell;rewrite Mem;exact(proj1 SO). }
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Reach))as Mt.
destruct(retdata_entry t args body ls rt(proj1 Mt)Enter)as(p & nv & _ & -> & Ln).
set(en:=set_locals ls(dec_clock t))in *.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 4)(function_body guestFn_set_retdata)ltac:(vm_compute;reflexivity)en z _(proj1 Mt)Run). }
destruct(N.eq_dec(w2n nv)0)as[Z|NZ].
+ assert(nv=n2w 0)by(rewrite <-(n2w_w2n nv),Z;reflexivity);subst nv.
eapply clear_retdata_case;[exact Et|exact Fr|exact Ln].
+ eapply grow_retdata_case with(ev:=parent)(len:=nv)(cap:=n2w 0);[exact Et|exact Fr|exact Ln| |change(0<w2n nv);lia].
exact(retdata_parent_read en parent 216 _ Mt Fr Et ltac:(cbn;tauto) Zero).
Qed.
End QckE.

Module QZe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qaq QZ QbL QY Qeq Qc7 QoP QaK Qco QaS QJ Qaf Qaa QhT QbM Qbf QdL QaF QaO QbB Qca QbA Qlu QBb Qac QaA Qau Qao QU.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qaw.
Import Qk4 QaU Qhp Qea Qaq QZ Qab Qmk Qc5 Qbf QiO QaB QDJ Qag QbO QdV.
Import Parameters.
Import QC8 Qg1 Qrk Qmt Qaa QjL Qu4 Qa0 QpT Qec QF8 QDI QsI Qaj.
Import QZV Qok Qah.
Import Qem QaT Qc2 Qa4 QAS QKb.
Import QdB Qhi QaQ Qbk Qad Qae QaY.
Import QRL QJm Qb5 QbH Qkx QkK QdO QGD QW4 Q1U QIq Qqo Qab Qan Qbt QbC QqV Qbg.
Import QcwB Q21 Qo3 QaaX Qa8e QNH Qqy Qg9 Qbn QeM QbL Qf2 QeK.
Import alignment.

Section Retdata.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@registered_heap F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).

Local Abbreviation step:=(registered_frame_step bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).


Theorem registered_growing_retdata(call z:state 64 F) ev len cap rv:
mapped call ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->active_child call ev ->frame_record ev ->
has_word call(strlit "n")len ->eval call(gas_load(strlit "ev")216)=Some(ValWord cap) ->
w2n cap<w2n len ->evaluate(function_body guestFn_set_retdata,call)=(Some(panSem.Return rv),z) ->
reg call ->exists dst,gas_cell z ev 144=Word dst /\gas_cell z ev 216=Word len /\
return_area bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns z dst(w2n len) /\
reg z /\(forall a,watch a ->memory z a=memory call a).
Proof.
intros M Owned Room Before Ev Fr Arg Cap Grow Run Reg.
assert(Away:forall a,w2n a+8<=scratchStart ->forall i,List.In i [144;152;216] ->a<>(ev+n2w i)%w).
{ intros a Low i In;apply(scratch_frame_slot_disjoint ev i a Fr);[destruct In as[<-|[<-|[<-|[]]]]|];lia. }
pose proof(proj1 Reg)as(hp & os & fs & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(returned_retdata_body_length call z len rv M Arg Run)as Len.
assert(Small:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Len;change(dimword 64)with 18446744073709551616;lia).
pose proof Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi.
destruct(fresh_retdata_body call z ev hp len cap rv (proj1 M) Ev Ptr Max Lo ltac:(change(dimword 64)with 18446744073709551616;lia) Arg Cap Grow Small Run)
as(Keys & Bounds & Destination & Used & Capacity & W).
set(top:=grown_retdata_heap hp len)in *.
assert(Keep:forall a,w2n a+8<=w2n hp ->memory z a=memory call a).
{ intros a Low;apply W;[now left|apply Away;change(w2n hp<=scratchStart)in Max;lia]. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Frame:table_heap_frame call z hp top).
{ constructor;[exact Ptr|unfold heap_ptr_at;rewrite Keys,FLOOKUP_UPDATE;reflexivity|
unfold top,grown_retdata_heap,heap_next;apply aligned_align|lia|now rewrite Keys,FLOOKUP_UPDATE|
now rewrite Keys,FLOOKUP_UPDATE|exact Dom|exact Byte|exact Keep]. }
exists hp;split;[exact Destination|split;[exact Capacity|split]].
- refine(fresh_registered_return_area call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top (w2n len)
M Reg Owned Frame ltac:(lia) _ _);now rewrite Keys,FLOOKUP_UPDATE.
- split;[refine(registered_table_heap_frame call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top M Reg Owned Room Frame _ _);now rewrite Keys,FLOOKUP_UPDATE|].
intros a A;apply Keep;pose proof(Fits _ _ Owned);pose proof(Before a A);lia.
Qed.

Definition registered_return_buffer(call:state 64 F) ev:=
gas_cell call ev 216=Word(n2w 0) \/exists dst cap,gas_cell call ev 144=Word dst /\gas_cell call ev 216=Word cap /\
return_area bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns call dst(w2n cap).

Lemma registered_buffer_read(call:state 64 F) ev (len cap:word 64):
mapped call ->active_child call ev ->frame_record ev ->registered_return_buffer call ev ->
eval call(gas_load(strlit "ev")216)=Some(ValWord cap) ->len<>n2w 0 ->w2n len<=w2n cap ->
exists dst,eval call(gas_load(strlit "ev")144)=Some(ValWord dst) /\
return_area bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns call dst(w2n cap).
Proof.
clear watch;intros M Ev Fr [Zero|(dst & saved & D & C & A)] Read NZ Fits.
- rewrite(QLR.retdata_parent_read call ev 216 _ M Fr Ev ltac:(cbn;auto) Zero)in Read.
injection Read as <-;change(w2n len<=0)in Fits;exfalso;apply NZ;rewrite <-(n2w_w2n len);f_equal;lia.
- rewrite(QLR.retdata_parent_read call ev 216 _ M Fr Ev ltac:(cbn;auto) C)in Read.
injection Read as <-;exists dst;split;[exact(QLR.retdata_parent_read call ev 144 _ M Fr Ev ltac:(cbn;auto) D)|exact A].
Qed.




Theorem registered_finish_retdata(x z:state 64 F) args body ls rt r ev:
mapped x ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->active_child x ev ->frame_record ev ->empty_word x ->
QJ.entry_call x(strlit "set_retdata")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
(forall len cap,has_word call(strlit "n")len ->eval call(gas_load(strlit "ev")216)=Some(ValWord cap) ->
len<>n2w 0 ->w2n len<=w2n cap ->exists dst,eval call(gas_load(strlit "ev")144)=Some(ValWord dst) /\
return_area bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns call dst(w2n cap)) ->
evaluate(body,call)=(r,z) ->finish_or_error r ->step call z.
Proof.
intros M Owned Room Before Ev Fr (empty & Empty) Enter call Reuse Run Flow.
pose proof(ep_entry_body x _ args body ls rt (proj1 M) Enter)as B.
assert(Decl:ep_bodyof(strlit "set_retdata")=function_body guestFn_set_retdata)by(vm_compute;reflexivity).
rewrite Decl in B;subst body.
destruct(Qqy.entry_sok x _ args _ ls rt (proj1 M) Enter (strlit "n") One ltac:(vm_compute;reflexivity))as(val & N & Shape).
destruct(shaped_one val Shape)as(len & ->).
destruct(quiet_call_finishes_as_return x z (strlit "set_retdata") args (function_body guestFn_set_retdata) ls rt r (proj1 M) ltac:(vm_compute;reflexivity) Enter Run Flow)as(rv & ->).
assert(Arg:has_word call(strlit "n")len)by exact N.
assert(Away:forall a,w2n a+8<=scratchStart ->forall i,List.In i [144;152;216] ->a<>(ev+n2w i)%w).
{ intros a Low i In;apply(scratch_frame_slot_disjoint ev i a Fr);[destruct In as[<-|[<-|[<-|[]]]]|];lia. }
destruct(decide(len=n2w 0))as[->|Nonzero].
- destruct(clear_return_footprint call z ev empty rv Arg Ev Empty Run)as(G & W).
refine(scratch_registered_step _ call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M Owned Room Before _ Run).
split;[intros;now rewrite G|intros a Low;exact(W a(Away a Low))].
- destruct(active_frame_read call ev 216 M Fr Ev ltac:(lia) eq_refl)as(cap & Cap).
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|ReuseCase].
2:{ destruct(Reuse len cap Arg Cap Nonzero ReuseCase)as(dst & Dst & Area).
exact(reused_area_step bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
call z ev dst cap len rv M Room Before Ev Fr Arg Cap Dst Nonzero ReuseCase Area Run). }
intros Reg;destruct(registered_growing_retdata call z ev len cap rv M Owned Room Before Ev Fr Arg Cap Grow Run Reg)
as(dst & _ & _ & _ & Result);exact Result.
Qed.
End Retdata.
End QZe.

Module Qakv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QIC QdB Qhi QaQ QQ QG Qad QJ Qac QU Qbk Qa4 QT QN Qae.
Open Scope N_scope.


Import Qaio Qaff QmZ QkJ QbC.
Theorem registered_code_install {F}(s t:state 64 F)bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns (watch:word 64->Prop)n r:
let reg:=fun st=>registered_heap st bs pl rows count bo arr tx log buf ws dir floor msg fence first owns packet bytes in
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->has_word s(strlit "n")n ->w2n n<=65536 ->
(forall en fin hp ret,reached creation_install_tail s(function_body guestFn_set_code)en ->
has_word en(strlit "code")hp ->has_word en(strlit "code_len")n ->
w2n hp+w2n n<=w2n heap_limit ->heap_ptr_at s hp ->deposit_address s en hp ->reg en ->
evaluate(function_body guestFn_set_code,en)=(Some(panSem.Return ret),fin) ->
reg fin /\forall a,watch a ->memory fin a=memory en a) ->
evaluate(creation_install_tail,s)=(r,t) ->launch_flow r ->reg s ->
reg t /\forall a,watch a ->memory t a=memory s a.
Proof.
intros reg M Owned Room Before Narg Small SetCode Run Flow Init.
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(creation_install_avoids_evm s t err(proj1 M)Run). }
2:{ exfalso;refine(deccall_no_fall _ _ _ _ _ s t _ Run);reflexivity. }
pose proof(proj1 Init)as(hp & os & fs & ws0 & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
destruct(placed_code_install s t hp n ret M Ptr Max Narg Small Run)as(en & fin & v & At & Code & Len & Range & Heap & A & I & Exec & Last & Addr).
destruct(SetCode en fin hp v At Code Len Range Ptr Addr
(registered_table_heap_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M Init Owned Room Heap A I)Exec)as(Rt & W).
split;[exact(registered_message_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Last Rt)|].
intros a K;rewrite(f_equal(fun x=>memory x a)Last:memory t a=memory fin a),(W a K).
apply(table_older_words _ _ _ _ Heap);pose proof(Fits packet bytes Owned);pose proof(Before a K);lia.
Qed.
End Qakv.

Module Qaiu.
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
Import QT QN QU Qlk Qng QQ QBk QyT Qa0 Qa1 Qm1 Qmh QgB.
Import asm.
Import panLang.
Open Scope N_scope.

Import QD6 Qli Qhx QtE QqZ Qrz Qvi QbV.

Import QvQ QcG QrL QrO QgF QaF QaO QdG.
Import QaT Qat Qfn Qaj QaC.
Import QaI Qa6.
Import Qhz.
Local Opaque evaluate.
Import Qmy.


Import QhG.

Import QY QZ QgP Qax QgO QgS QaM QfG.
Import alignment.
Local Opaque guest_table.

Import Qaq.

Import QcY.
Import QlY Qcn.
Import QwC QjA Ql7 QlA Qbo QbH Qne QJ Qau.
Import Qc2 Qnu.
Import QUX.
Import Qag.
Import QqR.
Theorem returned_deposit_message {F}(s t:state 64 F) child ret:
has_word s(strlit "child")child ->evaluate(function_body guestFn_create_finish,s)=(Some(panSem.Return ret),t) ->
exists n (x u:state 64 F),gas_cell s child 128=panSem.Word n /\FLOOKUP(locals x)(strlit "msg")=FLOOKUP(locals s)(strlit "msg") /\w2n n<=65536 /\has_word x(strlit "n")n /\code x=code s /\memaddrs x=memaddrs s /\memory_globals x=memory_globals s /\memory_globals u=memory_globals t /\reached (function_body guestFn_create_finish)s create_deposit_tail x /\evaluate(create_deposit_tail,x)=(Some(panSem.Return ret),u).
Proof.
intros Kid Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as(codeval & z & ReadCode & Body & ->).
destruct(returned_decl _ _ _ _ _ _ _ Body) as(nval & u & Read & Checks & ->).
lazymatch type of Checks with evaluate(Seq ?p ?q,?st)=_=>pose proof(after_raise_guards p q st u ret eq_refl Checks) as Later;set(x:=st) in Later end.
assert(Reached:reached(function_body guestFn_create_finish)s create_deposit_tail x).
{ pose proof(reached_root (function_body guestFn_create_finish)s) as P.
destruct(decl_return_reached_mem _ _ _ _ _ _ _ _ _ P Run) as(v & end1 & V1 & P1 & E1 & _);rewrite ReadCode in V1;injection V1 as <-;rewrite Body in E1;injection E1 as <-.
destruct(decl_return_reached_mem _ _ _ _ _ _ _ _ _ P1 Body) as(v & end2 & V2 & P2 & E2 & _);rewrite Read in V2;injection V2 as <-.
lazymatch type of Checks with evaluate(Seq ?a ?b,?st)=_=>pose proof(raise_guard_passed a b st u ret eq_refl Checks) as G;
pose proof(reached_child _ _ _ _ _ _ P2 (seq_right_run a b st st G)) as P3 end.
lazymatch type of Later with evaluate(Seq ?a ?b,x)=_=>pose proof(raise_guard_passed a b x u ret eq_refl Later) as G2;
exact(reached_child _ _ _ _ _ _ P3 (seq_right_run a b x x G2)) end. }
assert(V:FLOOKUP(locals x)(strlit "n")=Some nval) by(unfold x;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Later;cbn [evaluate_body] in Later;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Later.
cbn [evaluate_body eval] in Later;rewrite V in Later;destruct nval as[[n]| | ];try discriminate Later.
cbn [ValWord word_cmp] in Later;rewrite word_lo_w2n in Later;change(w2n(n2w 65536:word 64)) with 65536 in Later.
destruct(N.ltb_spec 65536 (w2n n)) as[Large|Small].
- cbn iota in Later;rewrite(evaluate_eqn(Raise _ _)) in Later;cbn [evaluate_body eval] in Later;destruct(FLOOKUP _ _) in Later;try destruct(_ && _)%bool in Later;discriminate Later.
- exists n,x,u;split.
2:{ split;[unfold x;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|]. split;[exact Small|split;[exact V|repeat split;try reflexivity;try exact Reached]].
cbn iota in Later;rewrite(evaluate_eqn panLang.Skip) in Later;exact Later. }
lazymatch type of Read with eval ?st _=_=>assert(K:has_word st(strlit "child")child) by(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kid);
exact(read_cell_word _ _ _ _ (QU.increment_eval st _ _ (n2w 128) K) Read) end.
Qed.
End Qaiu.

Module Qbaw.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaK QZ Qaq Qae Qbk Qad QJ QQ QG QN QT Qbo Qvn Qnh QyX.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma placed_deposit_fee {F}(x t:state 64 F) f args body ls rt r frame hp:
let call:=set_locals ls(dec_clock x)in
mapped x ->active_child x frame ->frame_record frame ->fee_entry f=true ->
QJ.entry_call x f args body ls rt ->evaluate(body,call)=(r,t) ->
heap_ptr_at call hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
table_heap_frame call t hp hp /\
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals call)(strlit "bal_accounts") /\
FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals call)(strlit "bal_idx_accts").
Proof.
intros call M Active Fr Fee Enter Run Ptr A Cap.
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
- constructor;[exact Ptr|exact Top|exact A|exact(conj(N.le_refl _)Cap)|apply G|apply G|exact D|exact B|exact Low];cbn;auto.
- split;apply G;unfold dispatch_names;cbn;intuition congruence.
Qed.
End Qbaw.

Module Qa0I.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qazh QaK Qaq QZ QyX QdB QaQ Qbk Qad QJ Qaf Qab Qaa QQ QG QT QN QbP Qp8 QeM Qao Qa4 QfH QaW Qah ProtectedGlobal Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition creation_cleanup f:=f=strlit "refill_frame_state_gas" \/f=strlit "frame_halt".

Theorem creation_cleanup_frame {F}(s t:state 64 F) f args p ls rt child r: mapped s ->creation_cleanup f ->
QJ.entry_call s f args p ls rt ->frame_record child ->active_child s child ->
let en:=set_locals ls(dec_clock s)in evaluate(p,en)=(r,t) ->finish_or_error r ->
forall h,heap_ptr_at en h ->w2n h<=w2n heap_limit ->alignment.aligned 3 h ->
table_heap_frame en t h h /\
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals en)(strlit "bal_accounts") /\
FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals en)(strlit "bal_idx_accts").
Proof.
intros M Names Enter Fr Ev en Run Flow h Ptr Max Al.
destruct(quiet_call_finishes_as_return s t f args p ls rt r (proj1 M)
ltac:(destruct Names as[->| ->];vm_compute;reflexivity) Enter Run Flow)as[v ->].
assert(Check:fee_names_check p=true /\forall a,w2n a+8<=w2n h ->memory t a=memory en a).
{ destruct Enter as(vs & Args & Look & Tick);rewrite(proj1 M)in Look.
destruct Names as[->| ->].
- assert(Fn:FLOOKUP guest_table(strlit "refill_frame_state_gas")=Some([],(function_body guestFn_refill_frame_state_gas,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s (strlit "refill_frame_state_gas") vs [] _ One p ls rt (proj1 M) Fn ltac:(rewrite(proj1 M);exact Look))as ->.
split;[vm_compute;reflexivity|intros a Low].
destruct(active_frame_read en child 64 M Fr Ev ltac:(lia) eq_refl)as(left & L).
destruct(active_frame_read en child 192 M Fr Ev ltac:(lia) eq_refl)as(spill & S).
apply(refill_frame_writes en t child left spill v Ev L S Run);intros i I.
apply(heap_away_child child a Fr);[change (w2n heap_limit) with scratchStart in Max;lia|destruct I as[<-|[<-|[<-|[]]]];lia].
- assert(Fn:FLOOKUP guest_table(strlit "frame_halt")=Some([(strlit "err",One)],(function_body guestFn_frame_halt,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(err & _ & Err & ->).
split;[vm_compute;reflexivity|intros a Low].
destruct(active_frame_read en child 64 M Fr Ev ltac:(lia) eq_refl)as(left & L).
destruct(active_frame_read en child 184 M Fr Ev ltac:(lia) eq_refl)as(spent & S).
apply(halt_frame_writes en t child spent left err v Ev Err S L Run);intros i I.
apply(heap_away_child child a Fr);[change (w2n heap_limit) with scratchStart in Max;lia|destruct I as[<-|[<-|[<-|[]]]];lia]. }
destruct Check as(G & Words);unfold fee_names_check in G;rewrite forallb_forall in G.
assert(Globals:forall k,List.In k(strlit "heap_ptr"::dispatch_names) ->FLOOKUP(globals t)k=FLOOKUP(globals en)k).
{ intros k K;exact(full_globals_sound k _ (preserves_key_sound k 4)p(G k K)en t _ (proj1 M) Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split;[constructor|split];try assumption;try(apply Globals;cbn;tauto).
- unfold heap_ptr_at;rewrite Globals by(cbn;tauto);exact Ptr.
- exact(conj(N.le_refl _)Max).
Qed.
End Qa0I.

Module Qbo6.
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
Import QJ Qaf Qac QT QN Qgb Qau Qao Qd3 QaDH QaA Qcs QU QQ QaI QaC QZ Qaa QaK QhE QV8 QoP Qeq Qc7.
Open Scope N_scope.
Import Parameters.
Import Qac Qag QJ Qbt QeY QbC Qa4.
Local Opaque evaluate.
Section Handled.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall s t,state_frame t=state_frame s ->P s ->P t.
 
Lemma scoped_handled_call (Q:state 64 F->Prop) f args tag key h:tag=strlit "EvmErr" ->
(forall s body ls rt r z,reached root start(panLang.Call(Some(None,Some(tag,(key,h))))f args)s ->
P s ->Q s ->QJ.entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(r,z) ->finish_or_error r ->P z) ->
preserves_phrase root start P h ->forall s r t,reached root start(panLang.Call(Some(None,Some(tag,(key,h))))f args)s ->
P s ->Q s ->evaluate(panLang.Call(Some(None,Some(tag,(key,h))))f args,s)=(r,t) ->launch_flow r ->P t.
Proof.
intros Tg Fn Hp s r t At Live Tag E Flow;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as [vs|] eqn:A in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _) as [[b [ls rt]]|] eqn:L in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0) eqn:Tick in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call s f args b ls rt) by(exists vs;auto).
destruct(evaluate(b,_)) as [[res|] u] eqn:B in E;[destruct res as [| | | |v|tag' exn|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(negb _) in E;[injection E as <- <-;contradiction|].
pose proof(Fn _ _ _ _ _ _ At Live Tag Enter B I) as Before;injection E as <- <-;match goal with |-P ?z=>exact(same u z eq_refl Before) end.
- destruct(bool_decide(tag'=tag))eqn:Tq in E.
+ apply bool_decide_spec in Tq;subst tag'.
destruct(FLOOKUP(eshapes s)tag)as[sh|]eqn:Sh in E;[|injection E as <- <-;contradiction].
match type of E with context[if ?c then _ else _]=>destruct c eqn:V in E end;[|injection E as <- <-;contradiction].
apply andb_true_iff in V as(V1 & V2);apply bool_decide_spec in V1.
pose proof(Fn _ _ _ _ _ _ At Live Tag Enter B Tg)as Before.
refine(Hp _ _ _ _ _ E Flow).
* eapply reached_child;[exact At|exact(handler_run None tag key h f args s b ls rt exn u sh Enter B Sh V1 V2)].
* match goal with |-P ?z=>exact(same u z eq_refl Before) end.
+ injection E as <- <-;cbn in Flow.
pose proof(Fn _ _ _ _ _ _ At Live Tag Enter B Flow)as Before.
match goal with |-P ?z=>exact(same u z eq_refl Before) end.
Qed.
End Handled.
End Qbo6.

Module Qacc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qa0I Qcv QJ Qaf QT QN QdO QaW QgC QV8 QaK Qaj QaC QQ QG Qaa Qab Qbk Qad Qaq Qae Qazh QbC Qa4 QZ QbS Qn8 Qd3 ProtectedGlobal QU.
Open Scope N_scope.

Definition deposit_handler:=match creation_child_tail with
|Seq(If _(Dec _ _ _(Seq _(Dec _ _ _(Seq(panLang.Call(Some(None,Some(_,(_,h)))) _ _) _)))) _) _=>h
|_=>panLang.Skip end.

Definition deposit_calls:=map strlit["create_finish";"state_restore";"refill_frame_state_gas";"frame_halt"].
Definition deposit_ev_names:=check_name(strlit "ev")(check_name(strlit "ev")(checked_keys(strlit "ev"))(strlit "ceil32"))(strlit "words_of").
Example deposit_keeps_ev:forallb(fun f=>call_global_check(strlit "ev")(enabled deposit_ev_names)(ep_bodyof f))deposit_calls=true.
Proof. vm_compute;reflexivity. Qed.
Lemma active_after_deposit_call {F}(s t:state 64 F) f args p ls rt child r:code s=guest_table ->
List.In f deposit_calls ->QJ.entry_call s f args p ls rt ->active_child s child ->
evaluate(p,set_locals ls(dec_clock s))=(r,t) ->active_child t child.
Proof.
intros C Member Enter Active Run;pose proof deposit_keeps_ev as Check;rewrite forallb_forall in Check.
pose proof(ep_entry_body s f args p ls rt C Enter)as Eq.
unfold active_child;rewrite(full_globals_sound _ _ (@check_name_sound F _ _ _ (@check_name_sound F _ _ _ (checked_keys_sound _)))p ltac:(rewrite Eq;apply Check;exact Member)
(set_locals ls(dec_clock s))t r C Run);exact Active.
Qed.

Definition empty_result_store:=panLang.Store(gas_addr(strlit "ev")120)(Var Global(strlit "evm_empty")).
Definition zero_result_store:=panLang.Store(gas_addr(strlit "ev")128)(Const(n2w 0)).
Definition discard_call f args:prog 64:=panLang.Call(Some(None,None))f args.
Example deposit_handler_shape:deposit_handler=
Seq(discard_call(strlit "state_restore")[Var Local(strlit "snapshot")])
(Seq(discard_call(strlit "refill_frame_state_gas")[])(Seq(discard_call(strlit "frame_halt")[Var Local(strlit "err")])
(Seq empty_result_store zero_result_store))).
Proof. reflexivity. Qed.

Local Opaque evaluate guest_table.
Lemma placed_result_store {F}(s t:state 64 F)q frame h r:mapped s ->active_child s frame ->frame_record frame ->
global_word s(strlit "evm_empty") ->heap_ptr_at s h ->alignment.aligned 3 h ->w2n h<=w2n heap_limit ->
(q=empty_result_store \/q=zero_result_store) ->evaluate(q,s)=(r,t) ->launch_flow r ->
table_heap_frame s t h h /\globals t=globals s.
Proof.
intros M Child Fr (empty & Empty) Hp Al Max Kind E Flow.
assert(Norm:r=None).
{ destruct r as[res|];[|reflexivity];destruct res;cbn in Flow;try contradiction;
destruct Kind as[->| ->];unfold empty_result_store,zero_result_store in E;rewrite evaluate_eqn in E;
cbn[evaluate_body]in E;repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;discriminate E. }
subst r;assert(Store:exists off val w,off<=200 /\q=panLang.Store(gas_addr(strlit "ev")off)val /\eval s val=Some(ValWord w)).
{ destruct Kind as[->| ->];[exists 120, (Var Global(strlit "evm_empty")),empty|exists 128,(Const(n2w 0)),(n2w 0)];repeat split;try lia;assumption. }
destruct Store as(off & val & w & Bound & -> & Read).
destruct(store_eval_frame s t _ _ E)as(_ & G & _);split;[|exact G].
destruct(stored_word s t _ _ _ _ (gas_address_eval s _ frame off Child)Read E)as(_ & _ & Keep).
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _);constructor;try assumption.
- unfold heap_ptr_at;now rewrite G.
- exact(conj(N.le_refl _)Max).
- now rewrite G.
- now rewrite G.
- intros a A;apply Keep;apply(heap_away_child frame a Fr);[change (w2n heap_limit) with scratchStart in Max;lia|exact Bound].
Qed.

Import QG9 Qbt QZW QeY Qag Qac Qan Qyn.
Definition deposit_catch_call:=panLang.Call(Some(None,Some(strlit "EvmErr",(strlit "err",deposit_handler))))
(strlit "create_finish")[Var Local(strlit "msg");Var Local(strlit "child")].

Import Qbo6.
Section Catch.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop)(child message:word 64).
Let live(s:state 64 F):=P s /\active_child s child.
Hypotheses (M:mapped start)(Fr:frame_record child)(Empty:global_word start(strlit "evm_empty")).
Hypothesis same:forall s t,state_frame t=state_frame s ->P s ->P t.
Hypothesis move:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Hypothesis heap:forall s,P s ->exists h,heap_ptr_at s h /\alignment.aligned 3 h /\w2n h<=w2n heap_limit.
Hypothesis transfer:forall s t h,mapped s ->table_heap_frame s t h h ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->P s ->P t.
Hypothesis calls:forall q f args,(f=strlit "create_finish" \/f=strlit "state_restore") ->
calls_here q f args ->forall s p ls rt r z,reached root start q s ->P s ->active_child s child ->
(f=strlit "create_finish" ->args=[Var Local(strlit "msg");Var Local(strlit "child")] /\has_word s(strlit "msg")message) ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->
finish_or_error r ->P z.

Lemma deposit_invocation q f args:List.In f deposit_calls ->calls_here q f args ->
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
exact(transfer (set_locals ls(dec_clock s)) z h Ms H A I (same s (set_locals ls(dec_clock s)) eq_refl Ps)).
Qed.
Lemma deposit_plain f args:f<>strlit "create_finish" ->List.In f deposit_calls ->preserves_phrase root start live(discard_call f args).
Proof.
intros NotFinish Member;refine(mapped_invariant_check root start live (fun _=>false)(fun g=>bool_decide(g=f)) _ M _ _ _ _).
- intros s t Ms E D B (Ps & A);split;[exact(move s t Ms E D B Ps)|unfold active_child;now rewrite(f_equal snd E:globals t=globals s)].
- intros q Bad;discriminate Bad.
- intros q g es H Here;apply bool_decide_spec in H;subst g;intros s p ls rt r z At Live Enter E Flow;exact(deposit_invocation q f es Member Here s p ls rt r z At Live ltac:(contradiction) Enter E Flow).
- cbn [discard_call invariant_check local_destination];apply bool_decide_spec;reflexivity.
Qed.
Lemma deposit_store q:(q=empty_result_store \/q=zero_result_store) ->preserves_phrase root start live q.
Proof.
intros Kind s r t At (Ps & Ev) E Flow;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(heap s Ps)as(h & H & A & Max).
destruct(placed_result_store s t q child h r Ms Ev Fr (reached_global_word _ _ _ _ _ At Empty)H A Max Kind E Flow)as(Fm & G).
split;[apply(transfer s t h Ms Fm);[now rewrite G|now rewrite G|exact Ps]|unfold active_child;now rewrite G].
Qed.
Theorem placed_deposit_catch:forall s r t,reached root start deposit_catch_call s ->live s ->has_word s(strlit "msg")message ->
evaluate(deposit_catch_call,s)=(r,t) ->launch_flow r ->live t.
Proof.
assert(SameLive:forall s t,state_frame t=state_frame s ->live s ->live t).
{ intros s t E (Ps & A);split;[exact(same s t E Ps)|].
change(active_child(state_frame t)child);rewrite E;exact A. }
unfold deposit_catch_call;apply(scoped_handled_call root start live SameLive (fun s=>has_word s(strlit "msg")message)).
- reflexivity.
- intros s p ls rt r z At Live Named Enter E Flow.
refine(deposit_invocation deposit_catch_call (strlit "create_finish") [Var Local(strlit "msg");Var Local(strlit "child")] (or_introl eq_refl) (conj eq_refl eq_refl) s p ls rt r z At Live _ Enter E Flow);intro;auto.
- rewrite deposit_handler_shape;repeat apply preserves_seq.
+ apply deposit_plain;[discriminate|cbn;tauto].
+ apply deposit_plain;[discriminate|cbn;tauto].
+ apply deposit_plain;[discriminate|cbn;tauto].
+ apply deposit_store;now left.
+ apply deposit_store;now right.
Qed.
End Catch.
End Qacc.

Module Qbb4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qaq QZ QbL QY Qeq Qc7 QoP QaK Qco QaS QJ Qaf Qaa QhT QbM Qbf QdL QaF QaO QbB Qca QbA Qlu QBb Qac QaA Qau Qao QU.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qaw.
Import Qk4 QaU Qhp Qea Qaq QZ Qab Qmk Qc5 Qbf QiO QaB QDJ Qag QbO QdV.
Import Parameters.
Import QDQ Qmt Qeg QgV QDo Qok Qrk QpI Qcu QaH.
Import Qks.
Import QbX QaV Qck QbN Qb4.
Import Qtw.
Import Qan Qay QaZ QcU QKj Qc2 QeX QHJ QbI.
Import Qqq QKU Qf8 Qu9.
Import Qg1 Qe6 Qc5.
Import Qq0 QAd QdK QeT Qdg QyL Qah Qcn.
Import QJt QxK QjA QLH Qbg Qbs.
Import Qb5 QIP Qbo ProtectedGlobal QaW Qaj.
Definition deposit_helpers:=List.map strlit ["charge_state_gas";"charge_gas";"add_sat"].
Definition deposit_slots:list N:=[64;72;184;192].
Example deposit_helpers_checked:
forallb(bound_slot_routine(member_name deposit_helpers)deposit_slots)deposit_helpers=true /\
forallb(preserves_key(strlit "ev")4)deposit_helpers=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qbb4.

Module QbQi.
Import Qaiu.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaK QZ Qaq Qae Qbk Qad QJ QQ QG QN QT Qbo Qvn Qnh QyX.
Import Qbaw Qacc QIC QG9 Qbt Qag Qbp Qa4 Qbb4 Qab Qaa Qb5 QbC QIP ProtectedGlobal QgC QaW QdO.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_create_finish).
Import Qbx QsH QqR QaI QaT QblZ Qbg Q09 QU Qaf Qat Qau QnC Ql7.
Import extra.
Local Opaque evaluate guest_table.
Section Return.
Context {F:Type}(P:state 64 F->Prop)(child:word 64).
Hypothesis Fr:frame_record child.
Hypothesis Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,heap_ptr_at x hp /\aligned 3 hp /\w2n hp<=w2n heap_limit.
Hypothesis Transfer:forall x y hp,mapped x ->table_heap_frame x y hp hp ->
FLOOKUP(globals y)(strlit "bal_accounts")=FLOOKUP(globals x)(strlit "bal_accounts") ->
FLOOKUP(globals y)(strlit "bal_idx_accts")=FLOOKUP(globals x)(strlit "bal_idx_accts") ->P x ->P y.
Local Lemma paid_fee (s t:state 64 F) f args:mapped s ->active_child s child ->fee_entry f=true ->
evaluate(panLang.Call(Some(None,None))f args,s)=(None,t) ->P s ->P t /\active_child t child.
Proof.
intros M A Fee Run Ps;destruct(returning_local_call s t None f args Run)as(b & ls & rt & v & z & Enter & E & Last & _).
set(en:=set_locals ls(dec_clock s))in *;destruct(Heap s Ps)as(h & Ptr & Al & Max).
destruct(placed_deposit_fee s z f args b ls rt _ child h M A Fr Fee Enter E Ptr Al Max)as(H & Ac & Ix).
pose proof(Transfer en z h M H Ac Ix (Move s en M eq_refl eq_refl eq_refl Ps))as Pz.
split.
- apply(Move z t (mapped_preserved _ _ _ _ E M));[exact(f_equal (@memory_globals F) Last)|exact(f_equal (@memaddrs _ _)Last)|exact(f_equal (@be _ _)Last)|exact Pz].
- destruct Enter as(vs & _ & L & _);rewrite(proj1 M)in L.
assert(Member:member_name deposit_helpers f=true)by(apply orb_true_iff in Fee as[V|V];apply bool_decide_spec in V;subst f;reflexivity).
unfold active_child;rewrite(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))Last:FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals z)(strlit "ev")).
rewrite(slot_globals_checked _ _ (proj2 deposit_helpers_checked) f Member vs b ls rt L en z _ (proj1 M) E);exact A.
Qed.

Theorem returning_deposit_prefix (s t:state 64 F)ret:mapped s ->active_child s child ->P s ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->
exists n c last,reached body s creation_install_tail c /\has_word c(strlit "n")n /\w2n n<=65536 /\
FLOOKUP(locals c)(strlit "msg")=FLOOKUP(locals s)(strlit "msg") /\active_child c child /\P c /\evaluate(creation_install_tail,c)=(Some(panSem.Return ret),last) /\
(P last ->P t).
Proof.
intros M A Ps Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v0 & z0 & Read0 & _).
destruct(child_load_binding s 120 v0 Read0)as(kid & Kid).
destruct(returned_deposit_message s t kid ret Kid Run)as(n & x & u & _ & Message & Size & Nx & Cx & Dx & Same & End & Site & Tail).
pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof(Move s x M Same Dx (Qbg.reached_byte_order _ _ _ _ Site) Ps)as Px.
unfold create_deposit_tail in Tail;cbn [function_body guestFn_create_finish panLang.body] in Tail.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Site Tail)as(vs & p & ls & rt & val & z & last & Args & Look & _ & Words & At & Fees & ->).
lazymatch type of Fees with evaluate(_,?st)=_=>set(a:=st)in Fees,At end.
rewrite(proj1 Mx)in Look.
pose proof(arithmetic_read_env (strlit "words_of")eq_refl _ _ _ _ Look (set_locals ls(dec_clock x)) z _ (proj1 Mx) Words)as Read.
pose proof(path_mapped _ _ _ _ M At)as Ma.
destruct(evaluate_invariants _ _ _ _ Words)as(D & _ & B & _).
assert(Pa:P a)by(exact(Move x a Mx Read D B Px)).
assert(Aa:active_child a child)by(unfold active_child;change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord child));rewrite(f_equal snd Read:globals z=globals x),(f_equal snd Same:globals x=globals s);exact A).
assert(Na:has_word a(strlit "n")n)by(unfold a,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nx).
lazymatch type of Fees with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_return_after q rest a _ _ (frame_statement_exit q eq_refl) Fees)as(b & Reg & Fees')end.
lazymatch type of Fees' with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_return_after q rest b _ _ (frame_statement_exit q eq_refl) Fees')as(c & Bank & Install)end.
pose proof(paid_fee a b (strlit "charge_gas") _ Ma Aa eq_refl Reg Pa)as(Pb & Ab).
pose proof(paid_fee b c (strlit "charge_state_gas") _ (mapped_preserved _ _ _ _ Reg Ma) Ab eq_refl Bank Pb)as(Pc & Ac).
assert(Visit:reached body s creation_install_tail c).
{ lazymatch type of Fees with evaluate(Seq ?q ?rest,_)=_=>pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest a b Reg))as Next end.
exact(reached_child _ _ _ _ _ _ Next(seq_right_run _ _ b c Bank)). }
assert(Nc:has_word c(strlit "n")n).
{ unfold has_word;lazymatch type of Bank with evaluate(?q,_)=_=>rewrite(frame_slot_sound (strlit "n")q eq_refl _ _ _ Bank Logic.I)end.
lazymatch type of Reg with evaluate(?q,_)=_=>rewrite(frame_slot_sound (strlit "n")q eq_refl _ _ _ Reg Logic.I)end;exact Na. }
assert(McSlot:FLOOKUP(locals c)(strlit "msg")=FLOOKUP(locals s)(strlit "msg")).
{ lazymatch type of Bank with evaluate(?q,_)=_=>rewrite(frame_slot_sound (strlit "msg")q eq_refl _ _ _ Bank Logic.I)end.
lazymatch type of Reg with evaluate(?q,_)=_=>rewrite(frame_slot_sound (strlit "msg")q eq_refl _ _ _ Reg Logic.I)end.
unfold a;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Message. }
exists n,c,last;refine(conj Visit(conj Nc(conj Size(conj McSlot(conj Ac(conj Pc(conj Install _))))))).
intro Pl;destruct(evaluate_invariants _ _ _ _ Run)as(Dt & _ & Bt & _).
destruct(evaluate_invariants _ _ _ _ Install)as(Dl & _ & Bl & _).
pose proof(path_mapped _ _ _ _ M Visit)as Mc.
apply(Move last t (mapped_preserved _ _ _ _ Install Mc));[exact(eq_sym End)| | |exact Pl].
- rewrite Dt,Dl;exact(eq_sym (proj2 Mc)) || (rewrite (proj2 Mc),(proj2 M);reflexivity).
- rewrite Bt,Bl;exact(eq_sym(Qbg.reached_byte_order _ _ _ _ Visit)).
Qed.
End Return.
End QbQi.

Module Qaic.
Import Qbo Qvn QY QZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaK QZ Qaq Qae Qbk Qad QJ QQ QG QN QT Qbo Qvn Qnh QyX.
Import Qbaw Qacc QIC QG9 Qbt Qag Qbp Qa4 Qbb4 Qab Qaa Qb5 QbC QIP ProtectedGlobal QgC QaW QdO.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_create_finish).
Import Qaff QU QeY Qan.
Import extra.
Local Opaque evaluate guest_table.
Definition outside_fee_words (child a:word 64):=forall i,List.In i [64;72;184;192] ->a<>(child+n2w i)%w.
Lemma message_outside_fee_words child:frame_record child ->outside_fee_words child(child+n2w 112)%w.
Proof.
intros Fr off [<-|[<-|[<-|[<-|[]]]]];intro Eql;apply(f_equal w2n)in Eql;
destruct Fr as(_ & Top & _);change(w2n child+280<=2965299200)in Top;
rewrite !frame_slot_offset in Eql by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Section Caught.
Context {F:Type}(P:state 64 F->Prop)(child:word 64).
Hypothesis Fr:frame_record child.
Hypothesis Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,heap_ptr_at x hp /\aligned 3 hp /\w2n hp<=w2n heap_limit.
Hypothesis Transfer:forall x y hp,mapped x ->table_heap_frame x y hp hp ->
FLOOKUP(globals y)(strlit "bal_accounts")=FLOOKUP(globals x)(strlit "bal_accounts") ->
FLOOKUP(globals y)(strlit "bal_idx_accts")=FLOOKUP(globals x)(strlit "bal_idx_accts") ->P x ->P y.
Let live(x:state 64 F):=P x /\active_child x child.
Local Lemma lift x y:mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->live x ->live y.
Proof. intros M H D B (Px & Ev);split;[exact(Move x y M H D B Px)|unfold active_child;now rewrite(f_equal snd H:globals y=globals x)]. Qed.
Local Definition before_deposit p:=invariant_check (arithmetic_read_only(arithmetic_reader 5)) fee_entry p.
Lemma placed_fee_phrase_cells (TransferMessage:forall x y hp,mapped x ->table_heap_frame x y hp hp ->
FLOOKUP(globals y)(strlit "bal_accounts")=FLOOKUP(globals x)(strlit "bal_accounts") ->
FLOOKUP(globals y)(strlit "bal_idx_accts")=FLOOKUP(globals x)(strlit "bal_idx_accts") ->
(forall a,outside_fee_words child a ->memory y a=memory x a) ->P x ->P y) p:before_deposit p=true ->forall x r z,mapped x ->live x ->evaluate(p,x)=(r,z) ->launch_flow r ->live z.
Proof.
intros Check x r z M L E Fl.
refine(mapped_invariant_check p x live _ _ p M lift _ _ Check x r z (reached_root _ _) L E Fl).
- intros q Test s res t At Ps Run Flow;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);exact(lift s t Ms (arithmetic_read_only_sound _ (arithmetic_reader_sound 5) q Test s t res (proj1 Ms) Run) D B Ps).
- intros q f args Fee Here s b ls rt res t At (Ps & Ev) Enter Run Flow;pose proof(path_mapped _ _ _ _ M At)as Ms.
set(en:=set_locals ls(dec_clock s))in *;destruct(Heap s Ps)as(h & Ptr & Al & Max).
destruct(placed_deposit_fee s t f args b ls rt res child h Ms Ev Fr Fee Enter Run Ptr Al Max)as(H & A & I).
assert(Cells:forall a,(forall i,List.In i [64;72;184;192] ->a<>(child+n2w i)%w) ->memory t a=memory en a).
{ intros a Away;exact(run_memory_cell b en a (proj1 Ms)
(separated_fee_writes s _ _ _ _ _ child a (proj1 Ms) Ev Away Fee Enter)
(_,_) (reached_root _ _)(Qbo.checked_callee _ _ _ _ _ _ (proj1 Ms)Enter)res t Run). }
split;[exact(TransferMessage en t h Ms H A I Cells (Move s en Ms eq_refl eq_refl eq_refl Ps))|].
destruct Enter as(vs & _ & Look & _);rewrite(proj1 Ms)in Look.
assert(Member:member_name deposit_helpers f=true)by(apply orb_true_iff in Fee as[V|V];apply bool_decide_spec in V;subst f;reflexivity).
unfold active_child;rewrite(slot_globals_checked _ _ (proj2 deposit_helpers_checked) f Member vs b ls rt Look en t res (proj1 Ms) Run);exact Ev.
Qed.
Lemma placed_fee_phrase_message (TransferMessage:forall x y hp,mapped x ->table_heap_frame x y hp hp ->
FLOOKUP(globals y)(strlit "bal_accounts")=FLOOKUP(globals x)(strlit "bal_accounts") ->
FLOOKUP(globals y)(strlit "bal_idx_accts")=FLOOKUP(globals x)(strlit "bal_idx_accts") ->
gas_cell y child 112=gas_cell x child 112 ->P x ->P y) p:before_deposit p=true ->forall x r z,mapped x ->live x ->evaluate(p,x)=(r,z) ->launch_flow r ->live z.
Proof.
refine(placed_fee_phrase_cells _ p);intros x y hp M H A I Cells;apply(TransferMessage x y hp M H A I).
exact(Cells _ (message_outside_fee_words child Fr)).
Qed.
Lemma placed_fee_phrase p:before_deposit p=true ->forall x r z,mapped x ->live x ->evaluate(p,x)=(r,z) ->launch_flow r ->live z.
Proof. apply(placed_fee_phrase_message (fun x y hp M H A I _=>Transfer x y hp M H A I)). Qed.
Local Definition caught(p:prog 64):=forall (s t:state 64 F) err,mapped s ->live s ->
evaluate(p,s)=(Some(Exception(strlit "EvmErr")err),t) ->P t.
Local Lemma caught_decl k sh e q:caught q ->caught(Dec k sh e q).
Proof.
intros Next s t err M L E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|discriminate E];destruct(bool_decide _)eqn:S;[|discriminate E].
lazymatch type of E with context[evaluate(q,?st)]=>set(en:=st)in E end.
destruct(evaluate(q,en))as[r u]eqn:Run in E;injection E as -> <-.
eapply(Move u);[exact(mapped_preserved _ _ _ _ Run M)|reflexivity|reflexivity|reflexivity|].
exact(Next en u err M (lift s en M eq_refl eq_refl eq_refl L)Run).
Qed.
Local Lemma caught_seq p q:before_deposit p=true ->caught q ->caught(Seq p q).
Proof.
intros Check Next s t err M L E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[res|]u]eqn:Run.
- injection E as -> <-;exact(proj1(placed_fee_phrase p Check s _ u M L Run eq_refl)).
- exact(Next u t err(mapped_preserved _ _ _ _ Run M)(placed_fee_phrase p Check s None u M L Run I)E).
Qed.
Local Lemma caught_read k sh f args q:@preserves_call F f ->caught q ->caught(DecCall k sh f args q).
Proof.
intros Read Next s t err M L E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate E].
destruct(clock s=?0)eqn:Cl;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[o z]eqn:B.
rewrite(proj1 M)in Look;pose proof(Read _ _ _ _ Look (set_locals ls(dec_clock s)) z o (proj1 M) B)as Same.
destruct(evaluate_invariants _ _ _ _ B)as(D & _ & Bt & _).
assert(Keep:forall u:state 64 F,memory_globals u=memory_globals z ->memaddrs u=memaddrs z ->be u=be z ->live u).
{ intros u H U V;exact(lift s u M (eq_trans H Same)(eq_trans U D)(eq_trans V Bt)L). }
destruct o as[[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(_ && _)%bool eqn:C in E;[|discriminate E].
lazymatch type of E with context[evaluate(q,?st)]=>set(en:=st)in E end.
destruct(evaluate(q,en))as[r u]eqn:Q in E;injection E as -> <-.
assert(Me:mapped en)by exact(mapped_preserved _ _ _ _ B M).
eapply(Move u);[exact(mapped_preserved _ _ _ _ Q Me)|reflexivity|reflexivity|reflexivity|].
exact(Next en u err Me (Keep en eq_refl eq_refl eq_refl)Q).
- injection E as -> -> <-;apply(proj1(Keep (empty_locals z) eq_refl eq_refl eq_refl)).
Qed.
Theorem caught_deposit_prefix:caught body.
Proof.
apply caught_decl,caught_decl,caught_seq;[reflexivity|].
apply caught_seq;[reflexivity|].
apply caught_read;[exact(arithmetic_reader_sound 5 (strlit "words_of")eq_refl)|].
apply caught_seq;[reflexivity|];apply caught_seq;[reflexivity|].
intros s t err M L E;exfalso;exact(creation_install_avoids_evm s t err(proj1 M)E).
Qed.
End Caught.
End Qaic.

Module Q4i.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaK QIC Qakv QbQi Qaic QU QdB QaQ QQ QG Qad QJ Qag Qaa QaY Qaf Qan Qbk Qa4 QT QN Qaq Qae Qaio Qab.
Open Scope N_scope.
Section Registration.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition child_deposit_publications:=forall site x fin hp len v,
reached(function_body guestFn_create_finish)entry creation_install_tail site ->
reached creation_install_tail site(function_body guestFn_set_code)x ->
heap_ptr_at site hp ->deposit_address site x hp ->
has_word x(strlit "code")hp ->has_word x(strlit "code_len")len ->
w2n len<=65536 ->w2n hp+w2n len<=w2n heap_limit ->lower<=clock fin ->
reg x ->evaluate(function_body guestFn_set_code,x)=(Some(panSem.Return v),fin) ->
reg fin /\forall a,watch a ->memory fin a=memory x a.

Theorem registered_child_deposit (last:state 64 F) child r:
mapped entry ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->active_child entry child ->frame_record child ->
(forall v,r=Some(panSem.Return v) ->child_deposit_publications) ->evaluate(function_body guestFn_create_finish,entry)=(r,last) ->
finish_or_error r ->lower<=clock last ->reg entry ->reg last /\forall a,watch a ->memory last a=memory entry a.
Proof.
intros M Owned Room Before Active ChildPlaced Publish Run Flow Time Init.
set(P:=fun s:state 64 F=>reg s /\forall a,watch a ->memory s a=memory entry a).
assert(P0:P entry)by(exact(conj Init(fun _ _=>eq_refl))).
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
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
- destruct(returning_deposit_prefix P child ChildPlaced Move Heap Transfer entry last ret M Active P0 Run)
as(len & site & done_ & Path & Narg & Small & _ & _ & At & Exec & Close).
apply Close.
destruct(registered_code_install site done_ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch len _
(path_mapped _ _ _ _ M Path) Owned Room Before Narg Small
ltac:(intros x fin hp v Step Code Len Range Ptr Addr Rx Ex;
pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ Path Step))as T;
rewrite Run,Ex in T;cbn[snd]in T;
exact(Publish ret eq_refl site x fin hp len v Path Step Ptr Addr Code Len Small Range ltac:(lia) Rx Ex))
Exec I (proj1 At))as(R & W).
exact(conj R(fun a K=>eq_trans(W a K)(proj2 At a K))).
- change(tag=strlit "EvmErr")in Flow;subst tag.
exact(caught_deposit_prefix P child ChildPlaced Move Heap Transfer entry last err M (conj P0 Active) Run).
Qed.
End Registration.
End Q4i.

Module QZK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qvg QU QQ QG QT QN Qah QaW QIq Qqo.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qa8E QbK6 Qacs QdB QaQ QW4 QZy QaG Qh4 Qar QbK Qdi Qam Qf8 Qc6 Qcw QdC Qdf Qad QJ QaF QaO Qaq QY Qhu Qby Qae.
Section Rollback.
Context {F:Type}(call:state 64 F)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition access_rollback_layout:=
owns bs 80 /\owns tx 72 /\owns fence(w2n first-w2n fence) /\
exists child h account storage,has_word call(strlit "child")child /\frame_record child /\
child_access_rows call h child account storage /\child_message_links call child msg /\
let write:=fun a=>instance_cell account a \/instance_cell storage a in
disjoint_cells watch write /\
(forall hp parts records zones,catalog_directory call hp dir parts records zones ->
forall b len,directory_read_piece call hp dir parts records zones b len ->
forall a,contained_word b len a ->~write a) /\
(forall hp ix,heap_ptr_at call hp ->
FLOOKUP(globals call)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready call hp ix ->
forall b len,instance_segments ix b len ->forall a,contained_word b len a ->~write a).
Theorem registered_access_rollback z rv:
mapped call ->access_rollback_layout ->evaluate(function_body guestFn_rollback_child_access,call)=(Some(panSem.Return rv),z) ->
reg call ->reg z /\forall a,watch a ->memory z a=memory call a.
Proof.
intros M (Bs & Tx & Msg & ch & h & ac & sk & Ch & Fr & Access & Links & Watch & Directory & Index) Run (Tables & Catalog).
destruct(source_work_total statement_steps(function_body guestFn_rollback_child_access)call)as(k & Work).
destruct(owned_access_rollback call z bs tx msg fence first owns ch h ac sk rv k M Ch Fr Access Links Tables Bs Tx Msg Run Work)
as(_ & Post & _ & Write & hp & old & fresh & Layout & Cold).
split;[split;[exact Post|]|intros a W;apply Write;exact(Watch a W)].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(cold_rollback_catalog call z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp old fresh [ac;sk]
M Catalog Layout Cold _ Dom Byte _ _).
- intro key;refine(full_globals_sound key _ (preserves_key_sound key 12) _ _ call z _ (proj1 M) Run);vm_compute;reflexivity.
- intros ps rs zs D b len Piece a C;apply Write;exact(Directory hp ps rs zs D b len Piece a C).
- intros ix Name Ready b len S a C;apply Write;exact(Index hp ix (proj1 Layout) Name Ready b len S a C).
Qed.
End Rollback.
End QZK.

Module QHC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qkx Qaj Qan QN QT Qel QIS QZW QjL Qbt QeY Qbp Qag Qac Qa4 QbC QG QQ QJ.
Import QGD Qmg Qvk Qa9 Qbg Qab Qaa Qaf.
Import Parameters.
Import Qr1 QLS QKe QBt QGD QJm QPA Qbt QbC Qa4 QaK QbL QU QN QT Qaf Qab QQ Qlj QeP QaE QiL QY QaU ProtectedGlobal QIq Qqo Qan Qaw Qas Qb5 Qf2 Qkx QkK QbS Qbp Qad Qae QaD Qac Qaq.
Import QJQ Q3J Q2N QG5 QaG Qft QPI QXb QbE Q2n Q3K Q3L Qvg QIw Qaj.
Import Qci QaL Qag Q3X QeK Qay Qah QcM Qdb QjL QdO QRL QJ.
Import Qa9 QXs Qaa Q1f QlY QjA QaM QXr Qui.
Import lemmas.
Import QT QN QU QbO Qc7 QhE Qaq QaK QhP Qec QaS Qbf QJ Qac.
Import Qaw Qcm Qbk QQ ProtectedGlobal Qad Qaa.
Import QeP Qfd.
Import Qiw QiD Qej QY QZ.
Import Qf2 Qea Qel Qbt Qan Qbg Qa7 Qab Qaf.
Import QdV Qee QbL QaU Qjf QaO QaF QbC.
Import Qii QdN.
Import QpR Qg0 Qim QiR QiH Qb5 QaW Qhp Qir Qmu Qd6 QpN RunInvCont QmA QpW Qic Qpa.
Import SiteEm QnW Qot QiC Qiy QiJ QjU Qay QcM QoR PlacedSites Qm5 QlP HandlerFam3 Qnf QoF Qah QnR CoreSites2 Qon QoM Qkx Qm7 QlM QiG Qox Qov QeK Qa4 Qae Qax Qat QbP Qcj Qbq Qa9 QoV Ql1 Qlc Qoe Qaj QhI QeB QhH Qbp QoK QoI Qf3 Qoh Qao Qag QnF QgS Qe5 QnV QoN Qc0 QbA Qjk Qa6 QdR QkJ Qls QjR Qpn Qoy QeF QdD Qa1 QaG Qmp Qo5 Qjv QhC Qa8 QoX Qoz QoQ Qkj CoreSites3 QaT QaA Qnc Qbo Qdv QbH Qom.
Import alignment.
Import list.
Import alist.
Import QG QT QN QQ QbL QY Qeq Qc7 QoP QaK Qco QaS QJ Qaf QhT QbM QdL QaF QaO QbB Qca QbA Qlu QBb Qac QaA Qau Qao QU.
Import Qaw.
Import Qk4 QaU Qhp Qea Qaq QZ Qmk Qc5 Qbf QiO QaB QDJ Qag QbO QdV.
Import QC8 Qg1 Qrk Qmt Qaa QjL Qu4 Qa0 QpT Qec QF8 QDI QsI Qaj.
Import QZV Qok Qah.
Import Qem QaT Qc2 Qa4 QAS QKb.
Import QdB Qhi QaQ Qbk Qad Qae QaY.
Import QbS Q21 QZe QRL QJm Qb5 QbH Qf2 Qkx QkK QdO QGD QW4 Q1U QIq Qqo Qab Qan Qbt QbC QqV Qbg.

Import QIw Q25 Q4i QZK QZq Qvg QeM.
Import extra.
Import Q26 QZY.

Import Q1I QHP QkK QbH Qkx Qi0 Qnl QbL QGD Qmg Qa9.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst arithmetic_reader arithmetic_read_only.

 
Definition parent_watch(parent prev a:word 64):=observed_link parent prev a \/exists i,List.In i[8;24;32;40;232;112] /\a=(parent+n2w i)%w.
Definition watch_kept {F}(fin z:state 64 F) parent prev:=(forall a,parent_watch parent prev a ->memory z a=memory fin a) /\empty_word z.








 
End QHC.

Module Q4j.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import QbP QaK QJ Qaf QN QT QIq Qqo Qaq QZ Qb5 QQ ProtectedGlobal Qah QeK QeM QdO Qbp Qag QgQ QdK QeT Qg9 Qqy Qkx QK7 QcM Qcn Qa9 Qan Qaa Qbt QbH QkK Qa4 QY Qru.
Import panSem.
Import Qg9 Qla Qcj.
Import Qel QIS QZW QeY QG.
Import Qmg Qvk Qbg.
Import Qr1 QLS QKe QBt QGD QJm QPA Qbt QbC Qa4 QaK QbL QU QN QT Qaf Qab QQ Qlj QeP QaE QiL QY QaU ProtectedGlobal QIq Qqo Qan Qaw Qas Qb5 Qf2 Qkx QkK QbS Qbp Qad Qae QaD Qac Qaq.
Import QJQ Q3J Q2N QG5 QaG Qft QPI QXb QbE Q2n Q3K Q3L Qvg QIw Qaj.
Import Qci QaL Qag Q3X QeK Qay Qah QcM Qdb QjL QdO QRL QJ.
Import Qa9 QXs Qaa Q1f QlY QjA QaM QXr Qui.
Import lemmas.
Import QT QN QU QbO Qc7 QhE Qaq QaK QhP Qec QaS Qbf QJ Qac.
Import Qaw Qcm Qbk QQ ProtectedGlobal Qad Qaa.
Import QeP Qfd.
Import Qiw QiD Qej QY QZ.
Import Qf2 Qea Qel Qbt Qan Qbg Qa7 Qab Qaf.
Import QdV Qee QbL QaU Qjf QaO QaF QbC.
Import Qii QdN.
Import QpR Qg0 Qim QiR QiH Qb5 QaW Qhp Qir Qmu Qd6 QpN RunInvCont QmA QpW Qic Qpa.
Import SiteEm QnW Qot QiC Qiy QiJ QjU Qay QcM QoR PlacedSites Qm5 QlP HandlerFam3 Qnf QoF Qah QnR CoreSites2 Qon QoM Qkx Qm7 QlM QiG Qox Qov QeK Qa4 Qae Qax Qat QbP Qcj Qbq Qa9 QoV Ql1 Qlc Qoe Qaj QhI QeB QhH Qbp QoK QoI Qf3 Qoh Qao Qag QnF QgS Qe5 QnV QoN Qc0 QbA Qjk Qa6 QdR QkJ Qls QjR Qpn Qoy QeF QdD Qa1 QaG Qmp Qo5 Qjv QhC Qa8 QoX Qoz QoQ Qkj CoreSites3 QaT QaA Qnc Qbo Qdv QbH Qom.
Import alignment.
Import alist.
Import QG QT QN QQ QbL QY Qeq Qc7 QoP QaK Qco QaS QJ Qaf QhT QbM QdL QaF QaO QbB Qca QbA Qlu QBb Qac QaA Qau Qao QU.
Import Qaw.
Import Qk4 QaU Qhp Qea Qaq QZ Qmk Qc5 Qbf QiO QaB QDJ Qag QbO QdV.
Import QC8 Qg1 Qrk Qmt Qaa QjL Qu4 Qa0 QpT Qec QF8 QDI QsI Qaj.
Import QZV Qok Qah.
Import Qem QaT Qc2 Qa4 QAS QKb.
Import QdB Qhi QaQ Qbk Qad Qae QaY.
Import QbS Q21 QZe QRL QJm Qb5 QbH Qf2 Qkx QkK QdO QGD QW4 Q1U QIq Qqo Qab Qan Qbt QbC QqV Qbg.

Import QIw Q25 Q4i QZK QZq Qvg QeM.
Import extra.
Import Q26 QZY.
Import Q1I QHP QkK QbH Qkx Qi0 QbL QGD Qmg Qa9.

Import QJm QK7 QHC QcM Qnl QlM Qfg.
Open Scope N_scope.

Definition watch_offsets:list N:=[8;24;32;40;232;112].
Definition avoid_watch(o c:N):bool:=forallb(fun w=>(w+8<=?o) ||(o+8*c<=?w))watch_offsets.

 
Fixpoint ev_stores_avoid (se:senv)(p:prog 64):bool:=
match p with
|Seq a b|If _ a b=>ev_stores_avoid se a && ev_stores_avoid se b
|While _ b=>ev_stores_avoid se b
|Dec key sh _ b|DecCall key sh _ _ b=>ev_stores_avoid((key,sh)::se)b
|Call(Some(_,Some(_,(key,b))))_ _=>ev_stores_avoid(srem key se)b
|Store dst value=>match ev_offset dst with
|None=>true
|Some offset=>match vsize se value with
|Some count=>(w2n offset+8*count<=?280) && avoid_watch(w2n offset)count
|None=>false
end
end
|_=>true
end.

Local Lemma ev_stores_avoid_step {F} p(s:state 64 F) q u se:
ev_stores_avoid se p=true ->sok se s ->lchild p s q u ->
exists se',ev_stores_avoid se' q=true /\sok se' u.
Proof.
intros Check Shape Step;destruct Step;cbn[ev_stores_avoid]in Check.
- exists((x,sh)::se);split;[exact Check|exact(sok_cons _ _ _ _ _ Shape(eq_sym H0))].
- exists se;apply andb_true_iff in Check;tauto.
- exists se;apply andb_true_iff in Check as[_ Right];split;[exact Right|].
exact(sok_SP se s u Shape(run_keeps_shapes(p,s)None u H (or_introl eq_refl))).
- exists se;apply andb_true_iff in Check as[Left Right];split;[destruct(negb _);assumption|exact Shape].
- exists se;exact(conj Check Shape).
- exists se;split;[exact Check|].
exact(sok_SP se(dec_clock s)u Shape(run_keeps_shapes(p,dec_clock s)r u H2
ltac:(destruct H3 as[->| ->];[left|right;right];reflexivity))).
- exists(srem key se);split;[exact Check|].
apply(sok_rem se s _ key Shape);intros x Apart.
rewrite set_var_key by(intro Eq;apply Apart;exact(eq_sym Eq));reflexivity.
- exists((key,sh)::se);split;[exact Check|].
exact(sok_cons se(set_locals(locals s)u)key sh val Shape H1).
Qed.

Local Lemma ev_stores_avoid_at {F} root(start s:state 64 F) se p:
ev_stores_avoid se root=true ->sok se start ->lreach root start p s ->
exists se',ev_stores_avoid se' p=true /\sok se' s.
Proof.
intros Check Shape At.
induction At as[|a u b t Path [se' [Ok Exact]] Edge];[exists se;auto|].
exact(ev_stores_avoid_step a u b t se' Ok Exact Edge).
Qed.

Theorem lexical_ev_store_avoids {F} root(start s:state 64 F) se dst value offset v:
ev_stores_avoid se root=true ->sok se start ->
lreach root start (Store dst value) s ->
ev_offset dst=Some offset ->eval s value=Some v ->
w2n offset+8*LENGTH(flatten v)<=280 /\forall i,List.In i watch_offsets ->i+8<=w2n offset \/w2n offset+8*LENGTH(flatten v)<=i.
Proof.
intros Check Shape At Offset Value.
destruct(ev_stores_avoid_at root start s se _ Check Shape At)as(se' & Test & Exact).
cbn[ev_stores_avoid]in Test;rewrite Offset in Test.
destruct(vsize se' value)as[count|]eqn:Size;[|discriminate Test].
rewrite(vsize_sound se' s value v count Exact Value Size).
apply andb_true_iff in Test as(Fit & Av);split;[apply N.leb_le;exact Fit|].
intros i I;unfold avoid_watch in Av;pose proof(proj1(forallb_forall _ _)Av i I)as Ai.
apply orb_true_iff in Ai as[A|A];apply N.leb_le in A;[left|right];exact A.
Qed.


Lemma frame_words_avoid(ev:word 64) k i ws:frame_record ev ->k+8*N.of_nat(length ws)<=280 ->i<280 ->
(i+8<=k \/k+8*N.of_nat(length ws)<=i) ->misses_words(ev+n2w i)%w(ev+n2w k)%w ws.
Proof.
intros R;destruct(frame_record_room ev R)as(Hi & Lo);revert k;induction ws as[|w ws IH];intros k Fit Small Out;[exact Logic.I|].
cbn[misses_words length]in *;split.
- intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !frame_slot_offset in Eq;
try(unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia);lia.
- assert(Step:(ev+n2w k+byte.bytes_in_word)%w=(ev+n2w(k+8))%w).
{ change(byte.bytes_in_word:word 64)with(n2w 8:word 64);rewrite <-WORD_ADD_ASSOC,word_add_n2w;reflexivity. }
rewrite Step;apply IH;lia.
Qed.

Local Opaque evaluate guest_table.
Example helpers_watch_checked:forallb(fun f=>
evm_quiet_fn f && leaves_active f && ev_stores_avoid(params f)(ep_bodyof f) &&
checked_frame_control frame_write (arithmetic_reader 5)(ep_bodyof f) &&
globals_check(strlit "evm_empty")(routine_keeps_global(strlit "evm_empty")3)(ep_bodyof f))finish_frame_helpers=true.
Proof. vm_compute;reflexivity. Qed.


Lemma watch_above_child(child prev parent a:word 64):
frame_record parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->parent_watch parent prev a ->w2n child+280<=w2n a.
Proof.
intros(Lp & Hp & _) Gc Gp W;change(w2n parent+280<=2965299200)in Hp.
destruct W as[([(off & L & ->)|Hi] & _)|(i & I & ->)].
- rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- lia.
- rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];lia);lia.
Qed.

 
Theorem finish_helper_watch {F}(fin x z:state 64 F) f args body ls rt r cur child parent prev:
member_name finish_frame_helpers f=true ->mapped x ->active_child x cur ->(cur=child \/cur=parent) ->
frame_record child ->frame_record parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->
watch_kept fin x parent prev ->QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->watch_kept fin z parent prev.
Proof.
intros Pick M Ev Which FrC FrP Gc Gp(W & Em)Enter Run Flow.
apply existsb_exists in Pick as(g & In & Same);apply bool_decide_spec in Same;subst g.
pose proof(proj1(forallb_forall _ _)helpers_watch_checked f In)as Static.
repeat rewrite andb_true_iff in Static.
destruct Static as((((Quiet & Active) & Avoid) & Checked) & EmptyK).
pose proof(ep_entry_body x f args body ls rt(proj1 M)Enter)as Name;rewrite <-Name in Avoid,Checked,EmptyK.
destruct(quiet_call_finishes_as_return x z f args body ls rt r(proj1 M)Quiet Enter Run Flow)as(rv & ->).
set(en:=set_locals ls(dec_clock x))in *.
split.
- intros a A;rewrite <-(W a A);change(memory z a=memory en a).
set(P:=fun u:state 64 F=>memory u a=memory en a).
refine(checked_lexical_frame_control body en P(proj1 M)frame_write(arithmetic_reader 5)_ _ body Checked en z _(lr0 _ _)Run Logic.I eq_refl).
+ intros q u name actual p locals sh At Here Read(vs & Args & Look & Tick)t v Body Word.
pose proof(lreach_code body en q u(proj1 M)At)as Cu;rewrite Cu in Look.
pose proof(arithmetic_reader_sound 5 name Read vs p locals sh Look(set_locals locals(dec_clock u))t _ Cu Body)as Data.
exact(eq_trans(f_equal(fun d=>fst d a)Data)Word).
+ intros q Good u t o At E End Word;destruct q;cbn[frame_write]in Good;try discriminate Good.
destruct(ev_offset e)as[k|]eqn:Off in Good;[|discriminate Good].
destruct(store_step _ _ _ _ _ E)as[(_ & ->)|(_ & dst & val & mem & Dst & Val & Write & ->)];[exact Word|].
refine(eq_trans _ Word);refine(misses_words_sound _ _ _ _ _ _ _ Write).
pose proof(proj1 active_writer_table)as Closed.
pose proof(allowed_callee _ _ Closed _ _ _ _ _ _(proj1 M)Enter Active)as Keep.
pose proof(proj2(reached_keeps_key _ _ Closed body en _ _(proj1 M)Keep(lreach_reached _ _ _ _ At)))as G.
rewrite(ev_offset_eval u e k cur dst Off(eq_trans G Ev)Dst).
destruct(lexical_ev_store_avoids body en u(params f)e e0 k val Avoid(Qqy.entry_sok x f args body ls rt(proj1 M)Enter)At Off Val)as(Fit & Av).
rewrite LENGTH_length in Fit,Av.
destruct Which as[-> | ->].
* apply(frame_words_miss child a(w2n k)(flatten val)FrC Fit);right;exact(watch_above_child child prev parent a FrP Gc Gp A).
* destruct A as[Obs|(i & I & ->)].
-- apply(frame_words_miss parent a(w2n k)(flatten val)FrP Fit);exact(observation_outside parent prev a Gp(proj1 Obs)).
-- apply(frame_words_avoid parent(w2n k)i(flatten val)FrP Fit);[destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];lia|exact(Av i I)].
- pose proof(globals_check_sound(strlit "evm_empty")_(routine_keeps_global_sound(strlit "evm_empty")3)body EmptyK en z _(proj1 M)Run)as Ge.
destruct Em as(w & Ew);exists w;rewrite Ge;exact Ew.
Qed.
End Q4j.

Module Q5C.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import QbP QaK QJ Qaf QN QT QIq Qqo Qaq QZ Qb5 QQ ProtectedGlobal Qah QeK QeM QdO Qbp Qag QgQ QdK QeT Qg9 Qqy Qkx QK7 QcM Qcn Qa9 Qan Qaa Qbt QbH QkK Qa4 QY Qru.
Import panSem.
Import Qg9 Qla Qcj.
Import Qel QIS QZW QeY QG.
Import Qmg Qvk Qbg.
Import Qr1 QLS QKe QBt QGD QJm QPA Qbt QbC Qa4 QaK QbL QU QN QT Qaf Qab QQ Qlj QeP QaE QiL QY QaU ProtectedGlobal QIq Qqo Qan Qaw Qas Qb5 Qf2 Qkx QkK QbS Qbp Qad Qae QaD Qac Qaq.
Import QJQ Q3J Q2N QG5 QaG Qft QPI QXb QbE Q2n Q3K Q3L Qvg QIw Qaj.
Import Qci QaL Qag Q3X QeK Qay Qah QcM Qdb QjL QdO QRL QJ.
Import Qa9 QXs Qaa Q1f QlY QjA QaM QXr Qui.
Import lemmas.
Import QT QN QU QbO Qc7 QhE Qaq QaK QhP Qec QaS Qbf QJ Qac.
Import Qaw Qcm Qbk QQ ProtectedGlobal Qad Qaa.
Import QeP Qfd.
Import Qiw QiD Qej QY QZ.
Import Qf2 Qea Qel Qbt Qan Qbg Qa7 Qab Qaf.
Import QdV Qee QbL QaU Qjf QaO QaF QbC.
Import Qii QdN.
Import QpR Qg0 Qim QiR QiH Qb5 QaW Qhp Qir Qmu Qd6 QpN RunInvCont QmA QpW Qic Qpa.
Import SiteEm QnW Qot QiC Qiy QiJ QjU Qay QcM QoR PlacedSites Qm5 QlP HandlerFam3 Qnf QoF Qah QnR CoreSites2 Qon QoM Qkx Qm7 QlM QiG Qox Qov QeK Qa4 Qae Qax Qat QbP Qcj Qbq Qa9 QoV Ql1 Qlc Qoe Qaj QhI QeB QhH Qbp QoK QoI Qf3 Qoh Qao Qag QnF QgS Qe5 QnV QoN Qc0 QbA Qjk Qa6 QdR QkJ Qls QjR Qpn Qoy QeF QdD Qa1 QaG Qmp Qo5 Qjv QhC Qa8 QoX Qoz QoQ Qkj CoreSites3 QaT QaA Qnc Qbo Qdv QbH Qom.
Import alignment.
Import alist.
Import QG QT QN QQ QbL QY Qeq Qc7 QoP QaK Qco QaS QJ Qaf QhT QbM QdL QaF QaO QbB Qca QbA Qlu QBb Qac QaA Qau Qao QU.
Import Qaw.
Import Qk4 QaU Qhp Qea Qaq QZ Qmk Qc5 Qbf QiO QaB QDJ Qag QbO QdV.
Import QC8 Qg1 Qrk Qmt Qaa QjL Qu4 Qa0 QpT Qec QF8 QDI QsI Qaj.
Import QZV Qok Qah.
Import Qem QaT Qc2 Qa4 QAS QKb.
Import QdB Qhi QaQ Qbk Qad Qae QaY.
Import QbS Q21 QZe QRL QJm Qb5 QbH Qf2 Qkx QkK QdO QGD QW4 Q1U QIq Qqo Qab Qan Qbt QbC QqV Qbg.

Import QIw Q25 Q4i QZK QZq Qvg QeM.
Import extra.
Import Q26 QZY.
Import Q1I QkK QbH Qkx Qi0 QbL QGD Qmg Qa9.
Import QK7 QcM Qnl QlM Qfg.
Import Qan.

Import Q4j QKB QHC QJm Qru QHP.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Theorem finish_release_watch {F}(fin x z:state 64 F) f args body ls rt r parent prev:
finish_release f=true ->mapped x ->watch_kept fin x parent prev ->QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->watch_kept fin z parent prev.
Proof.
intros R M(W & Em)Enter Run Flow.
assert(Release:exists key,release_entry f key /\key<>strlit "evm_empty" /\evm_quiet_fn f=true).
{ apply orb_true_iff in R as[R|R];apply bool_decide_spec in R;subst f.
- exists(strlit "scratch_ptr");split;[exact scratch_release_decl|split;[intro E;injection E as E;discriminate E|reflexivity]].
- exists(strlit "frame_mem_ptr");split;[exact frame_release_decl|split;[intro E;injection E as E;discriminate E|reflexivity]]. }
destruct Release as(key & Decl & Away & Quiet).
destruct(quiet_call_finishes_as_return x z f args body ls rt r(proj1 M)Quiet Enter Run Flow)as(rv & ->).
destruct Enter as(vs & Args & Look & Tick);rewrite(proj1 M)in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Decl Look)as(mark & -> & Arg & ->).
destruct(release_body_effect key(set_locals ls(dec_clock x))z mark rv Arg Run)as(G & Mem).
split.
- intros a A;rewrite Mem;exact(W a A).
- destruct Em as(w & Ew);exists w;rewrite G,FLOOKUP_UPDATE.
destruct(decide(key=strlit "evm_empty"))as[E|_];[contradiction|exact Ew].
Qed.

 
Definition finish_rest f:=finish_allow f=true /\member_name finish_frame_helpers f<>true /\finish_release f<>true /\f<>strlit "frame_exception".
End Q5C.

Module Q5D.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qmp Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Import Parameters.
Import Qaw Qcm Qbk QQ ProtectedGlobal Qad Qaa.
Import QeP Qfd.
Import Qiw QiD Qej QY QZ.
Import Qf2 Qea Qel Qbt Qan Qbg Qa7 Qab Qaf.
Import QdV Qee QbL QaU Qjf QaO QaF QbC.
Import Qii QdN.
Import QpR Qg0 Qim QiR QiH Qb5 QaW Qhp Qir Qmu Qd6 QpN RunInvCont QmA QpW Qic Qpa.
Import SiteEm QnW Qot QiC Qiy QiJ QjU Qay QcM QoR PlacedSites Qm5 QlP HandlerFam3 Qnf QoF Qah QnR CoreSites2 Qon QoM Qkx Qm7 QlM QiG Qox Qov QeK Qa4 Qae Qax Qat QbP Qcj Qbq Qa9 QoV Ql1 Qlc Qoe Qaj QhI QeB QhH Qbp QoK QoI Qf3 Qoh Qao Qag QnF QgS Qe5 QnV QoN Qc0 QbA Qjk Qa6 QdR QkJ Qls QjR Qpn Qoy QeF QdD Qa1 QaG Qmp Qo5 Qjv QhC Qa8 QoX Qoz QoQ Qkj CoreSites3 QaT QaA Qnc Qbo Qdv QbH Qom.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Import Qkj SiteEm QnW QoQ Qot QiC Qiy QiJ QjU Qay QcM QoR PlacedSites Qm5 QlP HandlerFam3 Qnf QoF Qf3 Qah QnR CoreSites2 Qon QoM Qkx Qm7 QlM Qjk CoreSites3 Qnc QhC Qa8 QiG Qox Qov QeK Qa4.

Import QkK QoX.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.

 
Definition off_frame(ev a:word 64):=forall k,144<=k ->k+8<=232 ->a<>(ev+n2w k)%w.

Lemma ev_store_w {F} k ve(s t:state 64 F) r(ev a:word 64):evaluate(panLang.Store(gas_addr(strlit "ev")k)ve,s)=(r,t) ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->(forall v,eval s ve=Some v ->exists w,v=ValWord w) ->144<=k ->k+8<=232 ->
frame_record ev ->off_frame ev a ->
(r=Some Error \/r=None) /\memory t a=memory s a /\locals t=locals s /\globals t=globals s /\code t=code s.
Proof.
intros E Ev Vw K1 K2 Fr Ha;destruct(store_step _ _ _ _ _ E)as[(-> & ->)|(-> & dst & v & m & D & V & M & ->)];
[split;[left;reflexivity|repeat split]|].
split;[right;reflexivity|].
rewrite(gas_address_eval s _ ev k Ev)in D;injection D as <-.
destruct(Vw v V)as(w & ->).
cbn[memory set_memory locals globals code];repeat split;try reflexivity.
refine(misses_words_sound _ _ _ _ _ _ _ M);cbn;split;[exact(Ha k K1 K2)|exact Logic.I].
Qed.

 
Theorem set_retdata_wkeep {F}(s t:state 64 F)(ev rec nv rd cp hp ew:word 64) ret:code s=guest_table ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(locals s)(strlit "n")=Some(ValWord nv) ->w2n nv+40<dimword 64 ->
gas_cell s ev 144=panSem.Word rd ->gas_cell s ev 216=panSem.Word cp ->(w2n cp=0 \/w2n rd+w2n cp<=w2n rec) ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=scratchStart ->scratchStart<=w2n rec ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord ew) ->frame_record ev ->w2n rec+104<=w2n ev ->
evaluate(function_body guestFn_set_retdata,s)=(Some(panSem.Return ret),t) ->forall a,w2n rec<=w2n a ->off_frame ev a ->memory t a=memory s a.
Proof.
intros C Ev Ln Nfit R144 R216 Old Hp Hpl Fl Emp Fr B E a Up Ha.
pose proof(w2n_lt rec)as Rlt.
assert(Dw:dimword 64=18446744073709551616)by reflexivity.
unfold function_body in E;cbn[guestFn_set_retdata body]in E.
destruct(seq_some _ _ _ _ _ E)as[E1|(m & E1 & E2)].
-  
apply returned_if_yes in E1.
destruct(seq_some _ _ _ _ _ E1)as[Es|(m1 & Es & E1')];
[destruct(ev_store_w 144 _ _ _ _ _ a Es Ev(vw_global _ _ _ Emp)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(ev_store_w 144 _ _ _ _ _ a Es Ev(vw_global _ _ _ Emp)ltac:(lia)ltac:(lia)Fr Ha)as(_ & M1 & _ & G1 & _).
assert(Ev1:FLOOKUP(globals m1)(strlit "ev")=Some(ValWord ev))by(rewrite G1;exact Ev).
destruct(seq_some _ _ _ _ _ E1')as[Es2|(m2 & Es2 & E2')];
[destruct(ev_store_w 152 _ _ _ _ _ a Es2 Ev1(vw_const _ _)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(ev_store_w 152 _ _ _ _ _ a Es2 Ev1(vw_const _ _)ltac:(lia)ltac:(lia)Fr Ha)as(_ & M2 & _ & G2 & _).
assert(Ev2:FLOOKUP(globals m2)(strlit "ev")=Some(ValWord ev))by(rewrite G2;exact Ev1).
destruct(seq_some _ _ _ _ _ E2')as[Es3|(m3 & Es3 & E3')];
[destruct(ev_store_w 216 _ _ _ _ _ a Es3 Ev2(vw_const _ _)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(ev_store_w 216 _ _ _ _ _ a Es3 Ev2(vw_const _ _)ltac:(lia)ltac:(lia)Fr Ha)as(_ & M3 & _ & _ & _).
destruct(return_mem _ _ _ _ E3')as(Mt & _);rewrite Mt,M3,M2,M1;reflexivity.
- destruct(ifskip_none _ _ _ _ E1)as(g1 & G1 & [(_ & Ex)|(Z1 & ->)]).
{ exfalso;destruct(seq_none _ _ _ _ Ex)as(x1 & _ & Ex1);destruct(seq_none _ _ _ _ Ex1)as(x2 & _ & Ex2);
destruct(seq_none _ _ _ _ Ex2)as(x3 & _ & Ex3);destruct(return_mem _ _ _ _ Ex3)as(_ & N);exact(N eq_refl). }
assert(Nz:w2n nv<>0).
{ intro Z0;assert(Nv:nv=n2w 0)by(rewrite <-(n2w_w2n nv),Z0;reflexivity);subst nv.
cbn[eval]in G1;rewrite Ln in G1;cbn in G1;injection G1 as G1;subst g1;vm_compute in Z1;discriminate Z1. }
destruct(returned_decl _ _ _ _ _ _ _ E2)as(cv & u1 & Ecv & E3 & ->).
pose proof(ev_load _ ev 216 _ cp Ev Ecv R216)as ->.
destruct(returned_decl _ _ _ _ _ _ _ E3)as(dv & u2 & Edv & E4 & ->).
assert(Ev1:FLOOKUP(globals(set_var(strlit "cap")(ValWord cp)s))(strlit "ev")=Some(ValWord ev))by exact Ev.
pose proof(ev_load _ ev 144 _ rd Ev1 Edv R144)as ->.
cbn[memory set_locals].
set(x2:=set_var(strlit "dst")(ValWord rd)(set_var(strlit "cap")(ValWord cp)s))in E4.
assert(Ln2:FLOOKUP(locals x2)(strlit "n")=Some(ValWord nv))by(unfold x2;rewrite !setv_other by discriminate;exact Ln).
assert(Lc2:FLOOKUP(locals x2)(strlit "cap")=Some(ValWord cp))by(unfold x2;rewrite setv_other by discriminate;exact(setv_here _ _ _)).
assert(Ld2:FLOOKUP(locals x2)(strlit "dst")=Some(ValWord rd))by exact(setv_here _ _ _).
assert(Ev2:FLOOKUP(globals x2)(strlit "ev")=Some(ValWord ev))by exact Ev.
assert(C2:code x2=guest_table)by exact C.
assert(Hp2:FLOOKUP(globals x2)(strlit "heap_ptr")=Some(ValWord hp))by exact Hp.
eapply returning_sequence in E4;[|vm_compute;reflexivity];destruct E4 as(w & E5 & E6).
assert(Inv:memory w a=memory s a /\code w=guest_table /\FLOOKUP(globals w)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(locals w)(strlit "n")=Some(ValWord nv) /\exists d,FLOOKUP(locals w)(strlit "dst")=Some(ValWord d) /\w2n d+w2n nv<=w2n rec).
{ destruct(ifskip_none _ _ _ _ E5)as(g2 & G2 & [(Nz2 & Et)|(Z2 & ->)]);rewrite(cmp_eval _ _ _ _ cp nv Lc2 Ln2)in G2;injection G2 as G2.
- destruct(seq_none _ _ _ _ Et)as(m1 & Eac & Est).
destruct(acall_none _ _ _ _ _ Eac)as(ba & lsa & rta & va & za & Ena & Eba & ->).
assert(Ar:extra.OPT_MMAP(eval x2)[Op asm.Add[Var Local(strlit "n");Const(n2w 8)]]=Some[ValWord(nv+n2w 8)%w]).
{ cbn[extra.OPT_MMAP eval];rewrite Ln2;cbn;rewrite ?(proj1 WORD_ADD_0);reflexivity. }
destruct(alloc_dest x2 za _ ba lsa rta(nv+n2w 8)%w va C2 Ena Ar(ex_intro _ hp(conj Hp2 Hpl))Eba)as(pp & -> & Bd).
assert(Dal:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)))by(vm_compute;reflexivity).
destruct(entry_locals x2 _ _ ba lsa rta _ _ _ _ C2 Dal Ena Ar)as(-> & ->).
lazymatch type of Eba with evaluate(_,?en)=_=>
destruct(heap_alloc_return en za(nv+n2w 8)%w(ValWord pp)(C2:code en=guest_table)
ltac:(unfold has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Eba)
as(hq & _ & _ & _ & _ & Mza & Gza) end.
rewrite wadd in Bd by(change(w2n(n2w 8:word 64))with 8;lia);change(w2n(n2w 8:word 64))with 8 in Bd.
set(m1:=set_var(strlit "dst")(ValWord pp)(set_locals(locals x2)za))in Est.
assert(Lm1:FLOOKUP(locals m1)(strlit "n")=Some(ValWord nv))by(unfold m1;rewrite setv_other by discriminate;exact Ln2).
assert(Ldm:FLOOKUP(locals m1)(strlit "dst")=Some(ValWord pp))by exact(setv_here _ _ _).
assert(Evm:FLOOKUP(globals m1)(strlit "ev")=Some(ValWord ev))by(unfold m1;cbn[globals set_var set_locals];rewrite Gza;exact Ev2).
assert(Mm1:memory m1=memory x2)by(unfold m1;cbn[memory set_var set_locals];exact Mza).
assert(Cm1:code m1=guest_table)by(unfold m1;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eba);exact C2).
destruct(seq_none _ _ _ _ Est)as(m2 & Es1 & Es2).
destruct(ev_store_w 144 _ _ _ _ _ a Es1 Evm(vw_local _ _ _ Ldm)ltac:(lia)ltac:(lia)Fr Ha)as(_ & M2 & L2 & G2' & C2').
assert(Evm2:FLOOKUP(globals m2)(strlit "ev")=Some(ValWord ev))by(rewrite G2';exact Evm).
destruct(ev_store_w 216 _ _ _ _ _ a Es2 Evm2(vw_local _ _ _ ltac:(rewrite L2;exact Lm1))ltac:(lia)ltac:(lia)Fr Ha)as(_ & M3 & L3 & G3 & C3).
split;[rewrite M3,M2,Mm1;reflexivity|].
split;[rewrite C3,C2';exact Cm1|].
split;[rewrite G3;exact Evm2|].
split;[rewrite L3,L2;exact Lm1|].
exists pp;split;[rewrite L3,L2;exact Ldm|change scratchStart with 2952790016 in *;lia].
- pose proof(cmp_false asm.Lower cp nv g2 G2 Z2)as Fq;cbn[asm.word_cmp]in Fq.
assert(Le:w2n nv<=w2n cp).
{ destruct(N.le_gt_cases(w2n nv)(w2n cp))as[L|Lt];[exact L|apply(proj2(WORD_LO cp nv))in Lt;rewrite Lt in Fq;discriminate Fq]. }
split;[reflexivity|split;[exact C2|split;[exact Ev2|split;[exact Ln2|exists rd;split;[exact Ld2|lia]]]]]. }
destruct Inv as(Mw & Cw & Evw & Lnw & d & Ldw & Bdw).
eapply returning_sequence in E6;[|vm_compute;reflexivity];destruct E6 as(w2 & Em & E7).
destruct(call_none _ _ _ _ Em)as(bm & lsm & rtm & vm & zm & Enm & Ebm & ->).
assert(Av:memcpy_avoids w[Var Local(strlit "dst");Var Local(strlit "p");Var Local(strlit "n")]a).
{ intros d0 s0 n0 A;destruct(mmap3 _ _ _ _ _ _ _ A)as(A1 & _ & A3).
cbn[eval]in A1,A3;rewrite Ldw in A1;rewrite Lnw in A3;injection A1 as <-;injection A3 as <-.
rewrite Dw in *;split;[lia|split;[lia|right;lia]]. }
pose proof(mc_keep w zm _ bm lsm rtm _ a Cw Enm Av Ebm)as Mz.
set(w2:=set_locals(locals w)zm)in E7.
assert(Pk:preserves_key(strlit "ev")7(strlit "memcpy")=true)by(vm_compute;reflexivity).
assert(Evw2:FLOOKUP(globals w2)(strlit "ev")=Some(ValWord ev)).
{ unfold w2;cbn[globals set_locals].
pose proof Enm as(vsm & _ & Lkm & _);rewrite Cw in Lkm.
rewrite(preserves_key_sound(strlit "ev")7(strlit "memcpy")Pk vsm _ _ _ Lkm(set_locals lsm(dec_clock w))zm _ Cw Ebm);exact Evw. }
assert(Lnw2:FLOOKUP(locals w2)(strlit "n")=Some(ValWord nv))by(unfold w2;cbn[locals set_locals];exact Lnw).
destruct(seq_some _ _ _ _ _ E7)as[Es|(m4 & Es & Er)];
[destruct(ev_store_w 152 _ _ _ _ _ a Es Evw2(vw_local _ _ _ Lnw2)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(ev_store_w 152 _ _ _ _ _ a Es Evw2(vw_local _ _ _ Lnw2)ltac:(lia)ltac:(lia)Fr Ha)as(_ & M4 & _).
destruct(return_mem _ _ _ _ Er)as(Mt & _);rewrite Mt,M4;unfold w2;cbn[memory set_locals];rewrite Mz;exact Mw.
Qed.

 
Theorem memcpy_wkeep {F}(x z:state 64 F) args p ls rt o(ev rec d src n:word 64):code x=guest_table ->
entry_call x(strlit "memcpy")args p ls rt ->extra.OPT_MMAP(eval x)args=Some[ValWord d;ValWord src;ValWord n] ->
w2n n+32<dimword 64 ->w2n d+w2n n<=dimword 64 ->
evaluate(p,set_locals ls(dec_clock x))=(o,z) ->forall a,w2n d+w2n n<=w2n a ->memory z a=memory x a.
Proof.
intros C En A Nb Db Run a Up.
assert(Av:memcpy_avoids x args a).
{ intros d' src' n' A';rewrite A in A';injection A' as <- <- <-;split;[exact Nb|split;[exact Db|right;lia]]. }
exact(run_memory_cell p(set_locals ls(dec_clock x))a C(memcpy_summary x args p ls rt a C En Av)(p,set_locals ls(dec_clock x))(reached_root _ _)(Qbo.checked_callee _ _ _ _ _ _ C En)o z Run).
Qed.
End Q5D.

Module Q5e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qg9 Qyb Qjr QhL Qay QgU Qcg QaN QA6 Qbh QbH.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcm Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeP Qjf Qee QbL.
Import Qfd QaF QaO Qaj QeB Qim Qa4 Qiw QiD Qej.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdV Qir QbC Qag Qii QiR QdN Qhp Qbp Qm5 Qnf PlacedSites.
Import QpR QnR Qox Qg0 Qmu Qd6 Qa6 Qc0 QbA QpN RunInvCont Qov.
Import QeK QmA SiteEm QoI QoK QoN QpW Qic Qf3.
Import Qoh Qpa Qkj QnW QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoF CoreSites2 Qon QoM Qkx Qm7 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qoe QhI QnF QgS QnV QdR QkJ Qls QjR.
Import Qpn Qoy QeF QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qta Qtf Qla QxO Qu6 Qbz Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgg QAO QwS QAq QAD Qr6 QcU QAG QA5 QsR.
Import QrF Qs1 Qe8 Qcr Quy Qgt Qf9 QbF Qh2 QwW.
Import QvR Qwe Qwr Qsh Qp2 Qba QqL Qp9 Qd9 Qap.
Import QaV Qak QaP QbX Qbb QpH Qbc Qob Qpg QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtr Qkk Qcb Qwg Qdx.
Import Qxu Qai Qnq Qh8 QfE QcL QeG Qxb QjK QbN.
Import QwE QeT Qes Qbm QgH QaH Qf1 Qq5 Qqv Qwn Qch QjE.
Import QAs Qx9 QAx Qne Qau Qpi QsM Qwc Qhe Qw2.
Import QxM QzW Qbn Qda Qdj QhS Qcs Qn7 QlF QaM QcY QlO.
Import QkI Qhb Qca QnT Qfg Qcn QtB QqR Qr7 QpQ Qr9.
Import QwN Qj8 QnX QnS QuU QxG QwO QxT Qg8 Qw1 QdT QqD.
Import Quu QvS QxH Qy0 Qo4 Qzs LowCells Qzz QzA Qy1 Qy6 Qi7.
Import QbE QyG QzP QyH Qh1 QuD QAp Qav QcI.
Import QdX QAW QAP QzX QAo QmE Qk7 QyM QA4 QA3 QcC.
Import Qd2 Qbd QbJ QbT Qas Qaz Qik Qbx Qeu Qky QaY Qfx.
Import QzR QxU Qb6 Qqx Qdu QfF Qcd Qbr Qbv Qoj Qn5 QtI.
Import QvB Qn6 Qmw QwG Qx1 QdH QnU QnO Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdp Qv0 Qhw Qpx Qvc Qlp Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrm Qws Qar QaD QbG QAU Qfp QeA.
Import QfV QfN QaL QbY Qfa QbI Qcz Qew Qfc QaZ Qa5 QcH.
Import QdF Qbw Qdl Qdh QdP Qb9 QdA QdZ Qdc QcN QeJ.
Import QdU Qex Qfi Qc9 Qfm Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5.
Import QeV Qgc Qge Qf7 Qgf Qgn Qgl Qgm Qfr Qek Qgp Qgi.
Import Qc1 QfW QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb3 Qga Qfz QgG Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeO Qb2 Qgr Qc4 QcV QdM QeH Qet QdC Qe0.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeL Qfk Qb8 Qil Qe9.
Import QcB QcX Qe3 Qff Qia Qfy QjM QcJ QqA QbQ QAV Qk9.
Import QAt QqO.
Import Qlb.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QAT QBs QBH QBo QCv QC3.
Import QBZ QCD QvC QCF QC4 QCG QDf.
Import QkS QDr Qpl QCE QC2 QDb.
Import QnL QCs QCr QC1 Qjo QkW QiT QbV Qkq Qdy QBn.
Import QeU QkU QgP QdS Qhn QaB QjG Qiv Qig Qkn Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 Qez Qgb.
Import Qj6 QiY QlD Qkp QaI QeR QdQ QkV QaC Ql5 Qmv.
Import Qa0 Qd0 Qci Qld QjD Qjh Qer QlZ QlT Qk5 Qmj.
Import Qmi QmW Qml Qmr Qmn QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlW QjY Qmq Qny QlE Qnm QnD.
Import QnE QnH QmL QkM Qie Qit Qkr Qjl Qjs QlS Qtt QlA.
Import Qih Qsd Qsr QgY QbM Qs0 Qsl QtG Quh QuP.
Import QBy QBE QrH QBQ QlU QBG QCf QDc QlQ QhT QCK QDp.
Import Qj4 Qco QeX Qck QgN QeQ Qcy Qcv QkN QbD Qfe.
Import QgO Qlq Qm3 Qnb QhX QcD Qk0 Qjb QeZ QoL Qn3 Qu1.
Import QmX QmV Qns Qhk Qrj QrJ QpL QdK Qem Qqd Qpd.
Import QDK QDF.
Import QCX Qtq Qs9 QDg QDq Qlv QCj QBI Qmh QDh QmS.
Import QhN Qlx Qsp Qux QlG.
Import QDL Qlt.
Import Parameters SourceSemantics.
Import option.
Import QCL QoW QCd Qdb QBg QA1 QAu Qzp Qtu QAL Qo7 Qly.
Import Qbs Qyz QuR Qut QA0 Qcc QsE QCJ Qjt Qli QtQ Qq1.
Import Qvu Qzm QCp QCS QsF Qsv.
Import QrQ Qx5 QCI QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfZ Qjc Qgd QjC Qj9 Qka QhF Qe7 Qcf.
Import QcE QcS Qib Qfq QhO Qg3 QeN Qkb Qg2 QjQ Qkg Qeb.
Import Qgh QiK QjN Qkh Qki QjS Qei Qe4 QcQ.
Import Qdt QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qll QmO QkP Qj1 Qrb QjB Qqh Qi8 Qod QiS.
Import Qt7 Qpq Qww QwK QwL QwQ Qwq Qwl QDP.
Import Qno QqQ Qc1.
Import QsP QrZ Qrv QpC.
Import Qy7 QDX.
Import QDG Qnd Ql4 QnQ Qjg QDs LinRel Qxi Qvs QwT Qx2 LinDom.
Import Qyp Qzk QDi.
Import QD8 Quv Qr5 QBh Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qwz QyW QzZ QAI QjT QqF QxV.
Import QeM Qm9 QrI Qu5 QCw QBC RmdEffect ShaEffect.
Import QD9.
Import QDY QCB Qlt Qno QqQ Qc1 Qpl.
Import Qvb Qyk Qx7 Qma QCu QDx QmK Qv8 Qp3 QyQ Qoo.
Import Qpv QyB Qyw QC5 QA2 QCU Qyg QDy QCT QDz QyR.
Import QDS QBP Qqy QAB QDR QtV QDE QDa QEa.
Import Qn8 Qui QD3 QEb QCM QEl Qyd QEp QpS QEc.
Import QoW Qg9 Qla QjR Qcj Qa9 Qdv Qo4.
Import QcE QlB Qn0 Qji QjP QcS Qad QaD Qi1 Qgy Qdw Qdt QY.
Import Qdg Qmx QaW Qay Qbo QcM.
Import Classical.

Import Quw Qha QcP Qbn QlQ Qjg.

Import QbU QlG Qap.
Import QnM.
Import QxN QEd Qa3.
Import QBi QAe Qvo Qc6 Qbh QBJ Qbv.
Import QBR Qwj Qzx QDj Qzn Qvq Qf8 Qph Qog Qt6 Qqf.
Import QsQ Qxe QxW Qsc QpS Qlr QgW.
Import QFG QBc QFb QzJ QcR QCi QB8 QCq Qht QAN Qri.
Import QxI.
Import Qar Qbl QbT Qbd Qbi.
Import QbK Qb0.
Import QEh.
Import QCh Qbx QiS QaH.
Import Qhq QyA QAH Qxh QfL Qbb QuG QFc QqG Qwt.
Import QE8.
Import Qs3 QzF QsA Qj3 Qam.
Import QF0 QyI.
Import QGC.
Import Qa2 Qd1 Qh3.
Import Qyh.
Import QC6 QxA QzS QlK.


Import QEY QGu Qbe.
Import QGO.
Import QG4 QDT QBW.
Import QAC Qtd QzY.
Import QF5 QHk.
Import QzL QGL Qjq.
Import QFf Qfw QlH.
Import QGM QHl QBA Qos.
Import QGT QiX Qlw Qh4.
Import QH9 QHo QHb QG8 QoH.
Import Qdl QaJ Qb9 QaR Qpq.
Import QId QvM QCN Qoa Qdi.
Import QIv Qv2 Qw7 Qwp QIB QkW QuH QFN.
Import QZo QKL.

Import Qn8.
Import QAM Qwm.
Import QWC.
Import QeM QgQ QdK QeT Qqy QK7 Qcn Qru.
Import Qg9 Qla.
Import QIS QZW QeY.
Import Qmg Qvk.
Import Qr1 QLS QKe QBt QPA Qlj QaE QiL Qas QaD.
Import QJQ Q3J Q2N QG5 Qft QPI QXb QbE Q2n Q3K Q3L Qvg QIw.
Import Qci QaL Q3X Qdb.
Import QXs Q1f QlY QjA QaM QXr Qui.
Import QhE QhP.
Import Qcm ProtectedGlobal.
Import QeP Qfd.
Import Qiw QiD Qej.
Import Qel Qa7.
Import Qee Qjf.
Import Qii QdN.
Import QpR Qg0 Qim QiR QiH QaW Qir Qmu Qd6 QpN RunInvCont QmA QpW Qic Qpa.
Import SiteEm QnW Qot QiC Qiy QiJ QjU Qay QcM QoR PlacedSites Qm5 QlP HandlerFam3 Qnf QoF QnR CoreSites2 Qon QoM Qm7 QlM QiG Qox Qov QeK Qax Qat QbP Qcj Qbq Qa9 QoV Ql1 Qlc Qoe QhI QeB QhH Qbp QoK QoI Qf3 Qoh QnF QgS Qe5 QnV QoN Qc0 Qjk Qa6 QdR QkJ Qls QjR Qpn Qoy QeF QdD Qa1 QaG Qmp Qo5 Qjv QhC Qa8 QoX Qoz QoQ Qkj CoreSites3 Qnc Qbo Qdv Qom.
Import QG QT QN QQ QbL QY Qeq Qc7 QoP QaK Qco QaS QJ Qaf QhT QbM QdL QaF QaO QbB Qca QbA Qlu QBb Qac QaA Qau Qao QU.
Import Qaw.
Import Qk4 QaU Qhp Qea Qaq QZ Qmk Qc5 Qbf QiO QaB QDJ Qag QbO QdV.
Import QC8 Qg1 Qrk Qmt Qaa QjL Qu4 Qa0 QpT Qec QF8 QDI QsI Qaj.
Import QZV Qok Qah.
Import Qem QaT Qc2 Qa4 QAS QKb.
Import QdB Qhi QaQ Qbk Qad Qae QaY.
Import QbS Q21 QZe QRL QJm Qb5 QbH Qf2 Qkx QkK QdO QGD QW4 Q1U QIq Qqo Qab Qan Qbt QbC QqV Qbg.

Import QIw Q25 Q4i QZK QZq Qvg QeM.
Import Q26 QZY.
Import Q1I QkK QbH Qkx Qi0 QbL QGD Qmg Qa9.
Import QK7 QcM Qnl QlM Qfg.
Import Qan.
Import Q4j QKB QJm Qru QHP.

Import Q5C QHC Qiw Qg0 QdV Qej QBt.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Example push_empty_checked:globals_check(strlit "evm_empty")(routine_keeps_global(strlit "evm_empty")6)(function_body guestFn_stack_push)=true.
Proof. vm_compute;reflexivity. Qed.

 
Lemma stack_push_watch {F}(fin x z:state 64 F) args body ls rt r cur base sp cap parent prev:
mapped x ->frame_record cur ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord cur) ->
gas_cell x cur 8=panSem.Word base ->gas_cell x cur 16=panSem.Word sp ->gas_cell x cur 232=panSem.Word cap ->
w2n sp<w2n cap ->w2n cap<=1024 ->w2n base+32*w2n sp+32<dimword 64 ->
(forall a,parent_watch parent prev a ->outside_interval(w2n base+32*w2n sp)32 a /\a<>(cur+n2w 16)%w) ->
watch_kept fin x parent prev ->QJ.entry_call x(strlit "stack_push")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->watch_kept fin z parent prev.
Proof.
intros M Fr Ev Base Sp Cap Room Lim Fit Sep(W & Em)Enter Run Flow.
destruct(stack_push_entry_width x args body ls rt(proj1 M)Enter)as(-> & Width).
set(en:=set_locals ls(dec_clock x))in *.
pose proof(globals_check_sound _ _(routine_keeps_global_sound _ 6)_ push_empty_checked en z _(proj1 M)Run)as Ge.
assert(Ez:empty_word z)by(destruct Em as(w & Ew);exists w;rewrite Ge;exact Ew).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- split;[|exact Ez];intros a A;destruct(Sep a A)as(O & N16);rewrite <-(W a A).
exact(returning_stack_push_frame en z cur base cap sp rv M Fr Ev Base Sp Cap Room Lim Fit Width Run a O N16).
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(caught_stack_push en z cur sp cap exn M Fr Ev Sp Cap ltac:(lia)Lim Run)as(_ & _ & Eq).
split;[|exact Ez];intros a A;rewrite <-(W a A);now rewrite(f_equal fst Eq:memory z=memory en).
Qed.
End Q5e.

Module QKG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qmp Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Import Parameters.
Import Qaw Qcm Qbk QQ ProtectedGlobal Qad Qaa.
Import QeP Qfd.
Import Qiw QiD Qej QY QZ.
Import Qf2 Qea Qel Qbt Qan Qbg Qa7 Qab Qaf.
Import QdV Qee QbL QaU Qjf QaO QaF QbC.
Import Qii QdN.
Import QpR Qg0 Qim QiR QiH Qb5 QaW Qhp Qir Qmu Qd6 QpN RunInvCont QmA QpW Qic Qpa.
Import SiteEm QnW Qot QiC Qiy QiJ QjU Qay QcM QoR PlacedSites Qm5 QlP HandlerFam3 Qnf QoF Qah QnR CoreSites2 Qon QoM Qkx Qm7 QlM QiG Qox Qov QeK Qa4 Qae Qax Qat QbP Qcj Qbq Qa9 QoV Ql1 Qlc Qoe Qaj QhI QeB QhH Qbp QoK QoI Qf3 Qoh Qao Qag QnF QgS Qe5 QnV QoN Qc0 QbA Qjk Qa6 QdR QkJ Qls QjR Qpn Qoy QeF QdD Qa1 QaG Qmp Qo5 Qjv QhC Qa8 QoX Qoz QoQ Qkj CoreSites3 QaT QaA Qnc Qbo Qdv QbH Qom.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Import Qkj SiteEm QnW QoQ Qot QiC Qiy QiJ QjU Qay QcM QoR PlacedSites Qm5 QlP HandlerFam3 Qnf QoF Qf3 Qah QnR CoreSites2 Qon QoM Qkx Qm7 QlM Qjk CoreSites3 Qnc QhC Qa8 QiG Qox Qov QeK Qa4.
Import QkK QoX.
Import asm.
Import Qg9 Qyb Qjr QhL Qay QgU Qcg QaN QA6 Qbh QbH.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcm Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeP Qjf Qee QbL.
Import Qfd QaF QaO Qaj QeB Qim Qa4 Qiw QiD Qej.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdV Qir QbC Qag Qii QiR QdN Qhp Qbp Qm5 Qnf PlacedSites.
Import QpR QnR Qox Qg0 Qmu Qd6 Qa6 Qc0 QbA QpN RunInvCont Qov.
Import QeK QmA SiteEm QoI QoK QoN QpW Qic Qf3.
Import Qoh Qpa Qkj QnW QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoF CoreSites2 Qon QoM Qkx Qm7 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qoe QhI QnF QgS QnV QdR QkJ Qls QjR.
Import Qpn Qoy QeF QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qta Qtf Qla QxO Qu6 Qbz Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgg QAO QwS QAq QAD Qr6 QcU QAG QA5 QsR.
Import QrF Qs1 Qe8 Qcr Quy Qgt Qf9 QbF Qh2 QwW.
Import QvR Qwe Qwr Qsh Qp2 Qba QqL Qp9 Qd9 Qap.
Import QaV Qak QaP QbX Qbb QpH Qbc Qob Qpg QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtr Qkk Qcb Qwg Qdx.
Import Qxu Qai Qnq Qh8 QfE QcL QeG Qxb QjK QbN.
Import QwE QeT Qes Qbm QgH QaH Qf1 Qq5 Qqv Qwn Qch QjE.
Import QAs Qx9 QAx Qne Qau Qpi QsM Qwc Qhe Qw2.
Import QxM QzW Qbn Qda Qdj QhS Qcs Qn7 QlF QaM QcY QlO.
Import QkI Qhb Qca QnT Qfg Qcn QtB QqR Qr7 QpQ Qr9.
Import QwN Qj8 QnX QnS QuU QxG QwO QxT Qg8 Qw1 QdT QqD.
Import Quu QvS QxH Qy0 Qo4 Qzs LowCells Qzz QzA Qy1 Qy6 Qi7.
Import QbE QyG QzP QyH Qh1 QuD QAp Qav QcI.
Import QdX QAW QAP QzX QAo QmE Qk7 QyM QA4 QA3 QcC.
Import Qd2 Qbd QbJ QbT Qas Qaz Qik Qbx Qeu Qky QaY Qfx.
Import QzR QxU Qb6 Qqx Qdu QfF Qcd Qbr Qbv Qoj Qn5 QtI.
Import QvB Qn6 Qmw QwG Qx1 QdH QnU QnO Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdp Qv0 Qhw Qpx Qvc Qlp Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrm Qws Qar QaD QbG QAU Qfp QeA.
Import QfV QfN QaL QbY Qfa QbI Qcz Qew Qfc QaZ Qa5 QcH.
Import QdF Qbw Qdl Qdh QdP Qb9 QdA QdZ Qdc QcN QeJ.
Import QdU Qex Qfi Qc9 Qfm Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5.
Import QeV Qgc Qge Qf7 Qgf Qgn Qgl Qgm Qfr Qek Qgp Qgi.
Import Qc1 QfW QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb3 Qga Qfz QgG Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeO Qb2 Qgr Qc4 QcV QdM QeH Qet QdC Qe0.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeL Qfk Qb8 Qil Qe9.
Import QcB QcX Qe3 Qff Qia Qfy QjM QcJ QqA QbQ QAV Qk9.
Import QAt QqO.
Import Qlb.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QAT QBs QBH QBo QCv QC3.
Import QBZ QCD QvC QCF QC4 QCG QDf.
Import QkS QDr Qpl QCE QC2 QDb.
Import QnL QCs QCr QC1 Qjo QkW QiT QbV Qkq Qdy QBn.
Import QeU QkU QgP QdS Qhn QaB QjG Qiv Qig Qkn Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 Qez Qgb.
Import Qj6 QiY QlD Qkp QaI QeR QdQ QkV QaC Ql5 Qmv.
Import Qa0 Qd0 Qci Qld QjD Qjh Qer QlZ QlT Qk5 Qmj.
Import Qmi QmW Qml Qmr Qmn QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlW QjY Qmq Qny QlE Qnm QnD.
Import QnE QnH QmL QkM Qie Qit Qkr Qjl Qjs QlS Qtt QlA.
Import Qih Qsd Qsr QgY QbM Qs0 Qsl QtG Quh QuP.
Import QBy QBE QrH QBQ QlU QBG QCf QDc QlQ QhT QCK QDp.
Import Qj4 Qco QeX Qck QgN QeQ Qcy Qcv QkN QbD Qfe.
Import QgO Qlq Qm3 Qnb QhX QcD Qk0 Qjb QeZ QoL Qn3 Qu1.
Import QmX QmV Qns Qhk Qrj QrJ QpL QdK Qem Qqd Qpd.
Import QDK QDF.
Import QCX Qtq Qs9 QDg QDq Qlv QCj QBI Qmh QDh QmS.
Import QhN Qlx Qsp Qux QlG.
Import QDL Qlt.
Import Parameters SourceSemantics.
Import option.
Import QCL QoW QCd Qdb QBg QA1 QAu Qzp Qtu QAL Qo7 Qly.
Import Qbs Qyz QuR Qut QA0 Qcc QsE QCJ Qjt Qli QtQ Qq1.
Import Qvu Qzm QCp QCS QsF Qsv.
Import QrQ Qx5 QCI QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfZ Qjc Qgd QjC Qj9 Qka QhF Qe7 Qcf.
Import QcE QcS Qib Qfq QhO Qg3 QeN Qkb Qg2 QjQ Qkg Qeb.
Import Qgh QiK QjN Qkh Qki QjS Qei Qe4 QcQ.
Import Qdt QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qll QmO QkP Qj1 Qrb QjB Qqh Qi8 Qod QiS.
Import Qt7 Qpq Qww QwK QwL QwQ Qwq Qwl QDP.
Import Qno QqQ Qc1.
Import QsP QrZ Qrv QpC.
Import Qy7 QDX.
Import QDG Qnd Ql4 QnQ Qjg QDs LinRel Qxi Qvs QwT Qx2 LinDom.
Import Qyp Qzk QDi.
Import QD8 Quv Qr5 QBh Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qwz QyW QzZ QAI QjT QqF QxV.
Import QeM Qm9 QrI Qu5 QCw QBC RmdEffect ShaEffect.
Import QD9.
Import QDY QCB Qlt Qno QqQ Qc1 Qpl.
Import Qvb Qyk Qx7 Qma QCu QDx QmK Qv8 Qp3 QyQ Qoo.
Import Qpv QyB Qyw QC5 QA2 QCU Qyg QDy QCT QDz QyR.
Import QDS QBP Qqy QAB QDR QtV QDE QDa QEa.
Import Qn8 Qui QD3 QEb QCM QEl Qyd QEp QpS QEc.
Import QoW Qg9 Qla QjR Qcj Qa9 Qdv Qo4.
Import QcE QlB Qn0 Qji QjP QcS Qad QaD Qi1 Qgy Qdw Qdt QY.
Import Qdg Qmx QaW Qay Qbo QcM.
Import Classical.

Import Quw Qat Qa1 Qha QcP Qbn QlQ QdR Qdv Qjg.

Import QbU QlG QeF QdD Qap.
Import QnM QeB QhI QkJ Qjv QhC.
Import QxN QEd Qa3.
Import QBi QAe Qvo Qc6 Qjk Qbh QBJ Qa7 Qbv.
Import QBR Qwj Qzx QDj Qzn Qvq Qf8 Qph Qog Qa8 Qt6 Qqf.
Import QsQ Qxe QxW Qsc QpS Qlr QgW.
Import QFG QBc QFb QzJ QcR QCi QB8 QCq Qht QAN Qri.
Import QxI.
Import Qar Qbl QbT Qbd Qbi.
Import QbK Qb0.
Import QEh.
Import QCh Qbx QiS QaH.
Import Qhq QyA QAH Qxh QfL Qbb QuG QFc QqG Qwt.
Import QE8.
Import Qs3 QzF QsA Qj3 Qam.
Import QF0 QyI.
Import QGC.
Import Qa2 Qd1 Qh3.
Import Qyh.
Import QC6 QxA QzS QlK.


Import QEY QGu Qbe.
Import QGO.
Import QG4 QDT QBW.
Import QAC Qtd QzY.
Import QF5 QHk.
Import QzL QGL Qjq.
Import QFf Qfw QlH.
Import QGM QHl QBA Qos.
Import QGT QiX Qlw Qh4.
Import QH9 QHo QHb QG8 QoH.
Import Qdl QaJ Qb9 QaR Qpq.
Import QId QvM QCN Qoa Qdi.
Import QIv Qv2 Qw7 Qwp QIB QkW QuH QFN.
Import QZo QKL.

Import Qn8.
Import QAM Qwm Qg0 QiD Qiw.
Import QWC.
Import QbP QeM QgQ QdK QeT Qqy QK7 Qcn Qru.
Import Qg9 Qla Qcj.
Import Qel QIS QZW QeY.
Import Qmg Qvk.
Import Qr1 QLS QKe QBt QPA Qlj QeP QaE QiL ProtectedGlobal Qas Qbp QaD.
Import QJQ Q3J Q2N QG5 QaG Qft QPI QXb QbE Q2n Q3K Q3L Qvg QIw.
Import Qci QaL Q3X QeK Qay QcM Qdb.
Import Qa9 QXs Q1f QlY QjA QaM QXr Qui.
Import QG QT QN QQ QbL QY Qeq Qc7 QoP QaK Qco QaS QJ Qaf QhT QbM QdL QaF QaO QbB Qca QbA Qlu QBb Qac QaA Qau Qao QU.
Import Qaw.
Import Qk4 QaU Qhp Qea Qaq QZ Qmk Qc5 Qbf QiO QaB QDJ Qag QbO QdV.
Import QC8 Qg1 Qrk Qmt Qaa QjL Qu4 Qa0 QpT Qec QF8 QDI QsI Qaj.
Import QZV Qok Qah.
Import Qem QaT Qc2 Qa4 QAS QKb.
Import QdB Qhi QaQ Qbk Qad Qae QaY.
Import QbS Q21 QZe QRL QJm Qb5 QbH Qf2 Qkx QkK QdO QGD QW4 Q1U QIq Qqo Qab Qan Qbt QbC QqV Qbg.

Import QIw Q25 Q4i QZK QZq Qvg QeM.
Import Q26 QZY.
Import Q1I QbH Qkx Qi0 QbL QGD Qmg Qa9.
Import QK7 QcM Qnl QlM Qfg.
Import Qan.
Import Q4j QKB QJm Qru QHP.
Import Q5C Qiw Qg0 QdV Qej QBt.
Import QT QN QU Qmy QY QaC Qau Qaq QaK Qao Qa0 QQ QaF QaO QdD Qa8 Qfj Qi4 Qah QaW QaM Qa1 QaI.
Import QgT QaT Q2j Qo3 Qji Qaj QG1 Qat Qc0 QpA.
Import QZ5 Ql7 Qgy QEI Q54 Qug QtP Qpy.
Import Q4S Qcs Qci.
Import QxB.
Import QkK Qoz Q27.

Import Q5D QHC QNH Q5Q Q5e Qjw Qpz.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Example retdata_empty_checked:preserves_key(strlit "evm_empty")12(strlit "set_retdata")=true.
Proof. vm_compute;reflexivity. Qed.

Lemma watch_at_or_above_prev(parent prev a:word 64):frame_record parent ->w2n prev+104<=w2n parent ->parent_watch parent prev a ->
w2n prev<=w2n a /\off_frame parent a.
Proof.
intros(Lp & Hp & _) Gp W;change(w2n parent+280<=2965299200)in Hp.
destruct W as[([(off & L & ->)|Hi] & _)|(i & I & ->)].
- assert(Po:w2n(prev+n2w off)%w=w2n prev+off)by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
split;[lia|intros k K1 K2 E;apply(f_equal(@w2n 64))in E;rewrite Po,frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia].
- split;[lia|intros k K1 K2 E;subst a;rewrite frame_slot_offset in Hi by(change(dimword 64)with 18446744073709551616;lia);lia].
- assert(Pi:w2n(parent+n2w i)%w=w2n parent+i)by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];lia);reflexivity).
split;[rewrite Pi;lia|intros k K1 K2 E;apply(f_equal(@w2n 64))in E;rewrite Pi,frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];lia].
Qed.

 
Lemma retdata_watch {F}(fin x z:state 64 F) args body ls rt r parent prev rd cp hp:
mapped x ->frame_record parent ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->
FLOOKUP(globals x)(strlit "ev")=Some(ValWord parent) ->
gas_cell x parent 144=panSem.Word rd ->gas_cell x parent 216=panSem.Word cp ->(w2n cp=0 \/w2n rd+w2n cp<=w2n prev) ->
FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=scratchStart ->
watch_kept fin x parent prev ->QJ.entry_call x(strlit "set_retdata")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->watch_kept fin z parent prev.
Proof.
intros M Fr Gp Low Ev R144 R216 Old Hp Hpl(W & (ew & Emp))Enter Run Flow.
pose proof Enter as(vs & _ & Lk & _);rewrite(proj1 M)in Lk.
pose proof(preserves_key_sound(strlit "evm_empty")12(strlit "set_retdata")retdata_empty_checked vs body ls rt Lk(set_locals ls(dec_clock x))z r(proj1 M)Run)as Ge.
destruct(retdata_entry x args body ls rt(proj1 M)Enter)as(p & nv & _ & -> & Ln).
set(en:=set_locals ls(dec_clock x))in *.
assert(Ez:empty_word z)by(exists ew;rewrite Ge;exact Emp).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- pose proof(returned_retdata_body_length en z nv rv M Ln Run)as Lb.
assert(He:heapEnd<=4611686018427387904)by(apply N.leb_le;vm_compute;reflexivity).
assert(Nfit:w2n nv+40<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
split;[|exact Ez];intros a A;rewrite <-(W a A).
destruct(watch_at_or_above_prev parent prev a Fr Gp A)as(Up & Off).
exact(set_retdata_wkeep en z parent prev nv rd cp hp ew rv(proj1 M)Ev Ln Nfit R144 R216 Old Hp Hpl Low Emp Fr Gp Run a Up Off).
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 4)(function_body guestFn_set_retdata)ltac:(vm_compute;reflexivity)en z _(proj1 M)Run).
Qed.
End QKG.

Module QIy.
Import Qdk.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qai QNw Qxx Qpk QG2 Qfb QJ Qaf Qaa Qax Qak Qav QbM Qbf QdL Qb4 QiW Qqq Qc2 QyL Qsg Qg1 QtJ Qrk Qmt QcU QbI QbN QjK Qj4 QmT Qac QQ Qab QN QT QaZ Qcn QiQ QaS QaP Qxm QY QU Qaj QaK QbB Qag Qah QyZ.
Import alignment.
Import Qabr Qih Qaq QbE QZ QbL Qae QR3 QSH QfE QbS Qwy Qmz Qwb Qco QiQ QG2 QoS Qlu.
Import QGy QkG Qcu Qdo QnN QcY Qsg.
Import lemmas.
Import QdN Qs5 QvL Quz QbD QcW QdT.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Import Parameters.
Import QiH Qaw Qcm Qbk QQ Qah ProtectedGlobal QbH Qad Qae Qaa.
Import QeP Qfd.
Import Qaj QeB Qim Qiw QiD Qej QY QZ.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qa4 Qab QhH Qe5.
Import QdV Qir Qee QbL QaU Qjf QaO QaF QbC Qag.
Import Qii QiR QdN Qhp.
Import Qvw.
Import QB6 Qk4.
Import Quq Qok QsI.
Import Qr0 QbS QaC QfH Qcn Qlu Qcu QwF Qca QbA.
Import Qnx QCV Qfs Qc5 Qa6.
Import QHN Qv7 QnN.
Import Qi0 Qnl Qdo QqU Qj4 QbD QcW Qjy Qfg QEw QFz.
Import QhB Qqi Qij Qdy Qai QeE Qb4 QG Qaf Qav QbB Qak QdL Qax QbM.
Import SourceSemantics.
Import QxJ Quz QeS Qpk QuQ Qs5 QvL Qdm.
Import panSem.
Import QFr QbE QvL Qs5 QcW Qax Qj8 Qd6 QdN Qnx Qaq QZ QY QbD QaC Qac.
Import QEw Qcu.
Import QT QN QU Qlk Qng QQ QBk QyT Qa0 Qa1 Qm1 Qmh QgB.
Import asm.
Import QD6 Qli Qhx QtE QqZ Qrz Qvi.
Import QvQ QcG QrL QrO QgF QdG.


Import Qhz.
Import Qmy.


Import QgP QgO QgS QfG.


Import QlY Qcn.
Import QwC QjA QlA QbH Qne.
Import Qc2.

Import QIf QI3 QdN Qt8 QjJ QaK QeP.
Import QED QNX Qvw Q3e QMN Qmt QjL QiW Qbf Qfs.
Import QqX Qg1 Qea Qcs Qel QdV QbC Qba Qmd Qyn.
Import QLb.
Import QNF QtP QsD Qnz Q3V Ql7.
Import QIP Qbo Qnu QZm.
Import Q5N QK6 Q5p QQa QLR Qwf QMU Q5w Qvg Qug Qm2.
Import QgK QRE.
Import QpV QPC Q5x Qf2 QZy.

Import QEv.
Import Qna Qai.
Import QaF QaO Qqj Qg0 Qa1.
Import QhG Qc0 QbD Qq2 QuC.
Import Qkf Qhf Qa0 QaM.
Import Qo3 Qrr QmZ QaT Qau Qfn QrD.
Import Qlm Qr2 Qb7 Qcc QuK QbA Qa5 Qbs Qez Qcv Qem QlU Qao.
Import Qti.
Import Qu7 Qvv QvI Qaf Qab Qaa Qax QbE QdT Qft Qak Qjo Qqe QG QbS QJ.
Import Qu8 Qtn.
Import Qt1 Qw6 Qwd Qvr Qad.
Import Qqw Qkq Qcu Qbi Qbg QqE Qvl Qv6 Qeg Qf8 Qc6 Qi7 Qv1 Qah Qar QaX Qef Qb0.
Import Qyo QgV Qt3 Qy5 Qhb.
Import Qzy QfC.
Import QmQ Qzq Qks.
Import QrT.
Import Qag.
Import Qzr QmY Qjp.
Import Qur Qp7 QmM QaL Qbu Qqr.
Import Qxn Qb5 Qre Qxd Qan Qbt.
Import QwA QEC.
Import QJl QGY.
Import QIc Qic.
Import QXc.

Import QJp.
Import QkG Quz Qct.
Import QcY QP6 Qk1 QJj Qzo.
Import Qg8.
Import QaB.
Import QSX Qj8 QLO.

Import QUn QaN.
Import QT QN QU QY QSa Qat QLa QI0 QT4 QaC QaI Qkc Qaj QQ Qa6 Qaq QZ.
Import QHe QUQ QTj QbL QbV Qca QQh QP7 Qd6 ProtectedGlobal QaW Qac.
Import QCa QCP Qsz.
Import QQu QtT.
Import ffi.
Import QvA QrM.
Import Qpo QsZ Qc5 QaF QaB.
Import QB3 Qqz QeQ.
Import QpO.
Import QvV.
Import QvW.
Import QzN QBl Qoc Qtz QiW.
Import ProtectedGlobal Qe6 QBe QAE QhV.
Import Qfd QfH.
Import Qdm QQ QBM.
Import QDN Qvd QsO Qev Qee.
Import QpP QoB.
Import Qco Qau QeX Qbs Qaf QG.
Import Qak.
Import Qcn Qbt Qan.
Import QeS QrK Qof Qck Qx8 QmT.
Import QoU QRQ QFs.
Import QaC QcY QhG Qca QbL QbS QTV.
Import QCa QCP QUA QLa Qkc.
Import QVj QaN Qlr.
Import QQu QU2 Qw9 QtT Qsz QRF QbE.
Import QVx QTl QQk QFD QLO Qwk QtM QFH Qfu Qad.
Import Qo6 QTm Qqb.

Import Qk4 Qj7.
Import Qeg QIF QKi Qcu.
Import QmQ QgV.
Import Qr0 Qnx QMS QNb.
Import QKs QNg QKl QnN QuQ Qv7.
Import QqU Qku QjF QcW QrS QbD Qfg.
Import QwF Qj4 QbM.
Import Ql3 Qi0 QhB Qnl.
Import QT QN QU QbO Qc7 QhE Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Import QpR Qg0 Qim QiR QiH Qb5 QaW Qhp Qir Qmu Qd6 QpN RunInvCont QmA QpW Qic Qpa.
Import SiteEm QnW Qot QiC Qiy QiJ QjU Qay QcM QoR PlacedSites Qm5 QlP HandlerFam3 Qnf QoF Qah QnR CoreSites2 Qon QoM Qkx Qm7 QlM QiG Qox Qov QeK Qa4 Qae Qax Qat QbP Qcj Qbq Qa9 QoV Ql1 Qlc Qoe Qaj QhI QeB QhH Qbp QoK QoI Qf3 Qoh Qao Qag QnF QgS Qe5 QnV QoN Qc0 QbA Qjk Qa6 QdR QkJ Qls QjR Qpn Qoy QeF QdD Qa1 QaG Qmp Qo5 Qjv QhC Qa8 QoX Qoz QoQ Qkj CoreSites3 QaT QaA Qnc Qbo Qdv QbH Qom.
Import list.
Import alist.
Import Qkj SiteEm QnW QoQ Qot QiC Qiy QiJ QjU QcM QoR PlacedSites Qm5 QlP HandlerFam3 Qnf QoF Qf3 Qah QnR CoreSites2 Qon QoM Qkx Qm7 QlM Qjk CoreSites3 Qnc QhC Qa8 QiG Qox Qov QeK Qa4.
Import QkK QoX.
Import Qg9 Qyb Qjr QhL Qay QgU Qcg QaN QA6 Qbh QbH.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcm Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeP Qjf Qee QbL.
Import Qfd QaF QaO Qaj QeB Qim Qa4 Qiw QiD Qej.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdV Qir QbC Qag Qii QiR QdN Qhp Qbp Qm5 Qnf PlacedSites.
Import QpR QnR Qox Qg0 Qmu Qd6 Qa6 Qc0 QbA QpN RunInvCont Qov.
Import QeK QmA SiteEm QoI QoK QoN QpW Qic Qf3.
Import Qoh Qpa Qkj QnW QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoF CoreSites2 Qon QoM Qkx Qm7 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qoe QhI QnF QgS QnV QdR QkJ Qls QjR.
Import Qpn Qoy QeF QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qta Qtf Qla QxO Qu6 Qbz Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgg QAO QwS QAq QAD Qr6 QcU QAG QA5 QsR.
Import QrF Qs1 Qe8 Qcr Quy Qgt Qf9 QbF Qh2 QwW.
Import QvR Qwe Qwr Qsh Qp2 Qba QqL Qp9 Qd9 Qap.
Import QaV Qak QaP QbX Qbb QpH Qbc Qob Qpg QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtr Qkk Qcb Qwg Qdx.
Import Qxu Qai Qnq Qh8 QfE QcL QeG Qxb QjK QbN.
Import QwE QeT Qes Qbm QgH QaH Qf1 Qq5 Qqv Qwn Qch QjE.
Import QAs Qx9 QAx Qne Qau Qpi QsM Qwc Qhe Qw2.
Import QxM QzW Qbn Qda Qdj QhS Qcs Qn7 QlF QaM QcY QlO.
Import QkI Qhb Qca QnT Qfg Qcn QtB QqR Qr7 QpQ Qr9.
Import QwN Qj8 QnX QnS QuU QxG QwO QxT Qg8 Qw1 QdT QqD.
Import Quu QvS QxH Qy0 Qo4 Qzs LowCells Qzz QzA Qy1 Qy6 Qi7.
Import QbE QyG QzP QyH Qh1 QuD QAp Qav QcI.
Import QdX QAW QAP QzX QAo QmE Qk7 QyM QA4 QA3 QcC.
Import Qd2 Qbd QbJ QbT Qas Qaz Qik Qbx Qeu Qky QaY Qfx.
Import QzR QxU Qb6 Qqx Qdu QfF Qcd Qbr Qbv Qoj Qn5 QtI.
Import QvB Qn6 Qmw QwG Qx1 QdH QnU QnO Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdp Qv0 Qhw Qpx Qvc Qlp Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrm Qws Qar QaD QbG QAU Qfp QeA.
Import QfV QfN QaL QbY Qfa QbI Qcz Qew Qfc QaZ Qa5 QcH.
Import QdF Qbw Qdl Qdh QdP Qb9 QdA QdZ Qdc QcN QeJ.
Import QdU Qex Qfi Qc9 Qfm Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5.
Import QeV Qgc Qge Qf7 Qgf Qgn Qgl Qgm Qfr Qek Qgp Qgi.
Import Qc1 QfW QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb3 Qga Qfz QgG Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeO Qb2 Qgr Qc4 QcV QdM QeH Qet QdC Qe0.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeL Qfk Qb8 Qil Qe9.
Import QcB QcX Qe3 Qff Qia Qfy QjM QcJ QqA QbQ QAV Qk9.
Import QAt QqO.
Import Qlb.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QAT QBs QBH QBo QCv QC3.
Import QBZ QCD QvC QCF QC4 QCG QDf.
Import QkS QDr Qpl QCE QC2 QDb.
Import QnL QCs QCr QC1 Qjo QkW QiT QbV Qkq Qdy QBn.
Import QeU QkU QgP QdS Qhn QaB QjG Qiv Qig Qkn Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 Qez Qgb.
Import Qj6 QiY QlD Qkp QaI QeR QdQ QkV QaC Ql5 Qmv.
Import Qa0 Qd0 Qci Qld QjD Qjh Qer QlZ QlT Qk5 Qmj.
Import Qmi QmW Qml Qmr Qmn QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlW QjY Qmq Qny QlE Qnm QnD.
Import QnE QnH QmL QkM Qie Qit Qkr Qjl Qjs QlS Qtt QlA.
Import Qih Qsd Qsr QgY QbM Qs0 Qsl QtG Quh QuP.
Import QBy QBE QrH QBQ QlU QBG QCf QDc QlQ QhT QCK QDp.
Import Qj4 Qco QeX Qck QgN QeQ Qcy Qcv QkN QbD Qfe.
Import QgO Qlq Qm3 Qnb QhX QcD Qk0 Qjb QeZ QoL Qn3 Qu1.
Import QmX QmV Qns Qhk Qrj QrJ QpL QdK Qem Qqd Qpd.
Import QDK QDF.
Import QCX Qtq Qs9 QDg QDq Qlv QCj QBI Qmh QDh QmS.
Import QhN Qlx Qsp Qux QlG.
Import QDL Qlt.
Import Parameters SourceSemantics.
Import option.
Import QCL QoW QCd Qdb QBg QA1 QAu Qzp Qtu QAL Qo7 Qly.
Import Qbs Qyz QuR Qut QA0 Qcc QsE QCJ Qjt Qli QtQ Qq1.
Import Qvu Qzm QCp QCS QsF Qsv.
Import QrQ Qx5 QCI QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfZ Qjc Qgd QjC Qj9 Qka QhF Qe7 Qcf.
Import QcE QcS Qib Qfq QhO Qg3 QeN Qkb Qg2 QjQ Qkg Qeb.
Import Qgh QiK QjN Qkh Qki QjS Qei Qe4 QcQ.
Import Qdt QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qll QmO QkP Qj1 Qrb QjB Qqh Qi8 Qod QiS.
Import Qt7 Qpq Qww QwK QwL QwQ Qwq Qwl QDP.
Import Qno QqQ Qc1.
Import QsP QrZ Qrv QpC.
Import Qy7 QDX.
Import QDG Qnd Ql4 QnQ Qjg QDs LinRel Qxi Qvs QwT Qx2 LinDom.
Import Qyp Qzk QDi.
Import QD8 Quv Qr5 QBh Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qwz QyW QzZ QAI QjT QqF QxV.
Import QeM Qm9 QrI Qu5 QCw QBC RmdEffect ShaEffect.
Import QD9.
Import QDY QCB Qlt Qno QqQ Qc1 Qpl.
Import Qvb Qyk Qx7 Qma QCu QDx QmK Qv8 Qp3 QyQ Qoo.
Import Qpv QyB Qyw QC5 QA2 QCU Qyg QDy QCT QDz QyR.
Import QDS QBP Qqy QAB QDR QtV QDE QDa QEa.
Import Qn8 Qui QD3 QEb QCM QEl Qyd QEp QpS QEc.
Import QoW Qg9 Qla QjR Qcj Qa9 Qdv Qo4.
Import QcE QlB Qn0 Qji QjP QcS Qad QaD Qi1 Qgy Qdw Qdt QY.
Import Qdg Qmx QaW Qay Qbo QcM.
Import Classical.

Import Quw Qat Qa1 Qha QcP Qbn QlQ QdR Qdv Qjg.

Import QbU QlG QeF QdD Qap.
Import QnM QeB QhI QkJ Qjv QhC.
Import QxN QEd Qa3.
Import QBi QAe Qvo Qc6 Qjk Qbh QBJ Qa7 Qbv.
Import QBR Qwj Qzx QDj Qzn Qvq Qf8 Qph Qog Qa8 Qt6 Qqf.
Import QsQ Qxe QxW Qsc QpS Qlr QgW.
Import QFG QBc QFb QzJ QcR QCi QB8 QCq Qht QAN Qri.
Import QxI.
Import Qar Qbl QbT Qbd Qbi.
Import QbK Qb0.
Import QEh.
Import QCh Qbx QiS QaH.
Import Qhq QyA QAH Qxh QfL Qbb QuG QFc QqG Qwt.
Import QE8.
Import Qs3 QzF QsA Qj3 Qam.
Import QF0 QyI.
Import QGC.
Import Qa2 Qd1 Qh3.
Import Qyh.
Import QC6 QxA QzS QlK.


Import QEY QGu Qbe.
Import QGO.
Import QG4 QDT QBW.
Import QAC Qtd QzY.
Import QF5 QHk.
Import QzL QGL Qjq.
Import QFf Qfw QlH.
Import QGM QHl QBA Qos.
Import QGT QiX Qlw Qh4.
Import QH9 QHo QHb QG8 QoH.
Import Qdl QaJ Qb9 QaR Qpq.
Import QId QvM QCN Qoa Qdi.
Import QIv Qv2 Qw7 Qwp QIB QkW QuH QFN.
Import QZo QKL.

Import Qn8.
Import QAM Qwm Qg0 QiD Qiw.
Import QWC.
Import QbP QeM QgQ QdK QeT Qqy QK7 Qcn Qru.
Import Qg9 Qla Qcj.
Import Qel QIS QZW QeY.
Import Qmg Qvk.
Import Qr1 QLS QKe QBt QPA Qlj QeP QaE QiL ProtectedGlobal Qas Qbp QaD.
Import QJQ Q3J Q2N QG5 QaG Qft QPI QXb QbE Q2n Q3K Q3L Qvg QIw.
Import Qci QaL Q3X QeK Qay QcM Qdb.
Import Qa9 QXs Q1f QlY QjA QaM QXr Qui.
Import QG QT QN QQ QbL QY Qeq Qc7 QoP QaK Qco QaS QJ Qaf QhT QbM QdL QaF QaO QbB Qca QbA Qlu QBb Qac QaA Qau Qao QU.
Import Qaw.
Import Qk4 QaU Qhp Qea Qaq QZ Qmk Qc5 Qbf QiO QaB QDJ Qag QbO QdV.
Import QC8 Qg1 Qrk Qmt Qaa QjL Qu4 Qa0 QpT Qec QF8 QDI QsI Qaj.
Import QZV Qok Qah.
Import Qem QaT Qc2 Qa4 QAS QKb.
Import QdB Qhi QaQ Qbk Qad Qae QaY.
Import QbS Q21 QZe QRL QJm Qb5 QbH Qf2 Qkx QkK QdO QGD QW4 Q1U QIq Qqo Qab Qan Qbt QbC QqV Qbg.

Import QIw Q25 Q4i QZK QZq Qvg QeM.
Import Q26 QZY.
Import Q1I QbH Qkx Qi0 QbL QGD Qmg Qa9.
Import QK7 QcM Qnl QlM Qfg.
Import Qan.
Import Q4j QKB QJm Qru QHP.
Import Q5C Qiw Qg0 QdV Qej QBt.
Import QT QN QU Qmy QY QaC Qau Qaq QaK Qao Qa0 QQ QaF QaO QdD Qa8 Qfj Qi4 Qah QaW QaM Qa1 QaI.
Import QgT QaT Q2j Qo3 Qji Qaj QG1 Qat Qc0 QpA.
Import QZ5 Ql7 Qgy QEI Q54 Qug QtP Qpy.
Import Q4S Qcs Qci.
Import QxB.
Import QkK Qoz Q27.
Import Q5D QHC QNH Q5Q Q5e Qjw Qpz.
Import QQn QgR Qdo QnN QKG Qd6 Qcu QvL Qs5.
Open Scope N_scope.

 
Lemma parked_link_parent2 {F}(s:state 64 F) root stack child rec tail:
nested_frames root stack((child,rec)::tail) ->spill_chain s child rec((child,rec)::tail) ->
parked_banks(memory s)tail=true ->gas_cell s rec 16<>Word(n2w 0) ->
exists parent prev kind msg rest,tail=(parent,prev)::rest /\frame_link s rec parent prev kind msg /\ kind<>n2w 0 /\
frame_record child /\w2n rec+104<=w2n child /\
w2n child+280<=w2n prev /\frame_record parent /\w2n prev+104<=w2n parent /\parked_bank(memory s)parent prev rest=true.
Proof.
intros N Chain Park K;inversion Chain as[ev0 rec0 Z|ev0 rec0 parent prev kind msg tail0 Nk Link Up];subst;[contradiction|].
destruct(spill_head s parent prev tail Up)as(rest & ->).
inversion N as[|root0 stack0 parent0 prev0 tail2 child0 rec1 Np Fc Gap Ord];subst.
destruct(nested_head_layout root stack0 parent prev rest Np)as(Fp & Op).
apply andb_true_iff in Park as[P _];exists parent,prev,kind,msg,rest;auto 12.
Qed.

Theorem bank_start_facts {F}(x:state 64 F) child rec tail root stack fp:
executing_stack_state x child rec ->nested_frames root stack((child,rec)::tail) ->spill_chain x child rec((child,rec)::tail) ->
parked_banks(memory x)tail=true ->FLOOKUP(globals x)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
parked_buffers(memory x)fp((child,rec)::tail)=true ->gas_cell x rec 16<>Word(n2w 0) ->
exists parent prev rest(base sp cap:word 64),tail=(parent,prev)::rest /\
(forall a,parent_watch parent prev a ->scratch_order(w2n a)(globals x)) /\
FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) /\FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) /\
memory x rec=Word parent /\gas_cell x rec 8=panSem.Word prev /\gas_cell x rec 0=panSem.Word parent /\
frame_record child /\frame_record parent /\w2n child+280<=w2n prev /\w2n prev+104<=w2n parent /\scratchStart<=w2n prev /\
placed_stack x parent /\
gas_cell x parent 8=panSem.Word base /\gas_cell x parent 16=panSem.Word sp /\gas_cell x parent 232=panSem.Word cap /\
w2n sp<w2n cap /\w2n cap<=1024 /\w2n base+32*w2n cap<=w2n parent /\(w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base) /\
placed_frame_buffer x parent /\w2n fp<=w2n prev /\scratchStart<=w2n rec /\w2n rec+104<=scratchEnd.
Proof.
intros((Act & Cur & Emp & Pl) & Bank & Rec) N Chain Park Fm Buf K.
destruct(parked_link_parent2 x root stack child rec tail N Chain Park K)
as(parent & prev & kind & msg & rest & -> & Link & Nk & Fc & Ord & Gap & Fp & Gp & Pk).
assert(Le:w2n child<=w2n parent)by lia.
pose proof(proj1(parked_stack_placement x x child parent prev rest Pl Le Pk(fun _ _=>eq_refl)(fun _ _=>eq_refl)))as PlP.
pose proof Pk as Pk';unfold parked_bank in Pk';apply Bool.andb_true_iff in Pk' as[PkS _].
destruct(proj1(suspended_bank_exact x parent prev rest)PkS)as[(base & sp & cap & B & S & C & _ & Stop & End)Fit].
unfold parent_push_fits,cell_nat in Fit;rewrite S,C in Fit.
pose proof(parked_parent_placed x fp child rec parent prev rest Fm Buf)as PB.
destruct Pl as(b0 & s0 & c0 & fp0 & top & _ & _ & _ & _ & _ & _ & _ & T & F0 & Lo & Fo & Hi).
rewrite Fm in F0;injection F0 as <-.
destruct Rec as(ev1 & rec1 & Act1 & Cur1 & Fr1 & Rlo & Rhi1 & _).
assert(E1:rec1=rec)by(rewrite Cur in Cur1;injection Cur1 as ->;reflexivity);subst rec1.
pose proof Fc as(FcL & FcH & _).
exists parent,prev,rest,base,sp,cap;split;[reflexivity|].
split.
{ intros a A;pose proof(proj1(watch_at_or_above_prev parent prev a Fp Gp A))as Up.
exists fp,top;split;[exact Fm|split;[exact T|lia]]. }
split;[exact Act|split;[exact Cur|]].
split;[exact(proj1 Link)|split;[exact(proj1(proj2 Link))|split;[unfold gas_cell;rewrite(proj1 WORD_ADD_0);exact(proj1 Link)|]]].
split;[exact Fc|].
split;[exact Fp|split;[exact Gap|split;[exact Gp|split;[lia|]]]].
split;[exact PlP|split;[exact B|split;[exact S|split;[exact C|]]]].
split;[lia|split;[lia|split;[exact Stop|split;[exact End|]]]].
split;[exact PB|split;[lia|split;[exact Rlo|lia]]].
Qed.
End QIy.

Module Q6C.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.


Import QI6 QMC Qa9 QxB QdR QzM Qdv QlY QjA Qnz QsD Qnu QtP Qwf QY Qmy Qaq QaK Qan QdN QdV QQ Qcu QbL Qad QN QT QJ Ql7 QU Qab Qaa Qci QbE QgK Qac Qag QcM Qah Qau QkK QnR.
Import Ql0 Qcc QbV.

Import QLq QTZ Qy8 QnW.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Theorem message_push_height {F}(e u:state 64 F) q args(rec parent prev rd cp hp ew:word 64):
mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->gas_cell e rec 0=panSem.Word parent ->
frame_record parent ->placed_stack e parent ->
gas_cell e parent 144=panSem.Word rd ->gas_cell e parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
heap_ptr_at e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->memory ds=memory e ->
evaluate(rollback_child_call,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->memory ds=memory e ->
evaluate(incorporate_success_call,ds)=(None,a) ->parent_fields ds a parent /\exists hp',heap_ptr_at a hp' /\w2n hp'<=scratchStart) ->
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "stack_push")args ->
(exists ds w,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/
active_child u parent /\gas_cell u parent 16=gas_cell e parent 16.
Proof.
intros M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Site Here.
destruct(finish_push_message e u q args Site Here)as[Creation|(ds & Pds & Mem & EvF & Keys & Prefix)];[left;exact Creation|right].
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Pds))as Ms.
pose proof(EvF rec parent Cur Word)as Evds.
assert(Kf:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k)by exact Keys.
assert(Pds':placed_stack ds parent)
by(apply(placed_stack_frame e ds parent Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(R144d:gas_cell ds parent 144=panSem.Word rd)by(unfold gas_cell;rewrite Mem;exact R144).
assert(R216d:gas_cell ds parent 216=panSem.Word cp)by(unfold gas_cell;rewrite Mem;exact R216).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a & b & c & Ea & Eb & Ec & Ex)|(a & Ea & Ex)].
- assert(Acc:evaluate(failed_accounting,a)=(None,c)).
{ unfold failed_accounting;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
assert(Hpd:heap_ptr_at ds hp)by(unfold heap_ptr_at;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct(failed_push_entry_gen ds a c u parent prev rd cp hp ew Ms Evds Fr R144d R216d Old Hpd Hpl Low Gap Empd Ea(Roll ds a Pds Mem Ea) Acc Ex)as(W & K).
split;[exact(kept_active _ _ _ K Evds)|unfold gas_cell;rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Mem;reflexivity].
- destruct(Merge ds a Pds Mem Ea)as(Pa & hp' & Hp' & Hpl').
destruct(returned_push_entry_gen ds a u parent prev rd cp hp' ew Ms Evds Fr R144d R216d Old Low Gap Empd Ea Pa Hp' Hpl' Ex)as(W & K).
split;[exact(kept_active _ _ _ K Evds)|unfold gas_cell;rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Mem;reflexivity].
Qed.

Theorem creation_push_height {F}(e u:state 64 F) q args(rec parent prev ew:word 64):
mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->gas_cell e rec 0=panSem.Word parent ->
frame_record parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall sn mid,lreach(function_body guestFn_finish_child)e creation_finish_prefix sn ->state_frame sn=state_frame e ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
placed_stack mid parent /\return_room mid parent prev /\(exists hp,heap_ptr_at mid hp /\w2n hp<=scratchStart) /\gas_cell mid parent 16=gas_cell e parent 16) ->
(forall ds v a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->
evaluate(rollback_child_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall ds v a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->
evaluate(incorporate_success_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "stack_push")args ->
(exists ds w,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->
active_child u parent /\gas_cell u parent 16=gas_cell e parent 16.
Proof.
intros M Cur Word Fr Low Gap Emp Creation Roll Merge Site Here Kind.
destruct(finish_push_creation e u q args Site Here Kind)as(sn & mid & ds & v & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & Prefix).
destruct(Creation sn mid F1 F2 F3 F4)as(Pmid & Room & (hp & Hp & Hpl) & Hmid).
set(x:=set_var(strlit "empty")v ds)in *.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ F5))as Ms.
assert(Mx:mapped x)by exact(conj(proj1 Ms)(proj2 Ms)).
assert(Evx:active_child x parent)by exact(F7 rec parent Cur Word).
assert(Kx:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals x)k=FLOOKUP(globals mid)k)by exact F8.
assert(Memx:memory x=memory mid)by exact F6.
assert(Px:placed_stack x parent)
by(apply(placed_stack_frame mid x parent Memx);[apply Kx|apply Kx|exact Pmid];intro X;vm_compute in X;discriminate X).
assert(Roomx:return_room x parent prev)by exact(room_memory mid x parent prev Memx Room).
assert(Csn:code sn=guest_table)by(change(code(state_frame sn)=guest_table);rewrite F2;exact(proj1 M)).
assert(Empx:FLOOKUP(globals x)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite Kx by(intro X;vm_compute in X;discriminate X).
rewrite(creation_empty_kept sn mid None Csn F4);change(FLOOKUP(globals(state_frame sn))(strlit "evm_empty")=Some(ValWord ew));rewrite F2;exact Emp. }
assert(Hpx:heap_ptr_at x hp)by(unfold heap_ptr_at;rewrite Kx;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a & b & c & Ea & Eb & Ec & Ex)|(a & y & cargs & body & ls & rt & val & z & Ea & Ey & En & Run & ->)].
- assert(Acc:evaluate(failed_accounting,a)=(None,c)).
{ unfold failed_accounting;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
destruct(failed_push_entry_room x a c u parent prev hp ew Mx Evx Fr Roomx Hpx Hpl Low Gap Empx Ea(Roll ds v a F5 Ea) Acc Ex)as(W & K).
split;[exact(kept_active _ _ _ K Evx)|unfold gas_cell;rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Memx;exact Hmid].
- pose proof(Merge ds v a F5 Ea)as Pa.
pose proof(pre_keys incorporate_success_call _ _ _(proj1 Mx) ltac:(cbn;tauto) Ea)as Ka.
pose proof(mapped_preserved _ _ _ _ Ea Mx)as Ma.
destruct(creation_retdata_words a y parent ew(proj1 Ma)(kept_active _ _ _ Ka Evx) Fr(kept_empty _ _ _ Ka Empx) Ey)as(Wy & Ky).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Ey)(proj1 Ma))as Cy.
destruct(address_call_data y z cargs body ls rt val Cy En Run)as(Mz & Gz).
set(w:=set_var(strlit "av")val(set_locals(locals y)z)).
assert(W:parent_words x w parent).
{ intros a0 H0;change(memory z a0=memory x a0);rewrite Mz;exact(words_trans _ _ _ _(words_of_fields _ _ _ Pa) Wy a0 H0). }
assert(K:keys_kept x w).
{ intros k I;change(FLOOKUP(globals z)k=FLOOKUP(globals x)k);rewrite Gz;exact(keys_trans _ _ _ Ka Ky k I). }
split;[exact(kept_active _ _ _ K Evx)|unfold gas_cell;rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Memx;exact Hmid].
Qed.

Theorem push_site {F}(e u:state 64 F) q args(rec parent prev rd cp hp ew:word 64):
mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->gas_cell e rec 0=panSem.Word parent ->
frame_record parent ->placed_stack e parent ->
gas_cell e parent 144=panSem.Word rd ->gas_cell e parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
heap_ptr_at e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->memory ds=memory e ->
evaluate(rollback_child_call,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->memory ds=memory e ->
evaluate(incorporate_success_call,ds)=(None,a) ->parent_fields ds a parent /\exists hp',heap_ptr_at a hp' /\w2n hp'<=scratchStart) ->
(forall sn mid,lreach(function_body guestFn_finish_child)e creation_finish_prefix sn ->state_frame sn=state_frame e ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
placed_stack mid parent /\return_room mid parent prev /\(exists hp,heap_ptr_at mid hp /\w2n hp<=scratchStart) /\gas_cell mid parent 16=gas_cell e parent 16) ->
(forall ds v a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->
evaluate(rollback_child_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall ds v a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->
evaluate(incorporate_success_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "stack_push")args ->
active_child u parent /\gas_cell u parent 16=gas_cell e parent 16.
Proof.
intros M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Creation CRoll CMerge Site Here.
destruct(message_push_height e u q args rec parent prev rd cp hp ew M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Site Here)
as[Kind|Done];[|exact Done].
pose proof(proj1 M)as _;
exact(creation_push_height e u q args rec parent prev ew M Cur Word Fr Low Gap Emp Creation CRoll CMerge Site Here Kind).
Qed.
End Q6C.

Module Q8m.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qg9 Qyb Qjr QhL Qay QgU Qcg QaN QA6 Qbh QbH.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcm Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeP Qjf Qee QbL.
Import Qfd QaF QaO Qaj QeB Qim Qa4 Qiw QiD Qej.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdV Qir QbC Qag Qii QiR QdN Qhp Qbp Qm5 Qnf PlacedSites.
Import QpR QnR Qox Qg0 Qmu Qd6 Qa6 Qc0 QbA QpN RunInvCont Qov.
Import QeK QmA SiteEm QoI QoK QoN QpW Qic Qf3.
Import Qoh Qpa Qkj QnW QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoF CoreSites2 Qon QoM Qkx Qm7 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qoe QhI QnF QgS QnV QdR QkJ Qls QjR.
Import Qpn Qoy QeF QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qta Qtf Qla QxO Qu6 Qbz Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgg QAO QwS QAq QAD Qr6 QcU QAG QA5 QsR.
Import QrF Qs1 Qe8 Qcr Quy Qgt Qf9 QbF Qh2 QwW.
Import QvR Qwe Qwr Qsh Qp2 Qba QqL Qp9 Qd9 Qap.
Import QaV Qak QaP QbX Qbb QpH Qbc Qob Qpg QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtr Qkk Qcb Qwg Qdx.
Import Qxu Qai Qnq Qh8 QfE QcL QeG Qxb QjK QbN.
Import QwE QeT Qes Qbm QgH QaH Qf1 Qq5 Qqv Qwn Qch QjE.
Import QAs Qx9 QAx Qne Qau Qpi QsM Qwc Qhe Qw2.
Import QxM QzW Qbn Qda Qdj QhS Qcs Qn7 QlF QaM QcY QlO.
Import QkI Qhb Qca QnT Qfg Qcn QtB QqR Qr7 QpQ Qr9.
Import QwN Qj8 QnX QnS QuU QxG QwO QxT Qg8 Qw1 QdT QqD.
Import Quu QvS QxH Qy0 Qo4 Qzs LowCells Qzz QzA Qy1 Qy6 Qi7.
Import QbE QyG QzP QyH Qh1 QuD QAp Qav QcI.
Import QdX QAW QAP QzX QAo QmE Qk7 QyM QA4 QA3 QcC.
Import Qd2 Qbd QbJ QbT Qas Qaz Qik Qbx Qeu Qky QaY Qfx.
Import QzR QxU Qb6 Qqx Qdu QfF Qcd Qbr Qbv Qoj Qn5 QtI.
Import QvB Qn6 Qmw QwG Qx1 QdH QnU QnO Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdp Qv0 Qhw Qpx Qvc Qlp Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrm Qws Qar QaD QbG QAU Qfp QeA.
Import QfV QfN QaL QbY Qfa QbI Qcz Qew Qfc QaZ Qa5 QcH.
Import QdF Qbw Qdl Qdh QdP Qb9 QdA QdZ Qdc QcN QeJ.
Import QdU Qex Qfi Qc9 Qfm Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5.
Import QeV Qgc Qge Qf7 Qgf Qgn Qgl Qgm Qfr Qek Qgp Qgi.
Import Qc1 QfW QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb3 Qga Qfz QgG Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeO Qb2 Qgr Qc4 QcV QdM QeH Qet QdC Qe0.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeL Qfk Qb8 Qil Qe9.
Import QcB QcX Qe3 Qff Qia Qfy QjM QcJ QqA QbQ QAV Qk9.
Import QAt QqO.
Import Qlb.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QAT QBs QBH QBo QCv QC3.
Import QBZ QCD QvC QCF QC4 QCG QDf.
Import QkS QDr Qpl QCE QC2 QDb.
Import QnL QCs QCr QC1 Qjo QkW QiT QbV Qkq Qdy QBn.
Import QeU QkU QgP QdS Qhn QaB QjG Qiv Qig Qkn Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 Qez Qgb.
Import Qj6 QiY QlD Qkp QaI QeR QdQ QkV QaC Ql5 Qmv.
Import Qa0 Qd0 Qci Qld QjD Qjh Qer QlZ QlT Qk5 Qmj.
Import Qmi QmW Qml Qmr Qmn QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlW QjY Qmq Qny QlE Qnm QnD.
Import QnE QnH QmL QkM Qie Qit Qkr Qjl Qjs QlS Qtt QlA.
Import Qih Qsd Qsr QgY QbM Qs0 Qsl QtG Quh QuP.
Import QBy QBE QrH QBQ QlU QBG QCf QDc QlQ QhT QCK QDp.
Import Qj4 Qco QeX Qck QgN QeQ Qcy Qcv QkN QbD Qfe.
Import QgO Qlq Qm3 Qnb QhX QcD Qk0 Qjb QeZ QoL Qn3 Qu1.
Import QmX QmV Qns Qhk Qrj QrJ QpL QdK Qem Qqd Qpd.
Import QDK QDF.
Import QCX Qtq Qs9 QDg QDq Qlv QCj QBI Qmh QDh QmS.
Import QhN Qlx Qsp Qux QlG.
Import QDL Qlt.
Import Parameters SourceSemantics.
Import option.
Import QCL QoW QCd Qdb QBg QA1 QAu Qzp Qtu QAL Qo7 Qly.
Import Qbs Qyz QuR Qut QA0 Qcc QsE QCJ Qjt Qli QtQ Qq1.
Import Qvu Qzm QCp QCS QsF Qsv.
Import QrQ Qx5 QCI QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfZ Qjc Qgd QjC Qj9 Qka QhF Qe7 Qcf.
Import QcE QcS Qib Qfq QhO Qg3 QeN Qkb Qg2 QjQ Qkg Qeb.
Import Qgh QiK QjN Qkh Qki QjS Qei Qe4 QcQ.
Import Qdt QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qll QmO QkP Qj1 Qrb QjB Qqh Qi8 Qod QiS.
Import Qt7 Qpq Qww QwK QwL QwQ Qwq Qwl QDP.
Import Qno QqQ Qc1.
Import QsP QrZ Qrv QpC.
Import Qy7 QDX.
Import QDG Qnd Ql4 QnQ Qjg QDs LinRel Qxi Qvs QwT Qx2 LinDom.
Import Qyp Qzk QDi.
Import QD8 Quv Qr5 QBh Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qwz QyW QzZ QAI QjT QqF QxV.
Import QeM Qm9 QrI Qu5 QCw QBC RmdEffect ShaEffect.
Import QD9.
Import QDY QCB Qlt Qno QqQ Qc1 Qpl.
Import Qvb Qyk Qx7 Qma QCu QDx QmK Qv8 Qp3 QyQ Qoo.
Import Qpv QyB Qyw QC5 QA2 QCU Qyg QDy QCT QDz QyR.
Import QDS QBP Qqy QAB QDR QtV QDE QDa QEa.
Import Qn8 Qui QD3 QEb QCM QEl Qyd QEp QpS QEc.
Import QoW Qg9 Qla QjR Qcj Qa9 Qdv Qo4.
Import QcE QlB Qn0 Qji QjP QcS Qad QaD Qi1 Qgy Qdw Qdt QY.
Import Qdg Qmx QaW Qay Qbo QcM.
Import Classical.

Import Quw Qha QcP Qbn QlQ Qjg.

Import QbU QlG Qap.
Import QnM.
Import QxN QEd Qa3.
Import QBi QAe Qvo Qc6 Qbh QBJ Qbv.
Import QBR Qwj Qzx QDj Qzn Qvq Qf8 Qph Qog Qt6 Qqf.
Import QsQ Qxe QxW Qsc QpS Qlr QgW.
Import QFG QBc QFb QzJ QcR QCi QB8 QCq Qht QAN Qri.
Import QxI.
Import Qar Qbl QbT Qbd Qbi.
Import QbK Qb0.
Import QEh.
Import QCh Qbx QiS QaH.
Import Qhq QyA QAH Qxh QfL Qbb QuG QFc QqG Qwt.
Import QE8.
Import Qs3 QzF QsA Qj3 Qam.
Import QF0 QyI.
Import QGC.
Import Qa2 Qd1 Qh3.
Import Qyh.
Import QC6 QxA QzS QlK.


Import QEY QGu Qbe.
Import QGO.
Import QG4 QDT QBW.
Import QAC Qtd QzY.
Import QF5 QHk.
Import QzL QGL Qjq.
Import QFf Qfw QlH.
Import QGM QHl QBA Qos.
Import QGT QiX Qlw Qh4.
Import QH9 QHo QHb QG8 QoH.
Import Qdl QaJ Qb9 QaR Qpq.
Import QId QvM QCN Qoa Qdi.
Import QIv Qv2 Qw7 Qwp QIB QkW QuH QFN.
Import QZo QKL.

Import Qn8.
Import QAM Qwm.
Import QWC.
Import QeM QgQ QdK QeT Qqy QK7 Qcn Qru.
Import Qg9 Qla.
Import QIS QZW QeY.
Import Qmg Qvk.
Import Qr1 QLS QKe QBt QPA Qlj QaE QiL Qas QaD.
Import QJQ Q3J Q2N QG5 Qft QPI QXb QbE Q2n Q3K Q3L Qvg QIw.
Import Qci QaL Q3X Qdb.
Import QXs Q1f QlY QjA QaM QXr Qui.
Import QhE QhP.
Import Qcm ProtectedGlobal.
Import QeP Qfd.
Import Qiw QiD Qej.
Import Qel Qa7.
Import Qee Qjf.
Import Qii QdN.
Import QpR Qg0 Qim QiR QiH QaW Qir Qmu Qd6 QpN RunInvCont QmA QpW Qic Qpa.
Import SiteEm QnW Qot QiC Qiy QiJ QjU Qay QcM QoR PlacedSites Qm5 QlP HandlerFam3 Qnf QoF QnR CoreSites2 Qon QoM Qm7 QlM QiG Qox Qov QeK Qax Qat QbP Qcj Qbq Qa9 QoV Ql1 Qlc Qoe QhI QeB QhH Qbp QoK QoI Qf3 Qoh QnF QgS Qe5 QnV QoN Qc0 Qjk Qa6 QdR QkJ Qls QjR Qpn Qoy QeF QdD Qa1 QaG Qmp Qo5 Qjv QhC Qa8 QoX Qoz QoQ Qkj CoreSites3 Qnc Qbo Qdv Qom.
Import QG QT QN QQ QbL QY Qeq Qc7 QoP QaK Qco QaS QJ Qaf QhT QbM QdL QaF QaO QbB Qca QbA Qlu QBb Qac QaA Qau Qao QU.
Import Qaw.
Import Qk4 QaU Qhp Qea Qaq QZ Qmk Qc5 Qbf QiO QaB QDJ Qag QbO QdV.
Import QC8 Qg1 Qrk Qmt Qaa QjL Qu4 Qa0 QpT Qec QF8 QDI QsI Qaj.
Import QZV Qok Qah.
Import Qem QaT Qc2 Qa4 QAS QKb.
Import QdB Qhi QaQ Qbk Qad Qae QaY.
Import QbS Q21 QZe QRL QJm Qb5 QbH Qf2 Qkx QkK QdO QGD QW4 Q1U QIq Qqo Qab Qan Qbt QbC QqV Qbg.

Import QIw Q25 Q4i QZK QZq Qvg QeM.
Import Q26 QZY.
Import Q1I QkK QbH Qkx Qi0 QbL QGD Qmg Qa9.
Import QK7 QcM Qnl QlM Qfg.
Import Qan.
Import Q4j QKB QJm Qru QHP.
Import Q5C Qiw Qg0 QdV QBt.

Import Q5e QHC Qej.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Lemma push_callee_watch {F}(fin x z:state 64 F) args body ls rt r parent prev base sp cap:
mapped x ->frame_record parent ->w2n prev+104<=w2n parent ->
gas_cell fin parent 8=panSem.Word base ->gas_cell fin parent 16=panSem.Word sp ->gas_cell fin parent 232=panSem.Word cap ->
w2n sp<w2n cap ->w2n cap<=1024 ->w2n base+32*w2n cap<=w2n parent ->(w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base) ->
active_child x parent ->gas_cell x parent 16=gas_cell fin parent 16 ->
watch_kept fin x parent prev ->QJ.entry_call x(strlit "stack_push")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->watch_kept fin z parent prev.
Proof.
intros M Fr Gp B0 S0 C0 Room Lim Below Side Act H16 Wk Enter Run Flow.
pose proof Fr as(Lp & Hp & _);change(w2n parent+280<=2965299200)in Hp.
assert(Cell:forall i,List.In i[8;24;32;40;232;112] ->gas_cell x parent i=gas_cell fin parent i).
{ intros i I;unfold gas_cell;exact(proj1 Wk _(or_intror(ex_intro _ i(conj I eq_refl)))). }
assert(Bx:gas_cell x parent 8=panSem.Word base)by(rewrite(Cell 8)by(cbn;tauto);exact B0).
assert(Cx:gas_cell x parent 232=panSem.Word cap)by(rewrite(Cell 232)by(cbn;tauto);exact C0).
assert(Sx:gas_cell x parent 16=panSem.Word sp)by(rewrite H16;exact S0).
refine(stack_push_watch fin x z args body ls rt r parent base sp cap parent prev M Fr Act Bx Sx Cx Room Lim _ _ Wk Enter Run Flow).
- change(dimword 64)with 18446744073709551616;lia.
- intros a A.
assert(P16:w2n(parent+n2w 16)%w=w2n parent+16)by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
destruct A as[([(off & L & ->)|Hi] & _)|(i & I & ->)].
+ assert(Po:w2n(prev+n2w off)%w=w2n prev+off)by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
split;[unfold outside_interval;rewrite Po;lia|intro E;apply(f_equal(@w2n 64))in E;rewrite Po,P16 in E;lia].
+ split;[unfold outside_interval;right;lia|intro E;subst a;rewrite P16 in Hi;lia].
+ assert(Pi:w2n(parent+n2w i)%w=w2n parent+i)by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];lia);reflexivity).
split;[unfold outside_interval;rewrite Pi;right;lia|intro E;apply(f_equal(@w2n 64))in E;rewrite Pi,P16 in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];lia].
Qed.
End Q8m.

Module Q7G.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qmp Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Import Parameters.
Import Qaw Qcm Qbk QQ ProtectedGlobal Qad Qaa.
Import QeP Qfd.
Import Qiw QiD Qej QY QZ.
Import Qf2 Qea Qel Qbt Qan Qbg Qa7 Qab Qaf.
Import QdV Qee QbL QaU Qjf QaO QaF QbC.
Import Qii QdN.
Import QpR Qg0 Qim QiR QiH Qb5 QaW Qhp Qir Qmu Qd6 QpN RunInvCont QmA QpW Qic Qpa.
Import SiteEm QnW Qot QiC Qiy QiJ QjU Qay QcM QoR PlacedSites Qm5 QlP HandlerFam3 Qnf QoF Qah QnR CoreSites2 Qon QoM Qkx Qm7 QlM QiG Qox Qov QeK Qa4 Qae Qax Qat QbP Qcj Qbq Qa9 QoV Ql1 Qlc Qoe Qaj QhI QeB QhH Qbp QoK QoI Qf3 Qoh Qao Qag QnF QgS Qe5 QnV QoN Qc0 QbA Qjk Qa6 QdR QkJ Qls QjR Qpn Qoy QeF QdD Qa1 QaG Qmp Qo5 Qjv QhC Qa8 QoX Qoz QoQ Qkj CoreSites3 QaT QaA Qnc Qbo Qdv QbH Qom.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Import Qkj SiteEm QnW QoQ Qot QiC Qiy QiJ QjU Qay QcM QoR PlacedSites Qm5 QlP HandlerFam3 Qnf QoF Qf3 Qah QnR CoreSites2 Qon QoM Qkx Qm7 QlM Qjk CoreSites3 Qnc QhC Qa8 QiG Qox Qov QeK Qa4.
Import QkK QoX.
Import asm.
Import Qg9 Qyb Qjr QhL Qay QgU Qcg QaN QA6 Qbh QbH.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcm Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeP Qjf Qee QbL.
Import Qfd QaF QaO Qaj QeB Qim Qa4 Qiw QiD Qej.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdV Qir QbC Qag Qii QiR QdN Qhp Qbp Qm5 Qnf PlacedSites.
Import QpR QnR Qox Qg0 Qmu Qd6 Qa6 Qc0 QbA QpN RunInvCont Qov.
Import QeK QmA SiteEm QoI QoK QoN QpW Qic Qf3.
Import Qoh Qpa Qkj QnW QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoF CoreSites2 Qon QoM Qkx Qm7 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qoe QhI QnF QgS QnV QdR QkJ Qls QjR.
Import Qpn Qoy QeF QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qta Qtf Qla QxO Qu6 Qbz Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgg QAO QwS QAq QAD Qr6 QcU QAG QA5 QsR.
Import QrF Qs1 Qe8 Qcr Quy Qgt Qf9 QbF Qh2 QwW.
Import QvR Qwe Qwr Qsh Qp2 Qba QqL Qp9 Qd9 Qap.
Import QaV Qak QaP QbX Qbb QpH Qbc Qob Qpg QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtr Qkk Qcb Qwg Qdx.
Import Qxu Qai Qnq Qh8 QfE QcL QeG Qxb QjK QbN.
Import QwE QeT Qes Qbm QgH QaH Qf1 Qq5 Qqv Qwn Qch QjE.
Import QAs Qx9 QAx Qne Qau Qpi QsM Qwc Qhe Qw2.
Import QxM QzW Qbn Qda Qdj QhS Qcs Qn7 QlF QaM QcY QlO.
Import QkI Qhb Qca QnT Qfg Qcn QtB QqR Qr7 QpQ Qr9.
Import QwN Qj8 QnX QnS QuU QxG QwO QxT Qg8 Qw1 QdT QqD.
Import Quu QvS QxH Qy0 Qo4 Qzs LowCells Qzz QzA Qy1 Qy6 Qi7.
Import QbE QyG QzP QyH Qh1 QuD QAp Qav QcI.
Import QdX QAW QAP QzX QAo QmE Qk7 QyM QA4 QA3 QcC.
Import Qd2 Qbd QbJ QbT Qas Qaz Qik Qbx Qeu Qky QaY Qfx.
Import QzR QxU Qb6 Qqx Qdu QfF Qcd Qbr Qbv Qoj Qn5 QtI.
Import QvB Qn6 Qmw QwG Qx1 QdH QnU QnO Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdp Qv0 Qhw Qpx Qvc Qlp Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrm Qws Qar QaD QbG QAU Qfp QeA.
Import QfV QfN QaL QbY Qfa QbI Qcz Qew Qfc QaZ Qa5 QcH.
Import QdF Qbw Qdl Qdh QdP Qb9 QdA QdZ Qdc QcN QeJ.
Import QdU Qex Qfi Qc9 Qfm Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5.
Import QeV Qgc Qge Qf7 Qgf Qgn Qgl Qgm Qfr Qek Qgp Qgi.
Import Qc1 QfW QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb3 Qga Qfz QgG Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeO Qb2 Qgr Qc4 QcV QdM QeH Qet QdC Qe0.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeL Qfk Qb8 Qil Qe9.
Import QcB QcX Qe3 Qff Qia Qfy QjM QcJ QqA QbQ QAV Qk9.
Import QAt QqO.
Import Qlb.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QAT QBs QBH QBo QCv QC3.
Import QBZ QCD QvC QCF QC4 QCG QDf.
Import QkS QDr Qpl QCE QC2 QDb.
Import QnL QCs QCr QC1 Qjo QkW QiT QbV Qkq Qdy QBn.
Import QeU QkU QgP QdS Qhn QaB QjG Qiv Qig Qkn Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 Qez Qgb.
Import Qj6 QiY QlD Qkp QaI QeR QdQ QkV QaC Ql5 Qmv.
Import Qa0 Qd0 Qci Qld QjD Qjh Qer QlZ QlT Qk5 Qmj.
Import Qmi QmW Qml Qmr Qmn QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlW QjY Qmq Qny QlE Qnm QnD.
Import QnE QnH QmL QkM Qie Qit Qkr Qjl Qjs QlS Qtt QlA.
Import Qih Qsd Qsr QgY QbM Qs0 Qsl QtG Quh QuP.
Import QBy QBE QrH QBQ QlU QBG QCf QDc QlQ QhT QCK QDp.
Import Qj4 Qco QeX Qck QgN QeQ Qcy Qcv QkN QbD Qfe.
Import QgO Qlq Qm3 Qnb QhX QcD Qk0 Qjb QeZ QoL Qn3 Qu1.
Import QmX QmV Qns Qhk Qrj QrJ QpL QdK Qem Qqd Qpd.
Import QDK QDF.
Import QCX Qtq Qs9 QDg QDq Qlv QCj QBI Qmh QDh QmS.
Import QhN Qlx Qsp Qux QlG.
Import QDL Qlt.
Import Parameters SourceSemantics.
Import option.
Import QCL QoW QCd Qdb QBg QA1 QAu Qzp Qtu QAL Qo7 Qly.
Import Qbs Qyz QuR Qut QA0 Qcc QsE QCJ Qjt Qli QtQ Qq1.
Import Qvu Qzm QCp QCS QsF Qsv.
Import QrQ Qx5 QCI QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfZ Qjc Qgd QjC Qj9 Qka QhF Qe7 Qcf.
Import QcE QcS Qib Qfq QhO Qg3 QeN Qkb Qg2 QjQ Qkg Qeb.
Import Qgh QiK QjN Qkh Qki QjS Qei Qe4 QcQ.
Import Qdt QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qll QmO QkP Qj1 Qrb QjB Qqh Qi8 Qod QiS.
Import Qt7 Qpq Qww QwK QwL QwQ Qwq Qwl QDP.
Import Qno QqQ Qc1.
Import QsP QrZ Qrv QpC.
Import Qy7 QDX.
Import QDG Qnd Ql4 QnQ Qjg QDs LinRel Qxi Qvs QwT Qx2 LinDom.
Import Qyp Qzk QDi.
Import QD8 Quv Qr5 QBh Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qwz QyW QzZ QAI QjT QqF QxV.
Import QeM Qm9 QrI Qu5 QCw QBC RmdEffect ShaEffect.
Import QD9.
Import QDY QCB Qlt Qno QqQ Qc1 Qpl.
Import Qvb Qyk Qx7 Qma QCu QDx QmK Qv8 Qp3 QyQ Qoo.
Import Qpv QyB Qyw QC5 QA2 QCU Qyg QDy QCT QDz QyR.
Import QDS QBP Qqy QAB QDR QtV QDE QDa QEa.
Import Qn8 Qui QD3 QEb QCM QEl Qyd QEp QpS QEc.
Import QoW Qg9 Qla QjR Qcj Qa9 Qdv Qo4.
Import QcE QlB Qn0 Qji QjP QcS Qad QaD Qi1 Qgy Qdw Qdt QY.
Import Qdg Qmx QaW Qay Qbo QcM.
Import Classical.

Import Quw Qat Qa1 Qha QcP Qbn QlQ QdR Qdv Qjg.

Import QbU QlG QeF QdD Qap.
Import QnM QeB QhI QkJ Qjv QhC.
Import QxN QEd Qa3.
Import QBi QAe Qvo Qc6 Qjk Qbh QBJ Qa7 Qbv.
Import QBR Qwj Qzx QDj Qzn Qvq Qf8 Qph Qog Qa8 Qt6 Qqf.
Import QsQ Qxe QxW Qsc QpS Qlr QgW.
Import QFG QBc QFb QzJ QcR QCi QB8 QCq Qht QAN Qri.
Import QxI.
Import Qar Qbl QbT Qbd Qbi.
Import QbK Qb0.
Import QEh.
Import QCh Qbx QiS QaH.
Import Qhq QyA QAH Qxh QfL Qbb QuG QFc QqG Qwt.
Import QE8.
Import Qs3 QzF QsA Qj3 Qam.
Import QF0 QyI.
Import QGC.
Import Qa2 Qd1 Qh3.
Import Qyh.
Import QC6 QxA QzS QlK.


Import QEY QGu Qbe.
Import QGO.
Import QG4 QDT QBW.
Import QAC Qtd QzY.
Import QF5 QHk.
Import QzL QGL Qjq.
Import QFf Qfw QlH.
Import QGM QHl QBA Qos.
Import QGT QiX Qlw Qh4.
Import QH9 QHo QHb QG8 QoH.
Import Qdl QaJ Qb9 QaR Qpq.
Import QId QvM QCN Qoa Qdi.
Import QIv Qv2 Qw7 Qwp QIB QkW QuH QFN.
Import QZo QKL.

Import Qn8.
Import QAM Qwm Qg0 QiD Qiw.
Import QWC.
Import QbP QeM QgQ QdK QeT Qqy QK7 Qcn Qru.
Import Qg9 Qla Qcj.
Import Qel QIS QZW QeY.
Import Qmg Qvk.
Import Qr1 QLS QKe QBt QPA Qlj QeP QaE QiL ProtectedGlobal Qas Qbp QaD.
Import QJQ Q3J Q2N QG5 QaG Qft QPI QXb QbE Q2n Q3K Q3L Qvg QIw.
Import Qci QaL Q3X QeK Qay QcM Qdb.
Import Qa9 QXs Q1f QlY QjA QaM QXr Qui.
Import QG QT QN QQ QbL QY Qeq Qc7 QoP QaK Qco QaS QJ Qaf QhT QbM QdL QaF QaO QbB Qca QbA Qlu QBb Qac QaA Qau Qao QU.
Import Qaw.
Import Qk4 QaU Qhp Qea Qaq QZ Qmk Qc5 Qbf QiO QaB QDJ Qag QbO QdV.
Import QC8 Qg1 Qrk Qmt Qaa QjL Qu4 Qa0 QpT Qec QF8 QDI QsI Qaj.
Import QZV Qok Qah.
Import Qem QaT Qc2 Qa4 QAS QKb.
Import QdB Qhi QaQ Qbk Qad Qae QaY.
Import QbS Q21 QZe QRL QJm Qb5 QbH Qf2 Qkx QkK QdO QGD QW4 Q1U QIq Qqo Qab Qan Qbt QbC QqV Qbg.

Import QIw Q25 Q4i QZK QZq Qvg QeM.
Import Q26 QZY.
Import Q1I Qi0 QbL QGD Qmg.
Import QK7 Qnl Qfg.
Import Qan.
Import Q4j QKB QJm Qru QHP.
Import Q5C Qiw Qg0 QdV Qej QBt.
Import QT QN QU Qmy QY QaC Qau Qaq QaK Qa0 QQ QaF QaO Qfj Qi4 QaW QaM QaI.
Import QgT Q2j Qo3 Qji QG1 QpA.
Import QZ5 Ql7 Qgy QEI Q54 Qug QtP Qpy.
Import Q4S Qcs Qci.
Import QxB.
Import Q27.
Import QNH Q5Q Q5e Qjw Qpz.
Import SiteEm QnW Qot QiC Qiy QiJ QjU Qay QcM QoR PlacedSites Qm5 HandlerFam3 Qnf QoF QnR CoreSites2 Qon QoM Qkx Qm7 QlM QiG Qox Qov QeK Qa4 Qae Qax Qat QbP Qbq Qa9 QoV Ql1 Qlc Qoe Qaj QhI QeB QhH Qbp QoK QoI Qf3 Qoh Qao Qag QnF QgS Qe5 QnV QoN Qc0 QbA Qjk Qa6 QdR QkJ Qls QjR Qpn Qoy QeF QdD Qa1 QaG Qmp Qo5 Qjv QhC Qa8 QoX Qoz QoQ Qkj CoreSites3 QaT QaA Qnc Qbo Qdv QbH Qom QkK Qta Qtf Qcj QlP Qla Qg9 QsC Qah QvC QmS QiV.
Import Qq3 Qyf QoW Qvs QwT Qx2 LinDom LinRel Qxi Qes Qtu Qyv.

Import QKG Q5D QHC Quv.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma memcpy_entry_words {F}(x:state 64 F) args p ls rt:code x=guest_table ->
QJ.entry_call x(strlit "memcpy")args p ls rt ->exists d src n,extra.OPT_MMAP(eval x)args=Some[ValWord d;ValWord src;ValWord n].
Proof.
intros C(vs & Args & Look & _);rewrite C in Look.
assert(D:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite D in Look;destruct(_ && _)%bool eqn:A in Look;[|discriminate Look].
apply Bool.andb_true_iff in A as[_ Shape];apply bool_decide_spec in Shape.
inversion Shape as[|p1 v1 ps1 vs1 E1 T1];subst.
inversion T1 as[|p2 v2 ps2 vs2 E2 T2];subst.
inversion T2 as[|p3 v3 ps3 vs3 E3 T3];subst.
inversion T3;subst.
destruct(shape_word v1(eq_sym E1))as(d & ->);destruct(shape_word v2(eq_sym E2))as(src & ->);destruct(shape_word v3(eq_sym E3))as(n & ->).
exists d,src,n;exact Args.
Qed.

Example memcpy_empty_checked:preserves_key(strlit "evm_empty")12(strlit "memcpy")=true.
Proof. vm_compute;reflexivity. Qed.

 
Lemma memcpy_callee_watch {F}(fin x z:state 64 F) args body ls rt r parent prev:
mapped x ->frame_record parent ->w2n prev+104<=w2n parent ->
(forall d src n,extra.OPT_MMAP(eval x)args=Some[ValWord d;ValWord src;ValWord n] ->
w2n d+w2n n<=w2n prev /\w2n n+32<dimword 64 /\w2n d+w2n n<=dimword 64) ->
watch_kept fin x parent prev ->QJ.entry_call x(strlit "memcpy")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->watch_kept fin z parent prev.
Proof.
intros M Fr Gp Site(W & (ew & Emp))Enter Run Flow.
pose proof Enter as(vs & _ & Lk & _);rewrite(proj1 M)in Lk.
pose proof(preserves_key_sound(strlit "evm_empty")12(strlit "memcpy")memcpy_empty_checked vs body ls rt Lk(set_locals ls(dec_clock x))z r(proj1 M)Run)as Ge.
destruct(memcpy_entry_words x args body ls rt(proj1 M)Enter)as(d & src & n & Av).
destruct(Site d src n Av)as(B & Nb & Db).
split;[|exists ew;rewrite Ge;exact Emp].
intros a A;rewrite <-(W a A).
apply(memcpy_wkeep x z args body ls rt r prev prev d src n(proj1 M)Enter Av Nb Db Run a).
pose proof(proj1(watch_at_or_above_prev parent prev a Fr Gp A))as Up;lia.
Qed.
End Q7G.

Module Q7H.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QI6 QJQ QlY QqX QU Qmy QaK QZ Qaq QbA QY Qa9 Q6V QJ QQ QT QN Qan Qaa Qab QbE QdT Qc0 Qnz QsD Qah ProtectedGlobal Qcn.
Import QaG.

Import QRe QDD Qct.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Theorem finish_copy_below {F}(en u:state 64 F) q args(rec parent prev fp:word 64):
mapped en ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->
memory en rec=panSem.Word parent ->frame_record parent ->
let base:=load_table(memory en)parent 24 in
let off:=load_table(memory en)rec 72 in
let size:=load_table(memory en)rec 80 in
(0<w2n size ->scratchStart<=w2n base /\ w2n base+w2n off<dimword 64) ->
holds(suspended_output parent rec)(memory en) ->placed_frame_buffer en parent ->
FLOOKUP(globals en)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n prev ->w2n prev+104<=w2n parent ->
(forall ds arm s len,lreach(function_body guestFn_finish_child)en finish_dispatch ds ->
memory ds=memory en ->active_child ds parent ->
(arm=failed_message_arm \/ arm=returned_message_arm) ->evaluate(arm,ds)=(None,s) ->
lreach(function_body guestFn_finish_child)en cleanup_copy s ->
eval s(child_gas_load 128)=Some(ValWord len) ->0<w2n len ->0<w2n size ->
gas_cell s parent 24=gas_cell ds parent 24) ->
lreach(function_body guestFn_finish_child)en q u ->calls_here q(strlit "memcpy")args ->
forall d src n,extra.OPT_MMAP(eval u)args=Some[ValWord d;ValWord src;ValWord n] ->
w2n d+w2n n<=w2n prev /\w2n n+32<dimword 64 /\w2n d+w2n n<=dimword 64.
Proof.
intros M Cur Parent Fr base off size Fits Sus Buf Fpe FpP Gp Keep Site Here d src n Av.
destruct(finish_copy_arm_parent en u q args Site Here)
as(ds & arm & s & Dispatch & Mem & Active & Which & Run & Scope & Copy).
assert(Word:gas_cell en rec 0=panSem.Word parent)by(unfold gas_cell;rewrite(proj1 WORD_ADD_0);exact Parent).
pose proof(Active rec parent Cur Word)as Ev.
destruct(reached_output_locals en s rec off size Cur (load_cell_word _ _ _) (load_cell_word _ _ _) Scope)as(Off & Size).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Scope))as Ms.
destruct(cleanup_memcpy_operands s u q args size (proj1 Ms) Size Copy Here d src n Av)as(len & Len & Min & Pos & Dst).
assert(Sz:0<w2n size)by lia;assert(Ln:0<w2n len)by lia.
pose proof(Keep ds arm s len Dispatch Mem Ev Which Run Scope Len Ln Sz)as Same.
assert(Es:active_child s parent).
{ assert(K:keeps_key(strlit "ev") leaves_active arm=true)by(destruct Which as[->| ->];vm_compute;reflexivity).
unfold active_child;rewrite(run_keeps_key _ _ (proj1 active_writer_table)(arm,ds)
(lreach_code _ _ _ _ (proj1 M)Dispatch) K None s Run);exact Ev. }
assert(Cell:gas_cell s parent 24=panSem.Word base).
{ rewrite Same;unfold gas_cell;rewrite Mem;apply(load_cell_word en parent 24). }
pose proof(frame_slot_read s parent 24 base Es(scalar_frame_access s parent 24 Ms Fr ltac:(lia) eq_refl) Cell)as Base.
rewrite(Dst base off Base Off);destruct(Fits Sz)as(Low & Fit).
destruct Sus as(_ & _ & [Z|Win]);[exfalso;unfold size in Sz;rewrite Z in Sz;cbn in Sz;lia|].
unfold placed_frame_buffer in Buf;cbv zeta in Buf;destruct Buf as(fp' & Fp' & Lo & Lc & Bc).
rewrite Fpe in Fp';injection Fp' as <-.
assert(Dw:w2n(base+off)%w=w2n base+w2n off)by(rewrite <-(n2w_w2n off) at 1;rewrite(frame_slot_offset base(w2n off)Fit);reflexivity).
change(w2n(load_table(memory en)rec 72)+w2n(load_table(memory en)rec 80)<=w2n(load_table(memory en)parent 32))in Win.
assert(Nl:w2n n<=w2n size)by(rewrite Min;apply N.le_min_l).
pose proof(w2n_lt fp)as Fl;pose proof(w2n_lt prev)as Pl.
rewrite Dw;change(dimword 64)with 18446744073709551616 in *.
unfold base,off,size in *.
pose proof Fr as(_ & Hp & _);change(w2n parent+280<=2965299200)in Hp.
repeat split;lia.
Qed.
End Q7H.

Module Q7X.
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
Import QbE Qa0 Qau Qci QlY Qnu QqX Qnz QsD QtP Qwf QabF Qakb QEQ QMU Q1d QNH QkK Qcu QgK QRu QRE Qar Qb0 Qh4 Qmy.
Import QNF QaaX QLR.
Import QT QN QU QbO Qc7 QhE Qaq QaK QhP Qec QaS Qbf QJ Qac.
Import Qaw Qcm Qbk QQ ProtectedGlobal Qad Qaa.
Import QeP Qfd.
Import Qiw QiD Qej QY QZ.
Import Qf2 Qea Qel Qbt Qan Qbg Qa7 Qab Qaf.
Import QdV Qee QbL QaU Qjf QaO QaF QbC.
Import Qii QdN.
Import QpR Qg0 Qim QiR QiH Qb5 QaW Qhp Qir Qmu Qd6 QpN RunInvCont QmA QpW Qic Qpa.
Import SiteEm QnW Qot QiC Qiy QiJ QjU Qay QcM QoR PlacedSites Qm5 QlP HandlerFam3 Qnf QoF Qah QnR CoreSites2 Qon QoM Qkx Qm7 QlM QiG Qox Qov QeK Qa4 Qae Qax Qat QbP Qcj Qbq Qa9 QoV Ql1 Qlc Qoe Qaj QhI QeB QhH Qbp QoK QoI Qf3 Qoh Qao Qag QnF QgS Qe5 QnV QoN Qc0 QbA Qjk Qa6 QdR QkJ Qls QjR Qpn Qoy QeF QdD Qa1 QaG Qmp Qo5 Qjv QhC Qa8 QoX Qoz QoQ Qkj CoreSites3 QaT QaA Qnc Qbo Qdv QbH Qom.
Import alignment.
Import list.
Import alist.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Import Qkj SiteEm QnW QoQ Qot QiC Qiy QiJ QjU Qay QcM QoR PlacedSites Qm5 QlP HandlerFam3 Qnf QoF Qf3 Qah QnR CoreSites2 Qon QoM Qkx Qm7 QlM Qjk CoreSites3 Qnc QhC Qa8 QiG Qox Qov QeK Qa4.
Import QkK QoX.
Import asm.
Import Qg9 Qyb Qjr QhL Qay QgU Qcg QaN QA6 Qbh QbH.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcm Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeP Qjf Qee QbL.
Import Qfd QaF QaO Qaj QeB Qim Qa4 Qiw QiD Qej.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdV Qir QbC Qag Qii QiR QdN Qhp Qbp Qm5 Qnf PlacedSites.
Import QpR QnR Qox Qg0 Qmu Qd6 Qa6 Qc0 QbA QpN RunInvCont Qov.
Import QeK QmA SiteEm QoI QoK QoN QpW Qic Qf3.
Import Qoh Qpa Qkj QnW QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoF CoreSites2 Qon QoM Qkx Qm7 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qoe QhI QnF QgS QnV QdR QkJ Qls QjR.
Import Qpn Qoy QeF QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qta Qtf Qla QxO Qu6 Qbz Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgg QAO QwS QAq QAD Qr6 QcU QAG QA5 QsR.
Import QrF Qs1 Qe8 Qcr Quy Qgt Qf9 QbF Qh2 QwW.
Import QvR Qwe Qwr Qsh Qp2 Qba QqL Qp9 Qd9 Qap.
Import QaV Qak QaP QbX Qbb QpH Qbc Qob Qpg QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtr Qkk Qcb Qwg Qdx.
Import Qxu Qai Qnq Qh8 QfE QcL QeG Qxb QjK QbN.
Import QwE QeT Qes Qbm QgH QaH Qf1 Qq5 Qqv Qwn Qch QjE.
Import QAs Qx9 QAx Qne Qau Qpi QsM Qwc Qhe Qw2.
Import QxM QzW Qbn Qda Qdj QhS Qcs Qn7 QlF QaM QcY QlO.
Import QkI Qhb Qca QnT Qfg Qcn QtB QqR Qr7 QpQ Qr9.
Import QwN Qj8 QnX QnS QuU QxG QwO QxT Qg8 Qw1 QdT QqD.
Import Quu QvS QxH Qy0 Qo4 Qzs LowCells Qzz QzA Qy1 Qy6 Qi7.
Import QbE QyG QzP QyH Qh1 QuD QAp Qav QcI.
Import QdX QAW QAP QzX QAo QmE Qk7 QyM QA4 QA3 QcC.
Import Qd2 Qbd QbJ QbT Qas Qaz Qik Qbx Qeu Qky QaY Qfx.
Import QzR QxU Qb6 Qqx Qdu QfF Qcd Qbr Qbv Qoj Qn5 QtI.
Import QvB Qn6 Qmw QwG Qx1 QdH QnU QnO Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdp Qv0 Qhw Qpx Qvc Qlp Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrm Qws Qar QaD QbG QAU Qfp QeA.
Import QfV QfN QaL QbY Qfa QbI Qcz Qew Qfc QaZ Qa5 QcH.
Import QdF Qbw Qdl Qdh QdP Qb9 QdA QdZ Qdc QcN QeJ.
Import QdU Qex Qfi Qc9 Qfm Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5.
Import QeV Qgc Qge Qf7 Qgf Qgn Qgl Qgm Qfr Qek Qgp Qgi.
Import Qc1 QfW QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb3 Qga Qfz QgG Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeO Qb2 Qgr Qc4 QcV QdM QeH Qet QdC Qe0.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeL Qfk Qb8 Qil Qe9.
Import QcB QcX Qe3 Qff Qia Qfy QjM QcJ QqA QbQ QAV Qk9.
Import QAt QqO.
Import Qlb.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QAT QBs QBH QBo QCv QC3.
Import QBZ QCD QvC QCF QC4 QCG QDf.
Import QkS QDr Qpl QCE QC2 QDb.
Import QnL QCs QCr QC1 Qjo QkW QiT QbV Qkq Qdy QBn.
Import QeU QkU QgP QdS Qhn QaB QjG Qiv Qig Qkn Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 Qez Qgb.
Import Qj6 QiY QlD Qkp QaI QeR QdQ QkV QaC Ql5 Qmv.
Import Qa0 Qd0 Qci Qld QjD Qjh Qer QlZ QlT Qk5 Qmj.
Import Qmi QmW Qml Qmr Qmn QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlW QjY Qmq Qny QlE Qnm QnD.
Import QnE QnH QmL QkM Qie Qit Qkr Qjl Qjs QlS Qtt QlA.
Import Qih Qsd Qsr QgY QbM Qs0 Qsl QtG Quh QuP.
Import QBy QBE QrH QBQ QlU QBG QCf QDc QlQ QhT QCK QDp.
Import Qj4 Qco QeX Qck QgN QeQ Qcy Qcv QkN QbD Qfe.
Import QgO Qlq Qm3 Qnb QhX QcD Qk0 Qjb QeZ QoL Qn3 Qu1.
Import QmX QmV Qns Qhk Qrj QrJ QpL QdK Qem Qqd Qpd.
Import QDK QDF.
Import QCX Qtq Qs9 QDg QDq Qlv QCj QBI Qmh QDh QmS.
Import QhN Qlx Qsp Qux QlG.
Import QDL Qlt.
Import Parameters SourceSemantics.
Import option.
Import QCL QoW QCd Qdb QBg QA1 QAu Qzp Qtu QAL Qo7 Qly.
Import Qbs Qyz QuR Qut QA0 Qcc QsE QCJ Qjt Qli QtQ Qq1.
Import Qvu Qzm QCp QCS QsF Qsv.
Import QrQ Qx5 QCI QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfZ Qjc Qgd QjC Qj9 Qka QhF Qe7 Qcf.
Import QcE QcS Qib Qfq QhO Qg3 QeN Qkb Qg2 QjQ Qkg Qeb.
Import Qgh QiK QjN Qkh Qki QjS Qei Qe4 QcQ.
Import Qdt QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qll QmO QkP Qj1 Qrb QjB Qqh Qi8 Qod QiS.
Import Qt7 Qpq Qww QwK QwL QwQ Qwq Qwl QDP.
Import Qno QqQ Qc1.
Import QsP QrZ Qrv QpC.
Import Qy7 QDX.
Import QDG Qnd Ql4 QnQ Qjg QDs LinRel Qxi Qvs QwT Qx2 LinDom.
Import Qyp Qzk QDi.
Import QD8 Quv Qr5 QBh Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qwz QyW QzZ QAI QjT QqF QxV.
Import QeM Qm9 QrI Qu5 QCw QBC RmdEffect ShaEffect.
Import QD9.
Import QDY QCB Qlt Qno QqQ Qc1 Qpl.
Import Qvb Qyk Qx7 Qma QCu QDx QmK Qv8 Qp3 QyQ Qoo.
Import Qpv QyB Qyw QC5 QA2 QCU Qyg QDy QCT QDz QyR.
Import QDS QBP Qqy QAB QDR QtV QDE QDa QEa.
Import Qn8 Qui QD3 QEb QCM QEl Qyd QEp QpS QEc.
Import QoW Qg9 Qla QjR Qcj Qa9 Qdv Qo4.
Import QcE QlB Qn0 Qji QjP QcS Qad QaD Qi1 Qgy Qdw Qdt QY.
Import Qdg Qmx QaW Qay Qbo QcM.
Import Classical.

Import Quw Qat Qa1 Qha QcP Qbn QlQ QdR Qdv Qjg.

Import QbU QlG QeF QdD Qap.
Import QnM QeB QhI QkJ Qjv QhC.
Import QxN QEd Qa3.
Import QBi QAe Qvo Qc6 Qjk Qbh QBJ Qa7 Qbv.
Import QBR Qwj Qzx QDj Qzn Qvq Qf8 Qph Qog Qa8 Qt6 Qqf.
Import QsQ Qxe QxW Qsc QpS Qlr QgW.
Import QFG QBc QFb QzJ QcR QCi QB8 QCq Qht QAN Qri.
Import QxI.
Import Qar Qbl QbT Qbd Qbi.
Import QbK Qb0.
Import QEh.
Import QCh Qbx QiS QaH.
Import Qhq QyA QAH Qxh QfL Qbb QuG QFc QqG Qwt.
Import QE8.
Import Qs3 QzF QsA Qj3 Qam.
Import QF0 QyI.
Import QGC.
Import Qa2 Qd1 Qh3.
Import Qyh.
Import QC6 QxA QzS QlK.


Import QEY QGu Qbe.
Import QGO.
Import QG4 QDT QBW.
Import QAC Qtd QzY.
Import QF5 QHk.
Import QzL QGL Qjq.
Import QFf Qfw QlH.
Import QGM QHl QBA Qos.
Import QGT QiX Qlw Qh4.
Import QH9 QHo QHb QG8 QoH.
Import Qdl QaJ Qb9 QaR Qpq.
Import QId QvM QCN Qoa Qdi.
Import QIv Qv2 Qw7 Qwp QIB QkW QuH QFN.
Import QZo QKL.

Import Qn8.
Import QAM Qwm Qg0 QiD Qiw.
Import QWC.
Import QbP QeM QgQ QdK QeT Qqy QK7 Qcn Qru.
Import Qg9 Qla Qcj.
Import Qel QIS QZW QeY.
Import Qmg Qvk.
Import Qr1 QLS QKe QBt QPA Qlj QeP QaE QiL ProtectedGlobal Qas Qbp QaD.
Import QJQ Q3J Q2N QG5 QaG Qft QPI QXb QbE Q2n Q3K Q3L Qvg QIw.
Import Qci QaL Q3X QeK Qay QcM Qdb.
Import Qa9 QXs Q1f QlY QjA QaM QXr Qui.
Import QG QT QN QQ QbL QY Qeq Qc7 QoP QaK Qco QaS QJ Qaf QhT QbM QdL QaF QaO QbB Qca QbA Qlu QBb Qac QaA Qau Qao QU.
Import Qaw.
Import Qk4 QaU Qhp Qea Qaq QZ Qmk Qc5 Qbf QiO QaB QDJ Qag QbO QdV.
Import QC8 Qg1 Qrk Qmt Qaa QjL Qu4 Qa0 QpT Qec QF8 QDI QsI Qaj.
Import QZV Qok Qah.
Import Qem QaT Qc2 Qa4 QAS QKb.
Import QdB Qhi QaQ Qbk Qad Qae QaY.
Import QbS Q21 QZe QRL QJm Qb5 QbH Qf2 Qkx QkK QdO QGD QW4 Q1U QIq Qqo Qab Qan Qbt QbC QqV Qbg.

Import QIw Q25 Q4i QZK QZq Qvg QeM.
Import Q26 QZY.
Import Q1I QbH Qkx Qi0 QbL QGD Qmg Qa9.
Import QK7 QcM Qnl QlM Qfg.
Import Qan.
Import Q4j QKB QJm Qru QHP.
Import Q5C Qiw Qg0 QdV Qej QBt.
Import QT QN QU Qmy QY QaC Qau Qaq QaK Qao Qa0 QQ QaF QaO QdD Qa8 Qfj Qi4 Qah QaW QaM Qa1 QaI.
Import QgT QaT Q2j Qo3 Qji Qaj QG1 Qat Qc0 QpA.
Import QZ5 Ql7 Qgy QEI Q54 Qug QtP Qpy.
Import Q4S Qcs Qci.
Import QxB.
Import QkK Qoz Q27.
Import Q5D QNH Q5Q Q5e Qjw Qpz.

Import Qy8 QKG QHC QdT Qad.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Lemma failed_retdata_room {F}(ds a c:state 64 F)(parent prev hp ew:word 64):
mapped ds ->active_child ds parent ->frame_record parent ->return_room ds parent prev ->
heap_ptr_at ds hp ->FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew) ->
evaluate(rollback_child_call,ds)=(None,a) ->parent_fields ds a parent ->evaluate(failed_accounting,a)=(None,c) ->
mapped c /\active_child c parent /\return_room c parent prev /\heap_ptr_at c hp /\FLOOKUP(globals c)(strlit "evm_empty")=Some(ValWord ew).
Proof.
intros M Ev Fr Room Hp Emp Roll Pa Acc.
pose proof(mapped_preserved _ _ _ _ Roll M)as Ma;pose proof(mapped_preserved _ _ _ _ Acc Ma)as Mc.
pose proof(pre_keys rollback_child_call _ _ _(proj1 M) ltac:(cbn;tauto) Roll)as Ka.
pose proof(pre_keys failed_accounting _ _ _(proj1 Ma) ltac:(cbn;tauto) Acc)as Kc.
pose proof(accounting_parent_fields a c parent None(proj1 Ma)(kept_active _ _ _ Ka Ev) Fr Acc)as Pc.
pose proof(fields_trans _ _ _ _ Pa Pc)as Pac.
split;[exact Mc|split;[exact(kept_active _ _ _(keys_trans _ _ _ Ka Kc) Ev)|split;[exact(room_transfer _ _ _ _ Pac Room)|split]]].
- unfold heap_ptr_at;rewrite(fail_heap failed_accounting _ _ _(proj1 Ma)(or_intror eq_refl) Acc),(fail_heap rollback_child_call _ _ _(proj1 M)(or_introl eq_refl) Roll);exact Hp.
- exact(kept_empty _ _ _(keys_trans _ _ _ Ka Kc) Emp).
Qed.

 
Lemma retdata_room_watch {F}(fin x z:state 64 F) args body ls rt r parent prev hp:
mapped x ->frame_record parent ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->
FLOOKUP(globals x)(strlit "ev")=Some(ValWord parent) ->return_room x parent prev ->
heap_ptr_at x hp ->w2n hp<=scratchStart ->
watch_kept fin x parent prev ->QJ.entry_call x(strlit "set_retdata")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->watch_kept fin z parent prev.
Proof.
intros M Fr Gp Low Ev Room Hp Hpl Wk Enter Run Flow.
destruct Room as[Z|(rd & cp & A & B & C)].
- exact(retdata_watch fin x z args body ls rt r parent prev(load_table(memory x)parent 144)(n2w 0)hp M Fr Gp Low Ev(load_cell_word _ _ _)Z(or_introl eq_refl)Hp Hpl Wk Enter Run Flow).
- exact(retdata_watch fin x z args body ls rt r parent prev rd cp hp M Fr Gp Low Ev A B(or_intror C)Hp Hpl Wk Enter Run Flow).
Qed.
End Q7X.

Module Q7I.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qmp Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Import Parameters.
Import Qaw Qcm Qbk QQ ProtectedGlobal Qad Qaa.
Import QeP Qfd.
Import Qiw QiD Qej QY QZ.
Import Qf2 Qea Qel Qbt Qan Qbg Qa7 Qab Qaf.
Import QdV Qee QbL QaU Qjf QaO QaF QbC.
Import Qii QdN.
Import QpR Qg0 Qim QiR QiH Qb5 QaW Qhp Qir Qmu Qd6 QpN RunInvCont QmA QpW Qic Qpa.
Import SiteEm QnW Qot QiC Qiy QiJ QjU Qay QcM QoR PlacedSites Qm5 QlP HandlerFam3 Qnf QoF Qah QnR CoreSites2 Qon QoM Qkx Qm7 QlM QiG Qox Qov QeK Qa4 Qae Qax Qat QbP Qcj Qbq Qa9 QoV Ql1 Qlc Qoe Qaj QhI QeB QhH Qbp QoK QoI Qf3 Qoh Qao Qag QnF QgS Qe5 QnV QoN Qc0 QbA Qjk Qa6 QdR QkJ Qls QjR Qpn Qoy QeF QdD Qa1 QaG Qmp Qo5 Qjv QhC Qa8 QoX Qoz QoQ Qkj CoreSites3 QaT QaA Qnc Qbo Qdv QbH Qom.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Import Qkj SiteEm QnW QoQ Qot QiC Qiy QiJ QjU Qay QcM QoR PlacedSites Qm5 QlP HandlerFam3 Qnf QoF Qf3 Qah QnR CoreSites2 Qon QoM Qkx Qm7 QlM Qjk CoreSites3 Qnc QhC Qa8 QiG Qox Qov QeK Qa4.
Import QkK QoX.
Import asm.
Import Qg9 Qyb Qjr QhL Qay QgU Qcg QaN QA6 Qbh QbH.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcm Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeP Qjf Qee QbL.
Import Qfd QaF QaO Qaj QeB Qim Qa4 Qiw QiD Qej.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdV Qir QbC Qag Qii QiR QdN Qhp Qbp Qm5 Qnf PlacedSites.
Import QpR QnR Qox Qg0 Qmu Qd6 Qa6 Qc0 QbA QpN RunInvCont Qov.
Import QeK QmA SiteEm QoI QoK QoN QpW Qic Qf3.
Import Qoh Qpa Qkj QnW QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoF CoreSites2 Qon QoM Qkx Qm7 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qoe QhI QnF QgS QnV QdR QkJ Qls QjR.
Import Qpn Qoy QeF QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qta Qtf Qla QxO Qu6 Qbz Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgg QAO QwS QAq QAD Qr6 QcU QAG QA5 QsR.
Import QrF Qs1 Qe8 Qcr Quy Qgt Qf9 QbF Qh2 QwW.
Import QvR Qwe Qwr Qsh Qp2 Qba QqL Qp9 Qd9 Qap.
Import QaV Qak QaP QbX Qbb QpH Qbc Qob Qpg QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtr Qkk Qcb Qwg Qdx.
Import Qxu Qai Qnq Qh8 QfE QcL QeG Qxb QjK QbN.
Import QwE QeT Qes Qbm QgH QaH Qf1 Qq5 Qqv Qwn Qch QjE.
Import QAs Qx9 QAx Qne Qau Qpi QsM Qwc Qhe Qw2.
Import QxM QzW Qbn Qda Qdj QhS Qcs Qn7 QlF QaM QcY QlO.
Import QkI Qhb Qca QnT Qfg Qcn QtB QqR Qr7 QpQ Qr9.
Import QwN Qj8 QnX QnS QuU QxG QwO QxT Qg8 Qw1 QdT QqD.
Import Quu QvS QxH Qy0 Qo4 Qzs LowCells Qzz QzA Qy1 Qy6 Qi7.
Import QbE QyG QzP QyH Qh1 QuD QAp Qav QcI.
Import QdX QAW QAP QzX QAo QmE Qk7 QyM QA4 QA3 QcC.
Import Qd2 Qbd QbJ QbT Qas Qaz Qik Qbx Qeu Qky QaY Qfx.
Import QzR QxU Qb6 Qqx Qdu QfF Qcd Qbr Qbv Qoj Qn5 QtI.
Import QvB Qn6 Qmw QwG Qx1 QdH QnU QnO Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdp Qv0 Qhw Qpx Qvc Qlp Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrm Qws Qar QaD QbG QAU Qfp QeA.
Import QfV QfN QaL QbY Qfa QbI Qcz Qew Qfc QaZ Qa5 QcH.
Import QdF Qbw Qdl Qdh QdP Qb9 QdA QdZ Qdc QcN QeJ.
Import QdU Qex Qfi Qc9 Qfm Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5.
Import QeV Qgc Qge Qf7 Qgf Qgn Qgl Qgm Qfr Qek Qgp Qgi.
Import Qc1 QfW QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb3 Qga Qfz QgG Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeO Qb2 Qgr Qc4 QcV QdM QeH Qet QdC Qe0.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeL Qfk Qb8 Qil Qe9.
Import QcB QcX Qe3 Qff Qia Qfy QjM QcJ QqA QbQ QAV Qk9.
Import QAt QqO.
Import Qlb.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QAT QBs QBH QBo QCv QC3.
Import QBZ QCD QvC QCF QC4 QCG QDf.
Import QkS QDr Qpl QCE QC2 QDb.
Import QnL QCs QCr QC1 Qjo QkW QiT QbV Qkq Qdy QBn.
Import QeU QkU QgP QdS Qhn QaB QjG Qiv Qig Qkn Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 Qez Qgb.
Import Qj6 QiY QlD Qkp QaI QeR QdQ QkV QaC Ql5 Qmv.
Import Qa0 Qd0 Qci Qld QjD Qjh Qer QlZ QlT Qk5 Qmj.
Import Qmi QmW Qml Qmr Qmn QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlW QjY Qmq Qny QlE Qnm QnD.
Import QnE QnH QmL QkM Qie Qit Qkr Qjl Qjs QlS Qtt QlA.
Import Qih Qsd Qsr QgY QbM Qs0 Qsl QtG Quh QuP.
Import QBy QBE QrH QBQ QlU QBG QCf QDc QlQ QhT QCK QDp.
Import Qj4 Qco QeX Qck QgN QeQ Qcy Qcv QkN QbD Qfe.
Import QgO Qlq Qm3 Qnb QhX QcD Qk0 Qjb QeZ QoL Qn3 Qu1.
Import QmX QmV Qns Qhk Qrj QrJ QpL QdK Qem Qqd Qpd.
Import QDK QDF.
Import QCX Qtq Qs9 QDg QDq Qlv QCj QBI Qmh QDh QmS.
Import QhN Qlx Qsp Qux QlG.
Import QDL Qlt.
Import Parameters SourceSemantics.
Import option.
Import QCL QoW QCd Qdb QBg QA1 QAu Qzp Qtu QAL Qo7 Qly.
Import Qbs Qyz QuR Qut QA0 Qcc QsE QCJ Qjt Qli QtQ Qq1.
Import Qvu Qzm QCp QCS QsF Qsv.
Import QrQ Qx5 QCI QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfZ Qjc Qgd QjC Qj9 Qka QhF Qe7 Qcf.
Import QcE QcS Qib Qfq QhO Qg3 QeN Qkb Qg2 QjQ Qkg Qeb.
Import Qgh QiK QjN Qkh Qki QjS Qei Qe4 QcQ.
Import Qdt QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qll QmO QkP Qj1 Qrb QjB Qqh Qi8 Qod QiS.
Import Qt7 Qpq Qww QwK QwL QwQ Qwq Qwl QDP.
Import Qno QqQ Qc1.
Import QsP QrZ Qrv QpC.
Import Qy7 QDX.
Import QDG Qnd Ql4 QnQ Qjg QDs LinRel Qxi Qvs QwT Qx2 LinDom.
Import Qyp Qzk QDi.
Import QD8 Quv Qr5 QBh Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qwz QyW QzZ QAI QjT QqF QxV.
Import QeM Qm9 QrI Qu5 QCw QBC RmdEffect ShaEffect.
Import QD9.
Import QDY QCB Qlt Qno QqQ Qc1 Qpl.
Import Qvb Qyk Qx7 Qma QCu QDx QmK Qv8 Qp3 QyQ Qoo.
Import Qpv QyB Qyw QC5 QA2 QCU Qyg QDy QCT QDz QyR.
Import QDS QBP Qqy QAB QDR QtV QDE QDa QEa.
Import Qn8 Qui QD3 QEb QCM QEl Qyd QEp QpS QEc.
Import QoW Qg9 Qla QjR Qcj Qa9 Qdv Qo4.
Import QcE QlB Qn0 Qji QjP QcS Qad QaD Qi1 Qgy Qdw Qdt QY.
Import Qdg Qmx QaW Qay Qbo QcM.
Import Classical.

Import Quw Qat Qa1 Qha QcP Qbn QlQ QdR Qdv Qjg.

Import QbU QlG QeF QdD Qap.
Import QnM QeB QhI QkJ Qjv QhC.
Import QxN QEd Qa3.
Import QBi QAe Qvo Qc6 Qjk Qbh QBJ Qa7 Qbv.
Import QBR Qwj Qzx QDj Qzn Qvq Qf8 Qph Qog Qa8 Qt6 Qqf.
Import QsQ Qxe QxW Qsc QpS Qlr QgW.
Import QFG QBc QFb QzJ QcR QCi QB8 QCq Qht QAN Qri.
Import QxI.
Import Qar Qbl QbT Qbd Qbi.
Import QbK Qb0.
Import QEh.
Import QCh Qbx QiS QaH.
Import Qhq QyA QAH Qxh QfL Qbb QuG QFc QqG Qwt.
Import QE8.
Import Qs3 QzF QsA Qj3 Qam.
Import QF0 QyI.
Import QGC.
Import Qa2 Qd1 Qh3.
Import Qyh.
Import QC6 QxA QzS QlK.


Import QEY QGu Qbe.
Import QGO.
Import QG4 QDT QBW.
Import QAC Qtd QzY.
Import QF5 QHk.
Import QzL QGL Qjq.
Import QFf Qfw QlH.
Import QGM QHl QBA Qos.
Import QGT QiX Qlw Qh4.
Import QH9 QHo QHb QG8 QoH.
Import Qdl QaJ Qb9 QaR Qpq.
Import QId QvM QCN Qoa Qdi.
Import QIv Qv2 Qw7 Qwp QIB QkW QuH QFN.
Import QZo QKL.

Import Qn8.
Import QAM Qwm Qg0 QiD Qiw.
Import QWC.
Import QbP QeM QgQ QdK QeT Qqy QK7 Qcn Qru.
Import Qg9 Qla Qcj.
Import Qel QIS QZW QeY.
Import Qmg Qvk.
Import Qr1 QLS QKe QBt QPA Qlj QeP QaE QiL ProtectedGlobal Qas Qbp QaD.
Import QJQ Q3J Q2N QG5 QaG Qft QPI QXb QbE Q2n Q3K Q3L Qvg QIw.
Import Qci QaL Q3X QeK Qay QcM Qdb.
Import Qa9 QXs Q1f QlY QjA QaM QXr Qui.
Import QG QT QN QQ QbL QY Qeq Qc7 QoP QaK Qco QaS QJ Qaf QhT QbM QdL QaF QaO QbB Qca QbA Qlu QBb Qac QaA Qau Qao QU.
Import Qaw.
Import Qk4 QaU Qhp Qea Qaq QZ Qmk Qc5 Qbf QiO QaB QDJ Qag QbO QdV.
Import QC8 Qg1 Qrk Qmt Qaa QjL Qu4 Qa0 QpT Qec QF8 QDI QsI Qaj.
Import QZV Qok Qah.
Import Qem QaT Qc2 Qa4 QAS QKb.
Import QdB Qhi QaQ Qbk Qad Qae QaY.
Import QbS Q21 QZe QRL QJm Qb5 QbH Qf2 Qkx QkK QdO QGD QW4 Q1U QIq Qqo Qab Qan Qbt QbC QqV Qbg.

Import QIw Q25 Q4i QZK QZq Qvg QeM.
Import Q26 QZY.
Import Q1I QbH Qkx Qi0 QbL QGD Qmg Qa9.
Import QK7 QcM Qnl QlM Qfg.
Import Qan.
Import QKB QJm Qru QHP.
Import Q5C Qiw Qg0 QdV Qej QBt.
Import QT QN QU Qmy QY QaC Qau Qaq QaK Qao Qa0 QQ QaF QaO QdD Qa8 Qfj Qi4 Qah QaW QaM Qa1 QaI.
Import QgT QaT Q2j Qo3 Qji Qaj QG1 Qat Qc0 QpA.
Import QZ5 Ql7 Qgy QEI Q54 Qug QtP Qpy.
Import Q4S Qcs Qci.
Import QxB.
Import QkK Qoz Q27.
Import QNH Q5e Qjw.

Import QKG Q5D Q4j QHC Q5Q Qpz.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem set_retdata_zero_wkeep {F}(s t:state 64 F)(ev ew:word 64) ret:code s=guest_table ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(locals s)(strlit "n")=Some(ValWord(n2w 0)) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord ew) ->frame_record ev ->
evaluate(function_body guestFn_set_retdata,s)=(Some(panSem.Return ret),t) ->forall a,off_frame ev a ->memory t a=memory s a.
Proof.
intros C Ev Ln Emp Fr E a Ha.
unfold function_body in E;cbn[guestFn_set_retdata body]in E.
destruct(seq_some _ _ _ _ _ E)as[E1|(m & E1 & E2)].
- apply returned_if_yes in E1.
destruct(seq_some _ _ _ _ _ E1)as[Es|(m1 & Es & E1')];
[destruct(ev_store_w 144 _ _ _ _ _ a Es Ev(vw_global _ _ _ Emp)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(ev_store_w 144 _ _ _ _ _ a Es Ev(vw_global _ _ _ Emp)ltac:(lia)ltac:(lia)Fr Ha)as(_ & M1 & _ & G1 & _).
assert(Ev1:FLOOKUP(globals m1)(strlit "ev")=Some(ValWord ev))by(rewrite G1;exact Ev).
destruct(seq_some _ _ _ _ _ E1')as[Es2|(m2 & Es2 & E2')];
[destruct(ev_store_w 152 _ _ _ _ _ a Es2 Ev1(vw_const _ _)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(ev_store_w 152 _ _ _ _ _ a Es2 Ev1(vw_const _ _)ltac:(lia)ltac:(lia)Fr Ha)as(_ & M2 & _ & G2 & _).
assert(Ev2:FLOOKUP(globals m2)(strlit "ev")=Some(ValWord ev))by(rewrite G2;exact Ev1).
destruct(seq_some _ _ _ _ _ E2')as[Es3|(m3 & Es3 & E3')];
[destruct(ev_store_w 216 _ _ _ _ _ a Es3 Ev2(vw_const _ _)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(ev_store_w 216 _ _ _ _ _ a Es3 Ev2(vw_const _ _)ltac:(lia)ltac:(lia)Fr Ha)as(_ & M3 & _ & _ & _).
destruct(return_mem _ _ _ _ E3')as(Mt & _);rewrite Mt,M3,M2,M1;reflexivity.
- exfalso;destruct(ifskip_none _ _ _ _ E1)as(g1 & G1 & [(_ & Ex)|(Z & _)]).
+ destruct(seq_none _ _ _ _ Ex)as(x1 & _ & Ex1);destruct(seq_none _ _ _ _ Ex1)as(x2 & _ & Ex2);
destruct(seq_none _ _ _ _ Ex2)as(x3 & _ & Ex3);destruct(return_mem _ _ _ _ Ex3)as(_ & N);exact(N eq_refl).
+ cbn[eval]in G1;rewrite Ln in G1;vm_compute in G1;injection G1 as <-;vm_compute in Z;discriminate Z.
Qed.

 
Lemma retdata_zero_watch {F}(fin x z:state 64 F) body ls rt r cur child parent prev:
mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord cur) ->(cur=child \/cur=parent) ->
frame_record child ->frame_record parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->
watch_kept fin x parent prev ->
QJ.entry_call x(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)]body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->watch_kept fin z parent prev.
Proof.
intros M Ev Which FrC FrP Gc Gp(W & (ew & Emp))Enter Run Flow.
pose proof Enter as(vs & _ & Lk & _);rewrite(proj1 M)in Lk.
pose proof(preserves_key_sound(strlit "evm_empty")12(strlit "set_retdata")retdata_empty_checked vs body ls rt Lk(set_locals ls(dec_clock x))z r(proj1 M)Run)as Ge.
destruct(retdata_entry x _ body ls rt(proj1 M)Enter)as(p & nv & Am & -> & Ln).
assert(Nv:nv=n2w 0).
{ cbn in Am;destruct(FLOOKUP(locals x)(strlit "empty"))as[h|];cbn in Am;[injection Am as _ Nv;exact(eq_sym Nv)|discriminate Am]. }
subst nv;set(en:=set_locals ls(dec_clock x))in *.
assert(Ez:empty_word z)by(exists ew;rewrite Ge;exact Emp).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- split;[|exact Ez];intros a A;rewrite <-(W a A).
assert(Off:off_frame cur a).
{ destruct Which as[-> | ->].
- pose proof(watch_above_child child prev parent a FrP Gc Gp A)as Hi.
pose proof FrC as(Lc & Hc & _);change(w2n child+280<=2965299200)in Hc.
intros k K1 K2 E;apply(f_equal(@w2n 64))in E;rewrite frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- exact(proj2(watch_at_or_above_prev parent prev a FrP Gp A)). }
assert(Frc:frame_record cur)by(destruct Which as[-> | ->];assumption).
exact(set_retdata_zero_wkeep en z cur ew rv(proj1 M)Ev Ln Emp Frc Run a Off).
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 4)(function_body guestFn_set_retdata)ltac:(vm_compute;reflexivity)en z _(proj1 M)Run).
Qed.
End Q7I.

Module Q5T.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QI6 QKB Qa9 QxB QdR QzM Qdv QlY QjA QqX QsD Qnu Qwf QY Qmy Qaq QaK Qan QdN QdV QQ Qcu QbL Qad QN QT QJ Ql7 QU Qab Qaa Qci QbE QgK.
Import QMC Qa0 Qy8 QAc Qac.


Import Q6B QLq QTZ QtP Qnz.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Lemma finish_rollback_message_reach {F}(e u:state 64 F) q args:
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "rollback_child_access")args ->
(exists ds w,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/
exists ds,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\memory ds=memory e /\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) /\
u=ds /\q=rollback_child_call.
Proof.
intros R Here.
pose proof(Qa9.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[Rl|(wz & _ & _ & Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> & _)|(gwz & Test & Pb & Rb)];[notsite Here|].
destruct(negb(bool_decide(gwz=n2w 0)))eqn:Message.
{ left;lazymatch type of P with lreach _ _ _ ?ds=>exists ds,gwz;split;[exact P|split;[exact Test|exact Message]]end. }
right.
destruct(tseq _ _ _ _ _ _ _ Pb Rb)as[(-> & _)|[Rl2|(w3z & Arm & P3 & R3)]];[notsite Here| |].
2:{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ R3 Here)as I;vm_compute in I;exact I. }
destruct(global_assign_view _ _ _ _ SetRec)as(Mrec & Lrec).
destruct(global_assign_view _ _ _ _ SetEv)as(Mev & Lev).
pose proof(frame_slot_sound(strlit "kind") creation_finish_prefix eq_refl _ _ None Create Logic.I)as K.
cbn[eval]in Test;rewrite Lrec,Lev,K in Test.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>
pose proof(skipped_creation_identity sn mid gwz Test Message Create)as Same end.
destruct(global_assign_keys _ _ _ _ SetRec)as(_ & Krec).
destruct(global_assign_keys _ _ _ _ SetEv)as(_ & Kev).
lazymatch type of P with lreach _ _ _ ?ds=>exists ds end.
split;[exact P|split;[now rewrite Mrec,Mev,Same|split;[|split]]].
- intros rec parent Cur Word;rewrite Same in SetEv.
refine(switch_sets_parent _ _ _ _ parent _ SetEv SetRec).
unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(switched_parent_binding e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1),Same;reflexivity.
- pose proof(lrs _ _ _ _ _ _ Pb(l_seql _ _ _))as Pi2.
destruct(tif _ _ _ _ _ _ _ _ Pi2 Rl2)as[(-> & _)|(aw & ATest & Pa & Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed.
+ destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here| |exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq & ->);split;[reflexivity|rewrite Eq;reflexivity].
+ destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
Qed.

Lemma finish_rollback_creation {F}(e u:state 64 F) q args:
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "rollback_child_access")args ->
(exists ds w,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->
exists sn mid ds v,lreach(function_body guestFn_finish_child)e creation_finish_prefix sn /\state_frame sn=state_frame e /\
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(creation_finish_prefix,sn)=(None,mid) /\
lreach(function_body guestFn_finish_child)e finish_dispatch ds /\memory ds=memory mid /\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals mid)k) /\
u=set_var(strlit "empty")v ds /\q=rollback_child_call.
Proof.
intros R Here(ds0 & w0z & D0 & T0 & C0).
pose proof(Qa9.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pcr.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[Rl|(wz & _ & _ & Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> & _)|(gwz & Test & Pb & Rb)];[notsite Here|].
lazymatch type of P with lreach _ _ _ ?d=>pose proof(dispatch_unique e ds0 d D0 P)as Same0;subst ds0 end.
rewrite Test in T0;injection T0 as <-;rewrite C0 in Rb,Pb.
destruct(global_assign_view _ _ _ _ SetRec)as(Mrec & Lrec).
destruct(global_assign_view _ _ _ _ SetEv)as(Mev & Lev).
destruct(global_assign_keys _ _ _ _ SetRec)as(_ & Krec).
destruct(global_assign_keys _ _ _ _ SetEv)as(_ & Kev).
pose proof(frame_slot_sound(strlit "parent") creation_finish_prefix eq_refl _ _ None Create Logic.I)as Kp.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>
lazymatch type of P with lreach _ _ _ ?d=>
assert(Front:lreach(function_body guestFn_finish_child)e creation_finish_prefix sn /\state_frame sn=state_frame e /\
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(creation_finish_prefix,sn)=(None,mid) /\
lreach(function_body guestFn_finish_child)e finish_dispatch d /\memory d=memory mid /\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell e rec 0=panSem.Word parent ->FLOOKUP(globals d)(strlit "ev")=Some(ValWord parent)) /\
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals d)k=FLOOKUP(globals mid)k));
[|destruct Front as(F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8);
adv Pb Rb Here;
lazymatch type of Pb with lreach _ _ _(set_var _ ?vv d)=>exists sn,mid,d,vv end;
refine(conj F1(conj F2(conj F3(conj F4(conj F5(conj F6(conj F7(conj F8 _))))))))]
end end.
{ split;[exact Pcr|split;[reflexivity|split;[|split;[exact Create|split;[exact P|split;[now rewrite Mrec,Mev|split]]]]]].
- cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));
change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
- intros rec parent Cur Word.
refine(switch_sets_parent _ _ _ _ parent _ SetEv SetRec).
unfold has_word;rewrite Kp;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(switched_parent_binding e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1);reflexivity. }
destruct(tif _ _ _ _ _ _ _ _ Pb Rb)as[(-> & _)|(aw & ATest & Pa & Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed.
- destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here| |exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq & ->);split;[reflexivity|rewrite Eq;reflexivity].
- destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
Qed.
End Q5T.

Module Q7Y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qmp Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Import Parameters.
Import Qaw Qcm Qbk QQ ProtectedGlobal Qad Qaa.
Import QeP Qfd.
Import Qiw QiD Qej QY QZ.
Import Qf2 Qea Qel Qbt Qan Qbg Qa7 Qab Qaf.
Import QdV Qee QbL QaU Qjf QaO QaF QbC.
Import Qii QdN.
Import QpR Qg0 Qim QiR QiH Qb5 QaW Qhp Qir Qmu Qd6 QpN RunInvCont QmA QpW Qic Qpa.
Import SiteEm QnW Qot QiC Qiy QiJ QjU Qay QcM QoR PlacedSites Qm5 QlP HandlerFam3 Qnf QoF Qah QnR CoreSites2 Qon QoM Qkx Qm7 QlM QiG Qox Qov QeK Qa4 Qae Qax Qat QbP Qcj Qbq Qa9 QoV Ql1 Qlc Qoe Qaj QhI QeB QhH Qbp QoK QoI Qf3 Qoh Qao Qag QnF QgS Qe5 QnV QoN Qc0 QbA Qjk Qa6 QdR QkJ Qls QjR Qpn Qoy QeF QdD Qa1 QaG Qmp Qo5 Qjv QhC Qa8 QoX Qoz QoQ Qkj CoreSites3 QaT QaA Qnc Qbo Qdv QbH Qom.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Import Qkj SiteEm QnW QoQ Qot QiC Qiy QiJ QjU Qay QcM QoR PlacedSites Qm5 QlP HandlerFam3 Qnf QoF Qf3 Qah QnR CoreSites2 Qon QoM Qkx Qm7 QlM Qjk CoreSites3 Qnc QhC Qa8 QiG Qox Qov QeK Qa4.
Import QkK QoX.
Import asm.
Import Qg9 Qyb Qjr QhL Qay QgU Qcg QaN QA6 Qbh QbH.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcm Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeP Qjf Qee QbL.
Import Qfd QaF QaO Qaj QeB Qim Qa4 Qiw QiD Qej.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdV Qir QbC Qag Qii QiR QdN Qhp Qbp Qm5 Qnf PlacedSites.
Import QpR QnR Qox Qg0 Qmu Qd6 Qa6 Qc0 QbA QpN RunInvCont Qov.
Import QeK QmA SiteEm QoI QoK QoN QpW Qic Qf3.
Import Qoh Qpa Qkj QnW QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoF CoreSites2 Qon QoM Qkx Qm7 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qoe QhI QnF QgS QnV QdR QkJ Qls QjR.
Import Qpn Qoy QeF QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qta Qtf Qla QxO Qu6 Qbz Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgg QAO QwS QAq QAD Qr6 QcU QAG QA5 QsR.
Import QrF Qs1 Qe8 Qcr Quy Qgt Qf9 QbF Qh2 QwW.
Import QvR Qwe Qwr Qsh Qp2 Qba QqL Qp9 Qd9 Qap.
Import QaV Qak QaP QbX Qbb QpH Qbc Qob Qpg QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtr Qkk Qcb Qwg Qdx.
Import Qxu Qai Qnq Qh8 QfE QcL QeG Qxb QjK QbN.
Import QwE QeT Qes Qbm QgH QaH Qf1 Qq5 Qqv Qwn Qch QjE.
Import QAs Qx9 QAx Qne Qau Qpi QsM Qwc Qhe Qw2.
Import QxM QzW Qbn Qda Qdj QhS Qcs Qn7 QlF QaM QcY QlO.
Import QkI Qhb Qca QnT Qfg Qcn QtB QqR Qr7 QpQ Qr9.
Import QwN Qj8 QnX QnS QuU QxG QwO QxT Qg8 Qw1 QdT QqD.
Import Quu QvS QxH Qy0 Qo4 Qzs LowCells Qzz QzA Qy1 Qy6 Qi7.
Import QbE QyG QzP QyH Qh1 QuD QAp Qav QcI.
Import QdX QAW QAP QzX QAo QmE Qk7 QyM QA4 QA3 QcC.
Import Qd2 Qbd QbJ QbT Qas Qaz Qik Qbx Qeu Qky QaY Qfx.
Import QzR QxU Qb6 Qqx Qdu QfF Qcd Qbr Qbv Qoj Qn5 QtI.
Import QvB Qn6 Qmw QwG Qx1 QdH QnU QnO Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdp Qv0 Qhw Qpx Qvc Qlp Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrm Qws Qar QaD QbG QAU Qfp QeA.
Import QfV QfN QaL QbY Qfa QbI Qcz Qew Qfc QaZ Qa5 QcH.
Import QdF Qbw Qdl Qdh QdP Qb9 QdA QdZ Qdc QcN QeJ.
Import QdU Qex Qfi Qc9 Qfm Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5.
Import QeV Qgc Qge Qf7 Qgf Qgn Qgl Qgm Qfr Qek Qgp Qgi.
Import Qc1 QfW QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb3 Qga Qfz QgG Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeO Qb2 Qgr Qc4 QcV QdM QeH Qet QdC Qe0.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeL Qfk Qb8 Qil Qe9.
Import QcB QcX Qe3 Qff Qia Qfy QjM QcJ QqA QbQ QAV Qk9.
Import QAt QqO.
Import Qlb.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QAT QBs QBH QBo QCv QC3.
Import QBZ QCD QvC QCF QC4 QCG QDf.
Import QkS QDr Qpl QCE QC2 QDb.
Import QnL QCs QCr QC1 Qjo QkW QiT QbV Qkq Qdy QBn.
Import QeU QkU QgP QdS Qhn QaB QjG Qiv Qig Qkn Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 Qez Qgb.
Import Qj6 QiY QlD Qkp QaI QeR QdQ QkV QaC Ql5 Qmv.
Import Qa0 Qd0 Qci Qld QjD Qjh Qer QlZ QlT Qk5 Qmj.
Import Qmi QmW Qml Qmr Qmn QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlW QjY Qmq Qny QlE Qnm QnD.
Import QnE QnH QmL QkM Qie Qit Qkr Qjl Qjs QlS Qtt QlA.
Import Qih Qsd Qsr QgY QbM Qs0 Qsl QtG Quh QuP.
Import QBy QBE QrH QBQ QlU QBG QCf QDc QlQ QhT QCK QDp.
Import Qj4 Qco QeX Qck QgN QeQ Qcy Qcv QkN QbD Qfe.
Import QgO Qlq Qm3 Qnb QhX QcD Qk0 Qjb QeZ QoL Qn3 Qu1.
Import QmX QmV Qns Qhk Qrj QrJ QpL QdK Qem Qqd Qpd.
Import QDK QDF.
Import QCX Qtq Qs9 QDg QDq Qlv QCj QBI Qmh QDh QmS.
Import QhN Qlx Qsp Qux QlG.
Import QDL Qlt.
Import Parameters SourceSemantics.
Import option.
Import QCL QoW QCd Qdb QBg QA1 QAu Qzp Qtu QAL Qo7 Qly.
Import Qbs Qyz QuR Qut QA0 Qcc QsE QCJ Qjt Qli QtQ Qq1.
Import Qvu Qzm QCp QCS QsF Qsv.
Import QrQ Qx5 QCI QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfZ Qjc Qgd QjC Qj9 Qka QhF Qe7 Qcf.
Import QcE QcS Qib Qfq QhO Qg3 QeN Qkb Qg2 QjQ Qkg Qeb.
Import Qgh QiK QjN Qkh Qki QjS Qei Qe4 QcQ.
Import Qdt QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qll QmO QkP Qj1 Qrb QjB Qqh Qi8 Qod QiS.
Import Qt7 Qpq Qww QwK QwL QwQ Qwq Qwl QDP.
Import Qno QqQ Qc1.
Import QsP QrZ Qrv QpC.
Import Qy7 QDX.
Import QDG Qnd Ql4 QnQ Qjg QDs LinRel Qxi Qvs QwT Qx2 LinDom.
Import Qyp Qzk QDi.
Import QD8 Quv Qr5 QBh Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qwz QyW QzZ QAI QjT QqF QxV.
Import QeM Qm9 QrI Qu5 QCw QBC RmdEffect ShaEffect.
Import QD9.
Import QDY QCB Qlt Qno QqQ Qc1 Qpl.
Import Qvb Qyk Qx7 Qma QCu QDx QmK Qv8 Qp3 QyQ Qoo.
Import Qpv QyB Qyw QC5 QA2 QCU Qyg QDy QCT QDz QyR.
Import QDS QBP Qqy QAB QDR QtV QDE QDa QEa.
Import Qn8 Qui QD3 QEb QCM QEl Qyd QEp QpS QEc.
Import QoW Qg9 Qla QjR Qcj Qa9 Qdv Qo4.
Import QcE QlB Qn0 Qji QjP QcS Qad QaD Qi1 Qgy Qdw Qdt QY.
Import Qdg Qmx QaW Qay Qbo QcM.
Import Classical.

Import Quw Qat Qa1 Qha QcP Qbn QlQ QdR Qdv Qjg.

Import QbU QlG QeF QdD Qap.
Import QnM QeB QhI QkJ Qjv QhC.
Import QxN QEd Qa3.
Import QBi QAe Qvo Qc6 Qjk Qbh QBJ Qa7 Qbv.
Import QBR Qwj Qzx QDj Qzn Qvq Qf8 Qph Qog Qa8 Qt6 Qqf.
Import QsQ Qxe QxW Qsc QpS Qlr QgW.
Import QFG QBc QFb QzJ QcR QCi QB8 QCq Qht QAN Qri.
Import QxI.
Import Qar Qbl QbT Qbd Qbi.
Import QbK Qb0.
Import QEh.
Import QCh Qbx QiS QaH.
Import Qhq QyA QAH Qxh QfL Qbb QuG QFc QqG Qwt.
Import QE8.
Import Qs3 QzF QsA Qj3 Qam.
Import QF0 QyI.
Import QGC.
Import Qa2 Qd1 Qh3.
Import Qyh.
Import QC6 QxA QzS QlK.


Import QEY QGu Qbe.
Import QGO.
Import QG4 QDT QBW.
Import QAC Qtd QzY.
Import QF5 QHk.
Import QzL QGL Qjq.
Import QFf Qfw QlH.
Import QGM QHl QBA Qos.
Import QGT QiX Qlw Qh4.
Import QH9 QHo QHb QG8 QoH.
Import Qdl QaJ Qb9 QaR Qpq.
Import QId QvM QCN Qoa Qdi.
Import QIv Qv2 Qw7 Qwp QIB QkW QuH QFN.
Import QZo QKL.

Import Qn8.
Import QAM Qwm Qg0 QiD Qiw.
Import QWC.
Import QbP QeM QgQ QdK QeT Qqy QK7 Qcn Qru.
Import Qg9 Qla Qcj.
Import Qel QIS QZW QeY.
Import Qmg Qvk.
Import Qr1 QLS QKe QBt QPA Qlj QeP QaE QiL ProtectedGlobal Qas Qbp QaD.
Import QJQ Q3J Q2N QG5 QaG Qft QPI QXb QbE Q2n Q3K Q3L Qvg QIw.
Import Qci QaL Q3X QeK Qay QcM Qdb.
Import Qa9 QXs Q1f QlY QjA QaM QXr Qui.
Import QG QT QN QQ QbL QY Qeq Qc7 QoP QaK Qco QaS QJ Qaf QhT QbM QdL QaF QaO QbB Qca QbA Qlu QBb Qac QaA Qau Qao QU.
Import Qaw.
Import Qk4 QaU Qhp Qea Qaq QZ Qmk Qc5 Qbf QiO QaB QDJ Qag QbO QdV.
Import QC8 Qg1 Qrk Qmt Qaa QjL Qu4 Qa0 QpT Qec QF8 QDI QsI Qaj.
Import QZV Qok Qah.
Import Qem QaT Qc2 Qa4 QAS QKb.
Import QdB Qhi QaQ Qbk Qad Qae QaY.
Import QbS Q21 QZe QRL QJm Qb5 QbH Qf2 Qkx QkK QdO QGD QW4 Q1U QIq Qqo Qab Qan Qbt QbC QqV Qbg.

Import QIw Q25 Q4i QZK QZq QeM.
Import Q26 QZY.
Import Q1I QbH Qkx Qi0 QGD Qmg.
Import QK7 QcM Qnl QlM Qfg.

Import QJm Qru QHP.
Import Q5C Qiw Qg0 Qej QBt.
Import Qao QdD Qa8 Qfj.
Import Q2j Qo3 Qji QG1 Qc0 QpA.
Import QZ5 QEI Q54 Qug.
Import Q4S.

Import QkK Qoz Q27.
Import QNH Q5e Qjw.
Import QKG Q5D Q5Q.
Import QI6 Qy8 QLq QKB Qa9 QxB QdR QzM Qdv QlY QjA QqX QsD Qnu QtP Qwf Qan QdV QbL Ql7 Qaa Qci QgK.
Import QMC Qf8 Q2o QAd QMU QEQ.
Import Qqa Qrm.
Import QG Qab QblZ Qa1 QXb QaXI Qbx8 QbFS QPI.
Import Qad Qgy Qa0 Q1w.
Import QbKv Qb0 Qd1 QbKw QbFV Qh4 Qar Qbi Qef Qa1p Qkl.
Import QbUP Quo QaH Qam QaX QcE Qcq Qvr.
Import Qcu QdN.
Import Qac Qhx Qft.
Import QkD QgB.
Import QGc.
Import QGF Qgu.
Import Qdw.
Import Qba.
Import QH6.
Import QDu QcG QbB QaF QaO QfG.
Import QuX QJ QGX.
Import Qa30.
Import Qbrb Qhc QblT Qbq9.


Import Q9I QaAG QbbE Qbc9 Qah6.
Import QFr Qa72 QatJ QaoA.
Import QarE.
Import QarF Qbda.
Import Q1a QbPa QamM.
Import QbUO Qa6D Qmy QbE QgT.
Import QcjC.
Import Qcwf QaW Qah Qnz.
Import Qpy.
Import Qmd Qt8 QaK.
Import QT QN QU QaT Qaj Qat QgS Qau Qbn Qda Qdj QhS Qcs QY QbO.
Import Qn7.
Import QlF QaM QcY.
Import QkI QaI QaC Qhz QoE Qfn QhX Qaq Qa6.
Import Qvx Qe5 QxS.
Import MessageFields QgP QZ QaB.
Import QF2 Qi4.
Import Qzo QqD.
Import QQ.
Import Qax Qae.
Import QcX.
Import QnS Qih QOL.
Import Qee.

Import Q7I Q4j QHC QAc QZy QabF Qvg QbP Qpz QaG.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Example rollback_empty_checked:preserves_key(strlit "evm_empty")12(strlit "rollback_child_access")=true.
Proof. vm_compute;reflexivity. Qed.

 
Lemma rollback_watch {F}(fin x z:state 64 F) args body ls rt r child parent prev:
mapped x ->frame_record child ->frame_record parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->
extra.OPT_MMAP(eval x)args=Some[ValWord child] ->rollback_ready x child ->
watch_kept fin x parent prev ->QJ.entry_call x(strlit "rollback_child_access")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->watch_kept fin z parent prev.
Proof.
intros M FrC FrP Gc Gp Args Ready(W & (ew & Emp))Enter Run Flow.
pose proof Enter as(vs & A0 & Lk & _);rewrite(proj1 M)in Lk.
pose proof(preserves_key_sound(strlit "evm_empty")12(strlit "rollback_child_access")rollback_empty_checked vs body ls rt Lk(set_locals ls(dec_clock x))z r(proj1 M)Run)as Ge.
assert(Fn:FLOOKUP guest_table(strlit "rollback_child_access")=Some([(strlit "child",One)],(function_body guestFn_rollback_child_access,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lk)as(m & -> & Lm & ->).
rewrite A0 in Args;injection Args as Hm;subst m.
set(en:=set_locals ls(dec_clock x))in *.
assert(Ch:has_word en(strlit "child")child)by exact Lm.
pose proof(rollback_ready_frame x en child eq_refl eq_refl eq_refl Ready)as Ready'.
pose proof(proj1(proj2 FrC))as HiC;change(w2n child+280<=2965299200)in HiC.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- split;[|exists ew;rewrite Ge;exact Emp].
intros a A;rewrite <-(W a A).
pose proof(watch_above_child child prev parent a FrP Gc Gp A)as Hi.
destruct Ready' as[(A1 & A2)|(hp & ac & st & (Ac & St & A20 & S52 & AR & SR & Away & _) & Floor)].
+ destruct(unchanged_child_rollback en z child rv M Ch A1 A2 Run)as(_ & Mem);exact(Mem a).
+ destruct(source_work_total statement_steps(function_body guestFn_rollback_child_access)en)as(k & Wk).
destruct(priced_paired_rollback_writes en z child hp ac st rv k M Ch Floor ltac:(change(dimword 64)with 18446744073709551616;lia)
Ac St A20 S52 AR SR Away Run Wk)as(_ & _ & _ & Wr).
apply Wr;intros[I|I].
* pose proof(truncate_cells_below en hp ac AR a I);lia.
* pose proof(truncate_cells_below en hp st SR a I);lia.
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 4)(function_body guestFn_rollback_child_access)ltac:(vm_compute;reflexivity)en z _(proj1 M)Run).
Qed.
End Q7Y.

Module Q4A.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QI6 QKB Qa9 QxB QdR QzM Qdv QlY QjA QqX QsD Qwf QY Qmy Qaq QaK Qan QdN QdV QQ Qcu QbL Qad QN QT QJ Ql7 QU Qab Qaa Qci QbE QgK.
Import QMC Qa0 Qy8 QAc Qac.


Import Qnu Q6B QLq QTZ QtP Qnz.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Lemma finish_incorporate_message_reach {F}(e u:state 64 F) q args:
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "incorporate_child_on_success")args ->
(exists ds w,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/
exists ds,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\memory ds=memory e /\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) /\
u=ds /\q=incorporate_success_call.
Proof.
intros R Here.
pose proof(Qa9.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[Rl|(wz & _ & _ & Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> & _)|(gwz & Test & Pb & Rb)];[notsite Here|].
destruct(negb(bool_decide(gwz=n2w 0)))eqn:Message.
{ left;lazymatch type of P with lreach _ _ _ ?ds=>exists ds,gwz;split;[exact P|split;[exact Test|exact Message]]end. }
right.
destruct(tseq _ _ _ _ _ _ _ Pb Rb)as[(-> & _)|[Rl2|(w3z & Arm & P3 & R3)]];[notsite Here| |].
2:{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ R3 Here)as I;vm_compute in I;exact I. }
destruct(global_assign_view _ _ _ _ SetRec)as(Mrec & Lrec).
destruct(global_assign_view _ _ _ _ SetEv)as(Mev & Lev).
pose proof(frame_slot_sound(strlit "kind") creation_finish_prefix eq_refl _ _ None Create Logic.I)as K.
cbn[eval]in Test;rewrite Lrec,Lev,K in Test.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>
pose proof(skipped_creation_identity sn mid gwz Test Message Create)as Same end.
destruct(global_assign_keys _ _ _ _ SetRec)as(_ & Krec).
destruct(global_assign_keys _ _ _ _ SetEv)as(_ & Kev).
lazymatch type of P with lreach _ _ _ ?ds=>exists ds end.
split;[exact P|split;[now rewrite Mrec,Mev,Same|split;[|split]]].
- intros rec parent Cur Word;rewrite Same in SetEv.
refine(switch_sets_parent _ _ _ _ parent _ SetEv SetRec).
unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(switched_parent_binding e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1),Same;reflexivity.
- pose proof(lrs _ _ _ _ _ _ Pb(l_seql _ _ _))as Pi2.
destruct(tif _ _ _ _ _ _ _ _ Pi2 Rl2)as[(-> & _)|(aw & ATest & Pa & Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed.
+ destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
+ destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here| |exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq & ->);split;[reflexivity|rewrite Eq;reflexivity].
Qed.

Lemma finish_incorporate_creation {F}(e u:state 64 F) q args:
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "incorporate_child_on_success")args ->
(exists ds w,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->
exists sn mid ds v,lreach(function_body guestFn_finish_child)e creation_finish_prefix sn /\state_frame sn=state_frame e /\
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(creation_finish_prefix,sn)=(None,mid) /\
lreach(function_body guestFn_finish_child)e finish_dispatch ds /\memory ds=memory mid /\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals mid)k) /\
u=set_var(strlit "empty")v ds /\q=incorporate_success_call.
Proof.
intros R Here(ds0 & w0z & D0 & T0 & C0).
pose proof(Qa9.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pcr.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[Rl|(wz & _ & _ & Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> & _)|(gwz & Test & Pb & Rb)];[notsite Here|].
lazymatch type of P with lreach _ _ _ ?d=>pose proof(dispatch_unique e ds0 d D0 P)as Same0;subst ds0 end.
rewrite Test in T0;injection T0 as <-;rewrite C0 in Rb,Pb.
destruct(global_assign_view _ _ _ _ SetRec)as(Mrec & Lrec).
destruct(global_assign_view _ _ _ _ SetEv)as(Mev & Lev).
destruct(global_assign_keys _ _ _ _ SetRec)as(_ & Krec).
destruct(global_assign_keys _ _ _ _ SetEv)as(_ & Kev).
pose proof(frame_slot_sound(strlit "parent") creation_finish_prefix eq_refl _ _ None Create Logic.I)as Kp.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>
lazymatch type of P with lreach _ _ _ ?d=>
assert(Front:lreach(function_body guestFn_finish_child)e creation_finish_prefix sn /\state_frame sn=state_frame e /\
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(creation_finish_prefix,sn)=(None,mid) /\
lreach(function_body guestFn_finish_child)e finish_dispatch d /\memory d=memory mid /\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell e rec 0=panSem.Word parent ->FLOOKUP(globals d)(strlit "ev")=Some(ValWord parent)) /\
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals d)k=FLOOKUP(globals mid)k));
[|destruct Front as(F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8);
adv Pb Rb Here;
lazymatch type of Pb with lreach _ _ _(set_var _ ?vv d)=>exists sn,mid,d,vv end;
refine(conj F1(conj F2(conj F3(conj F4(conj F5(conj F6(conj F7(conj F8 _))))))))]
end end.
{ split;[exact Pcr|split;[reflexivity|split;[|split;[exact Create|split;[exact P|split;[now rewrite Mrec,Mev|split]]]]]].
- cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));
change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
- intros rec parent Cur Word.
refine(switch_sets_parent _ _ _ _ parent _ SetEv SetRec).
unfold has_word;rewrite Kp;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(switched_parent_binding e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1);reflexivity. }
destruct(tif _ _ _ _ _ _ _ _ Pb Rb)as[(-> & _)|(aw & ATest & Pa & Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed.
- destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
- destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here| |exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq & ->);split;[reflexivity|rewrite Eq;reflexivity].
Qed.
End Q4A.

Module Qaiv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdp Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Import QcF Qe7 Qfq Qe4 Qgh QhF Qt2 QcO.
Import QcS Qcf Qe8 Qcr QaC QmU QmF Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp5 Qi2.
Import panLang.
Import QjZ Qei QbG Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe QaZ Qhk Qb6 Qs2 QcU QaR.
Import QdP Qe4.
Import Qba Qao QOO QEk Qbp Qaf Qab QcP QqB Qcv Qbn Qfx.
Import QFp Qi9 Qa8.
Import QXa QIR.
Import Qxp Qqg.
Import QSR.
Import Qfy QfB QVT QbJ Qaz.
Import Qvy Qbd.
Import QsG Q1Q.
Import Qg6 QI9 QgW Qcf.
Import Qar Qbe Qup.
Import QaX Qph Qb0 Qaw.
Import QQC QWO.
Import Qsi.
Import Qh3 Qj3 QIG Qs3 Qd1.
Import Qgo.
Import QDC.
Import Qhj Qko Qa2 QbT.
Import QhW QPa.
Import QaH QjJ Qja Q2i QbE.
Import Qa1D Qazw.
Import QaRG Qeg Qbi QeP.
Import Qbk Qmd QaK.
Import Qdi QaG Qam.
Import Qb8 Qa3 Qh4 QaNZ QabF Qbaf Quo Qf8 Qc6 Qvg Qnz QZy.
Import QaO Qcu Qaq Qacs QJE QbK.
Import QhG QK6 QLR Qa5N QasJ QEQ Q2o QaNc Qnu Qct.
Import Q1d Qae.
Import QFH Q9R Qfu QH8 Qor.
Import QtM Qa4l Qi4 Qbt QcR QbC Qyn Qag Qa4 Qp8 Qjw Qm2 Qbdf Qah Qcn ProtectedGlobal Qaa.
Import Qaj QaF QQk Q4f Qmy QiK Qa0k QTV QUX QaA Qau Qpy.
Import QbCb QCa QtT QsS.
Import SourceSemantics Parameters.
Import QT QN QU Qlk Qng QQ QBk QyT Qa0 Qa1 Qm1 Qmh QgB.
Import asm.
Import QD6 Qli Qhx QtE QqZ Qrz Qvi QbV.
Import QvQ QcG QrL QrO QgF QaF QaO QdG.
Import QaT Qat Qfn Qaj.
Import QaI Qa6.
Import Qhz.
Import Qmy.

Import QhG.
Import QY.
Import Qc0 QbD QhV QaC.
Import QbJO QbJP QJ Qaa.
Import Qaq QZ Qdj QaG QbbH QEQ.
Import QbjL Qb9S.
Import Qpy Qab Qug QbA QaNc Qbdf ProtectedGlobal Qah Qcn QaK Qvg Qnz Qnu QbL.
Import Qad Qae Q4f QtM.
Import QQk.

Import QKt Qa26 QadM.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Definition union_site:=match log_loop_tail with panLang.Seq _ (panLang.Seq p _)=>p|_=>panLang.Skip end.
Local Lemma discard_clock_live {F}(b z:state 64 F) f args:
evaluate(panLang.Call(Some(None,None))f args,b)=(None,z) ->clock b<>0.
Proof. intros E Zero;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]in E;try discriminate E;destruct(lookup_code _ _ _)as[[p[ls sh]]|]in E;try discriminate E;rewrite Zero in E;discriminate E. Qed.

 
Theorem owned_log_repayment_scratch {F}(start s t:state 64 F)parent hp rv (P:footprint):
mapped start ->frame_record parent ->active_child start parent ->heap_ptr_at start hp ->w2n hp<=w2n heap_limit ->
(forall a,P a ->w2n a+8<=w2n hp \/scratchStart<=w2n a) ->P(parent+n2w 88)%w ->
(forall a,P a ->a<>(parent+n2w 96)%w) ->repayment_union_sites start P ->
reached incorporate_success_call start after_repayment s ->owned_merge_log s parent P ->
evaluate(after_repayment,s)=(Some(panSem.Return rv),t) ->forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr Ev Hp Hi Band Pub Away Union At Own Run.
destruct(decl_return_reached_mem _ _ _ _ _ _ _ _ _ At Run)as(v1 & u1 & _ & A1 & B1 & Mt).
destruct(decl_return_reached_mem _ _ _ _ _ _ _ _ _ A1 B1)as(v2 & u2 & _ & A2 & B2 & M1).
destruct(decl_return_reached_mem _ _ _ _ _ _ _ _ _ A2 B2)as(v3 & u3 & _ & A3 & B3 & M2).
destruct(decl_return_reached_mem _ _ _ _ _ _ _ _ _ A3 B3)as(v4 & u4 & _ & A4 & B4 & M3).
lazymatch type of B4 with evaluate(_,?st)=_ =>set(entry:=st)in * end.
change(evaluate(Seq log_while log_loop_tail,entry)=(Some(panSem.Return rv),u4))in B4.
change(reached incorporate_success_call start (Seq log_while log_loop_tail)entry)in A4.
destruct(seq_return_after log_while log_loop_tail _ _ _ ltac:(intros a b v E;exact(byte_flow_sound log_while eq_refl a b _ E)) B4)as(mid & Loop & Tail).
pose proof(reached_child _ _ _ _ _ _ A4(seq_left_run _ _ _))as ALoop.
destruct(returned_scratch_traversal start entry mid parent hp P M Fr Ev Hp Hi Band Pub ALoop Own Loop)as(_ & Keep).
pose proof(reached_child _ _ _ _ _ _ A4(seq_right_run _ _ _ _ Loop))as ATail.
destruct(return_after_store _ _ _ _ _ _ Tail)as(b & Store & Next).
assert(Check:keeps_key(strlit "ev")leaves_active incorporate_success_call=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) Check ATail)) Ev)as Emid.
pose proof(sum_store_frame _ _ _ _ _ _ (gas_address_eval mid _ parent 96 Emid) Store)as Cell.
pose proof(reached_child _ _ _ _ _ _ ATail(seq_right_run _ _ _ _ Store))as ANext.
destruct(returning_sequence union_site (panLang.Return(panLang.Const(n2w 0))) _ _ _ eq_refl Next)as(z & Call & End).
pose proof(reached_child _ _ _ _ _ _ ANext(seq_left_run _ _ _))as AU.
apply return_zero_state in End;subst u4.
destruct(source_work_total statement_steps union_site b)as(j & W).
destruct(discard_returned_grade _ _ _ _ _ Call W)as(vs & fn & ls & sh & val & fin & k & Args & Look & Body & _ & -> & _).
assert(Enter:QJ.entry_call b(strlit "htab_union_into") (match union_site with panLang.Call _ _ es=>es|_=>[] end)fn ls sh).
{ exists vs;split;[exact Args|split;[exact Look|]];exact(discard_clock_live _ _ _ _ Call). }
assert(Fn:FLOOKUP guest_table(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(function_body guestFn_htab_union_into,One)))by(vm_compute;reflexivity).
destruct(two_word_entry b (strlit "htab_union_into")(strlit "dst")(strlit "src") _ _ _ _ _ ltac:(discriminate) Fn (path_code _ _ (proj1 M) _ _ AU) Enter)as(-> & dst & src & D & S).
set(en:=set_locals ls(dec_clock b))in *.
assert(AUbody:reached incorporate_success_call start (function_body guestFn_htab_union_into)en)by(eapply reached_child;[exact AU|eapply called_run;exact Enter]).
assert(Words:forall a,P a ->memory fin a=memory en a).
{ destruct(Union en dst src AUbody D S)as[Empty|[Sets|[(ceiling & Record & Small & Region)|(okeys & onodes & oord & ocap & size & stride & Ready & Inside)]]].
- rewrite(empty_union_memory en fin src val S Empty Body);auto.
- exact(union_setters_frame en fin dst val P (path_mapped _ _ _ _ M AUbody) D Sets Body).
- exact(small_deletion_union_frame en fin src dst ceiling val P (path_mapped _ _ _ _ M AUbody) Record Small S D Region Body).
- intros a Pa;destruct(Inside a Pa)as(High & Ap).
destruct(deletion_union en fin dst okeys onodes oord ocap size stride val(path_mapped _ _ _ _ M AUbody) D Ready Body)as(_ & _ & Keep').
exact(Keep' a High Ap). }
intros a Read;rewrite Mt,M1,M2,M3;change(memory fin a=memory s a);rewrite(Words a Read);change(memory b a=memory s a);rewrite Cell by exact(Away a Read);exact(Keep a Read).
Qed.

Theorem success_body_owned_log_frame_scratch {F}(s en z:state 64 F)parent child hp rv(P:footprint):
mapped s ->reached incorporate_success_call s(function_body guestFn_incorporate_child_on_success)en ->
frame_record parent ->w2n child+280<=w2n parent ->active_child s parent ->active_child en parent ->has_word en(strlit "child")child ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->(forall a,P a ->w2n a+8<=w2n hp \/scratchStart<=w2n a) ->
P(parent+n2w 88)%w ->(forall a,P a ->outside_refund parent a /\a<>(parent+n2w 96)%w) ->
owned_merge_log en parent P ->repayment_union_sites s P ->
evaluate(function_body guestFn_incorporate_child_on_success,en)=(Some(panSem.Return rv),z) ->forall a,P a ->memory z a=memory en a.
Proof.
intros M Visit Fr Gap Ev Evc Ch Hp Hi Band Pub Away Own Union Call.
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(proj1(proj2 Fr))as Roof;change(w2n parent+280<=2965299200)in Roof.
assert(Sep:separate_child parent child).
{ intros i j I J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(success_merge_cut en z parent child rv (proj1 Me) Evc Ch Sep)as(u & last & Cut & Back & Cu & Credit & At & Prefix).
- intros i I Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I;apply(scalar_frame_access en parent i Me Fr);destruct I as[<-|[<-|[<-|[]]]];vm_compute;congruence.
- exact Call.
- pose proof(repayment_keeps_owned_log en u parent P Fr Prefix Own)as Owned.
pose proof(owned_log_repayment_scratch s u last parent hp rv P M Fr Ev Hp Hi Band Pub (fun a I=>proj2(Away a I)) Union (reached_trans _ _ _ _ _ _ Visit At) Owned Cut)as Keep.
intros a A;rewrite Back,(Keep a A),(Prefix a(proj1(Away a A)));reflexivity.
Qed.
End Qaiv.

Module Q4B.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdp Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Import QcF Qe7 Qfq Qe4 Qgh QhF Qt2 QcO.
Import QcS Qcf Qe8 Qcr QaC QmU QmF Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp5 Qi2.
Import panLang.
Import QjZ Qei QbG Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe QaZ Qhk Qb6 Qs2 QcU QaR.
Import QdP Qe4.
Import Qba Qao QOO QEk Qbp Qaf Qab QcP QqB Qcv Qbn Qfx.
Import QFp Qi9 Qa8.
Import QXa QIR.
Import Qxp Qqg.
Import QSR.
Import Qfy QfB QVT QbJ Qaz.
Import Qvy Qbd.
Import QsG Q1Q.
Import Qg6 QI9 QgW Qcf.
Import Qar Qbe Qup.
Import QaX Qph Qb0 Qaw.
Import QQC QWO.
Import Qsi.
Import Qh3 Qj3 QIG Qs3 Qd1.
Import Qgo.
Import QDC.
Import Qhj Qko Qa2 QbT.
Import QhW QPa.
Import QaH QjJ Qja Q2i QbE.
Import Qa1D Qazw.
Import QaRG Qeg Qbi QeP.
Import Qbk Qmd QaK.
Import Qdi QaG Qam.
Import Qb8 Qa3 Qh4 QaNZ QabF Qbaf Quo Qf8 Qc6 Qvg Qnz QZy.
Import QaO Qcu Qaq Qacs QJE QbK.
Import QhG QK6 QLR Qa5N QasJ QEQ Q2o QaNc Qnu Qct.
Import Q1d Qae.
Import QFH Q9R Qfu QH8 Qor.
Import QtM Qa4l Qi4 Qbt QcR QbC Qyn Qag Qa4 Qp8 Qjw Qm2 Qbdf Qah Qcn ProtectedGlobal Qaa.
Import Qaj QaF QQk Q4f Qmy QiK Qa0k QTV QUX QaA Qau Qpy.
Import QbCb QCa QtT QsS.
Import SourceSemantics Parameters.
Import QT QN QU Qlk Qng QQ QBk QyT Qa0 Qa1 Qm1 Qmh QgB.
Import asm.
Import QD6 Qli Qhx QtE QqZ Qrz Qvi QbV.
Import QvQ QcG QrL QrO QgF QdG.
Import Qfn.
Import QaI.
Import Qhz.
Import Qmy.

Import QhG.

Import QbD QhV QaC.
Import QbJO QbJP.
Import Qdj QbbH QEQ.
Import QbjL Qb9S.
Import Qpy Qug QaNc Qbdf Qcn Qvg Qnz Qnu.
Import Q4f QtM.
Import QQk.
Import QKt Qa26 QadM.
Import QT QN QU QbO Qc7 QhE Qaq QaK QhP Qec QaS Qbf QJ Qac.
Import Qaw Qcm Qbk QQ ProtectedGlobal Qad Qaa.
Import QeP Qfd.
Import Qiw QiD Qej QY QZ.
Import Qf2 Qea Qel Qbt Qan Qbg Qa7 Qab Qaf.
Import QdV Qee QbL QaU Qjf QaO QaF QbC.
Import Qii QdN.
Import QpR Qg0 Qim QiR QiH Qb5 QaW Qhp Qir Qmu Qd6 QpN RunInvCont QmA QpW Qic Qpa.
Import SiteEm QnW Qot QiC Qiy QiJ QjU Qay QcM QoR PlacedSites Qm5 QlP HandlerFam3 Qnf QoF Qah QnR CoreSites2 Qon QoM Qkx Qm7 QlM QiG Qox Qov QeK Qa4 Qae Qax Qat QbP Qcj Qbq Qa9 QoV Ql1 Qlc Qoe Qaj QhI QeB QhH Qbp QoK QoI Qf3 Qoh Qao Qag QnF QgS Qe5 QnV QoN Qc0 QbA Qjk Qa6 QdR QkJ Qls QjR Qpn Qoy QeF QdD Qa1 QaG Qmp Qo5 Qjv QhC Qa8 QoX Qoz QoQ Qkj CoreSites3 QaT QaA Qnc Qbo Qdv QbH Qom.
Import list.
Import alist.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Import Qkj SiteEm QnW QoQ Qot QiC Qiy QiJ QjU QcM QoR PlacedSites Qm5 QlP HandlerFam3 Qnf QoF Qf3 Qah QnR CoreSites2 Qon QoM Qkx Qm7 QlM Qjk CoreSites3 Qnc QhC Qa8 QiG Qox Qov QeK Qa4.
Import QkK QoX.
Import Qg9 Qyb Qjr QhL Qay QgU Qcg QaN QA6 Qbh QbH.
Import panSem.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcm Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeP Qjf Qee QbL.
Import Qfd QaF QaO Qaj QeB Qim Qa4 Qiw QiD Qej.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdV Qir QbC Qag Qii QiR QdN Qhp Qbp Qm5 Qnf PlacedSites.
Import QpR QnR Qox Qg0 Qmu Qd6 Qa6 Qc0 QbA QpN RunInvCont Qov.
Import QeK QmA SiteEm QoI QoK QoN QpW Qic Qf3.
Import Qoh Qpa Qkj QnW QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoF CoreSites2 Qon QoM Qkx Qm7 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qoe QhI QnF QgS QnV QdR QkJ Qls QjR.
Import Qpn Qoy QeF QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qta Qtf Qla QxO Qu6 Qbz Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgg QAO QwS QAq QAD Qr6 QcU QAG QA5 QsR.
Import QrF Qs1 Qe8 Qcr Quy Qgt Qf9 QbF Qh2 QwW.
Import QvR Qwe Qwr Qsh Qp2 Qba QqL Qp9 Qd9 Qap.
Import QaV Qak QaP QbX Qbb QpH Qbc Qob Qpg QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtr Qkk Qcb Qwg Qdx.
Import Qxu Qai Qnq Qh8 QfE QcL QeG Qxb QjK QbN.
Import QwE QeT Qes Qbm QgH QaH Qf1 Qq5 Qqv Qwn Qch QjE.
Import QAs Qx9 QAx Qne Qau Qpi QsM Qwc Qhe Qw2.
Import QxM QzW Qbn Qda Qdj QhS Qcs Qn7 QlF QaM QcY QlO.
Import QkI Qhb Qca QnT Qfg Qcn QtB QqR Qr7 QpQ Qr9.
Import QwN Qj8 QnX QnS QuU QxG QwO QxT Qg8 Qw1 QdT QqD.
Import Quu QvS QxH Qy0 Qo4 Qzs LowCells Qzz QzA Qy1 Qy6 Qi7.
Import QbE QyG QzP QyH Qh1 QuD QAp Qav QcI.
Import QdX QAW QAP QzX QAo QmE Qk7 QyM QA4 QA3 QcC.
Import Qd2 Qbd QbJ QbT Qas Qaz Qik Qbx Qeu Qky QaY Qfx.
Import QzR QxU Qb6 Qqx Qdu QfF Qcd Qbr Qbv Qoj Qn5 QtI.
Import QvB Qn6 Qmw QwG Qx1 QdH QnU QnO Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdp Qv0 Qhw Qpx Qvc Qlp Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrm Qws Qar QaD QbG QAU Qfp QeA.
Import QfV QfN QaL QbY Qfa QbI Qcz Qew Qfc QaZ Qa5 QcH.
Import QdF Qbw Qdl Qdh QdP Qb9 QdA QdZ Qdc QcN QeJ.
Import QdU Qex Qfi Qc9 Qfm Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5.
Import QeV Qgc Qge Qf7 Qgf Qgn Qgl Qgm Qfr Qek Qgp Qgi.
Import Qc1 QfW QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb3 Qga Qfz QgG Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeO Qb2 Qgr Qc4 QcV QdM QeH Qet QdC Qe0.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeL Qfk Qb8 Qil Qe9.
Import QcB QcX Qe3 Qff Qia Qfy QjM QcJ QqA QbQ QAV Qk9.
Import QAt QqO.
Import Qlb.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QAT QBs QBH QBo QCv QC3.
Import QBZ QCD QvC QCF QC4 QCG QDf.
Import QkS QDr Qpl QCE QC2 QDb.
Import QnL QCs QCr QC1 Qjo QkW QiT QbV Qkq Qdy QBn.
Import QeU QkU QgP QdS Qhn QaB QjG Qiv Qig Qkn Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 Qez Qgb.
Import Qj6 QiY QlD Qkp QaI QeR QdQ QkV QaC Ql5 Qmv.
Import Qa0 Qd0 Qci Qld QjD Qjh Qer QlZ QlT Qk5 Qmj.
Import Qmi QmW Qml Qmr Qmn QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlW QjY Qmq Qny QlE Qnm QnD.
Import QnE QnH QmL QkM Qie Qit Qkr Qjl Qjs QlS Qtt QlA.
Import Qih Qsd Qsr QgY QbM Qs0 Qsl QtG Quh QuP.
Import QBy QBE QrH QBQ QlU QBG QCf QDc QlQ QhT QCK QDp.
Import Qj4 Qco QeX Qck QgN QeQ Qcy Qcv QkN QbD Qfe.
Import QgO Qlq Qm3 Qnb QhX QcD Qk0 Qjb QeZ QoL Qn3 Qu1.
Import QmX QmV Qns Qhk Qrj QrJ QpL QdK Qem Qqd Qpd.
Import QDK QDF.
Import QCX Qtq Qs9 QDg QDq Qlv QCj QBI Qmh QDh QmS.
Import QhN Qlx Qsp Qux QlG.
Import QDL Qlt.
Import Parameters SourceSemantics.
Import option.
Import QCL QoW QCd Qdb QBg QA1 QAu Qzp Qtu QAL Qo7 Qly.
Import Qbs Qyz QuR Qut QA0 Qcc QsE QCJ Qjt Qli QtQ Qq1.
Import Qvu Qzm QCp QCS QsF Qsv.
Import QrQ Qx5 QCI QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfZ Qjc Qgd QjC Qj9 Qka QhF Qe7 Qcf.
Import QcE QcS Qib Qfq QhO Qg3 QeN Qkb Qg2 QjQ Qkg Qeb.
Import Qgh QiK QjN Qkh Qki QjS Qei Qe4 QcQ.
Import Qdt QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qll QmO QkP Qj1 Qrb QjB Qqh Qi8 Qod QiS.
Import Qt7 Qpq Qww QwK QwL QwQ Qwq Qwl QDP.
Import Qno QqQ Qc1.
Import QsP QrZ Qrv QpC.
Import Qy7 QDX.
Import QDG Qnd Ql4 QnQ Qjg QDs LinRel Qxi Qvs QwT Qx2 LinDom.
Import Qyp Qzk QDi.
Import QD8 Quv Qr5 QBh Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qwz QyW QzZ QAI QjT QqF QxV.
Import QeM Qm9 QrI Qu5 QCw QBC RmdEffect ShaEffect.
Import QD9.
Import QDY QCB Qlt Qno QqQ Qc1 Qpl.
Import Qvb Qyk Qx7 Qma QCu QDx QmK Qv8 Qp3 QyQ Qoo.
Import Qpv QyB Qyw QC5 QA2 QCU Qyg QDy QCT QDz QyR.
Import QDS QBP Qqy QAB QDR QtV QDE QDa QEa.
Import Qn8 Qui QD3 QEb QCM QEl Qyd QEp QpS QEc.
Import QoW Qg9 Qla QjR Qcj Qa9 Qdv Qo4.
Import QcE QlB Qn0 Qji QjP QcS Qad QaD Qi1 Qgy Qdw Qdt QY.
Import Qdg Qmx QaW Qay Qbo QcM.
Import Classical.

Import Quw Qat Qa1 Qha QcP Qbn QlQ QdR Qdv Qjg.

Import QbU QlG QeF QdD Qap.
Import QnM QeB QhI QkJ Qjv QhC.
Import QxN QEd Qa3.
Import QBi QAe Qvo Qc6 Qjk Qbh QBJ Qa7 Qbv.
Import QBR Qwj Qzx QDj Qzn Qvq Qf8 Qph Qog Qa8 Qt6 Qqf.
Import QsQ Qxe QxW Qsc QpS Qlr QgW.
Import QFG QBc QFb QzJ QcR QCi QB8 QCq Qht QAN Qri.
Import QxI.
Import Qar Qbl QbT Qbd Qbi.
Import QbK Qb0.
Import QEh.
Import QCh Qbx QiS QaH.
Import Qhq QyA QAH Qxh QfL Qbb QuG QFc QqG Qwt.
Import QE8.
Import Qs3 QzF QsA Qj3 Qam.
Import QF0 QyI.
Import QGC.
Import Qa2 Qd1 Qh3.
Import Qyh.
Import QC6 QxA QzS QlK.


Import QEY QGu Qbe.
Import QGO.
Import QG4 QDT QBW.
Import QAC Qtd QzY.
Import QF5 QHk.
Import QzL QGL Qjq.
Import QFf Qfw QlH.
Import QGM QHl QBA Qos.
Import QGT QiX Qlw Qh4.
Import QH9 QHo QHb QG8 QoH.
Import Qdl QaJ Qb9 QaR Qpq.
Import QId QvM QCN Qoa Qdi.
Import QIv Qv2 Qw7 Qwp QIB QkW QuH QFN.
Import QZo QKL.

Import Qn8.
Import QAM Qwm Qg0 QiD Qiw.
Import QWC.
Import QbP QeM QgQ QdK QeT Qqy QK7 Qcn Qru.
Import Qg9 Qla Qcj.
Import Qel QIS QZW QeY.
Import Qmg Qvk.
Import Qr1 QLS QKe QBt QPA Qlj QeP QaE QiL ProtectedGlobal Qas Qbp QaD.
Import QJQ Q3J Q2N QG5 QaG Qft QPI QXb QbE Q2n Q3K Q3L Qvg QIw.
Import Qci QaL Q3X QeK Qay QcM Qdb.
Import Qa9 QXs Q1f QlY QjA QaM QXr Qui.
Import QG QT QN QQ QbL QY Qeq Qc7 QoP QaK Qco QaS QJ Qaf QhT QbM QdL QaF QaO QbB Qca QbA Qlu QBb Qac QaA Qau Qao QU.
Import Qaw.
Import Qk4 QaU Qhp Qea Qaq QZ Qmk Qc5 Qbf QiO QaB QDJ Qag QbO QdV.
Import QC8 Qg1 Qrk Qmt Qaa QjL Qu4 Qa0 QpT Qec QF8 QDI QsI Qaj.
Import QZV Qok Qah.
Import Qem QaT Qc2 Qa4 QAS QKb.
Import QdB Qhi QaQ Qbk Qad Qae QaY.
Import QbS Q21 QZe QRL QJm Qb5 QbH Qf2 Qkx QkK QdO QGD QW4 Q1U QIq Qqo Qab Qan Qbt QbC QqV Qbg.

Import QIw Q25 Q4i QZK QZq QeM.
Import Q26 QZY.
Import Q1I QbH Qkx Qi0 QGD Qmg.
Import QK7 QcM Qnl QlM Qfg.

Import QJm Qru QHP.
Import Q5C Qiw Qg0 Qej QBt.
Import Qao QdD Qa8 Qfj.
Import Q2j Qo3 Qji QG1 QpA.
Import QZ5 QEI Q54 Qug.
Import Q4S.

Import QkK Qoz Q27.
Import QNH Q5e Qjw.
Import Q5D Q5Q.
Import QI6 Qy8 QLq QKB Qa9 QxB QdR QzM Qdv QjA QqX QsD QtP Qwf Qan QdV QbL Ql7 Qaa Qci QgK.
Import QMC Qf8 Q2o QAd QMU.
Import Qqa Qrm.
Import QG Qab QblZ Qa1 QXb QaXI Qbx8 QbFS QPI.
Import Qad Qgy Qa0 Q1w.
Import QbKv Qb0 Qd1 QbKw QbFV Qh4 Qar Qbi Qef Qa1p Qkl.
Import QbUP Quo QaH Qam QaX QcE Qcq Qvr.
Import Qcu QdN.
Import Qac Qhx Qft.
Import QkD QgB.
Import QGc.
Import QGF Qgu.
Import Qdw.
Import Qba.
Import QH6.
Import QDu QcG QbB QaF QaO.
Import QuX QJ QGX.
Import Qa30.
Import Qbrb Qhc QblT Qbq9.


Import Q9I QaAG QbbE Qbc9 Qah6.
Import QFr Qa72 QatJ QaoA.
Import QarE.
Import QarF Qbda.
Import Q1a QbPa QamM.
Import QbUO Qa6D Qmy QbE QgT.
Import QcjC.
Import Qcwf QaW Qah Qnz.
Import Qpy.
Import Qmd Qt8 QaK.
Import QT QN QU QaT Qaj Qat Qau Qbn Qda Qdj QhS Qcs QbO.
Import Qn7.
Import QlF.
Import QkI QaI QaC Qhz QoE Qfn QhX Qa6.
Import Qvx Qe5 QxS.
Import MessageFields QaB.
Import QF2 Qi4.
Import Qzo QqD.
Import QQ.
Import Qae.
Import QcX.
Import QnS Qih QOL.
Import Qee.
Import Q7I QAc QZy QabF Qvg QaG.
Import QY QZ QgP Qax QgO QgS QaM QfG.
Import Qaq.
Import QcY.
Import QlY Qc0.

Import Qaiv Q7Y QKG QHC Q4j QEQ Qnu QtM QKt QbP Qpz.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition incorp_watch(parent prev a:word 64):=parent_watch parent prev a \/a=(parent+n2w 88)%w.

Lemma incorp_away(parent prev a:word 64):frame_record parent ->w2n prev+104<=w2n parent ->incorp_watch parent prev a ->
outside_refund parent a /\a<>(parent+n2w 96)%w.
Proof.
intros(Lp & Hp & _) Gp W;change(w2n parent+280<=2965299200)in Hp.
assert(Pj:forall j,j<=280 ->w2n(parent+n2w j)%w=w2n parent+j)by(intros j J;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
destruct W as[[([(off & L & ->)|Hi] & _)|(i & I & ->)]| ->].
- assert(Po:w2n(prev+n2w off)%w=w2n prev+off)by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
split;[intros j J E|intro E];apply(f_equal(@w2n 64))in E;rewrite Po in E;
[rewrite Pj in E by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia);destruct J as[<-|[<-|[<-|[<-|[]]]]];lia|rewrite Pj in E by lia;lia].
- split;[intros j J E|intro E];subst a;[rewrite Pj in Hi by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia);destruct J as[<-|[<-|[<-|[<-|[]]]]];lia|rewrite Pj in Hi by lia;lia].
- split;[intros j J E|intro E];apply(f_equal(@w2n 64))in E;rewrite !Pj in E by(try(destruct J as[<-|[<-|[<-|[<-|[]]]]]);destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];lia);
try(destruct J as[<-|[<-|[<-|[<-|[]]]]]);destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];lia.
- split;[intros j J E|intro E];apply(f_equal(@w2n 64))in E;rewrite !Pj in E by(try(destruct J as[<-|[<-|[<-|[<-|[]]]]]);lia);
try(destruct J as[<-|[<-|[<-|[<-|[]]]]]);lia.
Qed.

Example incorp_empty_checked:preserves_key(strlit "evm_empty")12(strlit "incorporate_child_on_success")=true.
Proof. vm_compute;reflexivity. Qed.

 
Lemma incorporate_watch {F}(fin x z:state 64 F) args body ls rt r child parent prev hp:
mapped x ->frame_record child ->frame_record parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->
active_child x parent ->heap_ptr_at x hp ->w2n hp<=w2n heap_limit ->extra.OPT_MMAP(eval x)args=Some[ValWord child] ->
reached incorporate_success_call x(function_body guestFn_incorporate_child_on_success)(set_locals ls(dec_clock x)) ->
owned_merge_log(set_locals ls(dec_clock x))parent(incorp_watch parent prev) ->repayment_union_sites x(incorp_watch parent prev) ->
watch_kept fin x parent prev ->QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->watch_kept fin z parent prev.
Proof.
intros M FrC FrP Gc Gp Low Act Hp Hl Args Reach Own Union(W & (ew & Emp))Enter Run Flow.
pose proof Enter as(vs & A0 & Lk & _);rewrite(proj1 M)in Lk.
pose proof(preserves_key_sound(strlit "evm_empty")12(strlit "incorporate_child_on_success")incorp_empty_checked vs body ls rt Lk(set_locals ls(dec_clock x))z r(proj1 M)Run)as Ge.
assert(Fn:FLOOKUP guest_table(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(function_body guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lk)as(m & -> & Lm & ->).
rewrite A0 in Args;injection Args as Hm;subst m.
set(en:=set_locals ls(dec_clock x))in *.
assert(Ch:has_word en(strlit "child")child)by exact Lm.
pose proof FrP as(Lp & _ & _).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- split;[|exists ew;rewrite Ge;exact Emp].
intros a A;rewrite <-(W a A).
refine(success_body_owned_log_frame_scratch x en z parent child hp rv(incorp_watch parent prev)M Reach FrP ltac:(lia)Act Act Ch Hp Hl _ (or_intror eq_refl)
(fun b B=>incorp_away parent prev b FrP Gp B)Own Union Run a(or_introl A)).
intros b[B| ->];right;[pose proof(proj1(watch_at_or_above_prev parent prev b FrP Gp B));lia|].
rewrite frame_slot_offset by(pose proof(proj1(proj2 FrP));change scratchEnd with 2965299200 in *;change(dimword 64)with 18446744073709551616;lia);lia.
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 8)(function_body guestFn_incorporate_child_on_success)ltac:(vm_compute;reflexivity)en z _(proj1 M)Run).
Qed.
End Q4B.

Module Q8n.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qkx Qaj Qan QN QT Qel QIS QZW QjL Qbt QeY Qbp Qag Qac Qa4 QbC QG QQ QJ.
Import Qvk Qbg Qab Qaa Qaf.

Import Qn8 Q1I QGD QAc QuH Qmg Qa9.
Open Scope N_scope.

 
Definition suffix_allow f:=finish_allow f && negb(bool_decide(f=strlit "state_restore")) && negb(bool_decide(f=strlit "create_finish")).
Definition suffix_leaf p:=finish_test return_handler p && negb(is_call_to(strlit "create_finish")p).
Example suffix_checked:invariant_check suffix_leaf(writes_or_reads suffix_allow)creation_rest=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate guest_table guestAst arithmetic_reader arithmetic_read_only.
Section SuffixEffects.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis M:mapped start.
Hypothesis transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis framed:forall x y,state_frame y=state_frame x ->P x ->P y.
Local Lemma lexical_handled_call f args tag key h:tag=strlit "EvmErr" ->
preserves_lexical_invocation root start P(panLang.Call(Some(None,Some(tag,(key,h))))f args)f args ->
ProofBatch0063.Qmg.preserves_lexical_phrase root start P h ->ProofBatch0063.Qmg.preserves_lexical_phrase root start P(panLang.Call(Some(None,Some(tag,(key,h))))f args).
Proof.
intros Tg Fn Hp s r t At Live E Flow;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as [vs|] eqn:A in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _) as [[b [ls rt]]|] eqn:L in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0) eqn:Tick in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call s f args b ls rt) by(exists vs;auto).
destruct(evaluate(b,_)) as [[res|] u] eqn:B in E;[destruct res as [| | | |v|tag' exn|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(negb _) in E;[injection E as <- <-;contradiction|].
pose proof(Fn _ _ _ _ _ _ At Live Enter B I) as Before;injection E as <- <-;match goal with |-P ?z=>exact(framed u z eq_refl Before) end.
- destruct(bool_decide(tag'=tag))eqn:Tq in E.
+ apply bool_decide_spec in Tq;subst tag'.
destruct(FLOOKUP(eshapes s)tag)as[sh|]eqn:Sh in E;[|injection E as <- <-;contradiction].
match type of E with context[if ?c then _ else _]=>destruct c eqn:V in E end;[|injection E as <- <-;contradiction].
apply andb_true_iff in V as(V1 & V2);apply bool_decide_spec in V1.
pose proof(Fn _ _ _ _ _ _ At Live Enter B Tg)as Before.
refine(Hp _ _ _ _ _ E Flow).
* eapply lrs;[exact At|exact(l_handler None tag key h f args s b ls rt exn u sh Enter B Sh V1 V2)].
* match goal with |-P ?z=>exact(framed u z eq_refl Before) end.
+ injection E as <- <-;cbn in Flow.
pose proof(Fn _ _ _ _ _ _ At Live Enter B Flow)as Before.
match goal with |-P ?z=>exact(framed u z eq_refl Before) end.
Qed.

Hypothesis global:forall k e,k=strlit "ev" \/k=strlit "cur_cont" ->ProofBatch0063.Qmg.preserves_lexical_phrase root start P(Assign Global k e).
Hypothesis store:forall de dv,return_store(panLang.Store de dv)=true ->ProofBatch0063.Qmg.preserves_lexical_phrase root start P(panLang.Store de dv).
Hypothesis calls:forall site f args,suffix_allow f=true ->calls_here site f args ->preserves_lexical_invocation root start P site f args.
Local Lemma checked_finish_phrase leaf q:
(forall p,leaf p=true ->ProofBatch0063.Qmg.preserves_lexical_phrase root start P p) ->
invariant_check leaf(writes_or_reads suffix_allow)q=true ->ProofBatch0063.Qmg.preserves_lexical_phrase root start P q.
Proof.
intros Leaves Check s r z Route Live E Flow.
pose proof(path_mapped _ _ _ _ M (lreach_reached _ _ _ _ Route))as Ms.
refine(mapped_lexical_check q s P leaf (writes_or_reads suffix_allow) Ms (fun x y _=>transfer x y) _ _ Check r z Live E Flow).
- intros p H x o t At;apply(Leaves p H x o t(join_lexical_paths _ _ _ _ _ _ Route At)).
- intros site f args Ok Here x body ls rt o t At Own En R Fin.
pose proof(join_lexical_paths _ _ _ _ _ _ Route At)as Path.
apply orb_true_iff in Ok as[Read|Write];[|exact(calls site f args Write Here x body ls rt o t Path Own En R Fin)].
pose proof(proj1(path_mapped _ _ _ _ M (lreach_reached _ _ _ _ Path)))as C.
destruct En as(vs & _ & Lookup & _);rewrite C in Lookup.
destruct(evaluate_invariants _ _ _ _ R)as(D & _ & B & _).
exact(transfer x t(arithmetic_reader_sound 5 f Read vs body ls rt Lookup (set_locals ls(dec_clock x))t o C R) D B Own).
Qed.
Local Lemma lexical_read p:base_leaf p=true ->ProofBatch0063.Qmg.preserves_lexical_phrase root start P p.
Proof.
intros Read x r z At L E _;destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
apply(transfer x z);[|exact D|exact B|exact L].
exact(arithmetic_read_only_sound _(arithmetic_reader_sound 5)p Read x z r(proj1(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)))E).
Qed.
Theorem suffix_lexical_effects:ProofBatch0063.Qmg.preserves_lexical_phrase root start P creation_rest.
Proof.
refine(checked_finish_phrase suffix_leaf _ _ suffix_checked).
intros p Pass;unfold suffix_leaf in Pass;apply andb_true_iff in Pass as(Test & NC).
destruct(finish_test_cases return_handler p Test)as[B|[(k & e & -> & K)|[(e & ->)|(tag & key & h & f & args & -> & Tg & -> & H)]]].
- exact(lexical_read p B).
- exact(global k e K).
- intros x r z At L E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _ <-;
match goal with |-P ?z=>exact(framed x z eq_refl L) end.
- exfalso;cbn[is_call_to]in NC;rewrite bd_true in NC by reflexivity;discriminate NC.
Qed.
End SuffixEffects.
End Q8n.

Module Q1X.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qaq QZ QbL QY Qeq Qc7 QoP QaK Qco QaS QJ Qaf Qaa QhT QbM Qbf QdL QaF QaO QbB Qca QbA Qlu QBb Qac QaA Qau Qao QU.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qaw.
Import Qk4 QaU Qhp Qea Qaq QZ Qab Qmk Qc5 Qbf QiO QaB QDJ Qag QbO QdV.
Import Parameters.
Import QDQ Qmt Qeg QgV QDo Qok Qrk QpI Qcu QaH.
Import Qks.
Import QbX QaV Qck QbN Qb4.
Import Qtw.
Import Qan Qay QaZ QcU QKj Qc2 QeX QHJ QbI.
Import Qqq QKU Qf8 Qu9.
Import Qg1 Qe6 Qc5.
Import Qq0 QAd QdK QeT Qdg QyL Qah Qcn.
Import QJt QxK QjA QLH Qbg Qbs.
Import Qb5 QIP Qbo ProtectedGlobal QaW Qaj.
Import Q09 Qbb4 QIC Qaff Qbp Qaf.
Section Deposit.
Context {F:Type}(start:state 64 F)(child:word 64)(out:result 64).
Let root:=function_body guestFn_create_finish.
Hypothesis M:mapped start.
Hypothesis Fr:frame_record child.










End Deposit.
End Q1X.

Module Q8W.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import panLang.
Import Ast.
Import QN QT QU Qad Qae QbE Qaq QZ Qf8 QcP Qa8 Qar Qam Qb0 Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qbi QaQ QaBJ QB1 Qfw QaE QaX Qq0.
Import QaDm QQ QJ Qaf Qab Qac QAd Qhq QaGm QaAk QaRJ Qwp Qri.
Import QaH QO3 Qef.
Import QaXU QaHT QAN QoH QbK Qtd.
Import Qckl QG Qbo2.
Import Qa5E Qbx Qaa Qbfs Qckm QE2 QaEo.
Import Qau QbQ Ql7 QdK.
Local Abbreviation direct_set off key value:=(panLang.Call(Some(None,None))(strlit "jset")[journal_table_field off;key;value]).
End Q8W.

Module Qpr.
Import Base.
Import words.
Import list.
Import string.
Import mlstring.
Import panSem panProps pan_commonProps.
Import Ast.
Import Qdp Qaw Qa3 Qas QY QT QU QjZ QZ Qakg Qgo QaD QQ QgW Qg6 Qac Qaik QaH Qam Qar QaJ Qad QaR Qb0.

Import QPu QQG.
Open Scope N_scope.

Definition table_resident_key_at {F}(s:state 64 F)base off bytes key:=
exists hp row,heap_ptr_at s hp /\leaf_table_slot s base off(table_address row) /\
truncate_row s hp row /\table_bytes row=bytes /\resident_read_key hp row key.

Lemma table_resident_key_frame {F}(s t:state 64 F)base off bytes key:
state_frame t=state_frame s ->table_resident_key_at s base off bytes key ->
table_resident_key_at t base off bytes key.
Proof.
intros Frame(hp & row & Ptr & (Domain & Slot) & Ready & Size & Query).
exists hp,row;split.
- change(heap_ptr_at(state_frame t)hp);rewrite Frame;exact Ptr.
- split.
+ split.
* change(memaddrs(state_frame t)(base+n2w off)%w);rewrite Frame;exact Domain.
* change(gas_cell(state_frame t)base off=Word(table_address row));rewrite Frame;exact Slot.
+ exact(conj(truncate_row_frame s t hp row Frame Ready)
(conj Size Query)).
Qed.

Section RuntimeMark.
Context {F}(s t en fin:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:builder_region)
(msg fence first:word 64)(owner:message_table_owner)(spec:record_table)
(record_bytes bytes:N)(key:word 64)(ret:panSem.v 64).
Local Abbreviation R:=(fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation base:=(owner_record owner bs tx msg).
Local Abbreviation Query:=(fun st=>table_resident_key_at st base (record_offset spec)bytes key).

Lemma returning_read_set_resident_key:
List.In spec(owner_rows owner) ->
message_table_regions bs pl rows n bo arr tx log builder fence first base record_bytes ->
record_offset spec+8<=record_bytes ->
mapped s ->R s ->Query s ->state_frame en=state_frame s ->state_frame t=state_frame fin ->
(forall tab,leaf_table_slot s base (record_offset spec)tab ->has_word en(strlit "t")tab) ->
has_word en(strlit "key")key ->has_word en(strlit "value")(n2w 1) ->
evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return ret),fin) ->
R t /\Query t.
Proof.
intros Member Own FieldFit Map Tables Key Entry Exit T K V Run.
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Limit & BsTx & TxFence & Fence & Msg & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds).
assert(EnMap:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Map).
destruct(table_resident_key_frame s en base (record_offset spec)bytes key Entry Key)
as(h & item & Heap & Slot & Ready & Width & Pos).
assert(PtrE:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
unfold heap_ptr_at in PtrE,Heap;rewrite PtrE in Heap;injection Heap as <-.
assert(Tab:has_word en(strlit "t")(table_address item)).
{ apply T;change(leaf_table_slot(state_frame s)base (record_offset spec)(table_address item)).
rewrite <-Entry;exact Slot. }
destruct(runtime_resident_read_set en fin bs pl rows n bo arr tx log builder msg fence first owner spec item hp key
(n2w 1)ret (runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)
Member (proj2 Slot)Ready PtrE Al Limit Pos EnMap Tab K V Run)
as(stop & target & Next & Span & Repeat & Address & Size & Done & TablesF & Keep).
split;[exact(runtime_msg_state_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ Exit TablesF)|].
apply(table_resident_key_frame fin t base (record_offset spec)bytes key Exit).
exists stop,target;split;[exact Next|split;[split|exact(conj Done(conj(eq_trans Size Width)Repeat))]].
- rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 Slot).
- rewrite Address;unfold gas_cell;rewrite(Keep base record_bytes _ Own);[exact(proj2 Slot)|].
unfold contained_word.
destruct(Bounds base record_bytes Own)as(_ & _ & End).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia).
lia.
Qed.
End RuntimeMark.

Theorem returning_transaction_mark_keeps_resident_key {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first spec name bytes key:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
List.In spec tx_rows ->record_offset spec+8<=72 ->
mapped s ->R s ->table_resident_key_at s tx (record_offset spec)bytes key ->
has_word s(strlit name)key ->evaluate(mark_read_call(record_offset spec)name,s)=(None,t) ->
R t /\table_resident_key_at t tx (record_offset spec)bytes key.
Proof.
intros R Member FieldFit Map Tables Key Addr Run.
destruct(Key)as(hp & row & Ptr & Slot & Ready & Size & Query).
pose proof Tables as(h & old & fresh & warm & H & Al & Hi & BsTx & TxFence & Fence & Msg & First & Bs & Ts & Rest).
destruct(returning_mark_read s t (record_offset spec)name tx (table_address row)key
(proj1 Map)Ts Slot Addr Run)as(en & fin & ret & T & K & V & Entry & Body & Exit).
refine(returning_read_set_resident_key s t en fin bs pl rows n bo arr tx log builder msg fence first
transaction_fields spec 72 bytes key ret Member _ FieldFit Map Tables _ Entry Exit _ K V Body).
- left;right;split;reflexivity.
- exists hp,row;exact(conj Ptr(conj Slot(conj Ready(conj Size Query)))).
- intros tab Other;change(leaf_table_slot s tx (record_offset spec)tab)in Other.
pose proof(proj2 Other)as Cell;rewrite(proj2 Slot)in Cell;injection Cell as <-;exact T.
Qed.

Theorem returning_block_mark_keeps_resident_key {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first key ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped s ->R s ->table_resident_key_at s bs 72 20 key ->
has_word s(strlit "addr")key ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
R t /\table_resident_key_at t bs 72 20 key.
Proof.
intros R Map Tables Query Addr Run.
destruct(Query)as(hp & row & Ptr & Slot & Ready & Size & Key).
pose proof Tables as(h & old & fresh & warm & H & Al & Hi & BsTx & TxFence & Fence & Msg & First & Bs & Rest).
destruct(returning_block_mark s t bs (table_address row)ret (proj1 Map)Bs Slot Run)
as(en & fin & value & target & Entry & Exit & Input & T & K & V & Body).
unfold has_word in Input,Addr;rewrite Addr in Input;injection Input as <-.
assert(Member:List.In account_index_table(block_rows++[account_index_table]))
by(apply in_or_app;right;left;reflexivity).
refine(returning_read_set_resident_key s t en fin bs pl rows n bo arr tx log builder msg fence first
block_fields account_index_table 80 20 key value Member _ ltac:(vm_compute;discriminate)
Map Tables _ Entry Exit _ K V Body).
- left;left;left;split;reflexivity.
- exists hp,row;exact(conj Ptr(conj Slot(conj Ready(conj Size Key)))).
- intros tab Other;change(leaf_table_slot s bs 72 tab)in Other.
pose proof(proj2 Other)as Cell;rewrite(proj2 Slot)in Cell;injection Cell as <-;exact T.
Qed.
Lemma allocated_read_key_at {F}(s:state 64 F)base off bytes key hp item:
heap_ptr_at s hp ->leaf_table_slot s base off(table_address item) ->truncate_row s hp item ->table_bytes item=bytes ->
alignment.aligned 3 key ->bytes<=24 ->w2n key+24<=w2n hp ->
apart_from(fun b len=>b=key /\len=24)item ->table_resident_key_at s base off bytes key.
Proof.
intros Ptr Slot Row Size Align Width Room Apart.
exists hp,item;refine(conj Ptr(conj Slot(conj Row(conj Size _)))).
exact(allocated_region_supplies_resident_query hp item key 3 Align ltac:(rewrite Size;exact Width) Room Apart).
Qed.
End Qpr.

Module QaCh.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qas Qdp QaA Qb6 QT QU QQ Qp6 QGg Qab Qg6 QJ Qac QaH QN QaJ Qae QaR Qaw Qbi Qa1.
Import Qpr.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation optional_tail:=(after_account_mark(function_body guestFn_get_account_optional)).
Import Q1V Qq0 Qf8 Qc6 Qauy QqE Qg6 Qaq QaQ QbE.
Section OptionalRows.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:builder_region.
Variables msg fence first child:word 64.
Local Abbreviation RT:=(fun s:state 64 F=>runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first).
Definition optional_child_tables(s:state 64 F):=RT s /\child_message_links s child msg /\nested_child_rows s child.
Lemma optional_child_tables_frame(s t:state 64 F):state_frame t=state_frame s ->optional_child_tables s ->optional_child_tables t.
Proof.
intros Frame(R & Links & Rows);split;[exact(runtime_msg_state_frame s t _ _ _ _ _ _ _ _ _ _ _ _ Frame R)|split].
- exact(child_message_links_frame s t _ _ (f_equal (@memory _ _) Frame) Links).
- exact(nested_rows_same_heap s t child (f_equal (@memory _ _) Frame)(f_equal (@memaddrs _ _) Frame)(f_equal (@be _ _) Frame) Rows).
Qed.
Lemma optional_tables_live_layout(s:state 64 F):optional_child_tables s ->live_child_table_layout s child /\nested_child_rows s child.
Proof.
intros(R & Links & Warm);split;[|exact Warm]. unfold live_child_table_layout;exists bs,tx,msg,fence,first,(message_table_regions bs pl rows n bo arr tx log builder fence first).
exact(conj R Links).
Qed.
Definition optional_account_query (s:state 64 F) key:=account_key_phase true s tx key \/table_resident_key_at s tx 8 20 key.
Lemma optional_mark_child_tables phase(s t:state 64 F) key:
frame_record child ->mapped s ->optional_child_tables s ->(account_key_phase phase s tx key \/table_resident_key_at s tx 8 20 key) ->has_word s(strlit "addr")key ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->optional_child_tables t /\(phase=true ->account_key_phase false t tx key \/table_resident_key_at t tx 8 20 key).
Proof.
intros Fr M (R & Links & floor & a & b & Room & Warm) Phase Key Mark.
assert(Step:RT t /\(phase=true ->account_key_phase false t tx key \/table_resident_key_at t tx 8 20 key)).
{ destruct Phase as[Old|Resident].
- destruct(account_mark_step phase s t bs pl rows n bo arr tx log builder msg fence first key R Old M Key Mark)as(Rt & Next);split;[exact Rt|intro E;left;exact(Next E)].
- destruct(returning_transaction_mark_keeps_resident_key s t bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32) "addr" 20 key (or_introl eq_refl) ltac:(vm_compute;discriminate) M R Resident Key Mark)as(Rt & Post).
split;[exact Rt|intro;right;exact Post]. }
destruct Step as(Rt & Next).
destruct(rebase_child_rows s bs pl rows n bo arr tx log builder msg fence first child floor a b R Warm (proj1 Links)(proj2 Links))as(h & H & Al & Fit & At).
set(row:=Build_record_table 8 20 24 32).
pose proof(transaction_read_mark_child_rows s t bs pl rows n bo arr tx log builder msg fence first h child a b row key "addr" M R H Fr At (proj1 Links)(proj2 Links)(or_introl eq_refl)Key Mark)as W.
pose proof(transaction_mark_links s t bs pl rows n bo arr tx log builder msg fence first row "addr" key child R (or_introl eq_refl) M Key Mark Fr Links)as L.
split;[split;[exact Rt|split;[exact L|exists h,a,b;auto]]|exact Next].
Qed.
Theorem optional_child_rows_until_block_with (Q:state 64 F->Prop)(s t:state 64 F)key rv:
(forall u v,state_frame v=state_frame u ->Q u ->Q v) ->
(forall u v,mapped u ->optional_child_tables u ->has_word u(strlit "addr")key ->evaluate(mark_read_call 8 "addr",u)=(None,v) ->Q u ->Q v) ->
Q s ->frame_record child ->mapped s ->optional_child_tables s ->optional_account_query s key ->has_word s(strlit "addr")key ->
(forall en last v,reached(function_body guestFn_get_account_optional)s block_lookup_tail en ->
Q en ->has_word en(strlit "addr")key ->optional_child_tables en ->
evaluate(block_lookup_tail,en)=(Some(panSem.Return v),last) ->optional_child_tables last) ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return rv),t) ->optional_child_tables t.
Proof.
intros FrameQ MarkQ Qs Fr M Tables Phase Key Block Run.
pose proof(reached_root (function_body guestFn_get_account_optional)s)as At.
rewrite(proj1 installed_account_marks)in Run.
destruct(returning_sequence(mark_read_call 8 "addr")optional_tail s t rv eq_refl Run)as(u & Mark & Tail).
destruct(optional_mark_child_tables true s u key Fr M Tables Phase Key Mark)as(Ru & Next).
pose proof(account_mark_keeps_bindings s u key Key Mark)as Ku.
assert(Visit:reached(function_body guestFn_get_account_optional)s optional_tail u).
{ eapply reached_child;[exact At|apply(seq_right_run (mark_read_call 8 "addr")optional_tail s u Mark)]. }
destruct(optional_mark_branches _ _ u t key rv Visit(proj1(mapped_preserved _ _ _ _ Mark M))Ku Tail)
as[Same|(m & z & last & v & Km & Frame & Again & Site & Ev & End)].
- exact(optional_child_tables_frame u t Same Ru).
- assert(Mm:mapped m)by(change(mapped(state_frame m));rewrite Frame;exact(mapped_preserved _ _ _ _ Mark M)).
assert(Pm:account_key_phase false m tx key \/table_resident_key_at m tx 8 20 key).
{ destruct(Next eq_refl)as[Old|Resident];[left;exact(account_key_phase_frame false u m tx key Frame Old)|right;exact(table_resident_key_frame u m tx 8 20 key Frame Resident)]. }
destruct(optional_mark_child_tables false m z key Fr Mm (optional_child_tables_frame u m Frame Ru)
Pm Km Again)as(Rz & _).
pose proof(MarkQ m z Mm (optional_child_tables_frame u m Frame Ru) Km Again (FrameQ u m Frame (MarkQ s u M Tables Key Mark Qs)))as Qz.
exact(optional_child_tables_frame last t End (Block z last v Site Qz (account_mark_keeps_bindings m z key Km Again) Rz Ev)).
Qed.


End OptionalRows.
End QaCh.

Module Q8X.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QDC QLu QGg Q48 Qb6 Qhw QaH Qbi Qajg Qg6 Qdp Qbx Qfx QJ Qan Qaf QaA Qac QaJ QU Qae Qaa Q3b QN QT Qat QQ Qab.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Definition optional_tail:=after_account_mark(function_body guestFn_get_account_optional).

Import Qp6 QaCh Qpr.
End Q8X.

Module Q7J.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import QbP QaK QJ Qaf QN QT QIq Qqo Qaq QZ Qb5 QQ ProtectedGlobal Qah QeK QeM QdO Qbp Qag QgQ QdK QeT Qg9 Qqy Qkx QK7 QcM Qcn Qa9 Qan Qaa Qbt QbH QkK Qa4 QY Qru.
Import panSem.
Import Qg9 Qla Qcj.
Import Qel QIS QZW QeY QG.
Import Qmg Qvk Qbg.
Import Qr1 QLS QKe QBt QGD QJm QPA Qbt QbC Qa4 QaK QbL QU QN QT Qaf Qab QQ Qlj QeP QaE QiL QY QaU ProtectedGlobal QIq Qqo Qan Qaw Qas Qb5 Qf2 Qkx QkK QbS Qbp Qad Qae QaD Qac Qaq.
Import QJQ Q3J Q2N QG5 QaG Qft QPI QXb QbE Q2n Q3K Q3L Qvg QIw Qaj.
Import Qci QaL Qag Q3X QeK Qay Qah QcM Qdb QjL QdO QRL QJ.
Import Qa9 QXs Qaa Q1f QlY QjA QaM QXr Qui.
Import lemmas.
Import QT QN QU QbO Qc7 QhE Qaq QaK QhP Qec QaS Qbf QJ Qac.
Import Qaw Qcm Qbk QQ ProtectedGlobal Qad Qaa.
Import QeP Qfd.
Import Qiw QiD Qej QY QZ.
Import Qf2 Qea Qel Qbt Qan Qbg Qa7 Qab Qaf.
Import QdV Qee QbL QaU Qjf QaO QaF QbC.
Import Qii QdN.
Import QpR Qg0 Qim QiR QiH Qb5 QaW Qhp Qir Qmu Qd6 QpN RunInvCont QmA QpW Qic Qpa.
Import SiteEm QnW Qot QiC Qiy QiJ QjU Qay QcM QoR PlacedSites Qm5 QlP HandlerFam3 Qnf QoF Qah QnR CoreSites2 Qon QoM Qkx Qm7 QlM QiG Qox Qov QeK Qa4 Qae Qax Qat QbP Qcj Qbq Qa9 QoV Ql1 Qlc Qoe Qaj QhI QeB QhH Qbp QoK QoI Qf3 Qoh Qao Qag QnF QgS Qe5 QnV QoN Qc0 QbA Qjk Qa6 QdR QkJ Qls QjR Qpn Qoy QeF QdD Qa1 QaG Qmp Qo5 Qjv QhC Qa8 QoX Qoz QoQ Qkj CoreSites3 QaT QaA Qnc Qbo Qdv QbH Qom.
Import alignment.
Import alist.
Import QG QT QN QQ QbL QY Qeq Qc7 QoP QaK Qco QaS QJ Qaf QhT QbM QdL QaF QaO QbB Qca QbA Qlu QBb Qac QaA Qau Qao QU.
Import Qaw.
Import Qk4 QaU Qhp Qea Qaq QZ Qmk Qc5 Qbf QiO QaB QDJ Qag QbO QdV.
Import QC8 Qg1 Qrk Qmt Qaa QjL Qu4 Qa0 QpT Qec QF8 QDI QsI Qaj.
Import QZV Qok Qah.
Import Qem QaT Qc2 Qa4 QAS QKb.
Import QdB Qhi QaQ Qbk Qad Qae QaY.
Import QbS Q21 QZe QRL QJm Qb5 QbH Qf2 Qkx QkK QdO QGD QW4 Q1U QIq Qqo Qab Qan Qbt QbC QqV Qbg.

Import QIw Q25 Q4i QZK QZq Qvg QeM.
Import extra.
Import Q26 QZY.
Import Q1I Qkx Qi0 QGD Qmg.
Import QK7 Qnl QlM Qfg.

Import Q4j QKB QHC QJm Qru QHP.


Import QI6 QMC Qa9 QxB QdR QzM Qdv QlY QjA Qnz QsD Qnu QtP Qwf QY Qmy Qaq QaK Qan QdN QdV QQ Qcu QbL Qad QN QT QJ Ql7 QU Qab Qaa Qci QbE QgK Qac Qag QcM Qah Qau QkK QnR.
Import Ql0 Qcc QbV.
Import QLq QTZ Qy8 QnW.
Import Qg9 Qyb Qjr QhL Qay QgU Qcg QaN QA6 Qbh QbH.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcm Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeP Qjf Qee QbL.
Import Qfd QaF QaO Qaj QeB Qim Qa4 Qiw QiD Qej.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdV Qir QbC Qag Qii QiR QdN Qhp Qbp Qm5 Qnf PlacedSites.
Import QpR QnR Qox Qg0 Qmu Qd6 Qa6 Qc0 QbA QpN RunInvCont Qov.
Import QeK QmA SiteEm QoI QoK QoN QpW Qic Qf3.
Import Qoh Qpa Qkj QnW QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoF CoreSites2 Qon QoM Qkx Qm7 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qoe QhI QnF QgS QnV QdR QkJ Qls QjR.
Import Qpn Qoy QeF QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qta Qtf Qla QxO Qu6 Qbz Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgg QAO QwS QAq QAD Qr6 QcU QAG QA5 QsR.
Import QrF Qs1 Qe8 Qcr Quy Qgt Qf9 QbF Qh2 QwW.
Import QvR Qwe Qwr Qsh Qp2 Qba QqL Qp9 Qd9 Qap.
Import QaV Qak QaP QbX Qbb QpH Qbc Qob Qpg QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtr Qkk Qcb Qwg Qdx.
Import Qxu Qai Qnq Qh8 QfE QcL QeG Qxb QjK QbN.
Import QwE QeT Qes Qbm QgH QaH Qf1 Qq5 Qqv Qwn Qch QjE.
Import QAs Qx9 QAx Qne Qau Qpi QsM Qwc Qhe Qw2.
Import QxM QzW Qbn Qda Qdj QhS Qcs Qn7 QlF QaM QcY QlO.
Import QkI Qhb Qca QnT Qfg Qcn QtB QqR Qr7 QpQ Qr9.
Import QwN Qj8 QnX QnS QuU QxG QwO QxT Qg8 Qw1 QdT QqD.
Import Quu QvS QxH Qy0 Qo4 Qzs LowCells Qzz QzA Qy1 Qy6 Qi7.
Import QbE QyG QzP QyH Qh1 QuD QAp Qav QcI.
Import QdX QAW QAP QzX QAo QmE Qk7 QyM QA4 QA3 QcC.
Import Qd2 Qbd QbJ QbT Qas Qaz Qik Qbx Qeu Qky QaY Qfx.
Import QzR QxU Qb6 Qqx Qdu QfF Qcd Qbr Qbv Qoj Qn5 QtI.
Import QvB Qn6 Qmw QwG Qx1 QdH QnU QnO Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdp Qv0 Qhw Qpx Qvc Qlp Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrm Qws Qar QaD QbG QAU Qfp QeA.
Import QfV QfN QaL QbY Qfa QbI Qcz Qew Qfc QaZ Qa5 QcH.
Import QdF Qbw Qdl Qdh QdP Qb9 QdA QdZ Qdc QcN QeJ.
Import QdU Qex Qfi Qc9 Qfm Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5.
Import QeV Qgc Qge Qf7 Qgf Qgn Qgl Qgm Qfr Qek Qgp Qgi.
Import Qc1 QfW QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb3 Qga Qfz QgG Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeO Qb2 Qgr Qc4 QcV QdM QeH Qet QdC Qe0.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeL Qfk Qb8 Qil Qe9.
Import QcB QcX Qe3 Qff Qia Qfy QjM QcJ QqA QbQ QAV Qk9.
Import QAt QqO.
Import Qlb.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QAT QBs QBH QBo QCv QC3.
Import QBZ QCD QvC QCF QC4 QCG QDf.
Import QkS QDr Qpl QCE QC2 QDb.
Import QnL QCs QCr QC1 Qjo QkW QiT QbV Qkq Qdy QBn.
Import QeU QkU QgP QdS Qhn QaB QjG Qiv Qig Qkn Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 Qez Qgb.
Import Qj6 QiY QlD Qkp QaI QeR QdQ QkV QaC Ql5 Qmv.
Import Qa0 Qd0 Qci Qld QjD Qjh Qer QlZ QlT Qk5 Qmj.
Import Qmi QmW Qml Qmr Qmn QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlW QjY Qmq Qny QlE Qnm QnD.
Import QnE QnH QmL QkM Qie Qit Qkr Qjl Qjs QlS Qtt QlA.
Import Qih Qsd Qsr QgY QbM Qs0 Qsl QtG Quh QuP.
Import QBy QBE QrH QBQ QlU QBG QCf QDc QlQ QhT QCK QDp.
Import Qj4 Qco QeX Qck QgN QeQ Qcy Qcv QkN QbD Qfe.
Import QgO Qlq Qm3 Qnb QhX QcD Qk0 Qjb QeZ QoL Qn3 Qu1.
Import QmX QmV Qns Qhk Qrj QrJ QpL QdK Qem Qqd Qpd.
Import QDK QDF.
Import QCX Qtq Qs9 QDg QDq Qlv QCj QBI Qmh QDh QmS.
Import QhN Qlx Qsp Qux QlG.
Import QDL Qlt.
Import Parameters SourceSemantics.
Import option.
Import QCL QoW QCd Qdb QBg QA1 QAu Qzp Qtu QAL Qo7 Qly.
Import Qbs Qyz QuR Qut QA0 Qcc QsE QCJ Qjt Qli QtQ Qq1.
Import Qvu Qzm QCp QCS QsF Qsv.
Import QrQ Qx5 QCI QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfZ Qjc Qgd QjC Qj9 Qka QhF Qe7 Qcf.
Import QcE QcS Qib Qfq QhO Qg3 QeN Qkb Qg2 QjQ Qkg Qeb.
Import Qgh QiK QjN Qkh Qki QjS Qei Qe4 QcQ.
Import Qdt QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qll QmO QkP Qj1 Qrb QjB Qqh Qi8 Qod QiS.
Import Qt7 Qpq Qww QwK QwL QwQ Qwq Qwl QDP.
Import Qno QqQ Qc1.
Import QsP QrZ Qrv QpC.
Import Qy7 QDX.
Import QDG Qnd Ql4 QnQ Qjg QDs LinRel Qxi Qvs QwT Qx2 LinDom.
Import Qyp Qzk QDi.
Import QD8 Quv Qr5 QBh Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qwz QyW QzZ QAI QjT QqF QxV.
Import QeM Qm9 QrI Qu5 QCw QBC RmdEffect ShaEffect.
Import QD9.
Import QDY QCB Qlt Qno QqQ Qc1 Qpl.
Import Qvb Qyk Qx7 Qma QCu QDx QmK Qv8 Qp3 QyQ Qoo.
Import Qpv QyB Qyw QC5 QA2 QCU Qyg QDy QCT QDz QyR.
Import QDS QBP Qqy QAB QDR QtV QDE QDa QEa.
Import Qn8 Qui QD3 QEb QCM QEl Qyd QEp QpS QEc.
Import QoW Qg9 Qla QjR Qcj Qa9 Qdv Qo4.
Import QcE QlB Qn0 Qji QjP QcS Qad QaD Qi1 Qgy Qdw Qdt QY.
Import Qdg Qmx QaW Qay Qbo QcM.
Import Classical.

Import Quw Qha QcP Qbn QlQ Qjg.

Import QbU QlG Qap.
Import QnM.
Import QxN QEd Qa3.
Import QBi QAe Qvo Qc6 Qbh QBJ Qa7 Qbv QaE.
Import QBR Qwj Qzx QDj Qzn Qvq Qf8 Qph Qog Qt6 Qqf.
Import QsQ Qxe QxW Qsc QpS Qdb Qlr Qas QgW.
Import QFG QBc QFb QaB QzJ QcR QCi QB8 QCq Qht QAN Qri.
Import QxI.
Import Qar Qaw Qbl QbT Qbd Qbi.
Import QaQ QbK Qb0.
Import QEh.
Import QCh Qbx QiS QaH.
Import Qhq QyA QAH Qxh QfL Qbb QuG QFc QqG Qwt.
Import QE8.
Import Qs3 QzF QsA Qj3 Qam.
Import QF0 QyI.
Import QGC.
Import Qa2 QaD Qd1 Qh3.
Import Qyh.
Import QC6 QxA QzS QlK.


Import QEY QGu Qbe.
Import QGO.
Import QG4 QDT QBW.
Import QAC Qtd QzY.
Import QF5 QHk.
Import QzL QGL Qjq.
Import QFf Qfw QlH.
Import QGM QHl QBA Qos.
Import QGT QiX Qlw Qh4.
Import QH9 QHo QHb QG8 QoH.
Import Qdl QaJ Qb9 QaR Qpq.
Import QId QvM QCN Qoa Qdi.
Import QIv Qv2 Qw7 Qwp QIB QkW QuH QFN QiL.
Import Qr1 QLS QZo QKL QKe Qbt.
Import QdO QeY Qel QIS QbC.
Import Qn8 Qbk Qad.
Import Qf2 QAM Qwm QiD.
Import QWC Qaf.
Import Qiw Qg0 QdV QBt.
Import Qej.
Import Qb5 QbO Qc7 QhE QhP Qec QaS QaU Qbf Qac.


Import QaC Qau Qa0 QaF QaO Qfj Qi4 QaW QaM QaI.
Import QgT Q2j Qo3 Qji QG1 QpA.
Import QZ5 Ql7 Qgy QEI Q54 Qug QtP Qpy.
Import Q4S Qcs Qci.
Import QxB.
Import Q27.
Import QNH Q5Q Q5e Qjw Qpz.
Import SiteEm QnW Qot QiC Qiy QiJ QjU Qay QcM QoR PlacedSites Qm5 HandlerFam3 Qnf QoF QnR CoreSites2 Qon QoM Qkx Qm7 QlM QiG Qox Qov QeK Qa4 Qae Qax Qat Qbq QoV Ql1 Qlc Qoe Qaj QhI QeB QhH Qbp QoK QoI Qf3 Qoh Qao Qag QnF QgS Qe5 QnV QoN Qjk Qa6 QdR QkJ Qls QjR Qpn Qoy QeF QdD Qa1 Qmp Qo5 Qjv QhC Qa8 QoX Qoz QoQ Qkj CoreSites3 QaT QaA Qnc Qbo Qdv QbH Qom QkK Qta Qtf Qcj QlP Qla Qg9 QsC QvC QmS QiV.
Import Qq3 Qyf QoW Qvs QwT Qx2 LinDom LinRel Qxi Qes Qtu Qyv.
Import Q5D Quv.
Import QI6 QJQ QlY QqX QU Qmy QaK QZ Qaq QbA QY Qa9 Q6V QJ QQ QT QN Qan Qaa Qab QbE QdT Qc0 QsD Qah ProtectedGlobal Qcn.
Import QaG.
Import QRe QDD Qct.
Import Q6C Q8m Q7G Q7H.
Import Q6B Q7X Q7I QKG QHP Qy8 QTZ.
Import Q5T Q7Y QAl Qnz.
Import QbP Q4A Q4B Qnu QtM QKt.

Import Q8n QHC Q5C QAc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Definition suffix_rest f:=suffix_allow f=true /\member_name finish_frame_helpers f<>true /\finish_release f<>true /\f<>strlit "frame_exception".
Theorem suffix_watch {F}(fin:state 64 F) child rec parent prev:
mapped fin ->FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->
memory fin rec=Word parent ->frame_record child ->frame_record parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->
(forall site f args,suffix_allow f=true ->calls_here site f args ->
preserves_lexical_invocation(function_body guestFn_finish_child)fin(fun z=>watch_kept fin z parent prev)site f args) ->
ProofBatch0063.Qmg.preserves_lexical_phrase(function_body guestFn_finish_child)fin(fun z=>watch_kept fin z parent prev)creation_rest.
Proof.
intros M Ev Cur Mp FrC FrP Gc Gp Calls.
apply(suffix_lexical_effects(function_body guestFn_finish_child)fin(fun z=>watch_kept fin z parent prev)M).
- intros x y E _ _(W & Em);split.
+ intros a A;rewrite(f_equal fst E:memory y=memory x);exact(W a A).
+ destruct Em as(w & Ew);exists w;rewrite(f_equal snd E:globals y=globals x);exact Ew.
- intros x y E(W & Em);split.
+ intros a A;change(memory(state_frame y)a=memory fin a);rewrite E;exact(W a A).
+ destruct Em as(w & Ew);exists w;change(FLOOKUP(globals(state_frame y))(strlit "evm_empty")=Some(ValWord w));rewrite E;exact Ew.
- intros k e K x r z At(W & Em)E Flow.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[v|];[|injection E as <- <-;contradiction].
destruct(is_valid_value _ _ _ _);injection E as <- <-;[|contradiction].
split;[exact W|].
destruct Em as(w & Ew);exists w;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE.
destruct(decide(k=strlit "evm_empty"))as[E1|_];[|exact Ew].
destruct K as[-> | ->];injection E1 as E1;discriminate E1.
- exact Calls.
Qed.

Theorem suffix_watch2 {F}(fin:state 64 F) child rec parent prev:
mapped fin ->FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->
memory fin rec=Word parent ->frame_record child ->frame_record parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->
(forall site f args,suffix_rest f ->calls_here site f args ->
preserves_lexical_invocation(function_body guestFn_finish_child)fin(fun z=>watch_kept fin z parent prev)site f args) ->
ProofBatch0063.Qmg.preserves_lexical_phrase(function_body guestFn_finish_child)fin(fun z=>watch_kept fin z parent prev)creation_rest.
Proof.
intros M Ev Cur Mp FrC FrP Gc Gp Rest.
apply(suffix_watch fin child rec parent prev M Ev Cur Mp FrC FrP Gc Gp).
intros site f args Pick Here x body ls rt r z At Px Enter Run Flow.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct(classic(member_name finish_frame_helpers f=true))as[H|NH].
{ destruct(ev_lexical fin x _ child rec parent(proj1 M)Ev Cur Mp At)as[Ex|Ex].
- exact(finish_helper_watch fin x z f args body ls rt r child child parent prev H Mx Ex(or_introl eq_refl)FrC FrP Gc Gp Px Enter Run Flow).
- exact(finish_helper_watch fin x z f args body ls rt r parent child parent prev H Mx Ex(or_intror eq_refl)FrC FrP Gc Gp Px Enter Run Flow). }
destruct(classic(finish_release f=true))as[Rl|NR].
{ exact(finish_release_watch fin x z f args body ls rt r parent prev Rl Mx Px Enter Run Flow). }
destruct(classic(f=strlit "frame_exception"))as[->|NE].
{ exfalso;exact(finish_exception_unreached fin x site args At Here). }
exact(Rest site f args(conj Pick(conj NH(conj NR NE)))Here x body ls rt r z At Px Enter Run Flow).
Qed.

Theorem suffix_watch3 {F}(fin:state 64 F) child rec parent prev rd cp hp ew base sp cap fp:
mapped fin ->FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->
memory fin rec=Word parent ->gas_cell fin rec 0=panSem.Word parent ->
frame_record child ->frame_record parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->
placed_stack fin parent ->
gas_cell fin parent 144=panSem.Word rd ->gas_cell fin parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->
heap_ptr_at fin hp ->w2n hp<=scratchStart ->FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew) ->
gas_cell fin parent 8=panSem.Word base ->gas_cell fin parent 16=panSem.Word sp ->gas_cell fin parent 232=panSem.Word cap ->
w2n sp<w2n cap ->w2n cap<=1024 ->w2n base+32*w2n cap<=w2n parent ->(w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base) ->
(0<w2n(load_table(memory fin)rec 80) ->scratchStart<=w2n(load_table(memory fin)parent 24) /\
w2n(load_table(memory fin)parent 24)+w2n(load_table(memory fin)rec 72)<dimword 64) ->
holds(suspended_output parent rec)(memory fin) ->placed_frame_buffer fin parent ->
FLOOKUP(globals fin)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n prev ->
(forall ds arm s len,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->
memory ds=memory fin ->active_child ds parent ->
(arm=failed_message_arm \/ arm=returned_message_arm) ->evaluate(arm,ds)=(None,s) ->
lreach(function_body guestFn_finish_child)fin cleanup_copy s ->
eval s(child_gas_load 128)=Some(ValWord len) ->0<w2n len ->0<w2n(load_table(memory fin)rec 80) ->
gas_cell s parent 24=gas_cell ds parent 24) ->
(forall ds a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->memory ds=memory fin ->
evaluate(rollback_child_call,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->memory ds=memory fin ->
evaluate(incorporate_success_call,ds)=(None,a) ->parent_fields ds a parent /\exists hp',heap_ptr_at a hp' /\w2n hp'<=scratchStart) ->
(forall sn mid,lreach(function_body guestFn_finish_child)fin creation_finish_prefix sn ->state_frame sn=state_frame fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
placed_stack mid parent /\return_room mid parent prev /\(exists hp,heap_ptr_at mid hp /\w2n hp<=scratchStart) /\gas_cell mid parent 16=gas_cell fin parent 16) ->
(forall ds v a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->
evaluate(rollback_child_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall ds v a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->
evaluate(incorporate_success_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall site f args,suffix_rest f ->f<>strlit "stack_push" ->f<>strlit "memcpy" ->calls_here site f args ->
preserves_lexical_invocation(function_body guestFn_finish_child)fin(fun z=>watch_kept fin z parent prev)site f args) ->
ProofBatch0063.Qmg.preserves_lexical_phrase(function_body guestFn_finish_child)fin(fun z=>watch_kept fin z parent prev)creation_rest.
Proof.
intros M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep
Roll Merge Creation CRoll CMerge Rest.
apply(suffix_watch2 fin child rec parent prev M Ev Cur Mp FrC FrP Gc Gp).
intros site f args(Allow & NH & NR & NE)Here x body ls rt r z At Px Enter Run Flow.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct(classic(f=strlit "stack_push"))as[->|NP].
{ destruct(push_site fin x site args rec parent prev rd cp hp ew M Cur Word FrP Placed R144 R216 Old Low Gp Hp Hpl Emp Roll Merge Creation CRoll CMerge At Here)as(Act & H16).
exact(push_callee_watch fin x z args body ls rt r parent prev base sp cap Mx FrP Gp B0 S0 C0 Room Lim Below Side Act H16 Px Enter Run Flow). }
destruct(classic(f=strlit "memcpy"))as[->|NM].
{ exact(memcpy_callee_watch fin x z args body ls rt r parent prev Mx FrP Gp
(finish_copy_below fin x site args rec parent prev fp M Cur Mp FrP Fits Sus Buf Fpe FpP Gp Keep At Here)Px Enter Run Flow). }
exact(Rest site f args(conj Allow(conj NH(conj NR NE)))NP NM Here x body ls rt r z At Px Enter Run Flow).
Qed.

Theorem suffix_watch4 {F}(fin:state 64 F) child rec parent prev rd cp hp ew base sp cap fp:
mapped fin ->FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->
memory fin rec=Word parent ->gas_cell fin rec 0=panSem.Word parent ->
frame_record child ->frame_record parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->
placed_stack fin parent ->
gas_cell fin parent 144=panSem.Word rd ->gas_cell fin parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->
heap_ptr_at fin hp ->w2n hp<=scratchStart ->FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew) ->
gas_cell fin parent 8=panSem.Word base ->gas_cell fin parent 16=panSem.Word sp ->gas_cell fin parent 232=panSem.Word cap ->
w2n sp<w2n cap ->w2n cap<=1024 ->w2n base+32*w2n cap<=w2n parent ->(w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base) ->
(0<w2n(load_table(memory fin)rec 80) ->scratchStart<=w2n(load_table(memory fin)parent 24) /\
w2n(load_table(memory fin)parent 24)+w2n(load_table(memory fin)rec 72)<dimword 64) ->
holds(suspended_output parent rec)(memory fin) ->placed_frame_buffer fin parent ->
FLOOKUP(globals fin)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n prev ->
(forall ds arm s len,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->
memory ds=memory fin ->active_child ds parent ->
(arm=failed_message_arm \/ arm=returned_message_arm) ->evaluate(arm,ds)=(None,s) ->
lreach(function_body guestFn_finish_child)fin cleanup_copy s ->
eval s(child_gas_load 128)=Some(ValWord len) ->0<w2n len ->0<w2n(load_table(memory fin)rec 80) ->
gas_cell s parent 24=gas_cell ds parent 24) ->
(forall ds a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->memory ds=memory fin ->
evaluate(rollback_child_call,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->memory ds=memory fin ->
evaluate(incorporate_success_call,ds)=(None,a) ->parent_fields ds a parent /\exists hp',heap_ptr_at a hp' /\w2n hp'<=scratchStart) ->
(forall sn mid,lreach(function_body guestFn_finish_child)fin creation_finish_prefix sn ->state_frame sn=state_frame fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
placed_stack mid parent /\return_room mid parent prev /\(exists hp,heap_ptr_at mid hp /\w2n hp<=scratchStart) /\gas_cell mid parent 16=gas_cell fin parent 16) ->
(forall ds v a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->
evaluate(rollback_child_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall ds v a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->
evaluate(incorporate_success_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall site f args,suffix_rest f ->f<>strlit "stack_push" ->f<>strlit "memcpy" ->f<>strlit "set_retdata" ->calls_here site f args ->
preserves_lexical_invocation(function_body guestFn_finish_child)fin(fun z=>watch_kept fin z parent prev)site f args) ->
ProofBatch0063.Qmg.preserves_lexical_phrase(function_body guestFn_finish_child)fin(fun z=>watch_kept fin z parent prev)creation_rest.
Proof.
intros M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep
Roll Merge Creation CRoll CMerge Rest.
assert(Rf:return_room fin parent prev)by(destruct Old as[->|L];[left;exact R216|right;exists rd,cp;auto]).
apply(suffix_watch3 fin child rec parent prev rd cp hp ew base sp cap fp M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp
B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge).
intros site f args Fr0 NP NM Here x body ls rt r z At Px Enter Run Flow.
destruct(classic(f=strlit "set_retdata"))as[->|NR];[|exact(Rest site f args Fr0 NP NM NR Here x body ls rt r z At Px Enter Run Flow)].
destruct(finish_retdata_message_reach fin x site args At Here)as[Kind|(ds & Pds & Mem & EvF & Keys & Pre)].
- destruct(finish_retdata_creation fin x site args At Here Kind)as(sn & mid & ds & v & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & Pre).
destruct(Creation sn mid F1 F2 F3 F4)as(Pmid & Roommid & (hpm & Hpm & Hplm) & _).
set(xs:=set_var(strlit "empty")v ds)in *.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ F5))as Ms.
assert(Mxs:mapped xs)by exact(conj(proj1 Ms)(proj2 Ms)).
assert(Evx:active_child xs parent)by exact(F7 rec parent Cur Word).
assert(Kx:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals xs)k=FLOOKUP(globals mid)k)by exact F8.
assert(Roomx:return_room xs parent prev)by exact(room_memory mid xs parent prev F6 Roommid).
assert(Csn:code sn=guest_table)by(change(code(state_frame sn)=guest_table);rewrite F2;exact(proj1 M)).
assert(Empx:FLOOKUP(globals xs)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite Kx by(intro X;vm_compute in X;discriminate X).
rewrite(creation_empty_kept sn mid None Csn F4);change(FLOOKUP(globals(state_frame sn))(strlit "evm_empty")=Some(ValWord ew));rewrite F2;exact Emp. }
assert(Hpx:heap_ptr_at xs hpm)by(unfold heap_ptr_at;rewrite Kx;[exact Hpm| |];intro X;vm_compute in X;discriminate X).
destruct Pre as[(a & b & c & Ea & Eb & Ec & -> & Hq)|(a & Ea & -> & Hq)].
+ assert(Acc:evaluate(failed_accounting,a)=(None,c)).
{ unfold failed_accounting;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
destruct(failed_retdata_room xs a c parent prev hpm ew Mxs Evx FrP Roomx Hpx Empx Ea(CRoll ds v a F5 Ea)Acc)as(Mc & Evc & Rc & Hc & _).
exact(retdata_room_watch fin c z args body ls rt r parent prev hpm Mc FrP Gp Low Evc Rc Hc Hplm Px Enter Run Flow).
+ rewrite Hq,creation_set_retdata_shape in Here;destruct Here as(_ & <-).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Ma.
destruct(ev_lexical fin a site child rec parent(proj1 M)Ev Cur Mp At)as[Ea'|Ea'].
* exact(retdata_zero_watch fin a z body ls rt r child child parent prev Ma Ea'(or_introl eq_refl)FrC FrP Gc Gp Px Enter Run Flow).
* exact(retdata_zero_watch fin a z body ls rt r parent child parent prev Ma Ea'(or_intror eq_refl)FrC FrP Gc Gp Px Enter Run Flow).
- pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Pds))as Mds.
assert(Evds:active_child ds parent)by exact(EvF rec parent Cur Word).
assert(Rds:return_room ds parent prev)by exact(room_memory fin ds parent prev Mem Rf).
assert(Hds:heap_ptr_at ds hp)by(unfold heap_ptr_at;rewrite Keys;[exact Hp| |];intro X;vm_compute in X;discriminate X).
assert(Eds:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Keys;[exact Emp| |];intro X;vm_compute in X;discriminate X).
destruct Pre as[(a & b & c & Ea & Eb & Ec & -> & Hq)|(a & Ea & Pa & -> & Hq)].
+ assert(Acc:evaluate(failed_accounting,a)=(None,c)).
{ unfold failed_accounting;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
destruct(failed_retdata_room ds a c parent prev hp ew Mds Evds FrP Rds Hds Eds Ea(Roll ds a Pds Mem Ea)Acc)as(Mc & Evc & Rc & Hc & _).
exact(retdata_room_watch fin c z args body ls rt r parent prev hp Mc FrP Gp Low Evc Rc Hc Hpl Px Enter Run Flow).
+ destruct(Merge ds a Pds Mem Ea)as(Pa' & hp' & Hp' & Hpl').
pose proof(pre_keys incorporate_success_call _ _ _(proj1 Mds) ltac:(cbn;tauto) Ea)as Ka.
pose proof(mapped_preserved _ _ _ _ Ea Mds)as Ma.
exact(retdata_room_watch fin a z args body ls rt r parent prev hp' Ma FrP Gp Low(kept_active _ _ _ Ka Evds)(room_transfer _ _ _ _ Pa' Rds)Hp' Hpl' Px Enter Run Flow).
Qed.

Theorem suffix_watch5 {F}(fin:state 64 F) child rec parent prev rd cp hp ew base sp cap fp:
mapped fin ->FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->
memory fin rec=Word parent ->gas_cell fin rec 0=panSem.Word parent ->
frame_record child ->frame_record parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->
placed_stack fin parent ->
gas_cell fin parent 144=panSem.Word rd ->gas_cell fin parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->
heap_ptr_at fin hp ->w2n hp<=scratchStart ->FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew) ->
gas_cell fin parent 8=panSem.Word base ->gas_cell fin parent 16=panSem.Word sp ->gas_cell fin parent 232=panSem.Word cap ->
w2n sp<w2n cap ->w2n cap<=1024 ->w2n base+32*w2n cap<=w2n parent ->(w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base) ->
(0<w2n(load_table(memory fin)rec 80) ->scratchStart<=w2n(load_table(memory fin)parent 24) /\
w2n(load_table(memory fin)parent 24)+w2n(load_table(memory fin)rec 72)<dimword 64) ->
holds(suspended_output parent rec)(memory fin) ->placed_frame_buffer fin parent ->
FLOOKUP(globals fin)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n prev ->
(forall ds arm s len,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->
memory ds=memory fin ->active_child ds parent ->
(arm=failed_message_arm \/ arm=returned_message_arm) ->evaluate(arm,ds)=(None,s) ->
lreach(function_body guestFn_finish_child)fin cleanup_copy s ->
eval s(child_gas_load 128)=Some(ValWord len) ->0<w2n len ->0<w2n(load_table(memory fin)rec 80) ->
gas_cell s parent 24=gas_cell ds parent 24) ->
(forall ds a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->memory ds=memory fin ->
evaluate(rollback_child_call,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->memory ds=memory fin ->
evaluate(incorporate_success_call,ds)=(None,a) ->parent_fields ds a parent /\exists hp',heap_ptr_at a hp' /\w2n hp'<=scratchStart) ->
(forall sn mid,lreach(function_body guestFn_finish_child)fin creation_finish_prefix sn ->state_frame sn=state_frame fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
placed_stack mid parent /\return_room mid parent prev /\(exists hp,heap_ptr_at mid hp /\w2n hp<=scratchStart) /\gas_cell mid parent 16=gas_cell fin parent 16) ->
(forall ds v a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->
evaluate(rollback_child_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall ds v a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->
evaluate(incorporate_success_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
rollback_ready fin child ->
(forall sn mid,lreach(function_body guestFn_finish_child)fin creation_finish_prefix sn ->state_frame sn=state_frame fin ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->rollback_ready mid child) ->
(forall site f args,suffix_rest f ->f<>strlit "stack_push" ->f<>strlit "memcpy" ->f<>strlit "set_retdata" ->f<>strlit "rollback_child_access" ->calls_here site f args ->
preserves_lexical_invocation(function_body guestFn_finish_child)fin(fun z=>watch_kept fin z parent prev)site f args) ->
ProofBatch0063.Qmg.preserves_lexical_phrase(function_body guestFn_finish_child)fin(fun z=>watch_kept fin z parent prev)creation_rest.
Proof.
intros M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge ReadyFin ReadyC Rest.
apply(suffix_watch4 fin child rec parent prev rd cp hp ew base sp cap fp M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge).
intros site f args Fr0 NP NM NRd Here x body ls rt r z At Px Enter Run Flow.
destruct(classic(f=strlit "rollback_child_access"))as[->|NRb];[|exact(Rest site f args Fr0 NP NM NRd NRb Here x body ls rt r z At Px Enter Run Flow)].
destruct(finish_rollback_message_reach fin x site args At Here)as[Kind|(ds & Pds & Mem & EvF & Keys & -> & Hq)].
- destruct(finish_rollback_creation fin x site args At Here Kind)as(sn & mid & ds & v & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & -> & Hq).
rewrite Hq in Here;unfold rollback_child_call,unary_statement in Here;destruct Here as(_ & <-).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ F5))as Md.
assert(Mx:mapped(set_var(strlit "empty")v ds))by exact(conj(proj1 Md)(proj2 Md)).
assert(Chx:FLOOKUP(locals(set_var(strlit "empty")v ds))(strlit "child")=Some(ValWord child)).
{ cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|].
rewrite(dispatch_child fin ds F5);exact Ev. }
assert(Args:extra.OPT_MMAP(eval(set_var(strlit "empty")v ds))[Var Local(strlit "child")]=Some[ValWord child])by(cbn[extra.OPT_MMAP eval];rewrite Chx;reflexivity).
assert(Csn:code sn=guest_table)by(change(code(state_frame sn)=guest_table);rewrite F2;exact(proj1 M)).
assert(Rx:rollback_ready(set_var(strlit "empty")v ds)child).
{ apply(rollback_ready_frame mid _ child).
- exact F6.
- assert(Msn:mapped sn)by(split;[exact Csn|change(memaddrs(state_frame sn)=ordinaryDomain);rewrite F2;exact(proj2 M)]).
change(memaddrs ds=memaddrs mid);rewrite(proj2 Md),(proj2(mapped_preserved _ _ _ _ F4 Msn));reflexivity.
- change(be ds=be mid);rewrite(reached_byte_order _ _ _ _(lreach_reached _ _ _ _ F5)),(evaluated_byte_order _ _ _ _ F4).
change(be fin=be(state_frame sn));rewrite F2;reflexivity.
- exact(ReadyC sn mid F1 F2 F4). }
exact(rollback_watch fin _ z _ body ls rt r child parent prev Mx FrC FrP Gc Gp Args Rx Px Enter Run Flow).
- rewrite Hq in Here;unfold rollback_child_call,unary_statement in Here;destruct Here as(_ & <-).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Pds))as Md.
assert(Args:extra.OPT_MMAP(eval ds)[Var Local(strlit "child")]=Some[ValWord child])by(cbn[extra.OPT_MMAP eval];rewrite(dispatch_child fin ds Pds),Ev;reflexivity).
assert(Rd:rollback_ready ds child)by(apply(rollback_ready_frame fin ds child Mem);[exact(eq_trans(proj2 Md)(eq_sym(proj2 M)))|exact(reached_byte_order _ _ _ _(lreach_reached _ _ _ _ Pds))|exact ReadyFin]).
exact(rollback_watch fin ds z _ body ls rt r child parent prev Md FrC FrP Gc Gp Args Rd Px Enter Run Flow).
Qed.

Theorem suffix_watch6 {F}(fin:state 64 F) child rec parent prev rd cp hp ew base sp cap fp:
mapped fin ->FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->
memory fin rec=Word parent ->gas_cell fin rec 0=panSem.Word parent ->
frame_record child ->frame_record parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->
placed_stack fin parent ->
gas_cell fin parent 144=panSem.Word rd ->gas_cell fin parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->
heap_ptr_at fin hp ->w2n hp<=scratchStart ->FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew) ->
gas_cell fin parent 8=panSem.Word base ->gas_cell fin parent 16=panSem.Word sp ->gas_cell fin parent 232=panSem.Word cap ->
w2n sp<w2n cap ->w2n cap<=1024 ->w2n base+32*w2n cap<=w2n parent ->(w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base) ->
(0<w2n(load_table(memory fin)rec 80) ->scratchStart<=w2n(load_table(memory fin)parent 24) /\
w2n(load_table(memory fin)parent 24)+w2n(load_table(memory fin)rec 72)<dimword 64) ->
holds(suspended_output parent rec)(memory fin) ->placed_frame_buffer fin parent ->
FLOOKUP(globals fin)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n prev ->
(forall ds arm s len,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->
memory ds=memory fin ->active_child ds parent ->
(arm=failed_message_arm \/ arm=returned_message_arm) ->evaluate(arm,ds)=(None,s) ->
lreach(function_body guestFn_finish_child)fin cleanup_copy s ->
eval s(child_gas_load 128)=Some(ValWord len) ->0<w2n len ->0<w2n(load_table(memory fin)rec 80) ->
gas_cell s parent 24=gas_cell ds parent 24) ->
(forall ds a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->memory ds=memory fin ->
evaluate(rollback_child_call,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->memory ds=memory fin ->
evaluate(incorporate_success_call,ds)=(None,a) ->parent_fields ds a parent /\exists hp',heap_ptr_at a hp' /\w2n hp'<=scratchStart) ->
(forall sn mid,lreach(function_body guestFn_finish_child)fin creation_finish_prefix sn ->state_frame sn=state_frame fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
placed_stack mid parent /\return_room mid parent prev /\(exists hp,heap_ptr_at mid hp /\w2n hp<=scratchStart) /\gas_cell mid parent 16=gas_cell fin parent 16) ->
(forall ds v a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->
evaluate(rollback_child_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall ds v a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->
evaluate(incorporate_success_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
rollback_ready fin child ->
(forall sn mid,lreach(function_body guestFn_finish_child)fin creation_finish_prefix sn ->state_frame sn=state_frame fin ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->rollback_ready mid child) ->
(forall x args body ls rt,lreach(function_body guestFn_finish_child)fin incorporate_success_call x ->
QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->
owned_merge_log(set_locals ls(dec_clock x))parent(incorp_watch parent prev) /\repayment_union_sites x(incorp_watch parent prev)) ->
(forall site f args,suffix_rest f ->f<>strlit "stack_push" ->f<>strlit "memcpy" ->f<>strlit "set_retdata" ->f<>strlit "rollback_child_access" ->f<>strlit "incorporate_child_on_success" ->calls_here site f args ->
preserves_lexical_invocation(function_body guestFn_finish_child)fin(fun z=>watch_kept fin z parent prev)site f args) ->
ProofBatch0063.Qmg.preserves_lexical_phrase(function_body guestFn_finish_child)fin(fun z=>watch_kept fin z parent prev)creation_rest.
Proof.
intros M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge ReadyFin ReadyC IncCB Rest.
apply(suffix_watch5 fin child rec parent prev rd cp hp ew base sp cap fp M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge ReadyFin ReadyC).
intros site f args Fr0 NP NM NRd NRb Here x body ls rt r z At Px Enter Run Flow.
destruct(classic(f=strlit "incorporate_child_on_success"))as[->|NI];[|exact(Rest site f args Fr0 NP NM NRd NRb NI Here x body ls rt r z At Px Enter Run Flow)].
assert(HlL:w2n heap_limit=scratchStart)by reflexivity.
destruct(finish_incorporate_message_reach fin x site args At Here)as[Kind|(ds & Pds & Mem & EvF & Keys & -> & Hq)].
- destruct(finish_incorporate_creation fin x site args At Here Kind)as(sn & mid & ds & v & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & -> & Hq).
destruct(Creation sn mid F1 F2 F3 F4)as(_ & _ & (hpm & Hpm & Hplm) & _).
rewrite Hq in At,Here;unfold incorporate_success_call in Here;destruct Here as(_ & <-).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ F5))as Md.
assert(Mx:mapped(set_var(strlit "empty")v ds))by exact(conj(proj1 Md)(proj2 Md)).
assert(Chx:FLOOKUP(locals(set_var(strlit "empty")v ds))(strlit "child")=Some(ValWord child)).
{ cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|].
rewrite(dispatch_child fin ds F5);exact Ev. }
assert(Args:extra.OPT_MMAP(eval(set_var(strlit "empty")v ds))[Var Local(strlit "child")]=Some[ValWord child])by(cbn[extra.OPT_MMAP eval];rewrite Chx;reflexivity).
assert(Hpx:heap_ptr_at(set_var(strlit "empty")v ds)hpm)by(unfold heap_ptr_at;rewrite F8;[exact Hpm| |];intro X;vm_compute in X;discriminate X).
assert(Fn:FLOOKUP guest_table(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(function_body guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs0 & _ & Lk0 & _);rewrite(proj1 Mx)in Lk0;destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lk0)as(m0 & _ & _ & Hb);subst body.
destruct(IncCB _ _ _ ls rt At Enter)as(Own & Union).
exact(incorporate_watch fin _ z _ _ ls rt r child parent prev hpm Mx FrC FrP Gc Gp Low(F7 rec parent Cur Word)Hpx ltac:(rewrite HlL;exact Hplm)Args
(reached_child _ _ _ _ _ _(reached_root _ _)(called_run _ _ _ _ _ _ _ Enter))Own Union Px Enter Run Flow).
- rewrite Hq in At,Here;unfold incorporate_success_call in Here;destruct Here as(_ & <-).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Pds))as Md.
assert(Args:extra.OPT_MMAP(eval ds)[Var Local(strlit "child")]=Some[ValWord child])by(cbn[extra.OPT_MMAP eval];rewrite(dispatch_child fin ds Pds),Ev;reflexivity).
assert(Hds:heap_ptr_at ds hp)by(unfold heap_ptr_at;rewrite Keys;[exact Hp| |];intro X;vm_compute in X;discriminate X).
assert(Fn:FLOOKUP guest_table(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(function_body guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs0 & _ & Lk0 & _);rewrite(proj1 Md)in Lk0;destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lk0)as(m0 & _ & _ & Hb);subst body.
destruct(IncCB _ _ _ ls rt At Enter)as(Own & Union).
exact(incorporate_watch fin ds z _ _ ls rt r child parent prev hp Md FrC FrP Gc Gp Low(EvF rec parent Cur Word)Hds ltac:(rewrite HlL;exact Hpl)Args
(reached_child _ _ _ _ _ _(reached_root _ _)(called_run _ _ _ _ _ _ _ Enter))Own Union Px Enter Run Flow).
Qed.

 
Theorem suffix_watch_final {F}(fin:state 64 F) child rec parent prev rd cp hp ew base sp cap fp:
mapped fin ->FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->
memory fin rec=Word parent ->gas_cell fin rec 0=panSem.Word parent ->
frame_record child ->frame_record parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->
placed_stack fin parent ->
gas_cell fin parent 144=panSem.Word rd ->gas_cell fin parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->
heap_ptr_at fin hp ->w2n hp<=scratchStart ->FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew) ->
gas_cell fin parent 8=panSem.Word base ->gas_cell fin parent 16=panSem.Word sp ->gas_cell fin parent 232=panSem.Word cap ->
w2n sp<w2n cap ->w2n cap<=1024 ->w2n base+32*w2n cap<=w2n parent ->(w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base) ->
(0<w2n(load_table(memory fin)rec 80) ->scratchStart<=w2n(load_table(memory fin)parent 24) /\
w2n(load_table(memory fin)parent 24)+w2n(load_table(memory fin)rec 72)<dimword 64) ->
holds(suspended_output parent rec)(memory fin) ->placed_frame_buffer fin parent ->
FLOOKUP(globals fin)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n prev ->
(forall ds arm s len,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->
memory ds=memory fin ->active_child ds parent ->
(arm=failed_message_arm \/ arm=returned_message_arm) ->evaluate(arm,ds)=(None,s) ->
lreach(function_body guestFn_finish_child)fin cleanup_copy s ->
eval s(child_gas_load 128)=Some(ValWord len) ->0<w2n len ->0<w2n(load_table(memory fin)rec 80) ->
gas_cell s parent 24=gas_cell ds parent 24) ->
(forall ds a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->memory ds=memory fin ->
evaluate(rollback_child_call,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->memory ds=memory fin ->
evaluate(incorporate_success_call,ds)=(None,a) ->parent_fields ds a parent /\exists hp',heap_ptr_at a hp' /\w2n hp'<=scratchStart) ->
(forall sn mid,lreach(function_body guestFn_finish_child)fin creation_finish_prefix sn ->state_frame sn=state_frame fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
placed_stack mid parent /\return_room mid parent prev /\(exists hp,heap_ptr_at mid hp /\w2n hp<=scratchStart) /\gas_cell mid parent 16=gas_cell fin parent 16) ->
(forall ds v a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->
evaluate(rollback_child_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall ds v a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->
evaluate(incorporate_success_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
rollback_ready fin child ->
(forall sn mid,lreach(function_body guestFn_finish_child)fin creation_finish_prefix sn ->state_frame sn=state_frame fin ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->rollback_ready mid child) ->
(forall x args body ls rt,lreach(function_body guestFn_finish_child)fin incorporate_success_call x ->
QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->
owned_merge_log(set_locals ls(dec_clock x))parent(incorp_watch parent prev) /\repayment_union_sites x(incorp_watch parent prev)) ->
ProofBatch0063.Qmg.preserves_lexical_phrase(function_body guestFn_finish_child)fin(fun z=>watch_kept fin z parent prev)creation_rest.
Proof.
intros M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge ReadyFin ReadyC IncCB.
apply(suffix_watch6 fin child rec parent prev rd cp hp ew base sp cap fp M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge ReadyFin ReadyC IncCB).
intros site f args(Allow & NH & NR & NE)NP NM NRd NRb NI Here.
exfalso;unfold suffix_allow,finish_allow in Allow.
apply andb_true_iff in Allow as(Allow & Nc);apply andb_true_iff in Allow as(Allow & Ns).
apply existsb_exists in Allow as(g & In & Eq);apply bool_decide_spec in Eq;subst g.
cbn in In;repeat destruct In as[<-|In];try contradiction;
first[apply NH;vm_compute;reflexivity|apply NR;vm_compute;reflexivity|vm_compute in Ns;discriminate Ns|vm_compute in Nc;discriminate Nc].
Qed.
End Q7J.

Module QcxP.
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
Import QT QN QU Qlk Qng QQ QBk QyT Qa0 Qa1 Qm1 Qmh QgB.
Import asm.
Import panLang.
Open Scope N_scope.

Import QD6 Qli Qhx QtE QqZ Qrz Qvi QbV.

Import QvQ QcG QrL QrO QgF QaF QaO QdG.
Import QaT Qat Qfn Qaj QaC.
Import QaI Qa6.
Import Qhz.
Local Opaque evaluate.
Import Qmy.


Import QhG.

Import QY QZ QgP Qax QgO QgS QaM QfG.
Import alignment.
Local Opaque guest_table.

Import Qaq.

Import QcY.
Import QlY Qcn.
Import QwC QjA Ql7 QlA Qbo QbH Qne QJ Qau.
Import Qc2 Qnu.
Import QUX Qag.
Lemma decl_return_reached_frame {F} root(start:state 64 F) key sh e q (s t:state 64 F) ret:
reached root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some(panSem.Return ret),t) ->
exists x u,eval s e=Some x /\reached root start q(set_var key x s) /\evaluate(q,set_var key x s)=(Some(panSem.Return ret),u) /\memory_globals t=memory_globals u.
Proof.
intros At Run;destruct(decl_return_reached_mem _ _ _ _ _ _ _ _ _ At Run) as(x & u & X & Visit & B & M).
destruct(returned_decl _ _ _ _ _ _ _ Run) as(y & v & Y & Body & ->);rewrite X in Y;injection Y as <-;rewrite B in Body;injection Body as <-;exists x,u;auto.
Qed.
Theorem creation_dispatch_cut {F} (s t:state 64 F) child rec parent previous msg ret :
code s=guest_table ->FLOOKUP (globals s) (strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP (globals s) (strlit "ev")=Some(ValWord child) ->
frame_link s rec parent previous (n2w 2) msg ->
(forall en mid,reached finish_body s creation_finish_prefix en ->memory en=memory s ->globals en=globals s ->has_word en(strlit "kind")(n2w 2) ->has_word en(strlit "child")child ->evaluate(creation_finish_prefix,en)=(None,mid) ->gas_cell mid rec 8=panSem.Word previous) ->
evaluate(function_body guestFn_finish_child,s)=(Some(panSem.Return ret),t) ->
exists en mid u last,reached finish_body s creation_finish_prefix en /\ memory en=memory s /\globals en=globals s /\
has_word en(strlit "kind")(n2w 2) /\has_word en(strlit "child")child /\
evaluate(creation_finish_prefix,en)=(None,mid) /\reached finish_body s finish_dispatch u /\
FLOOKUP (globals u) (strlit "ev")=Some(ValWord parent) /\FLOOKUP (globals u) (strlit "cur_cont")=Some(ValWord previous) /\
has_word u (strlit "child") child /\ has_word u (strlit "kind")(n2w 2) /\memory u=memory mid /\
evaluate(finish_dispatch,u)=(Some(panSem.Return ret),last) /\ memory_globals last=memory_globals t /\code u=code s /\memaddrs u=memaddrs s /\
FLOOKUP(globals u)(strlit "evm_empty")=FLOOKUP(globals mid)(strlit "evm_empty").
Proof.
intros Code Rec Child (Parent & Prev & Kind & Msg) Space E.
pose proof(reached_root finish_body s) as Path.
destruct (decl_return_reached_frame _ _ _ _ _ _ _ _ _ Path E) as (r & z & R & Step & Body & M0);clear Path;rename Step into Path;change (FLOOKUP (globals s) (strlit "cur_cont")=Some r) in R;rewrite Rec in R;injection R as <-.
destruct (decl_return_reached_frame _ _ _ _ _ _ _ _ _ Path Body) as (c & z' & C & Step & Body' & M1);clear Path;rename Step into Path;change (FLOOKUP (globals s) (strlit "ev")=Some c) in C;rewrite Child in C;injection C as <-.
assert (P0:gas_cell s rec 0=panSem.Word parent) by (unfold gas_cell;rewrite (proj1 WORD_ADD_0);exact Parent).
Ltac restore_binding rec E i cell site :=
let val:=fresh "value" in let z:=fresh "result_state" in let V:=fresh "read" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct (decl_return_reached_frame _ _ _ _ _ _ _ _ _ site E) as (val & z & V & Step & T & Mem);clear site;rename Step into site;
lazymatch type of V with eval ?st _=Some _=>
let H:=fresh "record" in assert (H:has_word st (strlit "rec") rec) by
(unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);
pose proof (record_value st rec i _ val H cell V) as Eq;subst val;clear H V
end;clear E;rename T into E.
restore_binding rec Body' 0 P0 Path. restore_binding rec Body' 16 Kind Path. restore_binding rec Body' 40 Msg Path.
destruct (decl_return_reached_frame _ _ _ _ _ _ _ _ _ Path Body') as (refund & rz & ReadRefund & Step & RefundBody & RM);clear Path;rename Step into Path.
assert (Refund:forall flag,gas_cell s rec 64=panSem.Word flag -> refund=ValWord flag).
{ intros flag W;lazymatch type of ReadRefund with eval ?st _=Some _=>
apply (record_value st rec 64 flag refund);[unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact W|exact ReadRefund] end. }
clear Body';rename RefundBody into Body'.
do 5 (let val:=fresh "field" in let z:=fresh "last" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct (decl_return_reached_frame _ _ _ _ _ _ _ _ _ Path Body') as (val & z & _ & Step & T & Mem);clear Path;rename Step into Path;clear Body';rename T into Body').
lazymatch type of Body' with evaluate(_,?st)=_=>set (entry:=st) in Body' end.
assert (Words:has_word entry (strlit "rec") rec /\ has_word entry (strlit "child") child /\
has_word entry (strlit "kind") (n2w 2) /\ has_word entry (strlit "msg") msg /\ has_word entry (strlit "parent") parent)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct Words as (Re & Ch & K & M & P).
lazymatch type of Body' with evaluate(Seq ?q ?rest,_) = _ =>
change q with creation_finish_prefix in Body';
destruct(seq_return_after creation_finish_prefix rest entry _ _ (no_body_return_sound _ creation_prefix_returns) Body') as (mid & Pre & After);
pose proof(reached_child _ _ _ _ _ _ Path (seq_right_run _ _ _ _ Pre)) as Visit end.
assert(Site:reached finish_body s creation_finish_prefix entry) by(exact(reached_child _ _ _ _ _ _ Path (seq_left_run _ _ _))).
assert(Rm:has_word mid(strlit "rec")rec) by(unfold has_word;rewrite(frame_slot_sound (strlit "rec") creation_finish_prefix eq_refl _ _ _ Pre I);exact Re).
assert(Pm:has_word mid(strlit "parent")parent) by(unfold has_word;rewrite(frame_slot_sound (strlit "parent") creation_finish_prefix eq_refl _ _ _ Pre I);exact P).
assert(Cm:has_word mid(strlit "child")child) by(unfold has_word;rewrite(frame_slot_sound (strlit "child") creation_finish_prefix eq_refl _ _ _ Pre I);exact Ch).
assert(Km:has_word mid(strlit "kind")(n2w 2)) by(unfold has_word;rewrite(frame_slot_sound (strlit "kind") creation_finish_prefix eq_refl _ _ _ Pre I);exact K).
assert(Mid:gas_cell mid rec 8=panSem.Word previous).
{ exact(Space entry mid Site eq_refl eq_refl K Ch Pre). }
pose proof(evaluate_code_invariant _ _ _ _ Pre) as Cod;change(code mid=code s) in Cod.
pose proof(proj1(evaluate_invariants _ _ _ _ Pre)) as Dom;change(memaddrs mid=memaddrs s) in Dom.
lazymatch type of After with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_return_after q rest mid _ _ (no_body_return_sound q eq_refl) After) as (u & SetEv & Next);pose proof(reached_child _ _ _ _ _ _ Visit (seq_right_run _ _ _ _ SetEv)) as V1 end.
rewrite evaluate_eqn in SetEv;cbn [evaluate_body eval] in SetEv;rewrite Pm in SetEv;destruct(is_valid_value _ _ _ _) in SetEv;[injection SetEv as <-|discriminate SetEv].
lazymatch type of Next with evaluate(Seq ?q ?rest,?ps)=_=>destruct(seq_return_after q rest ps _ _ (no_body_return_sound q eq_refl) Next) as (d & SetRec & Dispatch);
pose proof(reached_child _ _ _ _ _ _ V1 (seq_right_run _ _ _ _ SetRec)) as V2 end.
rewrite evaluate_eqn in SetRec;cbn [evaluate_body] in SetRec.
lazymatch type of SetRec with context[eval ?st ?e]=>destruct(eval st e) as [v|] eqn:Read in SetRec end;[|discriminate SetRec].
pose proof(record_value _ rec 8 previous v Rm Mid Read) as ->.
destruct(is_valid_value _ _ _ _) in SetRec;[injection SetRec as <-|discriminate SetRec].
lazymatch type of Dispatch with evaluate(_,?ds)=(_,?z)=>exists entry,mid,ds,z end.
cbn [set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity;try congruence.
Qed.
End QcxP.

Module Q7Z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import QbP QaK QJ Qaf QN QT QIq Qqo Qaq QZ Qb5 QQ ProtectedGlobal Qah QeK QeM QdO Qbp Qag QgQ QdK QeT Qg9 Qqy Qkx QK7 QcM Qcn Qa9 Qan Qaa Qbt QbH QkK Qa4 QY Qru.
Import panSem.
Import Qg9 Qla Qcj.
Import Qel QIS QZW QeY QG.
Import Qmg Qvk Qbg.
Import Qr1 QLS QKe QBt QGD QJm QPA Qbt QbC Qa4 QaK QbL QU QN QT Qaf Qab QQ Qlj QeP QaE QiL QY QaU ProtectedGlobal QIq Qqo Qan Qaw Qas Qb5 Qf2 Qkx QkK QbS Qbp Qad Qae QaD Qac Qaq.
Import QJQ Q3J Q2N QG5 QaG Qft QPI QXb QbE Q2n Q3K Q3L Qvg QIw Qaj.
Import Qci QaL Qag Q3X QeK Qay Qah QcM Qdb QjL QdO QRL QJ.
Import Qa9 QXs Qaa Q1f QlY QjA QaM QXr Qui.
Import lemmas.
Import QT QN QU QbO Qc7 QhE Qaq QaK QhP Qec QaS Qbf QJ Qac.
Import Qaw Qcm Qbk QQ ProtectedGlobal Qad Qaa.
Import QeP Qfd.
Import Qiw QiD Qej QY QZ.
Import Qf2 Qea Qel Qbt Qan Qbg Qa7 Qab Qaf.
Import QdV Qee QbL QaU Qjf QaO QaF QbC.
Import Qii QdN.
Import QpR Qg0 Qim QiR QiH Qb5 QaW Qhp Qir Qmu Qd6 QpN RunInvCont QmA QpW Qic Qpa.
Import SiteEm QnW Qot QiC Qiy QiJ QjU Qay QcM QoR PlacedSites Qm5 QlP HandlerFam3 Qnf QoF Qah QnR CoreSites2 Qon QoM Qkx Qm7 QlM QiG Qox Qov QeK Qa4 Qae Qax Qat QbP Qcj Qbq Qa9 QoV Ql1 Qlc Qoe Qaj QhI QeB QhH Qbp QoK QoI Qf3 Qoh Qao Qag QnF QgS Qe5 QnV QoN Qc0 QbA Qjk Qa6 QdR QkJ Qls QjR Qpn Qoy QeF QdD Qa1 QaG Qmp Qo5 Qjv QhC Qa8 QoX Qoz QoQ Qkj CoreSites3 QaT QaA Qnc Qbo Qdv QbH Qom.
Import alignment.
Import alist.
Import QG QT QN QQ QbL QY Qeq Qc7 QoP QaK Qco QaS QJ Qaf QhT QbM QdL QaF QaO QbB Qca QbA Qlu QBb Qac QaA Qau Qao QU.
Import Qaw.
Import Qk4 QaU Qhp Qea Qaq QZ Qmk Qc5 Qbf QiO QaB QDJ Qag QbO QdV.
Import QC8 Qg1 Qrk Qmt Qaa QjL Qu4 Qa0 QpT Qec QF8 QDI QsI Qaj.
Import QZV Qok Qah.
Import Qem QaT Qc2 Qa4 QAS QKb.
Import QdB Qhi QaQ Qbk Qad Qae QaY.
Import QbS Q21 QZe QRL QJm Qb5 QbH Qf2 Qkx QkK QdO QGD QW4 Q1U QIq Qqo Qab Qan Qbt QbC QqV Qbg.

Import QIw Q25 Q4i QZK QZq Qvg QeM.
Import extra.
Import Q26 QZY.
Import Q1I Qkx Qi0 QGD Qmg.
Import QK7 Qnl QlM Qfg.

Import Q4j QKB QHC QJm Qru QHP.


Import QI6 QMC Qa9 QxB QdR QzM Qdv QlY QjA Qnz QsD Qnu QtP Qwf QY Qmy Qaq QaK Qan QdN QdV QQ Qcu QbL Qad QN QT QJ Ql7 QU Qab Qaa Qci QbE QgK Qac Qag QcM Qah Qau QkK QnR.
Import Ql0 Qcc QbV.
Import QLq QTZ Qy8 QnW.
Import Qg9 Qyb Qjr QhL Qay QgU Qcg QaN QA6 Qbh QbH.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcm Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeP Qjf Qee QbL.
Import Qfd QaF QaO Qaj QeB Qim Qa4 Qiw QiD Qej.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdV Qir QbC Qag Qii QiR QdN Qhp Qbp Qm5 Qnf PlacedSites.
Import QpR QnR Qox Qg0 Qmu Qd6 Qa6 Qc0 QbA QpN RunInvCont Qov.
Import QeK QmA SiteEm QoI QoK QoN QpW Qic Qf3.
Import Qoh Qpa Qkj QnW QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoF CoreSites2 Qon QoM Qkx Qm7 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qoe QhI QnF QgS QnV QdR QkJ Qls QjR.
Import Qpn Qoy QeF QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qta Qtf Qla QxO Qu6 Qbz Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgg QAO QwS QAq QAD Qr6 QcU QAG QA5 QsR.
Import QrF Qs1 Qe8 Qcr Quy Qgt Qf9 QbF Qh2 QwW.
Import QvR Qwe Qwr Qsh Qp2 Qba QqL Qp9 Qd9 Qap.
Import QaV Qak QaP QbX Qbb QpH Qbc Qob Qpg QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtr Qkk Qcb Qwg Qdx.
Import Qxu Qai Qnq Qh8 QfE QcL QeG Qxb QjK QbN.
Import QwE QeT Qes Qbm QgH QaH Qf1 Qq5 Qqv Qwn Qch QjE.
Import QAs Qx9 QAx Qne Qau Qpi QsM Qwc Qhe Qw2.
Import QxM QzW Qbn Qda Qdj QhS Qcs Qn7 QlF QaM QcY QlO.
Import QkI Qhb Qca QnT Qfg Qcn QtB QqR Qr7 QpQ Qr9.
Import QwN Qj8 QnX QnS QuU QxG QwO QxT Qg8 Qw1 QdT QqD.
Import Quu QvS QxH Qy0 Qo4 Qzs LowCells Qzz QzA Qy1 Qy6 Qi7.
Import QbE QyG QzP QyH Qh1 QuD QAp Qav QcI.
Import QdX QAW QAP QzX QAo QmE Qk7 QyM QA4 QA3 QcC.
Import Qd2 Qbd QbJ QbT Qas Qaz Qik Qbx Qeu Qky QaY Qfx.
Import QzR QxU Qb6 Qqx Qdu QfF Qcd Qbr Qbv Qoj Qn5 QtI.
Import QvB Qn6 Qmw QwG Qx1 QdH QnU QnO Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdp Qv0 Qhw Qpx Qvc Qlp Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrm Qws Qar QaD QbG QAU Qfp QeA.
Import QfV QfN QaL QbY Qfa QbI Qcz Qew Qfc QaZ Qa5 QcH.
Import QdF Qbw Qdl Qdh QdP Qb9 QdA QdZ Qdc QcN QeJ.
Import QdU Qex Qfi Qc9 Qfm Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5.
Import QeV Qgc Qge Qf7 Qgf Qgn Qgl Qgm Qfr Qek Qgp Qgi.
Import Qc1 QfW QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb3 Qga Qfz QgG Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeO Qb2 Qgr Qc4 QcV QdM QeH Qet QdC Qe0.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeL Qfk Qb8 Qil Qe9.
Import QcB QcX Qe3 Qff Qia Qfy QjM QcJ QqA QbQ QAV Qk9.
Import QAt QqO.
Import Qlb.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QAT QBs QBH QBo QCv QC3.
Import QBZ QCD QvC QCF QC4 QCG QDf.
Import QkS QDr Qpl QCE QC2 QDb.
Import QnL QCs QCr QC1 Qjo QkW QiT QbV Qkq Qdy QBn.
Import QeU QkU QgP QdS Qhn QaB QjG Qiv Qig Qkn Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 Qez Qgb.
Import Qj6 QiY QlD Qkp QaI QeR QdQ QkV QaC Ql5 Qmv.
Import Qa0 Qd0 Qci Qld QjD Qjh Qer QlZ QlT Qk5 Qmj.
Import Qmi QmW Qml Qmr Qmn QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlW QjY Qmq Qny QlE Qnm QnD.
Import QnE QnH QmL QkM Qie Qit Qkr Qjl Qjs QlS Qtt QlA.
Import Qih Qsd Qsr QgY QbM Qs0 Qsl QtG Quh QuP.
Import QBy QBE QrH QBQ QlU QBG QCf QDc QlQ QhT QCK QDp.
Import Qj4 Qco QeX Qck QgN QeQ Qcy Qcv QkN QbD Qfe.
Import QgO Qlq Qm3 Qnb QhX QcD Qk0 Qjb QeZ QoL Qn3 Qu1.
Import QmX QmV Qns Qhk Qrj QrJ QpL QdK Qem Qqd Qpd.
Import QDK QDF.
Import QCX Qtq Qs9 QDg QDq Qlv QCj QBI Qmh QDh QmS.
Import QhN Qlx Qsp Qux QlG.
Import QDL Qlt.
Import Parameters SourceSemantics.
Import option.
Import QCL QoW QCd Qdb QBg QA1 QAu Qzp Qtu QAL Qo7 Qly.
Import Qbs Qyz QuR Qut QA0 Qcc QsE QCJ Qjt Qli QtQ Qq1.
Import Qvu Qzm QCp QCS QsF Qsv.
Import QrQ Qx5 QCI QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfZ Qjc Qgd QjC Qj9 Qka QhF Qe7 Qcf.
Import QcE QcS Qib Qfq QhO Qg3 QeN Qkb Qg2 QjQ Qkg Qeb.
Import Qgh QiK QjN Qkh Qki QjS Qei Qe4 QcQ.
Import Qdt QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qll QmO QkP Qj1 Qrb QjB Qqh Qi8 Qod QiS.
Import Qt7 Qpq Qww QwK QwL QwQ Qwq Qwl QDP.
Import Qno QqQ Qc1.
Import QsP QrZ Qrv QpC.
Import Qy7 QDX.
Import QDG Qnd Ql4 QnQ Qjg QDs LinRel Qxi Qvs QwT Qx2 LinDom.
Import Qyp Qzk QDi.
Import QD8 Quv Qr5 QBh Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qwz QyW QzZ QAI QjT QqF QxV.
Import QeM Qm9 QrI Qu5 QCw QBC RmdEffect ShaEffect.
Import QD9.
Import QDY QCB Qlt Qno QqQ Qc1 Qpl.
Import Qvb Qyk Qx7 Qma QCu QDx QmK Qv8 Qp3 QyQ Qoo.
Import Qpv QyB Qyw QC5 QA2 QCU Qyg QDy QCT QDz QyR.
Import QDS QBP Qqy QAB QDR QtV QDE QDa QEa.
Import Qn8 Qui QD3 QEb QCM QEl Qyd QEp QpS QEc.
Import QoW Qg9 Qla QjR Qcj Qa9 Qdv Qo4.
Import QcE QlB Qn0 Qji QjP QcS Qad QaD Qi1 Qgy Qdw Qdt QY.
Import Qdg Qmx QaW Qay Qbo QcM.
Import Classical.

Import Quw Qha QcP QlQ Qjg.

Import QbU QlG Qap.
Import QnM.
Import QxN QEd Qa3.
Import QBi QAe Qvo Qc6 Qbh QBJ Qa7 Qbv QaE.
Import QBR Qwj Qzx QDj Qzn Qvq Qf8 Qph Qog Qt6 Qqf.
Import QsQ Qxe QxW Qsc QpS Qdb Qlr Qas QgW.
Import QFG QBc QFb QzJ QcR QCi QB8 QCq Qht QAN Qri.
Import QxI.
Import Qar Qaw Qbl QbT Qbd Qbi.
Import QaQ QbK Qb0.
Import QEh.
Import QCh Qbx QiS QaH.
Import Qhq QyA QAH Qxh QfL Qbb QuG QFc QqG Qwt.
Import QE8.
Import Qs3 QzF QsA Qj3 Qam.
Import QF0 QyI.
Import QGC.
Import Qa2 QaD Qd1 Qh3.
Import Qyh.
Import QC6 QxA QzS QlK.


Import QEY QGu Qbe.
Import QGO.
Import QG4 QDT QBW.
Import QAC Qtd QzY.
Import QF5 QHk.
Import QzL QGL Qjq.
Import QFf Qfw QlH.
Import QGM QHl QBA Qos.
Import QGT QiX Qlw Qh4.
Import QH9 QHo QHb QG8 QoH.
Import Qdl QaJ Qb9 QaR Qpq.
Import QId QvM QCN Qoa Qdi.
Import QIv Qv2 Qw7 Qwp QIB QkW QuH QFN QiL.
Import Qr1 QLS QZo QKL QKe Qbt.
Import QdO QeY Qel QIS QbC.
Import Qn8 Qbk Qad.
Import Qf2 QAM Qwm QiD.
Import QWC.
Import Qiw Qg0 QdV QBt.
Import Qej.
Import Qb5 Qc7 QhE QhP Qec QaS QaU Qbf Qac.


Import Qfj Qi4.
Import QgT Q2j Qo3 Qji QG1 QpA.
Import QZ5 Qgy QEI Q54 Qug QtP Qpy.
Import Q4S Qci.
Import QxB.
Import Q27.
Import QNH Q5Q Q5e Qjw Qpz.
Import SiteEm QnW Qot QiC QoR PlacedSites Qm5 HandlerFam3 Qnf QoF QnR CoreSites2 Qon QoM Qkx QiG Qox Qov QeK Qa4 Qae Qbq QoV Ql1 Qlc Qoe QhI QeB QhH Qbp QoK QoI Qf3 Qoh QnF Qe5 QnV QoN QdR QkJ Qls QjR Qpn Qoy QeF QdD Qmp Qo5 Qjv QhC Qa8 QoX Qoz QoQ Qkj CoreSites3 QaA Qnc Qdv Qom QkK Qta Qtf Qla Qg9 QsC QvC QmS QiV.
Import Qq3 Qyf QoW Qvs QwT Qx2 LinDom LinRel Qxi Qes Qtu Qyv.
Import Q5D Quv.
Import QI6 QJQ QqX QaK QbA Q6V Qab QbE Qc0 QsD.
Import QaG.
Import QRe QDD Qct.
Import Q6C Q8m Q7G Q7H.
Import Q6B Q7X Q7I QKG QHP Qy8 QTZ.
Import Q5T Q7Y QAl Qnz.
Import QbP Q4A Q4B QtM QKt.
Import Q8n QHC Q5C.
Import QhS QbO.
Import Qn7.
Import QlF.
Import QlO QaW QkI Qca QnT Qfg Qah.
Import QtB QqR Qr7.
Import Qaa QpQ Qjk QcM QlP QlM Qm7 Qr9 QwN Qd6 Qj8 QnX Qcx QnS Qay QuU QxG QwO QxT Qg8 Qw1 QdT QqD Qdj Qcj ProtectedGlobal Quu.
Import QnL QjU Qiy QiJ.
Import Qaf.
Import QpL.

Import QbR.
Import QcX.
Import QDA QcB.
Import QDv QG.
Import QlS Qru QEr.
Import QjK Qan.
Import QiQ Qbn QEj QaB.
Import Qda QEM Qao.
Import QrH Qhb QbS.
Import QyZ QGI QbL.


Import Qcs.
Import QT QN QU Qlk Qng QQ QBk QyT Qa0 Qa1 Qm1 Qmh QgB.
Import QD6 Qli Qhx QtE QqZ Qrz Qvi QbV.
Import QvQ QcG QrL QrO QgF QaF QaO QdG.
Import QaT Qat Qfn Qaj QaC.
Import QaI Qa6.
Import Qhz.
Import Qmy.

Import QhG.
Import QY QZ QgP Qax QgO QgS QaM QfG.
Import Qaq.
Import QcY.
Import QlY Qcn.
Import QwC Ql7 QlA Qbo QbH Qne QJ Qau.
Import Qc2 Qnu.
Import QUX Qag.

Import Q7J QvS QjA QcxP QAc Qa9.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma decl_exit_frame {F} name sh e p (s t last:state 64 F) value:
evaluate(Dec name sh e p,s)=(Some(panSem.Return value),t) ->
memory last=memory t /\clock last=clock t /\globals last=globals t ->
exists v u,eval s e=Some v /\sh=shape_of v /\evaluate(p,set_var name v s)=(Some(panSem.Return value),u) /\
(memory last=memory u /\clock last=clock u /\globals last=globals u).
Proof.
intros E H;destruct(returned_decl_shape _ _ _ _ _ _ _ E)as(v & u & Ev & Sh & Run & ->).
exists v,u;exact(conj Ev(conj Sh(conj Run H))).
Qed.

Ltac peel_decl P E Out:=
let v:=fresh "v" in let u:=fresh "u" in let Ev:=fresh "Ev" in let Sh:=fresh "Sh" in let E2:=fresh "E" in
let Out2:=fresh "Out" in
destruct(decl_exit_frame _ _ _ _ _ _ _ _ E Out)as(v & u & Ev & Sh & E2 & Out2);
clear Out;rename Out2 into Out;
let P2:=fresh "P" in pose proof(lrs _ _ _ _ _ _ P(l_dec _ _ _ _ _ _ Ev Sh))as P2;clear P E;rename P2 into P;rename E2 into E.

 
Lemma finish_completed_split {F}(fin t:state 64 F) rv:
evaluate(function_body guestFn_finish_child,fin)=(Some(panSem.Return rv),t) ->
exists sn mid u,lreach(function_body guestFn_finish_child)fin creation_finish_prefix sn /\memory sn=memory fin /\globals sn=globals fin /\
state_frame sn=state_frame fin /\FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") /\
evaluate(creation_finish_prefix,sn)=(None,mid) /\lreach(function_body guestFn_finish_child)fin creation_rest mid /\
evaluate(creation_rest,mid)=(Some(panSem.Return rv),u) /\memory t=memory u /\clock t=clock u /\globals t=globals u.
Proof.
intros E.
pose proof(Qa9.lr0(function_body guestFn_finish_child)fin)as P.
unfold function_body in E;cbn[guestFn_finish_child body]in E.
match type of E with evaluate(?bd,_)=_=>change(lreach(function_body guestFn_finish_child)fin bd fin)in P end.
assert(Exit:memory t=memory t /\clock t=clock t /\globals t=globals t)by exact(conj eq_refl(conj eq_refl eq_refl)).
do 11 peel_decl P E Exit.
destruct Exit as(MExit & CExit & GExit).
lazymatch type of E with evaluate(Seq ?q ?r,?st)=_ =>change q with creation_finish_prefix in E,P;change r with creation_rest in E,P end.
destruct(seq_return_after creation_finish_prefix creation_rest _ _ _(no_body_return_sound _ creation_prefix_returns)E)as(mid & Pre & After).
lazymatch type of Pre with evaluate(_,?st)=_ =>exists st,mid end.
eexists;split;[exact(lrs _ _ _ _ _ _ P(l_seql _ _ _))|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[|split;[exact Pre|split;[exact(lrs _ _ _ _ _ _ P(l_seqr _ _ _ _ Pre))|split;[exact After|split;[exact MExit|split;[exact CExit|exact GExit]]]]]]]]]].
cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals fin)(strlit "ev"));
change(FLOOKUP(globals fin)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
Qed.
End Q7Z.

Module Qaaa.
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
Import QT QN Qaa QJ QQA Qjg.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qm2.
Import Qp8 Qjw QjA QxK.
Import Qaf Q9t QsD.
Definition avoids_reached {F} root(start:state 64 F)(p:prog 64):=forall s,reached root start p s ->
forall t exn,evaluate(p,s)<>(Some(Exception(strlit "EvmErr")exn),t).
Lemma reached_avoids_global {F} root(start:state 64 F) p:code start=guest_table ->@avoids_evm_error F p ->avoids_reached root start p.
Proof. intros Code Safe s At t x;exact(Safe s t x (path_code _ _ Code _ _ At)). Qed.
Lemma reached_avoids_seq {F} root(start:state 64 F)p q:avoids_reached root start p ->avoids_reached root start q ->avoids_reached root start(Seq p q).
Proof.
intros A B s At t x E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s)) as[[o|]u] eqn:Run.
- injection E as -> ->;exact(A s (reached_child _ _ _ _ _ _ At (seq_left_run _ _ _)) _ _ Run).
- exact(B u (reached_child _ _ _ _ _ _ At (seq_right_run _ _ _ _ Run)) _ _ E).
Qed.
Lemma reached_avoids_branch {F} root(start:state 64 F)g p q:avoids_reached root start p ->avoids_reached root start q ->avoids_reached root start(If g p q).
Proof.
intros A B s At t x E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s g) as[[[w]| | ]|] eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ At (branch_run _ _ _ _ _ G)) as Site.
destruct(negb _) eqn:T in E;rewrite T in Site;[exact(A _ Site _ _ E)|exact(B _ Site _ _ E)].
Qed.
Lemma reached_avoids_decl {F} root(start:state 64 F) key sh exp p:avoids_reached root start p ->avoids_reached root start(Dec key sh exp p).
Proof. intros H s At t x E;destruct(decl_raised_site _ _ _ _ _ _ _ _ _ At E) as(v & u & _ & Site & B);exact(H _ Site _ _ B). Qed.
Lemma reached_avoids_bind {F} root(start:state 64 F) name key sh args q:
code start=guest_table ->@callee_avoids F name ->avoids_reached root start q ->avoids_reached root start(DecCall key sh name args q).
Proof.
intros Code Fn H s At t x E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as[vs|] eqn:A;[|discriminate E];destruct(lookup_code _ _ _) as[[b[ls rt]]|] eqn:L;[|discriminate E].
destruct(clock s=?0) eqn:Tick;[discriminate E|];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call s name args b ls rt) by(exists vs;split;[exact A|split;[exact L|apply N.eqb_neq;exact Tick]]).
destruct(evaluate(b,set_locals ls(dec_clock s))) as[[r|]z] eqn:B;[destruct r as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(_ && _)%bool eqn:Sh in E;[|discriminate E];apply andb_true_iff in Sh as[S R];apply bool_decide_spec in S,R.
destruct(evaluate(q,_)) as[o u] eqn:Q in E;injection E as -> _.
exact(H _ (reached_child _ _ _ _ _ _ At (continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S R)) _ _ Q).
- injection E as -> -> _;pose proof(path_code _ _ Code _ _ At) as C;rewrite C in L;exact(Fn _ _ _ _ L (set_locals ls(dec_clock s)) _ _ C B).
Qed.
End Qaaa.

Module QUJ.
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
Import QT QN Qaa QJ QQA Qjg.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qm2.
Import Qp8 Qjw QxK.
Import Qaf Q9t QsD.
Import Qaaa QJt QRu Qc2 QQ Qaq Qq2 QiW Qdm Qbs Qa1 QbD QaM Qaj QaC Qng QY QtP QjA.
Definition finish_push_arguments:list(exp 64):=[message_flag_argument 0;message_flag_argument 1;Var Local(strlit "av")].
Definition finish_push_room {F}(s:state 64 F):=forall arg u,List.In arg finish_push_arguments ->
reached finish_body s (discard "stack_push"[arg])u ->
exists ev,FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\frame_record ev /\stack_in_bounds u ev /\cell_nat u ev 16<1024.
Theorem finish_with_room_cannot_throw {F}(s t:state 64 F) exn:
mapped s ->finish_push_room s ->evaluate(finish_body,s)<>(Some(Exception(strlit "EvmErr")exn),t).
Proof.
intros M Room;assert(C:code s=guest_table) by exact(proj1 M).
assert(Push:forall arg,List.In arg finish_push_arguments ->avoids_reached finish_body s (discard "stack_push"[arg])).
{ intros arg I u At last err E;destruct(Room arg u I At) as(ev & Ev & Geo & Bound & Free).
assert(Mu:mapped u) by(split;[exact(path_code _ _ C _ _ At)|rewrite(reached_domain _ _ _ _ At);exact(proj2 M)]).
destruct(discarded_push_throws u last _ ev err Mu Geo Ev Bound E) as(Full & _);lia. }
enough(All:avoids_reached finish_body s finish_body) by exact(All s (reached_root _ _) t exn).
unfold finish_body at 2;cbn [function_body guestFn_finish_child body].
Ltac finish_safe F C Push := first[
solve[apply reached_avoids_global;[exact C|apply creation_prefix_avoids_evm]]
|solve[apply Push;cbv [finish_push_arguments List.In message_flag_argument];tauto]
|apply reached_avoids_decl;finish_safe F C Push
|apply reached_avoids_seq;[finish_safe F C Push|finish_safe F C Push]
|apply reached_avoids_branch;[finish_safe F C Push|finish_safe F C Push]
|apply reached_avoids_bind;[exact C|apply(@evm_safe_callee_sound F 16);vm_compute;reflexivity|finish_safe F C Push]
|apply reached_avoids_global;[exact C|apply(evm_error_free_sound _ (@evm_safe_callee_sound F 16));vm_compute;reflexivity]].
finish_safe F C Push.
Qed.
End QUJ.

Module Qvz.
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
Import QpL.
Import QaM.
Import QbR.
Import asm.
Import Ql7 QcX.
Import QDA QcB.
Import QDv QG.
Import QlS Qru QEr.
Import QjK Qan QlA.
Import QiQ Qbn QEj QaB QY.
Import Qda Qaq QEM Qao.
Import QrH Qhb Qag QbS.
Import list.
Import QQ QyZ QGI QbL.

Import QlY QcY Qbo QbH Qne.
Import Qxm.
Import Qj4 QKI QjA QwC.
Import Q9O Qa4 Qsg QbS.
Import Qbf QbM Qau QY Qe6 Qac Qaj Qc2 QaB QbQ Qee Qg1 QmT QiO Qfs QiW Qec QJ QN QG Qmk Qug Qc5 QaF QaO QT Qaf.
Import Qmt.
Import QF8 Qa0 QaZ Qqq QGK Qu4 QpT QjL QC8.


 
Lemma clean_finish_route {F}(s mid ep last:state 64 F):
evaluate(frame_step_select,before_selection s)=(None,mid) ->has_word mid(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,mid)=(None,last) ->~has_word last(strlit "go")(n2w 0) ->
evaluate(Qg1.epilogue_call,mid)=(None,ep) ->
follows_route finish_edges frame_iteration s finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep).
Proof.
intros Sel Dn E Again Epi.
assert(On:eval mid finish_condition=Some(ValWord(n2w 1))) by(cbn [finish_condition frame_finish_select frame_iteration function_body guestFn_run_frames body eval];rewrite Dn;reflexivity).
pose proof(branch_run finish_condition finish_when_done panLang.Skip mid _ On) as Arm1.
change(evaluate(If finish_condition finish_when_done panLang.Skip,mid)=(None,last)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite On in E;change(evaluate(finish_when_done,mid)=(None,last)) in E.
rewrite choose_child_shape in E;destruct(seq_done _ _ _ _ E) as (z & Sk & Work);pose proof Sk as S0;rewrite evaluate_eqn in S0;injection S0 as <-.
destruct(seq_done _ _ _ _ Work) as(ep' & Epi' & Do).
assert(Eq:ep'=ep) by(change(evaluate(Qg1.epilogue_call,mid)=(None,ep')) in Epi';congruence);subst ep'.
assert(K:exists w,eval ep kind_test=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=false).
{ change(evaluate(If kind_test root_finish child_arm,ep)=(None,last)) in Do.
rewrite evaluate_eqn in Do;cbn[evaluate_body] in Do.
destruct(eval ep kind_test) as [[[w]| | ]|] eqn:G;try discriminate Do.
exists w;split;[reflexivity|].
destruct(negb(bool_decide(w=n2w 0))) eqn:B;[exfalso;apply Again;exact(root_finish_clears_go _ _ Do)|reflexivity]. }
destruct K as(w & G & B).
pose proof(branch_run kind_test root_finish child_arm ep w G) as Arm;rewrite B in Arm.
cbn[follows_route finish_edges].
exists(Seq frame_step_select frame_finish_select),(before_selection s);split;[reflexivity|split;[apply dec_run with (val:=ValWord(n2w 0));reflexivity|]].
exists frame_finish_select,mid;split;[reflexivity|split;[apply seq_right_run;exact Sel|]].
exists finish_when_done,mid;split;[reflexivity|split;[exact Arm1|]].
exists(Seq Qg1.epilogue_call choose_child),mid;split;[reflexivity|split;[apply seq_right_run;rewrite evaluate_eqn;reflexivity|]].
exists choose_child,ep;split;[reflexivity|split;[apply seq_right_run;exact Epi|]].
exists child_arm,ep;split;[reflexivity|split;[exact Arm|]].
exists child_invoke,(set_var(strlit "err2")(ValWord(n2w 0))ep);split;[reflexivity|split;[apply dec_run;reflexivity|]].
split;reflexivity.
Qed.

 
Lemma normal_finish_invocation_timed {F} root (start s t:state 64 F):code s=guest_table ->reached root start child_invoke s ->evaluate(child_invoke,s)=(None,t) ->
exists en,reached root start finish_body en /\child_run child_invoke s finish_body en /\state_frame en=state_frame s /\
((exists rv z,evaluate(finish_body,en)=(Some(panSem.Return rv),z) /\state_frame t=state_frame z /\clock t=clock z) \/
(exists exn z,evaluate(finish_body,en)=(Some(Exception(strlit "EvmErr")exn),z) /\caught_finish_path root start z t exn /\clock t<=clock z)).
Proof.
intros C At E;rewrite evaluate_eqn in E;cbn [child_invoke evaluate_body extra.OPT_MMAP] in E.
destruct(lookup_code _ _ _) as [[b [ls rt]]|] eqn:L in E;[|discriminate E].
destruct(clock s=?0) eqn:Tick in E;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C finish_decl L) as ->.
assert(Enter:QJ.entry_call s(strlit "finish_child")[]finish_body ls rt) by(exists [];auto).
set(en:=set_locals ls(dec_clock s)) in *;exists en;split;[eapply reached_child;[exact At|eapply called_run;exact Enter]|split;[eapply called_run;exact Enter|split;[reflexivity|]]].
destruct(evaluate(finish_body,en)) as [[res|] u] eqn:R in E;[destruct res as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(negb _) in E;[discriminate E|injection E as <-];left;exists v,u;split;[exact R|split;reflexivity].
- destruct(bool_decide _) eqn:Tag in E;[apply bool_decide_spec in Tag;subst tag|discriminate E].
destruct(FLOOKUP(eshapes s)(strlit "EvmErr")) as[sh|] eqn:Sh in E;[|discriminate E].
destruct(_ && _)%bool eqn:Valid in E;[|discriminate E].
apply Bool.andb_true_iff in Valid as[V S];apply bool_decide_spec in V.
right;exists exn,u;split;[exact R|].
set(h:=set_var(strlit "err2")exn(set_locals(locals s)u)) in *.
split;[exists h,t|exact(evaluate_clock _ _ _ _ E)].
split;[eapply reached_child;[exact At|eapply handler_run;[exact Enter|exact R|exact Sh|exact V|exact S]]|].
split;[reflexivity|split;[unfold h;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity|auto]].
Qed.
Theorem continuing_epilogue_trace_timed {F}(s t:state 64 F) k:code s=guest_table ->evaluate(frame_iteration,s)=(None,t) ->
driver_active t ->cleanup_step s t k ->exists mid ep en,
reached frame_iteration s frame_finish_select mid /\state_frame mid=state_frame s /\evaluate(frame_step_select,before_selection s)=(None,mid) /\
evaluate(Qg1.epilogue_call,mid)=(None,ep) /\
follows_route finish_edges frame_iteration s finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep) /\
child_run finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep)finish_body en /\
reached frame_iteration s finish_body en /\state_frame en=state_frame ep /\
((exists rv z,evaluate(finish_body,en)=(Some(panSem.Return rv),z) /\state_frame t=state_frame z /\clock t=clock z) \/
(exists exn z,evaluate(finish_body,en)=(Some(Exception(strlit "EvmErr")exn),z) /\caught_finish_path frame_iteration s z t exn /\clock t<=clock z)).
Proof.
intros C Run On (mid & fin & j & Sel & Done & Frame & Finish & _ & _).
destruct(source_work_total statement_steps frame_iteration s) as(w & W).
destruct(scoped_step_work _ _ _ _ _ _ _ Run W) as(v & last & b & [= <-] & Body & BW & End & _).
destruct(normal_sequence_work _ _ _ _ _ Body BW) as(actual & jj & hh & Select & J & Fin & _).
change(evaluate(frame_step_select,before_selection s)=(None,actual)) in Select;rewrite Sel in Select;injection Select as <-.
change(evaluate(frame_finish_select,mid)=(None,last)) in Fin;rewrite Finish in Fin;injection Fin as <-.
assert(At:reached frame_iteration s frame_finish_select mid) by(eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run with (val:=ValWord(n2w 0));reflexivity]|apply seq_right_run;exact Sel]).
assert(Again:~has_word fin(strlit "go")(n2w 0)).
{ intro G;destruct On as(a & Test & Nonzero);rewrite End in Test;pose proof(leave_word s fin (strlit "done") (strlit "go") _ ltac:(discriminate) G) as Bad;
cbn [frame_guard eval] in Test;rewrite Bad in Test;injection Test as <-;contradiction. }
destruct(reached_continuing_cleanup _ _ _ _ At Done Finish Again) as(ep & u & Epi & Hit & Call & Z).
assert(Cm:code mid=guest_table) by(change(code(state_frame mid)=guest_table);rewrite Frame;exact C).
assert(Ce:code ep=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Epi) Cm)).
destruct(normal_finish_invocation_timed _ _ (set_var(strlit "err2")(ValWord(n2w 0))ep) u Ce Hit Call) as(en & Visit & Edge & Before & Result).
exists mid,ep,en;split;[exact At|split;[exact Frame|split;[exact Sel|split;[exact Epi|split;[exact(clean_finish_route s mid ep fin Sel Done Finish Again Epi)|split;[exact Edge|split;[exact Visit|split;[exact Before|]]]]]]]].
destruct Result as[(rv & z & Eval & Eq & Ck)|(exn & z & Raised & (h & last & CatchSite & He & Hlocal & Catch & Et) & Ck)].
- left;exists rv,z;split;[exact Eval|split;[rewrite End,Z;exact Eq|rewrite End,Z;exact Ck]].
- right;exists exn,z;split;[exact Raised|split;[exists h,last;split;[exact CatchSite|split;[exact He|split;[exact Hlocal|split;[exact Catch|rewrite End,Z;exact Et]]]]|rewrite End,Z;exact Ck]].
Qed.
End Qvz.

Module QUT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import QbP QaK QJ Qaf QN QT QIq Qqo Qaq QZ Qb5 QQ ProtectedGlobal Qah QeK QeM QdO Qbp Qag QgQ QdK QeT Qg9 Qqy Qkx QK7 QcM Qcn Qa9 Qan Qaa Qbt QbH QkK Qa4 QY Qru.
Import panSem.
Import Qg9 Qla Qcj.
Import Qel QIS QZW QeY QG.
Import Qmg Qvk Qbg.
Import Qr1 QLS QKe QBt QGD QJm QPA Qbt QbC Qa4 QaK QbL QU QN QT Qaf Qab QQ Qlj QeP QaE QiL QY QaU ProtectedGlobal QIq Qqo Qan Qaw Qas Qb5 Qf2 Qkx QkK QbS Qbp Qad Qae QaD Qac Qaq.
Import QJQ Q3J Q2N QG5 QaG Qft QPI QXb QbE Q2n Q3K Q3L Qvg QIw Qaj.
Import Qci QaL Qag Q3X QeK Qay Qah QcM Qdb QjL QdO QRL QJ.
Import Qa9 QXs Qaa Q1f QlY QjA QaM QXr Qui.
Import lemmas.
Import QT QN QU QbO Qc7 QhE Qaq QaK QhP Qec QaS Qbf QJ Qac.
Import Qaw Qcm Qbk QQ ProtectedGlobal Qad Qaa.
Import QeP Qfd.
Import Qiw QiD Qej QY QZ.
Import Qf2 Qea Qel Qbt Qan Qbg Qa7 Qab Qaf.
Import QdV Qee QbL QaU Qjf QaO QaF QbC.
Import Qii QdN.
Import QpR Qg0 Qim QiR QiH Qb5 QaW Qhp Qir Qmu Qd6 QpN RunInvCont QmA QpW Qic Qpa.
Import SiteEm QnW Qot QiC Qiy QiJ QjU Qay QcM QoR PlacedSites Qm5 QlP HandlerFam3 Qnf QoF Qah QnR CoreSites2 Qon QoM Qkx Qm7 QlM QiG Qox Qov QeK Qa4 Qae Qax Qat QbP Qcj Qbq Qa9 QoV Ql1 Qlc Qoe Qaj QhI QeB QhH Qbp QoK QoI Qf3 Qoh Qao Qag QnF QgS Qe5 QnV QoN Qc0 QbA Qjk Qa6 QdR QkJ Qls QjR Qpn Qoy QeF QdD Qa1 QaG Qmp Qo5 Qjv QhC Qa8 QoX Qoz QoQ Qkj CoreSites3 QaT QaA Qnc Qbo Qdv QbH Qom.
Import alignment.
Import alist.
Import QG QT QN QQ QbL QY Qeq Qc7 QoP QaK Qco QaS QJ Qaf QhT QbM QdL QaF QaO QbB Qca QbA Qlu QBb Qac QaA Qau Qao QU.
Import Qaw.
Import Qk4 QaU Qhp Qea Qaq QZ Qmk Qc5 Qbf QiO QaB QDJ Qag QbO QdV.
Import QC8 Qg1 Qrk Qmt Qaa QjL Qu4 Qa0 QpT Qec QF8 QDI QsI Qaj.
Import QZV Qok Qah.
Import Qem QaT Qc2 Qa4 QAS QKb.
Import QdB Qhi QaQ Qbk Qad Qae QaY.
Import QbS Q21 QZe QRL QJm Qb5 QbH Qf2 Qkx QkK QdO QGD QW4 Q1U QIq Qqo Qab Qan Qbt QbC QqV Qbg.

Import QIw Q25 Q4i QZK QZq Qvg QeM.
Import extra.
Import Q26 QZY.
Import Q1I Qkx Qi0 QGD Qmg.
Import QK7 Qnl QlM Qfg.

Import Q4j QKB QHC QJm Qru QHP.


Import QI6 QMC Qa9 QxB QdR QzM Qdv QlY QjA Qnz QsD Qnu QtP Qwf QY Qmy Qaq QaK Qan QdN QdV QQ Qcu QbL Qad QN QT QJ Ql7 QU Qab Qaa Qci QbE QgK Qac Qag QcM Qah Qau QkK QnR.
Import Ql0 Qcc QbV.
Import QLq QTZ Qy8 QnW.
Import Qg9 Qyb Qjr QhL Qay QgU Qcg QaN QA6 Qbh QbH.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcm Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeP Qjf Qee QbL.
Import Qfd QaF QaO Qaj QeB Qim Qa4 Qiw QiD Qej.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdV Qir QbC Qag Qii QiR QdN Qhp Qbp Qm5 Qnf PlacedSites.
Import QpR QnR Qox Qg0 Qmu Qd6 Qa6 Qc0 QbA QpN RunInvCont Qov.
Import QeK QmA SiteEm QoI QoK QoN QpW Qic Qf3.
Import Qoh Qpa Qkj QnW QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoF CoreSites2 Qon QoM Qkx Qm7 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qoe QhI QnF QgS QnV QdR QkJ Qls QjR.
Import Qpn Qoy QeF QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qta Qtf Qla QxO Qu6 Qbz Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgg QAO QwS QAq QAD Qr6 QcU QAG QA5 QsR.
Import QrF Qs1 Qe8 Qcr Quy Qgt Qf9 QbF Qh2 QwW.
Import QvR Qwe Qwr Qsh Qp2 Qba QqL Qp9 Qd9 Qap.
Import QaV Qak QaP QbX Qbb QpH Qbc Qob Qpg QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtr Qkk Qcb Qwg Qdx.
Import Qxu Qai Qnq Qh8 QfE QcL QeG Qxb QjK QbN.
Import QwE QeT Qes Qbm QgH QaH Qf1 Qq5 Qqv Qwn Qch QjE.
Import QAs Qx9 QAx Qne Qau Qpi QsM Qwc Qhe Qw2.
Import QxM QzW Qbn Qda Qdj QhS Qcs Qn7 QlF QaM QcY QlO.
Import QkI Qhb Qca QnT Qfg Qcn QtB QqR Qr7 QpQ Qr9.
Import QwN Qj8 QnX QnS QuU QxG QwO QxT Qg8 Qw1 QdT QqD.
Import Quu QvS QxH Qy0 Qo4 Qzs LowCells Qzz QzA Qy1 Qy6 Qi7.
Import QbE QyG QzP QyH Qh1 QuD QAp Qav QcI.
Import QdX QAW QAP QzX QAo QmE Qk7 QyM QA4 QA3 QcC.
Import Qd2 Qbd QbJ QbT Qas Qaz Qik Qbx Qeu Qky QaY Qfx.
Import QzR QxU Qb6 Qqx Qdu QfF Qcd Qbr Qbv Qoj Qn5 QtI.
Import QvB Qn6 Qmw QwG Qx1 QdH QnU QnO Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdp Qv0 Qhw Qpx Qvc Qlp Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrm Qws Qar QaD QbG QAU Qfp QeA.
Import QfV QfN QaL QbY Qfa QbI Qcz Qew Qfc QaZ Qa5 QcH.
Import QdF Qbw Qdl Qdh QdP Qb9 QdA QdZ Qdc QcN QeJ.
Import QdU Qex Qfi Qc9 Qfm Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5.
Import QeV Qgc Qge Qf7 Qgf Qgn Qgl Qgm Qfr Qek Qgp Qgi.
Import Qc1 QfW QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb3 Qga Qfz QgG Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeO Qb2 Qgr Qc4 QcV QdM QeH Qet QdC Qe0.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeL Qfk Qb8 Qil Qe9.
Import QcB QcX Qe3 Qff Qia Qfy QjM QcJ QqA QbQ QAV Qk9.
Import QAt QqO.
Import Qlb.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QAT QBs QBH QBo QCv QC3.
Import QBZ QCD QvC QCF QC4 QCG QDf.
Import QkS QDr Qpl QCE QC2 QDb.
Import QnL QCs QCr QC1 Qjo QkW QiT QbV Qkq Qdy QBn.
Import QeU QkU QgP QdS Qhn QaB QjG Qiv Qig Qkn Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 Qez Qgb.
Import Qj6 QiY QlD Qkp QaI QeR QdQ QkV QaC Ql5 Qmv.
Import Qa0 Qd0 Qci Qld QjD Qjh Qer QlZ QlT Qk5 Qmj.
Import Qmi QmW Qml Qmr Qmn QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlW QjY Qmq Qny QlE Qnm QnD.
Import QnE QnH QmL QkM Qie Qit Qkr Qjl Qjs QlS Qtt QlA.
Import Qih Qsd Qsr QgY QbM Qs0 Qsl QtG Quh QuP.
Import QBy QBE QrH QBQ QlU QBG QCf QDc QlQ QhT QCK QDp.
Import Qj4 Qco QeX Qck QgN QeQ Qcy Qcv QkN QbD Qfe.
Import QgO Qlq Qm3 Qnb QhX QcD Qk0 Qjb QeZ QoL Qn3 Qu1.
Import QmX QmV Qns Qhk Qrj QrJ QpL QdK Qem Qqd Qpd.
Import QDK QDF.
Import QCX Qtq Qs9 QDg QDq Qlv QCj QBI Qmh QDh QmS.
Import QhN Qlx Qsp Qux QlG.
Import QDL Qlt.
Import Parameters SourceSemantics.
Import option.
Import QCL QoW QCd Qdb QBg QA1 QAu Qzp Qtu QAL Qo7 Qly.
Import Qbs Qyz QuR Qut QA0 Qcc QsE QCJ Qjt Qli QtQ Qq1.
Import Qvu Qzm QCp QCS QsF Qsv.
Import QrQ Qx5 QCI QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfZ Qjc Qgd QjC Qj9 Qka QhF Qe7 Qcf.
Import QcE QcS Qib Qfq QhO Qg3 QeN Qkb Qg2 QjQ Qkg Qeb.
Import Qgh QiK QjN Qkh Qki QjS Qei Qe4 QcQ.
Import Qdt QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qll QmO QkP Qj1 Qrb QjB Qqh Qi8 Qod QiS.
Import Qt7 Qpq Qww QwK QwL QwQ Qwq Qwl QDP.
Import Qno QqQ Qc1.
Import QsP QrZ Qrv QpC.
Import Qy7 QDX.
Import QDG Qnd Ql4 QnQ Qjg QDs LinRel Qxi Qvs QwT Qx2 LinDom.
Import Qyp Qzk QDi.
Import QD8 Quv Qr5 QBh Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qwz QyW QzZ QAI QjT QqF QxV.
Import QeM Qm9 QrI Qu5 QCw QBC RmdEffect ShaEffect.
Import QD9.
Import QDY QCB Qlt Qno QqQ Qc1 Qpl.
Import Qvb Qyk Qx7 Qma QCu QDx QmK Qv8 Qp3 QyQ Qoo.
Import Qpv QyB Qyw QC5 QA2 QCU Qyg QDy QCT QDz QyR.
Import QDS QBP Qqy QAB QDR QtV QDE QDa QEa.
Import Qn8 Qui QD3 QEb QCM QEl Qyd QEp QpS QEc.
Import QoW Qg9 Qla QjR Qcj Qa9 Qdv Qo4.
Import QcE QlB Qn0 Qji QjP QcS Qad QaD Qi1 Qgy Qdw Qdt QY.
Import Qdg Qmx QaW Qay Qbo QcM.
Import Classical.

Import Quw Qha QcP Qbn QlQ Qjg.

Import QbU QlG Qap.
Import QnM.
Import QxN QEd Qa3.
Import QBi QAe Qvo Qc6 Qbh QBJ Qa7 Qbv QaE.
Import QBR Qwj Qzx QDj Qzn Qvq Qph Qog Qt6 Qqf.
Import QsQ Qxe QxW Qsc QpS Qdb Qlr Qas QgW.
Import QFG QBc QFb QaB QzJ QcR QCi QB8 QCq Qht QAN Qri.
Import QxI.
Import Qar Qaw Qbl QbT Qbd Qbi.
Import QaQ QbK Qb0.
Import QEh.
Import QCh Qbx QiS.
Import Qhq QyA QAH Qxh QfL Qbb QuG QFc QqG Qwt.
Import QE8.
Import Qs3 QzF QsA Qj3 Qam.
Import QF0 QyI.
Import QGC.
Import Qa2 QaD Qd1 Qh3.
Import Qyh.
Import QC6 QxA QzS QlK.


Import QEY QGu Qbe.
Import QGO.
Import QG4 QDT QBW.
Import QAC Qtd QzY.
Import QF5 QHk.
Import QzL QGL Qjq.
Import QFf Qfw QlH.
Import QGM QHl QBA Qos.
Import QGT QiX Qlw Qh4.
Import QH9 QHo QHb QG8 QoH.
Import Qdl QaJ Qb9 QaR Qpq.
Import QId QvM QCN Qoa Qdi.
Import QIv Qv2 Qw7 Qwp QIB QkW QuH QFN QiL.
Import Qr1 QLS QZo QKL QKe Qbt.
Import QdO QeY Qel QIS.
Import Qn8 Qbk.
Import Qf2 QAM Qwm QiD.
Import QWC Qaf.
Import Qiw Qg0 QdV QBt.
Import Qej.
Import Qb5 QbO Qc7 QhE QhP Qec QaS QaU Qbf Qac.


Import QaC Qau Qa0 QaF QaO Qfj Qi4 QaW QaM QaI.
Import QgT Q2j Qo3 Qji QG1 QpA.
Import QZ5 Ql7 Qgy QEI Q54 Qug QtP Qpy.
Import Q4S Qcs Qci.
Import QxB.
Import Q27.
Import QNH Q5Q Q5e Qjw Qpz.
Import SiteEm QnW Qot QiC Qiy QiJ QjU QcM QoR PlacedSites Qm5 HandlerFam3 Qnf QoF QnR CoreSites2 Qon QoM Qkx Qm7 QlM QiG Qox Qov QeK Qa4 Qax Qat Qbq QoV Ql1 Qlc Qoe QhI QeB QhH Qbp QoK QoI Qf3 Qoh Qao Qag QnF QgS Qe5 QnV QoN Qjk Qa6 QdR QkJ Qls QjR Qpn Qoy QeF QdD Qa1 Qmp Qo5 Qjv QhC Qa8 QoX Qoz QoQ Qkj CoreSites3 QaT QaA Qnc Qbo Qdv QbH Qom QkK Qta Qtf Qcj QlP Qla Qg9 QsC QvC QmS QiV.
Import Qq3 Qyf QoW Qvs QwT Qx2 LinDom LinRel Qxi Qes Qtu Qyv.
Import Q5D Quv.
Import QI6 QJQ QlY QqX QU Qmy QaK QZ Qaq QbA QY Qa9 Q6V QJ QQ QT QN Qaa Qab QbE QdT Qc0 QsD ProtectedGlobal.
Import QaG.
Import QRe QDD Qct.
Import Q6C Q8m Q7G Q7H.
Import Q6B Q7X Q7I QHP Qy8.
Import Q5T Q7Y QAl Qnz.
Import QbP Q4A Q4B Qnu QtM QKt.
Import Q8n QHC Q5C QAc.
Import QDQ Qmt Qeg QgV QDo Qok Qrk QpI Qcu QaH.
Import Qks.
Import QbX QaV Qck QbN Qb4.
Import Qtw.
Import Qan Qay QaZ QcU QKj QeX QHJ QbI.
Import Qqq QKU Qf8 Qu9.
Import Qg1 Qe6 Qc5.
Import QAd QdK QeT Qdg QyL Qah Qcn.
Import QIp QxK QjA Qbs.
Import QtJ Qfb Qdk Qob Qak Qav Qai.


Import QbS Qaj Qae.
Import Q1X QLH Qbg QbC QIC.
Import QDH Qad QW5 QYp Q8l Q5d Q8W.
Import QSH Q8X Qd6 QaY.
Import Q7J Q7Z Qq0 QTZ Qc2 QKG.
Import ffi.
Import QT QN Qaa QJ QQA Qjg.
Import Qm2.
Import Qp8 Qjw QxK.
Import Qaf Q9t QsD.
Import Qaaa QJt QRu QQ Qaq QiW Qdm Qbs QbD QaM Qaj QaC Qng QY QtP QjA.

Import Qdb QuH Qc2 QUJ Qq2 Qn8 Qa1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Fixpoint close(n:nat)(acc:list funname):list funname:=match n with O=>acc |S m=>
close m(fold_left(fun a g=>fold_left(fun b f=>if existsb(fun h=>bool_decide(h=f))b then b else f::b)(callees(bodyof g))a)acc acc) end.
Definition finC:=close 12(callees finish_body).
Example finC_root_check:forallb(fun f=>existsb(fun h=>bool_decide(h=f))finC)(callees finish_body)=true.
Proof. vm_compute;reflexivity. Qed.
Example finC_closed_check:forallb(fun g=>forallb(fun f=>existsb(fun h=>bool_decide(h=f))finC)(callees(bodyof g)))finC=true.
Proof. vm_compute;reflexivity. Qed.
Example finC_nopush_check:forallb(fun g=>forallb(fun q=>negb(is_call_to(strlit "stack_push")q))(subs(bodyof g)))finC=true.
Proof. vm_compute;reflexivity. Qed.

Lemma in_finC f:existsb(fun h=>bool_decide(h=f))finC=true ->In f finC.
Proof. intros E;apply existsb_exists in E as(h & I & B);apply bool_decide_spec in B;subst h;exact I. Qed.
Lemma finC_root f:In f(callees finish_body) ->In f finC.
Proof. intros I;apply in_finC;exact(proj1(forallb_forall _ _)finC_root_check f I). Qed.
Lemma finC_closed g f:In g finC ->In f(callees(bodyof g)) ->In f finC.
Proof. intros Ig If;apply in_finC;exact(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)finC_closed_check g Ig)f If). Qed.

Lemma calls_is_call(q:prog 64) f args:calls_here q f args ->is_call_to f q=true.
Proof. destruct q;cbn[calls_here is_call_to];try contradiction;intros[-> _];apply bd_true;reflexivity. Qed.

 
Lemma finish_push_lex {F}(s u:state 64 F) q args:code s=guest_table ->reached finish_body s q u ->calls_here q(strlit "stack_push")args ->
lreach finish_body s q u.
Proof.
intros Cs R Here;destruct(reached_closure finish_body s finC Cs finC_root finC_closed q u R)as[L|(g & Ig & Iq)];[exact L|exfalso].
pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)finC_nopush_check g Ig)q Iq)as N.
cbv beta in N;rewrite(calls_is_call q _ _ Here)in N;discriminate N.
Qed.

Theorem finish_room_from_sites {F}(fin:state 64 F) parent sp cap:
mapped fin ->frame_record parent ->gas_cell fin parent 16=panSem.Word sp ->gas_cell fin parent 232=panSem.Word cap ->
w2n sp<w2n cap ->w2n cap<=1024 ->
(forall q u args,lreach finish_body fin q u ->calls_here q(strlit "stack_push")args ->
active_child u parent /\gas_cell u parent 16=gas_cell fin parent 16 /\gas_cell u parent 232=gas_cell fin parent 232) ->
finish_push_room fin.
Proof.
intros M Fr S0 C0 Room Lim Sites arg u I R.
assert(Here:calls_here(discard "stack_push"[arg])(strlit "stack_push")[arg])by(split;reflexivity).
destruct(Sites _ u[arg](finish_push_lex fin u _ [arg](proj1 M)R Here)Here)as(Act & H16 & H232).
exists parent;split;[exact Act|split;[exact Fr|split]].
- unfold stack_in_bounds,cell_nat;rewrite H16,H232,S0,C0;lia.
- unfold cell_nat;rewrite H16,S0;lia.
Qed.
End QUT.

Module Q30.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import QbP QaK QJ Qaf QN QT QIq Qqo Qaq QZ Qb5 QQ ProtectedGlobal Qah QeK QeM QdO Qbp Qag QgQ QdK QeT Qg9 Qqy Qkx QK7 QcM Qcn Qa9 Qan Qaa Qbt QbH QkK Qa4 QY Qru.
Import panSem.
Import Qg9 Qla Qcj.
Import Qel QIS QZW QeY QG.
Import Qmg Qvk Qbg.
Import Qr1 QLS QKe QBt QGD QJm QPA Qbt QbC Qa4 QaK QbL QU QN QT Qaf Qab QQ Qlj QeP QaE QiL QY QaU ProtectedGlobal QIq Qqo Qan Qaw Qas Qb5 Qf2 Qkx QkK QbS Qbp Qad Qae QaD Qac Qaq.
Import QJQ Q3J Q2N QG5 QaG Qft QPI QXb QbE Q2n Q3K Q3L Qvg QIw Qaj.
Import Qci QaL Qag Q3X QeK Qay Qah QcM Qdb QjL QdO QRL QJ.
Import Qa9 QXs Qaa Q1f QlY QjA QaM QXr Qui.
Import lemmas.
Import QT QN QU QbO Qc7 QhE Qaq QaK QhP Qec QaS Qbf QJ Qac.
Import Qaw Qcm Qbk QQ ProtectedGlobal Qad Qaa.
Import QeP Qfd.
Import Qiw QiD Qej QY QZ.
Import Qf2 Qea Qel Qbt Qan Qbg Qa7 Qab Qaf.
Import QdV Qee QbL QaU Qjf QaO QaF QbC.
Import Qii QdN.
Import QpR Qg0 Qim QiR QiH Qb5 QaW Qhp Qir Qmu Qd6 QpN RunInvCont QmA QpW Qic Qpa.
Import SiteEm QnW Qot QiC Qiy QiJ QjU Qay QcM QoR PlacedSites Qm5 QlP HandlerFam3 Qnf QoF Qah QnR CoreSites2 Qon QoM Qkx Qm7 QlM QiG Qox Qov QeK Qa4 Qae Qax Qat QbP Qcj Qbq Qa9 QoV Ql1 Qlc Qoe Qaj QhI QeB QhH Qbp QoK QoI Qf3 Qoh Qao Qag QnF QgS Qe5 QnV QoN Qc0 QbA Qjk Qa6 QdR QkJ Qls QjR Qpn Qoy QeF QdD Qa1 QaG Qmp Qo5 Qjv QhC Qa8 QoX Qoz QoQ Qkj CoreSites3 QaT QaA Qnc Qbo Qdv QbH Qom.
Import alignment.
Import alist.
Import QG QT QN QQ QbL QY Qeq Qc7 QoP QaK Qco QaS QJ Qaf QhT QbM QdL QaF QaO QbB Qca QbA Qlu QBb Qac QaA Qau Qao QU.
Import Qaw.
Import Qk4 QaU Qhp Qea Qaq QZ Qmk Qc5 Qbf QiO QaB QDJ Qag QbO QdV.
Import QC8 Qg1 Qrk Qmt Qaa QjL Qu4 Qa0 QpT Qec QF8 QDI QsI Qaj.
Import QZV Qok Qah.
Import Qem QaT Qc2 Qa4 QAS QKb.
Import QdB Qhi QaQ Qbk Qad Qae QaY.
Import QbS Q21 QZe QRL QJm Qb5 QbH Qf2 Qkx QkK QdO QGD QW4 Q1U QIq Qqo Qab Qan Qbt QbC QqV Qbg.

Import QIw Q25 Q4i QZK QZq Qvg QeM.
Import extra.
Import Q26 QZY.
Import Q1I Qkx Qi0 QGD Qmg.
Import QK7 Qnl QlM Qfg.

Import Q4j QKB QHC QJm Qru QHP.


Import QI6 QMC Qa9 QxB QdR QzM Qdv QlY QjA Qnz QsD Qnu QtP Qwf QY Qmy Qaq QaK Qan QdN QdV QQ Qcu QbL Qad QN QT QJ Ql7 QU Qab Qaa Qci QbE QgK Qac Qag QcM Qah Qau QkK QnR.
Import Ql0 Qcc QbV.
Import QLq QTZ Qy8 QnW.
Import Qg9 Qyb Qjr QhL Qay QgU Qcg QaN QA6 Qbh QbH.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcm Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeP Qjf Qee QbL.
Import Qfd QaF QaO Qaj QeB Qim Qa4 Qiw QiD Qej.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdV Qir QbC Qag Qii QiR QdN Qhp Qbp Qm5 Qnf PlacedSites.
Import QpR QnR Qox Qg0 Qmu Qd6 Qa6 Qc0 QbA QpN RunInvCont Qov.
Import QeK QmA SiteEm QoI QoK QoN QpW Qic Qf3.
Import Qoh Qpa Qkj QnW QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoF CoreSites2 Qon QoM Qkx Qm7 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qoe QhI QnF QgS QnV QdR QkJ Qls QjR.
Import Qpn Qoy QeF QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qta Qtf Qla QxO Qu6 Qbz Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgg QAO QwS QAq QAD Qr6 QcU QAG QA5 QsR.
Import QrF Qs1 Qe8 Qcr Quy Qgt Qf9 QbF Qh2 QwW.
Import QvR Qwe Qwr Qsh Qp2 Qba QqL Qp9 Qd9 Qap.
Import QaV Qak QaP QbX Qbb QpH Qbc Qob Qpg QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtr Qkk Qcb Qwg Qdx.
Import Qxu Qai Qnq Qh8 QfE QcL QeG Qxb QjK QbN.
Import QwE QeT Qes Qbm QgH QaH Qf1 Qq5 Qqv Qwn Qch QjE.
Import QAs Qx9 QAx Qne Qau Qpi QsM Qwc Qhe Qw2.
Import QxM QzW Qbn Qda Qdj QhS Qcs Qn7 QlF QaM QcY QlO.
Import QkI Qhb Qca QnT Qfg Qcn QtB QqR Qr7 QpQ Qr9.
Import QwN Qj8 QnX QnS QuU QxG QwO QxT Qg8 Qw1 QdT QqD.
Import Quu QvS QxH Qy0 Qo4 Qzs LowCells Qzz QzA Qy1 Qy6 Qi7.
Import QbE QyG QzP QyH Qh1 QuD QAp Qav QcI.
Import QdX QAW QAP QzX QAo QmE Qk7 QyM QA4 QA3 QcC.
Import Qd2 Qbd QbJ QbT Qas Qaz Qik Qbx Qeu Qky QaY Qfx.
Import QzR QxU Qb6 Qqx Qdu QfF Qcd Qbr Qbv Qoj Qn5 QtI.
Import QvB Qn6 Qmw QwG Qx1 QdH QnU QnO Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdp Qv0 Qhw Qpx Qvc Qlp Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrm Qws Qar QaD QbG QAU Qfp QeA.
Import QfV QfN QaL QbY Qfa QbI Qcz Qew Qfc QaZ Qa5 QcH.
Import QdF Qbw Qdl Qdh QdP Qb9 QdA QdZ Qdc QcN QeJ.
Import QdU Qex Qfi Qc9 Qfm Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5.
Import QeV Qgc Qge Qf7 Qgf Qgn Qgl Qgm Qfr Qek Qgp Qgi.
Import Qc1 QfW QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb3 Qga Qfz QgG Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeO Qb2 Qgr Qc4 QcV QdM QeH Qet QdC Qe0.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeL Qfk Qb8 Qil Qe9.
Import QcB QcX Qe3 Qff Qia Qfy QjM QcJ QqA QbQ QAV Qk9.
Import QAt QqO.
Import Qlb.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QAT QBs QBH QBo QCv QC3.
Import QBZ QCD QvC QCF QC4 QCG QDf.
Import QkS QDr Qpl QCE QC2 QDb.
Import QnL QCs QCr QC1 Qjo QkW QiT QbV Qkq Qdy QBn.
Import QeU QkU QgP QdS Qhn QaB QjG Qiv Qig Qkn Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 Qez Qgb.
Import Qj6 QiY QlD Qkp QaI QeR QdQ QkV QaC Ql5 Qmv.
Import Qa0 Qd0 Qci Qld QjD Qjh Qer QlZ QlT Qk5 Qmj.
Import Qmi QmW Qml Qmr Qmn QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlW QjY Qmq Qny QlE Qnm QnD.
Import QnE QnH QmL QkM Qie Qit Qkr Qjl Qjs QlS Qtt QlA.
Import Qih Qsd Qsr QgY QbM Qs0 Qsl QtG Quh QuP.
Import QBy QBE QrH QBQ QlU QBG QCf QDc QlQ QhT QCK QDp.
Import Qj4 Qco QeX Qck QgN QeQ Qcy Qcv QkN QbD Qfe.
Import QgO Qlq Qm3 Qnb QhX QcD Qk0 Qjb QeZ QoL Qn3 Qu1.
Import QmX QmV Qns Qhk Qrj QrJ QpL QdK Qem Qqd Qpd.
Import QDK QDF.
Import QCX Qtq Qs9 QDg QDq Qlv QCj QBI Qmh QDh QmS.
Import QhN Qlx Qsp Qux QlG.
Import QDL Qlt.
Import Parameters SourceSemantics.
Import option.
Import QCL QoW QCd Qdb QBg QA1 QAu Qzp Qtu QAL Qo7 Qly.
Import Qbs Qyz QuR Qut QA0 Qcc QsE QCJ Qjt Qli QtQ Qq1.
Import Qvu Qzm QCp QCS QsF Qsv.
Import QrQ Qx5 QCI QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfZ Qjc Qgd QjC Qj9 Qka QhF Qe7 Qcf.
Import QcE QcS Qib Qfq QhO Qg3 QeN Qkb Qg2 QjQ Qkg Qeb.
Import Qgh QiK QjN Qkh Qki QjS Qei Qe4 QcQ.
Import Qdt QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qll QmO QkP Qj1 Qrb QjB Qqh Qi8 Qod QiS.
Import Qt7 Qpq Qww QwK QwL QwQ Qwq Qwl QDP.
Import Qno QqQ Qc1.
Import QsP QrZ Qrv QpC.
Import Qy7 QDX.
Import QDG Qnd Ql4 QnQ Qjg QDs LinRel Qxi Qvs QwT Qx2 LinDom.
Import Qyp Qzk QDi.
Import QD8 Quv Qr5 QBh Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qwz QyW QzZ QAI QjT QqF QxV.
Import QeM Qm9 QrI Qu5 QCw QBC RmdEffect ShaEffect.
Import QD9.
Import QDY QCB Qlt Qno QqQ Qc1 Qpl.
Import Qvb Qyk Qx7 Qma QCu QDx QmK Qv8 Qp3 QyQ Qoo.
Import Qpv QyB Qyw QC5 QA2 QCU Qyg QDy QCT QDz QyR.
Import QDS QBP Qqy QAB QDR QtV QDE QDa QEa.
Import Qn8 Qui QD3 QEb QCM QEl Qyd QEp QpS QEc.
Import QoW Qg9 Qla QjR Qcj Qa9 Qdv Qo4.
Import QcE QlB Qn0 Qji QjP QcS Qad QaD Qi1 Qgy Qdw Qdt QY.
Import Qdg Qmx QaW Qay Qbo QcM.
Import Classical.

Import Quw Qha QcP QlQ Qjg.

Import QbU QlG Qap.
Import QnM.
Import QxN QEd Qa3.
Import QBi QAe Qvo Qc6 Qbh QBJ Qa7 Qbv QaE.
Import QBR Qwj Qzx QDj Qzn Qvq Qph Qog Qt6 Qqf.
Import QsQ Qxe QxW Qsc QpS Qdb Qlr Qas QgW.
Import QFG QBc QFb QzJ QcR QCi QB8 QCq Qht QAN Qri.
Import QxI.
Import Qar Qaw Qbl QbT Qbd Qbi.
Import QaQ QbK Qb0.
Import QEh.
Import QCh Qbx QiS.
Import Qhq QyA QAH Qxh QfL Qbb QuG QFc QqG Qwt.
Import QE8.
Import Qs3 QzF QsA Qj3 Qam.
Import QF0 QyI.
Import QGC.
Import Qa2 QaD Qd1 Qh3.
Import Qyh.
Import QC6 QxA QzS QlK.


Import QEY QGu Qbe.
Import QGO.
Import QG4 QDT QBW.
Import QAC Qtd QzY.
Import QF5 QHk.
Import QzL QGL Qjq.
Import QFf Qfw QlH.
Import QGM QHl QBA Qos.
Import QGT QiX Qlw Qh4.
Import QH9 QHo QHb QG8 QoH.
Import Qdl QaJ Qb9 QaR Qpq.
Import QId QvM QCN Qoa Qdi.
Import QIv Qv2 Qw7 Qwp QIB QkW QuH QFN QiL.
Import Qr1 QLS QZo QKL QKe Qbt.
Import QdO QeY Qel QIS.
Import Qn8 Qbk.
Import Qf2 QAM Qwm QiD.
Import QWC.
Import Qiw Qg0 QdV QBt.
Import Qej.
Import Qb5 Qc7 QhE QhP Qec QaS QaU Qbf Qac.


Import Qfj Qi4.
Import QgT Q2j Qo3 Qji QG1 QpA.
Import QZ5 Qgy QEI Q54 Qug QtP Qpy.
Import Q4S Qci.
Import QxB.
Import Q27.
Import QNH Q5Q Q5e Qjw Qpz.
Import SiteEm QnW Qot QiC QoR PlacedSites Qm5 HandlerFam3 Qnf QoF QnR CoreSites2 Qon QoM Qkx QiG Qox Qov QeK Qa4 Qbq QoV Ql1 Qlc Qoe QhI QeB QhH Qbp QoK QoI Qf3 Qoh QnF Qe5 QnV QoN QdR QkJ Qls QjR Qpn Qoy QeF QdD Qmp Qo5 Qjv QhC Qa8 QoX Qoz QoQ Qkj CoreSites3 QaA Qnc Qdv Qom QkK Qta Qtf Qla Qg9 QsC QvC QmS QiV.
Import Qq3 Qyf QoW Qvs QwT Qx2 LinDom LinRel Qxi Qes Qtu Qyv.
Import Q5D Quv.
Import QI6 QJQ QqX QaK QbA Q6V Qab QbE Qc0 QsD.
Import QaG.
Import QRe QDD Qct.
Import Q6C Q8m Q7G Q7H.
Import Q6B Q7X Q7I QKG QHP Qy8 QTZ.
Import Q5T Q7Y QAl Qnz.
Import QbP Q4A Q4B QtM QKt.
Import Q8n QHC Q5C.
Import QhS QbO.
Import Qn7.
Import QlF.
Import QlO QaW QkI Qca QnT Qfg.
Import QtB QqR Qr7.
Import Qaa QpQ Qjk QcM QlP QlM Qm7 Qr9 QwN Qj8 QnX Qcx QnS QuU QxG QwO QxT Qg8 Qw1 QdT QqD Qdj Qcj ProtectedGlobal Quu.
Import QnL QjU Qiy QiJ.
Import Qaf.
Import QpL.

Import QbR.
Import QcX.
Import QDA QcB.
Import QDv QG.
Import QlS Qru QEr.
Import QjK.
Import QiQ Qbn QEj QaB.
Import Qda QEM Qao.
Import QrH Qhb.
Import QyZ QGI QbL.


Import Qcs.
Import QT QN QU Qlk Qng QQ QBk QyT Qa0 Qa1 Qm1 Qmh QgB.
Import QD6 Qli Qhx QtE QqZ Qrz Qvi QbV.
Import QvQ QcG QrL QrO QgF QaF QaO QdG.
Import QaT Qat Qfn QaC.
Import QaI Qa6.
Import Qhz.
Import Qmy.

Import QhG.
Import QY QgP Qax QgO QgS QaM QfG.
Import Qaq.
Import QcY.

Import QwC Ql7 QlA Qbo QbH Qne QJ Qau.
Import Qnu.
Import QUX Qag.
Import Q7J QvS QcxP QAc Qa9.
Import QDQ Qmt Qeg QgV QDo Qok Qrk QpI Qcu QaH.
Import Qks.
Import QbX QaV Qck QbN Qb4.
Import Qtw.
Import Qan Qay QaZ QcU QKj Qc2 QeX QHJ QbI.
Import Qqq QKU Qf8 Qu9.
Import Qg1 Qe6 Qc5.
Import QAd QdK QeT Qdg QyL Qah Qcn.
Import QIp QxK QjA Qbs.
Import QtJ Qfb Qdk Qob Qak Qav Qai.


Import QbS Qaj Qae.
Import Q1X QLH Qbg QbC QIC.
Import QDH Qad QW5 QYp Q8l Q5d Q8W.
Import QSH Q8X Qd6 QaY.
Import Q7Z QKI QlY Qq0 QZ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma finish_parent_split {F}(fin t:state 64 F) rv rec parent:
FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->gas_cell fin rec 0=panSem.Word parent ->
evaluate(function_body guestFn_finish_child,fin)=(Some(panSem.Return rv),t) ->
exists sn mid u,lreach(function_body guestFn_finish_child)fin creation_finish_prefix sn /\memory sn=memory fin /\globals sn=globals fin /\
state_frame sn=state_frame fin /\FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") /\
evaluate(creation_finish_prefix,sn)=(None,mid) /\lreach(function_body guestFn_finish_child)fin creation_rest mid /\
evaluate(creation_rest,mid)=(Some(panSem.Return rv),u) /\memory t=memory u /\clock t=clock u /\globals t=globals u /\
has_word sn(strlit "rec")rec /\has_word sn(strlit "parent")parent.
Proof.
intros Cur P0 E.
pose proof(Qa9.lr0(function_body guestFn_finish_child)fin)as P.
unfold function_body in E;cbn[guestFn_finish_child body]in E.
match type of E with evaluate(?bd,_)=_=>change(lreach(function_body guestFn_finish_child)fin bd fin)in P end.
assert(Exit:memory t=memory t /\clock t=clock t /\globals t=globals t)by exact(conj eq_refl(conj eq_refl eq_refl)).
do 11 peel_decl P E Exit.
destruct Exit as(MExit & CExit & GExit).
lazymatch type of E with evaluate(Seq ?q ?r,?st)=_ =>change q with creation_finish_prefix in E,P;change r with creation_rest in E,P end.
destruct(seq_return_after creation_finish_prefix creation_rest _ _ _(no_body_return_sound _ creation_prefix_returns)E)as(mid & Pre & After).
cbn[eval]in Ev;change(FLOOKUP(globals fin)(strlit "cur_cont")=Some v)in Ev;rewrite Cur in Ev;injection Ev as <-.
lazymatch type of Ev1 with eval ?st _=Some _=>
assert(Hst:has_word st(strlit "rec")rec)by(unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);
pose proof(record_value st rec 0 parent v1 Hst P0 Ev1)as ->;clear Hst end.
lazymatch type of Pre with evaluate(_,?st)=_ =>exists st,mid end.
eexists;split;[exact(lrs _ _ _ _ _ _ P(l_seql _ _ _))|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[|split;[exact Pre|split;[exact(lrs _ _ _ _ _ _ P(l_seqr _ _ _ _ Pre))|split;[exact After|split;[exact MExit|split;[exact CExit|split;[exact GExit|split]]]]]]]]]]].
- cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals fin)(strlit "ev"));
change(FLOOKUP(globals fin)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
- unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.

 
Theorem rest_parent_globals {F}(mid u:state 64 F) rec parent previous ret:
code mid=guest_table ->has_word mid(strlit "rec")rec ->has_word mid(strlit "parent")parent ->gas_cell mid rec 8=panSem.Word previous ->
evaluate(creation_rest,mid)=(Some(panSem.Return ret),u) ->
FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent) /\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord previous).
Proof.
intros Cm Rm Pm Mid Body'.
apply(set_frame_global _ _ _ mid _ _ _ Pm) in Body'.
set(pstate:=set_global(strlit "ev")(ValWord parent)mid) in *.
rewrite evaluate_eqn in Body';cbn [evaluate_body] in Body';rewrite fix_clock_evaluate,(evaluate_eqn (Assign _ _ _)) in Body';cbn [evaluate_body] in Body'.

lazymatch type of Body' with context [eval ?a ?e]=>destruct (eval a e) as [v|] eqn:Read in Body' end;[|discriminate Body'].
pose proof (record_value pstate rec 8 previous v Rm Mid Read) as ->.
destruct (is_valid_value _ _ _ _) in Body';[|discriminate Body'].
lazymatch type of Body' with evaluate(_,?st)=(_,?last)=>
destruct(finish_dispatch_globals st last _ Cm Body') as (Gev & Gcur);
rewrite Gev,Gcur end.
cbn [set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.

 
End Q30.

Module Q3z.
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
Import QT QN QU QaT Qaj Qat QgS Qbn Qda QhS Qcs QY QbO.
Import Qn7.
Import QlF QaM.
Import QlO QaW QkI Qhb QQ Qca QnT QcY Qfg Qah Qcn Qag.
Import QJ Qaf QbH QtB QqR Qr7.
Import Qaa Qbo Qaq QpQ Qjk QcM QlP QlM Qm7 Qr9 QwN QjU Qd6 Qj8 QbL Qiy QnX Qcx QnS QiJ Qay QuU QxG QwO QxT Qg8 Qw1 QdT QqD Qdj Qcj ProtectedGlobal Quu Qau.
Import Parameters.
Import alignment.
Import QnL QjU Qiy QiJ.
Import QvS QdT QbE.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Opaque fin_pre fin_post fin_tail finish_core strip_decs ld finish_pop_ev finish_pop_cont.

 
Local Lemma direct_decl_frame {F} name sh e p (s t:state 64 F) value:
evaluate(Dec name sh e p,s)=(Some(panSem.Return value),t) ->
exists v u,eval s e=Some v /\sh=shape_of v /\evaluate(p,set_var name v s)=(Some(panSem.Return value),u) /\
memory t=memory u /\ globals t=globals u.
Proof.
intros E;destruct(returned_decl_shape _ _ _ _ _ _ _ E)as(v & u & V & S & Run & ->).
exists v,u;exact(conj V(conj S(conj Run(conj eq_refl eq_refl)))).
Qed.

Theorem finish_frame_ptr {F}(s t:state 64 F) rec ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
evaluate(function_body guestFn_finish_child,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord(load_table(memory s)rec 56)) /\
FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord(load_table(memory s)rec 48)).
Proof.
intros C Cc E.
destruct finish_fragments as(Fp & Dp & Xp & Np & Kr & Kp & Km & Kmm & Fq & Dq & Xq & Nq & Km' & Kmm' & Ft & Dt & Xt & Tail).
pose proof(load_cell_word s rec 48)as M48;pose proof(load_cell_word s rec 56)as M56.
set(m48:=load_table(memory s)rec 48)in *;set(m56:=load_table(memory s)rec 56)in *.
rewrite finish_body_shape in E.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E)as Hd2;destruct Hd2 as(v1 & u1 & V1 & S1 & E1 & Dm1 & Dg1);clear E.
cbn [eval] in V1;rewrite Cc in V1;injection V1 as <-.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E1)as Hd3;destruct Hd3 as(v2 & u2 & V2 & S2 & E2 & Dm2 & Dg2);clear E1.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E2)as Hd4;destruct Hd4 as(v3 & u3 & V3 & S3 & E3 & Dm3 & Dg3);clear E2.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E3)as Hd5;destruct Hd5 as(v4 & u4 & V4 & S4 & E4 & Dm4 & Dg4);clear E3.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E4)as Hd6;destruct Hd6 as(v5 & u5 & V5 & S5 & E5 & Dm5 & Dg5);clear E4.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E5)as Hd7;destruct Hd7 as(v6 & u6 & V6 & S6 & E6 & Dm6 & Dg6);clear E5.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E6)as Hd8;destruct Hd8 as(v7 & u7 & V7 & S7 & E7 & Dm7 & Dg7);clear E6.
lazymatch type of V7 with eval ?st _=_=>pose proof(record_load st rec 48 v7 m48 ltac:(hw) V7 M48)as Eq7 end;subst v7.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E7)as Hd9;destruct Hd9 as(v8 & u8 & V8 & S8 & E8 & Dm8 & Dg8);clear E7.
lazymatch type of V8 with eval ?st _=_=>pose proof(record_load st rec 56 v8 m56 ltac:(hw) V8 M56)as Eq8 end;subst v8.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E8)as Hd10;destruct Hd10 as(v9 & u9 & V9 & S9 & E9 & Dm9 & Dg9);clear E8.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E9)as Hd11;destruct Hd11 as(v10 & u10 & V10 & S10 & E10 & Dm10 & Dg10);clear E9.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E10)as Hd12;destruct Hd12 as(v11 & u11 & V11 & S11 & E11 & Dm11 & Dg11);clear E10.
assert(Mend:memory t=memory u11)by exact((eq_trans Dm1 (eq_trans Dm2 (eq_trans Dm3 (eq_trans Dm4 (eq_trans Dm5 (eq_trans Dm6 (eq_trans Dm7 (eq_trans Dm8 (eq_trans Dm9 (eq_trans Dm10 Dm11))))))))))).
assert(Gend:globals t=globals u11)by exact((eq_trans Dg1 (eq_trans Dg2 (eq_trans Dg3 (eq_trans Dg4 (eq_trans Dg5 (eq_trans Dg6 (eq_trans Dg7 (eq_trans Dg8 (eq_trans Dg9 (eq_trans Dg10 Dg11))))))))))).
rewrite Gend.
clear Mend Gend.
lazymatch type of E11 with evaluate(_,?st)=_=>set(w:=st)in E11 end.
assert(Cw:code w=guest_table)by exact C.
assert(Wcm:has_word w(strlit "child_mark")m48)by(unfold w;hw).
assert(Wcmm:has_word w(strlit "child_mem_mark")m56)by(unfold w;hw).
clearbody w.
assert(NRpre:forall(a b:state 64 F)x,evaluate(fin_pre,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(fin_pre,a)Np _ _ Bad x eq_refl)).
assert(NRev:forall(a b:state 64 F)x,evaluate(finish_pop_ev,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(finish_pop_ev,a)eq_refl _ _ Bad x eq_refl)).
assert(NRcont:forall(a b:state 64 F)x,evaluate(finish_pop_cont,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(finish_pop_cont,a)eq_refl _ _ Bad x eq_refl)).
assert(NRpost:forall(a b:state 64 F)x,evaluate(fin_post,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(fin_post,a)Nq _ _ Bad x eq_refl)).
pose proof(seq_return_after fin_pre _ w _ _ NRpre E11)as Hd13;destruct Hd13 as(y1 & A1 & E12).
assert(Lk:forall key,keeps_local key fin_pre=true ->FLOOKUP(locals y1)key=FLOOKUP(locals w)key)
by(intros key K;exact(keeps_local_sound key(fin_pre,w)K None y1 A1(or_introl eq_refl))).
assert(Hcm:has_word y1(strlit "child_mark")m48)by(unfold has_word;rewrite(Lk _ Km);exact Wcm).
assert(Hcmm:has_word y1(strlit "child_mem_mark")m56)by(unfold has_word;rewrite(Lk _ Kmm);exact Wcmm).
pose proof(seq_return_after finish_pop_ev _ y1 _ _ NRev E12)as Hd15;destruct Hd15 as(y2 & A2 & E13).
pose proof(seq_return_after finish_pop_cont _ y2 _ _ NRcont E13)as Hd16;destruct Hd16 as(y3 & A3 & E14).
pose proof(global_assign_effect _ _ _ _ A2)as Hd17;destruct Hd17 as(e2 & _ & Y2);pose proof(global_assign_effect _ _ _ _ A3)as Hd18;destruct Hd18 as(e3 & _ & Y3).
assert(Ly3:locals y3=locals y1)by(rewrite Y3,Y2;reflexivity).
pose proof(seq_return_after fin_post _ y3 _ _ NRpost E14)as Hd19;destruct Hd19 as(y4 & A4 & E15).
assert(Hcm4:has_word y4(strlit "child_mark")m48).
{ unfold has_word;rewrite(keeps_local_sound _(fin_post,y3)Km' None y4 A4(or_introl eq_refl));cbn [snd];rewrite Ly3;exact Hcm. }
assert(Hcmm4:has_word y4(strlit "child_mem_mark")m56).
{ unfold has_word;rewrite(keeps_local_sound _(fin_post,y3)Kmm' None y4 A4(or_introl eq_refl));cbn [snd];rewrite Ly3;exact Hcmm. }
assert(Cy4:code y4=guest_table)
by exact(eq_trans(evaluate_code_invariant _ _ _ _ A4)(eq_trans(evaluate_code_invariant _ _ _ _ A3)(eq_trans(evaluate_code_invariant _ _ _ _ A2)(eq_trans(evaluate_code_invariant _ _ _ _ A1)Cw)))).
pose proof E15 as E15'.
pose proof(call_then_return _ _ _ _ _ _ E15)as Hd21;destruct Hd21 as(vs1 & pc1 & ls1 & sh1 & val1 & z1 & Ar1 & Lr1 & Cr1 & E16).
pose proof(returning_discard_normal _ _ _ _ _ _ _ _ _ _ _ _ E15' Ar1 Lr1 Cr1)as N1.
cbn [extra.OPT_MMAP eval] in Ar1;unfold has_word in Hcm4;rewrite Hcm4 in Ar1;injection Ar1 as <-.
rewrite Cy4 in Lr1;pose proof(release_result pc1 ls1 sh1 y4 z1 m48 val1 Lr1 Cr1)as Hd22;destruct Hd22 as(Gz1 & Mz1).
remember(set_locals(locals y4)z1)as y5 eqn:Y5.
assert(Cy5:code y5=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ N1)Cy4).
pose proof E16 as E16'.
pose proof(call_then_return _ _ _ _ _ _ E16)as Hd23;destruct Hd23 as(vs2 & pc2 & ls2 & sh2 & val2 & z2 & Ar2 & Lr2 & Cr2 & E17).
pose proof(returning_discard_normal _ _ _ _ _ _ _ _ _ _ _ _ E16' Ar2 Lr2 Cr2)as N2.
cbn [extra.OPT_MMAP eval] in Ar2;rewrite Y5 in Ar2;cbn [set_locals locals] in Ar2;unfold has_word in Hcmm4;rewrite Hcmm4 in Ar2;injection Ar2 as <-.
rewrite Cy5 in Lr2;pose proof(frame_release_result pc2 ls2 sh2 y5 z2 m56 val2 Lr2 Cr2)as Hd24;destruct Hd24 as(Gz2 & Mz2).
remember(set_locals(locals y5)z2)as y6 eqn:Y6.
assert(Cy6:code y6=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ N2)Cy5).
rewrite Tail in E17.
pose proof(call_then_return _ _ _ _ _ _ E17)as Hd26;destruct Hd26 as(vs3 & pc3 & ls3 & sh3 & val3 & z3 & Ar3 & Lr3 & Cr3 & E18).
rewrite Cy6 in Lr3;cbn [extra.OPT_MMAP eval] in Ar3;injection Ar3 as <-.
assert(Keeps:forall key,key=strlit "scratch_ptr" \/key=strlit "frame_mem_ptr" ->FLOOKUP(globals z3)key=FLOOKUP(globals y6)key).
{ intros key[->| ->];refine(routine_keeps_global_sound _ 6 _ _ _ _ ls3 sh3 Lr3(set_locals ls3(dec_clock y6))z3 _ Cy6 Cr3);vm_compute;reflexivity. }
rewrite evaluate_eqn in E18;cbn [evaluate_body eval] in E18;destruct(_<=?_)in E18;[injection E18 as _ <-|discriminate E18].
cbn [globals set_locals empty_locals];split.
- rewrite(Keeps(strlit "frame_mem_ptr"))by auto;rewrite Y6;cbn [set_locals globals dec_clock set_clock];rewrite Gz2;rewrite FLOOKUP_UPDATE.
destruct(decide _)as[_|D];[reflexivity|contradiction D;reflexivity].
- rewrite(Keeps(strlit "scratch_ptr"))by auto;rewrite Y6;cbn [set_locals globals dec_clock set_clock];rewrite Gz2;rewrite FLOOKUP_UPDATE.
destruct(decide _)as[Eq|_];[discriminate Eq|].
rewrite Y5;cbn [set_locals globals];rewrite Gz1;cbn [set_locals globals dec_clock set_clock];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[_|D];[reflexivity|contradiction D;reflexivity].
Qed.
End Q3z.

Module QC7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import QbP QaK QJ Qaf QN QT QIq Qqo Qaq QZ Qb5 QQ ProtectedGlobal Qah QeK QeM QdO Qbp Qag QgQ QdK QeT Qg9 Qqy Qkx QK7 QcM Qcn Qa9 Qan Qaa Qbt QbH QkK Qa4 QY Qru.
Import panSem.
Import Qg9 Qla Qcj.
Import Qel QIS QZW QeY QG.
Import Qmg Qvk Qbg.
Import Qr1 QLS QKe QBt QGD QJm QPA Qbt QbC Qa4 QaK QbL QU QN QT Qaf Qab QQ Qlj QeP QaE QiL QY QaU ProtectedGlobal QIq Qqo Qan Qaw Qas Qb5 Qf2 Qkx QkK QbS Qbp Qad Qae QaD Qac Qaq.
Import QJQ Q3J Q2N QG5 QaG Qft QPI QXb QbE Q2n Q3K Q3L Qvg QIw Qaj.
Import Qci QaL Qag Q3X QeK Qay Qah QcM Qdb QjL QdO QRL QJ.
Import Qa9 QXs Qaa Q1f QlY QjA QaM QXr Qui.
Import lemmas.
Import QT QN QU QbO Qc7 QhE Qaq QaK QhP Qec QaS Qbf QJ Qac.
Import Qaw Qcm Qbk QQ ProtectedGlobal Qad Qaa.
Import QeP Qfd.
Import Qiw QiD Qej QY QZ.
Import Qf2 Qea Qel Qbt Qan Qbg Qa7 Qab Qaf.
Import QdV Qee QbL QaU Qjf QaO QaF QbC.
Import Qii QdN.
Import QpR Qg0 Qim QiR QiH Qb5 QaW Qhp Qir Qmu Qd6 QpN RunInvCont QmA QpW Qic Qpa.
Import SiteEm QnW Qot QiC Qiy QiJ QjU Qay QcM QoR PlacedSites Qm5 QlP HandlerFam3 Qnf QoF Qah QnR CoreSites2 Qon QoM Qkx Qm7 QlM QiG Qox Qov QeK Qa4 Qae Qax Qat QbP Qcj Qbq Qa9 QoV Ql1 Qlc Qoe Qaj QhI QeB QhH Qbp QoK QoI Qf3 Qoh Qao Qag QnF QgS Qe5 QnV QoN Qc0 QbA Qjk Qa6 QdR QkJ Qls QjR Qpn Qoy QeF QdD Qa1 QaG Qmp Qo5 Qjv QhC Qa8 QoX Qoz QoQ Qkj CoreSites3 QaT QaA Qnc Qbo Qdv QbH Qom.
Import alignment.
Import alist.
Import QG QT QN QQ QbL QY Qeq Qc7 QoP QaK Qco QaS QJ Qaf QhT QbM QdL QaF QaO QbB Qca QbA Qlu QBb Qac QaA Qau Qao QU.
Import Qaw.
Import Qk4 QaU Qhp Qea Qaq QZ Qmk Qc5 Qbf QiO QaB QDJ Qag QbO QdV.
Import QC8 Qg1 Qrk Qmt Qaa QjL Qu4 Qa0 QpT Qec QF8 QDI QsI Qaj.
Import QZV Qok Qah.
Import Qem QaT Qc2 Qa4 QAS QKb.
Import QdB Qhi QaQ Qbk Qad Qae QaY.
Import QbS Q21 QZe QRL QJm Qb5 QbH Qf2 Qkx QkK QdO QGD QW4 Q1U QIq Qqo Qab Qan Qbt QbC QqV Qbg.

Import QIw Q25 Q4i QZK QZq Qvg QeM.
Import extra.
Import Q26 QZY.
Import Q1I Qkx Qi0 QGD Qmg.
Import QK7 Qnl QlM Qfg.

Import Q4j QKB QHC QJm Qru QHP.


Import QI6 QMC Qa9 QxB QdR QzM Qdv QlY QjA Qnz QsD Qnu QtP Qwf QY Qmy Qaq QaK Qan QdN QdV QQ Qcu QbL Qad QN QT QJ Ql7 QU Qab Qaa Qci QbE QgK Qac Qag QcM Qah Qau QkK QnR.
Import Ql0 Qcc QbV.
Import QLq QTZ Qy8 QnW.
Import Qg9 Qyb Qjr QhL Qay QgU Qcg QaN QA6 Qbh QbH.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcm Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeP Qjf Qee QbL.
Import Qfd QaF QaO Qaj QeB Qim Qa4 Qiw QiD Qej.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdV Qir QbC Qag Qii QiR QdN Qhp Qbp Qm5 Qnf PlacedSites.
Import QpR QnR Qox Qg0 Qmu Qd6 Qa6 Qc0 QbA QpN RunInvCont Qov.
Import QeK QmA SiteEm QoI QoK QoN QpW Qic Qf3.
Import Qoh Qpa Qkj QnW QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoF CoreSites2 Qon QoM Qkx Qm7 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qoe QhI QnF QgS QnV QdR QkJ Qls QjR.
Import Qpn Qoy QeF QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qta Qtf Qla QxO Qu6 Qbz Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgg QAO QwS QAq QAD Qr6 QcU QAG QA5 QsR.
Import QrF Qs1 Qe8 Qcr Quy Qgt Qf9 QbF Qh2 QwW.
Import QvR Qwe Qwr Qsh Qp2 Qba QqL Qp9 Qd9 Qap.
Import QaV Qak QaP QbX Qbb QpH Qbc Qob Qpg QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtr Qkk Qcb Qwg Qdx.
Import Qxu Qai Qnq Qh8 QfE QcL QeG Qxb QjK QbN.
Import QwE QeT Qes Qbm QgH QaH Qf1 Qq5 Qqv Qwn Qch QjE.
Import QAs Qx9 QAx Qne Qau Qpi QsM Qwc Qhe Qw2.
Import QxM QzW Qbn Qda Qdj QhS Qcs Qn7 QlF QaM QcY QlO.
Import QkI Qhb Qca QnT Qfg Qcn QtB QqR Qr7 QpQ Qr9.
Import QwN Qj8 QnX QnS QuU QxG QwO QxT Qg8 Qw1 QdT QqD.
Import Quu QvS QxH Qy0 Qo4 Qzs LowCells Qzz QzA Qy1 Qy6 Qi7.
Import QbE QyG QzP QyH Qh1 QuD QAp Qav QcI.
Import QdX QAW QAP QzX QAo QmE Qk7 QyM QA4 QA3 QcC.
Import Qd2 Qbd QbJ QbT Qas Qaz Qik Qbx Qeu Qky QaY Qfx.
Import QzR QxU Qb6 Qqx Qdu QfF Qcd Qbr Qbv Qoj Qn5 QtI.
Import QvB Qn6 Qmw QwG Qx1 QdH QnU QnO Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdp Qv0 Qhw Qpx Qvc Qlp Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrm Qws Qar QaD QbG QAU Qfp QeA.
Import QfV QfN QaL QbY Qfa QbI Qcz Qew Qfc QaZ Qa5 QcH.
Import QdF Qbw Qdl Qdh QdP Qb9 QdA QdZ Qdc QcN QeJ.
Import QdU Qex Qfi Qc9 Qfm Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5.
Import QeV Qgc Qge Qf7 Qgf Qgn Qgl Qgm Qfr Qek Qgp Qgi.
Import Qc1 QfW QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb3 Qga Qfz QgG Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeO Qb2 Qgr Qc4 QcV QdM QeH Qet QdC Qe0.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeL Qfk Qb8 Qil Qe9.
Import QcB QcX Qe3 Qff Qia Qfy QjM QcJ QqA QbQ QAV Qk9.
Import QAt QqO.
Import Qlb.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QAT QBs QBH QBo QCv QC3.
Import QBZ QCD QvC QCF QC4 QCG QDf.
Import QkS QDr Qpl QCE QC2 QDb.
Import QnL QCs QCr QC1 Qjo QkW QiT QbV Qkq Qdy QBn.
Import QeU QkU QgP QdS Qhn QaB QjG Qiv Qig Qkn Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 Qez Qgb.
Import Qj6 QiY QlD Qkp QaI QeR QdQ QkV QaC Ql5 Qmv.
Import Qa0 Qd0 Qci Qld QjD Qjh Qer QlZ QlT Qk5 Qmj.
Import Qmi QmW Qml Qmr Qmn QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlW QjY Qmq Qny QlE Qnm QnD.
Import QnE QnH QmL QkM Qie Qit Qkr Qjl Qjs QlS Qtt QlA.
Import Qih Qsd Qsr QgY QbM Qs0 Qsl QtG Quh QuP.
Import QBy QBE QrH QBQ QlU QBG QCf QDc QlQ QhT QCK QDp.
Import Qj4 Qco QeX Qck QgN QeQ Qcy Qcv QkN QbD Qfe.
Import QgO Qlq Qm3 Qnb QhX QcD Qk0 Qjb QeZ QoL Qn3 Qu1.
Import QmX QmV Qns Qhk Qrj QrJ QpL QdK Qem Qqd Qpd.
Import QDK QDF.
Import QCX Qtq Qs9 QDg QDq Qlv QCj QBI Qmh QDh QmS.
Import QhN Qlx Qsp Qux QlG.
Import QDL Qlt.
Import Parameters SourceSemantics.
Import option.
Import QCL QoW QCd Qdb QBg QA1 QAu Qzp Qtu QAL Qo7 Qly.
Import Qbs Qyz QuR Qut QA0 Qcc QsE QCJ Qjt Qli QtQ Qq1.
Import Qvu Qzm QCp QCS QsF Qsv.
Import QrQ Qx5 QCI QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfZ Qjc Qgd QjC Qj9 Qka QhF Qe7 Qcf.
Import QcE QcS Qib Qfq QhO Qg3 QeN Qkb Qg2 QjQ Qkg Qeb.
Import Qgh QiK QjN Qkh Qki QjS Qei Qe4 QcQ.
Import Qdt QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qll QmO QkP Qj1 Qrb QjB Qqh Qi8 Qod QiS.
Import Qt7 Qpq Qww QwK QwL QwQ Qwq Qwl QDP.
Import Qno QqQ Qc1.
Import QsP QrZ Qrv QpC.
Import Qy7 QDX.
Import QDG Qnd Ql4 QnQ Qjg QDs LinRel Qxi Qvs QwT Qx2 LinDom.
Import Qyp Qzk QDi.
Import QD8 Quv Qr5 QBh Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qwz QyW QzZ QAI QjT QqF QxV.
Import QeM Qm9 QrI Qu5 QCw QBC RmdEffect ShaEffect.
Import QD9.
Import QDY QCB Qlt Qno QqQ Qc1 Qpl.
Import Qvb Qyk Qx7 Qma QCu QDx QmK Qv8 Qp3 QyQ Qoo.
Import Qpv QyB Qyw QC5 QA2 QCU Qyg QDy QCT QDz QyR.
Import QDS QBP Qqy QAB QDR QtV QDE QDa QEa.
Import Qn8 Qui QD3 QEb QCM QEl Qyd QEp QpS QEc.
Import QoW Qg9 Qla QjR Qcj Qa9 Qdv Qo4.
Import QcE QlB Qn0 Qji QjP QcS Qad QaD Qi1 Qgy Qdw Qdt QY.
Import Qdg Qmx QaW Qay Qbo QcM.
Import Classical.

Import Quw Qha QcP QlQ Qjg.

Import QbU QlG Qap.
Import QnM.
Import QxN QEd Qa3.
Import QBi QAe Qvo Qc6 Qbh QBJ Qa7 Qbv QaE.
Import QBR Qwj Qzx QDj Qzn Qvq Qph Qog Qt6 Qqf.
Import QsQ Qxe QxW Qsc QpS Qdb Qlr Qas QgW.
Import QFG QBc QFb QzJ QcR QCi QB8 QCq Qht QAN Qri.
Import QxI.
Import Qar Qaw Qbl QbT Qbd Qbi.
Import QaQ QbK Qb0.
Import QEh.
Import QCh Qbx QiS.
Import Qhq QyA QAH Qxh QfL Qbb QuG QFc QqG Qwt.
Import QE8.
Import Qs3 QzF QsA Qj3 Qam.
Import QF0 QyI.
Import QGC.
Import Qa2 QaD Qd1 Qh3.
Import Qyh.
Import QC6 QxA QzS QlK.


Import QEY QGu Qbe.
Import QGO.
Import QG4 QDT QBW.
Import QAC Qtd QzY.
Import QF5 QHk.
Import QzL QGL Qjq.
Import QFf Qfw QlH.
Import QGM QHl QBA Qos.
Import QGT QiX Qlw Qh4.
Import QH9 QHo QHb QG8 QoH.
Import Qdl QaJ Qb9 QaR Qpq.
Import QId QvM QCN Qoa Qdi.
Import QIv Qv2 Qw7 Qwp QIB QkW QuH QFN QiL.
Import Qr1 QLS QZo QKL QKe Qbt.
Import QdO QeY Qel QIS.
Import Qn8 Qbk.
Import Qf2 QAM Qwm QiD.
Import QWC.
Import Qiw Qg0 QdV QBt.
Import Qej.
Import Qb5 QbO Qc7 QhE QhP.


Import QaC Qfj Qi4 QaW QaI.
Import QgT Q2j Qo3 Qji QG1 QpA.
Import QZ5 Qgy QEI Q54 QtP Qpy.
Import Q4S Qcs Qci.
Import QxB.
Import Q27.
Import QNH Q5Q Q5e Qjw Qpz.
Import SiteEm QnW Qot QiC Qiy QiJ QjU QcM QoR PlacedSites Qm5 HandlerFam3 Qnf QoF QnR CoreSites2 Qon QoM Qkx Qm7 QlM QiG Qox Qov QeK Qax Qat Qbq QoV Ql1 Qlc Qoe QhI QeB QhH Qbp QoK QoI Qf3 Qoh QnF QgS Qe5 QnV QoN Qjk Qa6 QdR QkJ Qls QjR Qpn Qoy QeF QdD Qa1 Qmp Qo5 Qjv QhC Qa8 QoX Qoz QoQ Qkj CoreSites3 QaT QaA Qnc Qdv Qom QkK Qta Qtf Qcj QlP Qla Qg9 QsC QvC QmS QiV.
Import Qq3 Qyf QoW Qvs QwT Qx2 LinDom LinRel Qxi Qes Qtu Qyv.
Import Q5D Quv.
Import QI6 QJQ QqX Qmy Qa9 Q6V QbE QdT Qc0 QsD ProtectedGlobal.
Import QaG.
Import QRe QDD Qct.
Import Q6C Q8m Q7G Q7H.
Import Q6B Q7X Q7I QHP Qy8.
Import Q5T Q7Y QAl Qnz.
Import QbP Q4A Q4B Qnu QtM QKt.
Import Q8n QHC Q5C QAc.
Import QDQ Qeg QgV QDo Qok Qrk QpI Qcu QaH.
Import Qks.
Import QbX QaV Qck QbN.
Import Qtw.
Import Qay QKj QeX.
Import QKU Qf8 Qu9.

Import QAd QdK QeT Qdg.
Import QxK Qbs.
Import Qfb Qdk Qob Qav.



Import Q1X QLH Qbg QbC QIC.
Import QDH Qad QW5 QYp Q8l Q5d Q8W.
Import QSH Q8X Qd6 QaY.
Import Q7J Q7Z QTZ QKG.
Import QZ6 QyL Qab Qae QaU QZ QcU QbI Qb4 QdL QbB Qak QHJ QIp Qah Qcn Qq0 Qaa QaS.
Import QcW Qdm QKR Qxx QbD Q6e QjF QaK QbA.
Import Qai.
Import QtJ.
Import QU.
Import QpL.
Import QaM.
Import QbR.
Import Ql7 QcX.
Import QDA QcB.
Import QDv.
Import QlS Qru QEr.
Import QjK Qan QlA.
Import QiQ Qbn QEj.
Import Qda Qaq QEM Qao.
Import QrH Qhb Qag.
Import QQ QyZ QGI QbL.

Import QlY QcY Qbo QbH Qne.
Import Qxm.
Import Qj4 QKI QjA QwC.
Import Q9O Qa4 Qsg QbS.
Import Qbf QbM Qau QY Qe6 Qac Qaj Qc2 QaB QbQ Qee Qg1 QmT QiO Qfs QiW Qec QJ QN QG Qmk Qug Qc5 QaF QaO QT Qaf.
Import Qmt.
Import QF8 Qa0 QaZ Qqq QGK Qu4 QpT QjL QC8.
Import ffi.
Import QT QN Qaa QJ QQA Qjg.
Import Qm2.
Import Qp8 Qjw QxK.
Import Qaf Q9t QsD.
Import Qaaa QJt QRu QQ Qaq Qdm Qbs QbD QaM Qaj QaC Qng QY QtP QjA.
Import Qdb QuH Qc2 QUJ Qq2 Qn8 Qa1.
Import Q30 Qwy Qd6 Q3z QZ QbE Qvz QUT QeE QdL QiW QKG.
Open Scope N_scope.
Local Opaque evaluate.

Definition finish_entry_facts(fin:state 64 HostMemory.HostMemory) child rec parent prev:=exists(rd cp hp:word 64)(ew:word 64)(base sp cap fp:word 64),
((forall a,parent_watch parent prev a ->scratch_order(w2n a)(globals fin))) /\
(mapped fin) /\
(FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child)) /\
(FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec)) /\
(memory fin rec=Word parent) /\
(gas_cell fin rec 0=panSem.Word parent) /\
(frame_record child) /\
(frame_record parent) /\
(w2n child+280<=w2n prev) /\
(w2n prev+104<=w2n parent) /\
(scratchStart<=w2n prev) /\
(placed_stack fin parent) /\
(gas_cell fin parent 144=panSem.Word rd) /\
(gas_cell fin parent 216=panSem.Word cp) /\
((cp=n2w 0 \/w2n rd+w2n cp<=w2n prev)) /\
(heap_ptr_at fin hp) /\
(w2n hp<=scratchStart) /\
(FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew)) /\
(gas_cell fin parent 8=panSem.Word base) /\
(gas_cell fin parent 16=panSem.Word sp) /\
(gas_cell fin parent 232=panSem.Word cap) /\
(w2n sp<w2n cap) /\
(w2n cap<=1024) /\
(w2n base+32*w2n cap<=w2n parent) /\
((w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base)) /\
((0<w2n(load_table(memory fin)rec 80) ->scratchStart<=w2n(load_table(memory fin)parent 24) /\
w2n(load_table(memory fin)parent 24)+w2n(load_table(memory fin)rec 72)<dimword 64)) /\
(holds(suspended_output parent rec)(memory fin)) /\
(placed_frame_buffer fin parent) /\
(FLOOKUP(globals fin)(strlit "frame_mem_ptr")=Some(ValWord fp)) /\
(w2n fp<=w2n prev) /\
((forall ds arm s len,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->
memory ds=memory fin ->active_child ds parent ->
(arm=failed_message_arm \/ arm=returned_message_arm) ->evaluate(arm,ds)=(None,s) ->
lreach(function_body guestFn_finish_child)fin cleanup_copy s ->
eval s(child_gas_load 128)=Some(ValWord len) ->0<w2n len ->0<w2n(load_table(memory fin)rec 80) ->
gas_cell s parent 24=gas_cell ds parent 24)) /\
((forall ds a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->memory ds=memory fin ->
evaluate(rollback_child_call,ds)=(None,a) ->parent_fields ds a parent)) /\
((forall ds a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->memory ds=memory fin ->
evaluate(incorporate_success_call,ds)=(None,a) ->parent_fields ds a parent /\exists hp',heap_ptr_at a hp' /\w2n hp'<=scratchStart)) /\
((forall sn mid,lreach(function_body guestFn_finish_child)fin creation_finish_prefix sn ->state_frame sn=state_frame fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
placed_stack mid parent /\return_room mid parent prev /\(exists hp,heap_ptr_at mid hp /\w2n hp<=scratchStart) /\gas_cell mid parent 16=gas_cell fin parent 16)) /\
((forall ds v a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->
evaluate(rollback_child_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent)) /\
((forall ds v a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->
evaluate(incorporate_success_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent)) /\
(rollback_ready fin child) /\
((forall sn mid,lreach(function_body guestFn_finish_child)fin creation_finish_prefix sn ->state_frame sn=state_frame fin ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->rollback_ready mid child)) /\
((forall x args body ls rt,lreach(function_body guestFn_finish_child)fin incorporate_success_call x ->
QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->
owned_merge_log(set_locals ls(dec_clock x))parent(incorp_watch parent prev) /\repayment_union_sites x(incorp_watch parent prev))).




 
End QC7.

Module QNC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import QbP QaK QJ Qaf QN QT QIq Qqo Qaq QZ Qb5 QQ ProtectedGlobal Qah QeK QeM QdO Qbp Qag QgQ QdK QeT Qg9 Qqy Qkx QK7 QcM Qcn Qa9 Qan Qaa Qbt QbH QkK Qa4 QY Qru.
Import panSem.
Import Qg9 Qla Qcj.
Import Qel QIS QZW QeY QG.
Import Qmg Qvk Qbg.
Import Qr1 QLS QKe QBt QGD QJm QPA Qbt QbC Qa4 QaK QbL QU QN QT Qaf Qab QQ Qlj QeP QaE QiL QY QaU ProtectedGlobal QIq Qqo Qan Qaw Qas Qb5 Qf2 Qkx QkK QbS Qbp Qad Qae QaD Qac Qaq.
Import QJQ Q3J Q2N QG5 QaG Qft QPI QXb QbE Q2n Q3K Q3L Qvg QIw Qaj.
Import Qci QaL Qag Q3X QeK Qay Qah QcM Qdb QjL QdO QRL QJ.
Import Qa9 QXs Qaa Q1f QlY QjA QaM QXr Qui.
Import lemmas.
Import QT QN QU QbO Qc7 QhE Qaq QaK QhP Qec QaS Qbf QJ Qac.
Import Qaw Qcm Qbk QQ ProtectedGlobal Qad Qaa.
Import QeP Qfd.
Import Qiw QiD Qej QY QZ.
Import Qf2 Qea Qel Qbt Qan Qbg Qa7 Qab Qaf.
Import QdV Qee QbL QaU Qjf QaO QaF QbC.
Import Qii QdN.
Import QpR Qg0 Qim QiR QiH Qb5 QaW Qhp Qir Qmu Qd6 QpN RunInvCont QmA QpW Qic Qpa.
Import SiteEm QnW Qot QiC Qiy QiJ QjU Qay QcM QoR PlacedSites Qm5 QlP HandlerFam3 Qnf QoF Qah QnR CoreSites2 Qon QoM Qkx Qm7 QlM QiG Qox Qov QeK Qa4 Qae Qax Qat QbP Qcj Qbq Qa9 QoV Ql1 Qlc Qoe Qaj QhI QeB QhH Qbp QoK QoI Qf3 Qoh Qao Qag QnF QgS Qe5 QnV QoN Qc0 QbA Qjk Qa6 QdR QkJ Qls QjR Qpn Qoy QeF QdD Qa1 QaG Qmp Qo5 Qjv QhC Qa8 QoX Qoz QoQ Qkj CoreSites3 QaT QaA Qnc Qbo Qdv QbH Qom.
Import alignment.
Import alist.
Import QG QT QN QQ QbL QY Qeq Qc7 QoP QaK Qco QaS QJ Qaf QhT QbM QdL QaF QaO QbB Qca QbA Qlu QBb Qac QaA Qau Qao QU.
Import Qaw.
Import Qk4 QaU Qhp Qea Qaq QZ Qmk Qc5 Qbf QiO QaB QDJ Qag QbO QdV.
Import QC8 Qg1 Qrk Qmt Qaa QjL Qu4 Qa0 QpT Qec QF8 QDI QsI Qaj.
Import QZV Qok Qah.
Import Qem QaT Qc2 Qa4 QAS QKb.
Import QdB Qhi QaQ Qbk Qad Qae QaY.
Import QbS Q21 QZe QRL QJm Qb5 QbH Qf2 Qkx QkK QdO QGD QW4 Q1U QIq Qqo Qab Qan Qbt QbC QqV Qbg.

Import QIw Q25 Q4i QZK QZq Qvg QeM.
Import extra.
Import Q26 QZY.
Import Q1I Qkx Qi0 QGD Qmg.
Import QK7 Qnl QlM Qfg.

Import Q4j QKB QHC QJm Qru QHP.


Import QI6 QMC Qa9 QxB QdR QzM Qdv QlY QjA Qnz QsD Qnu QtP Qwf QY Qmy Qaq QaK Qan QdN QdV QQ Qcu QbL Qad QN QT QJ Ql7 QU Qab Qaa Qci QbE QgK Qac Qag QcM Qah Qau QkK QnR.
Import Ql0 Qcc QbV.
Import QLq QTZ Qy8 QnW.
Import Qg9 Qyb Qjr QhL Qay QgU Qcg QaN QA6 Qbh QbH.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcm Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeP Qjf Qee QbL.
Import Qfd QaF QaO Qaj QeB Qim Qa4 Qiw QiD Qej.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdV Qir QbC Qag Qii QiR QdN Qhp Qbp Qm5 Qnf PlacedSites.
Import QpR QnR Qox Qg0 Qmu Qd6 Qa6 Qc0 QbA QpN RunInvCont Qov.
Import QeK QmA SiteEm QoI QoK QoN QpW Qic Qf3.
Import Qoh Qpa Qkj QnW QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoF CoreSites2 Qon QoM Qkx Qm7 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qoe QhI QnF QgS QnV QdR QkJ Qls QjR.
Import Qpn Qoy QeF QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qta Qtf Qla QxO Qu6 Qbz Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgg QAO QwS QAq QAD Qr6 QcU QAG QA5 QsR.
Import QrF Qs1 Qe8 Qcr Quy Qgt Qf9 QbF Qh2 QwW.
Import QvR Qwe Qwr Qsh Qp2 Qba QqL Qp9 Qd9 Qap.
Import QaV Qak QaP QbX Qbb QpH Qbc Qob Qpg QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtr Qkk Qcb Qwg Qdx.
Import Qxu Qai Qnq Qh8 QfE QcL QeG Qxb QjK QbN.
Import QwE QeT Qes Qbm QgH QaH Qf1 Qq5 Qqv Qwn Qch QjE.
Import QAs Qx9 QAx Qne Qau Qpi QsM Qwc Qhe Qw2.
Import QxM QzW Qbn Qda Qdj QhS Qcs Qn7 QlF QaM QcY QlO.
Import QkI Qhb Qca QnT Qfg Qcn QtB QqR Qr7 QpQ Qr9.
Import QwN Qj8 QnX QnS QuU QxG QwO QxT Qg8 Qw1 QdT QqD.
Import Quu QvS QxH Qy0 Qo4 Qzs LowCells Qzz QzA Qy1 Qy6 Qi7.
Import QbE QyG QzP QyH Qh1 QuD QAp Qav QcI.
Import QdX QAW QAP QzX QAo QmE Qk7 QyM QA4 QA3 QcC.
Import Qd2 Qbd QbJ QbT Qas Qaz Qik Qbx Qeu Qky QaY Qfx.
Import QzR QxU Qb6 Qqx Qdu QfF Qcd Qbr Qbv Qoj Qn5 QtI.
Import QvB Qn6 Qmw QwG Qx1 QdH QnU QnO Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdp Qv0 Qhw Qpx Qvc Qlp Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrm Qws Qar QaD QbG QAU Qfp QeA.
Import QfV QfN QaL QbY Qfa QbI Qcz Qew Qfc QaZ Qa5 QcH.
Import QdF Qbw Qdl Qdh QdP Qb9 QdA QdZ Qdc QcN QeJ.
Import QdU Qex Qfi Qc9 Qfm Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5.
Import QeV Qgc Qge Qf7 Qgf Qgn Qgl Qgm Qfr Qek Qgp Qgi.
Import Qc1 QfW QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb3 Qga Qfz QgG Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeO Qb2 Qgr Qc4 QcV QdM QeH Qet QdC Qe0.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeL Qfk Qb8 Qil Qe9.
Import QcB QcX Qe3 Qff Qia Qfy QjM QcJ QqA QbQ QAV Qk9.
Import QAt QqO.
Import Qlb.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QAT QBs QBH QBo QCv QC3.
Import QBZ QCD QvC QCF QC4 QCG QDf.
Import QkS QDr Qpl QCE QC2 QDb.
Import QnL QCs QCr QC1 Qjo QkW QiT QbV Qkq Qdy QBn.
Import QeU QkU QgP QdS Qhn QaB QjG Qiv Qig Qkn Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 Qez Qgb.
Import Qj6 QiY QlD Qkp QaI QeR QdQ QkV QaC Ql5 Qmv.
Import Qa0 Qd0 Qci Qld QjD Qjh Qer QlZ QlT Qk5 Qmj.
Import Qmi QmW Qml Qmr Qmn QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlW QjY Qmq Qny QlE Qnm QnD.
Import QnE QnH QmL QkM Qie Qit Qkr Qjl Qjs QlS Qtt QlA.
Import Qih Qsd Qsr QgY QbM Qs0 Qsl QtG Quh QuP.
Import QBy QBE QrH QBQ QlU QBG QCf QDc QlQ QhT QCK QDp.
Import Qj4 Qco QeX Qck QgN QeQ Qcy Qcv QkN QbD Qfe.
Import QgO Qlq Qm3 Qnb QhX QcD Qk0 Qjb QeZ QoL Qn3 Qu1.
Import QmX QmV Qns Qhk Qrj QrJ QpL QdK Qem Qqd Qpd.
Import QDK QDF.
Import QCX Qtq Qs9 QDg QDq Qlv QCj QBI Qmh QDh QmS.
Import QhN Qlx Qsp Qux QlG.
Import QDL Qlt.
Import Parameters SourceSemantics.
Import option.
Import QCL QoW QCd Qdb QBg QA1 QAu Qzp Qtu QAL Qo7 Qly.
Import Qbs Qyz QuR Qut QA0 Qcc QsE QCJ Qjt Qli QtQ Qq1.
Import Qvu Qzm QCp QCS QsF Qsv.
Import QrQ Qx5 QCI QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfZ Qjc Qgd QjC Qj9 Qka QhF Qe7 Qcf.
Import QcE QcS Qib Qfq QhO Qg3 QeN Qkb Qg2 QjQ Qkg Qeb.
Import Qgh QiK QjN Qkh Qki QjS Qei Qe4 QcQ.
Import Qdt QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qll QmO QkP Qj1 Qrb QjB Qqh Qi8 Qod QiS.
Import Qt7 Qpq Qww QwK QwL QwQ Qwq Qwl QDP.
Import Qno QqQ Qc1.
Import QsP QrZ Qrv QpC.
Import Qy7 QDX.
Import QDG Qnd Ql4 QnQ Qjg QDs LinRel Qxi Qvs QwT Qx2 LinDom.
Import Qyp Qzk QDi.
Import QD8 Quv Qr5 QBh Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qwz QyW QzZ QAI QjT QqF QxV.
Import QeM Qm9 QrI Qu5 QCw QBC RmdEffect ShaEffect.
Import QD9.
Import QDY QCB Qlt Qno QqQ Qc1 Qpl.
Import Qvb Qyk Qx7 Qma QCu QDx QmK Qv8 Qp3 QyQ Qoo.
Import Qpv QyB Qyw QC5 QA2 QCU Qyg QDy QCT QDz QyR.
Import QDS QBP Qqy QAB QDR QtV QDE QDa QEa.
Import Qn8 Qui QD3 QEb QCM QEl Qyd QEp QpS QEc.
Import QoW Qg9 Qla QjR Qcj Qa9 Qdv Qo4.
Import QcE QlB Qn0 Qji QjP QcS Qad QaD Qi1 Qgy Qdw Qdt QY.
Import Qdg Qmx QaW Qay Qbo QcM.
Import Classical.

Import Quw Qha QcP QlQ Qjg.

Import QbU QlG Qap.
Import QnM.
Import QxN QEd Qa3.
Import QBi QAe Qvo Qc6 Qbh QBJ Qa7 Qbv QaE.
Import QBR Qwj Qzx QDj Qzn Qvq Qph Qog Qt6 Qqf.
Import QsQ Qxe QxW Qsc QpS Qdb Qlr Qas QgW.
Import QFG QBc QFb QzJ QcR QCi QB8 QCq Qht QAN Qri.
Import QxI.
Import Qar Qaw Qbl QbT Qbd Qbi.
Import QaQ QbK Qb0.
Import QEh.
Import QCh Qbx QiS.
Import Qhq QyA QAH Qxh QfL Qbb QuG QFc QqG Qwt.
Import QE8.
Import Qs3 QzF QsA Qj3 Qam.
Import QF0 QyI.
Import QGC.
Import Qa2 QaD Qd1 Qh3.
Import Qyh.
Import QC6 QxA QzS QlK.


Import QEY QGu Qbe.
Import QGO.
Import QG4 QDT QBW.
Import QAC Qtd QzY.
Import QF5 QHk.
Import QzL QGL Qjq.
Import QFf Qfw QlH.
Import QGM QHl QBA Qos.
Import QGT QiX Qlw Qh4.
Import QH9 QHo QHb QG8 QoH.
Import Qdl QaJ Qb9 QaR Qpq.
Import QId QvM QCN Qoa Qdi.
Import QIv Qv2 Qw7 Qwp QIB QkW QuH QFN QiL.
Import Qr1 QLS QZo QKL QKe Qbt.
Import QdO QeY Qel QIS.
Import Qn8 Qbk.
Import Qf2 QAM Qwm QiD.
Import QWC.
Import Qiw Qg0 QdV QBt.
Import Qej.
Import Qb5 QbO Qc7 QhE QhP.


Import QaC Qfj Qi4 QaW QaI.
Import QgT Q2j Qo3 Qji QG1 QpA.
Import QZ5 Qgy QEI Q54 QtP Qpy.
Import Q4S Qcs Qci.
Import QxB.
Import Q27.
Import QNH Q5Q Q5e Qjw Qpz.
Import SiteEm QnW Qot QiC Qiy QiJ QjU QcM QoR PlacedSites Qm5 HandlerFam3 Qnf QoF QnR CoreSites2 Qon QoM Qkx Qm7 QlM QiG Qox Qov QeK Qax Qat Qbq QoV Ql1 Qlc Qoe QhI QeB QhH Qbp QoK QoI Qf3 Qoh QnF QgS Qe5 QnV QoN Qjk Qa6 QdR QkJ Qls QjR Qpn Qoy QeF QdD Qa1 Qmp Qo5 Qjv QhC Qa8 QoX Qoz QoQ Qkj CoreSites3 QaT QaA Qnc Qdv Qom QkK Qta Qtf Qcj QlP Qla Qg9 QsC QvC QmS QiV.
Import Qq3 Qyf QoW Qvs QwT Qx2 LinDom LinRel Qxi Qes Qtu Qyv.
Import Q5D Quv.
Import QI6 QJQ QqX Qmy Qa9 Q6V QbE QdT Qc0 QsD ProtectedGlobal.
Import QaG.
Import QRe QDD Qct.
Import Q6C Q8m Q7G Q7H.
Import Q6B Q7X Q7I QHP Qy8.
Import Q5T Q7Y QAl Qnz.
Import QbP Q4A Q4B Qnu QtM QKt.
Import Q8n QHC Q5C QAc.
Import QDQ Qeg QgV QDo Qok Qrk QpI Qcu QaH.
Import Qks.
Import QbX QaV Qck QbN.
Import Qtw.
Import Qay QKj QeX.
Import QKU Qf8 Qu9.

Import QAd QdK QeT Qdg.
Import QxK Qbs.
Import Qfb Qdk Qob Qav.



Import Q1X QLH Qbg QbC QIC.
Import QDH Qad QW5 QYp Q8l Q5d Q8W.
Import QSH Q8X Qd6 QaY.
Import Q7J Q7Z QTZ QKG.
Import QZ6 QyL Qab Qae QaU QZ QcU QbI Qb4 QdL QbB Qak QHJ QIp Qah Qcn Qq0 Qaa QaS.
Import QcW Qdm QKR Qxx QbD Q6e QjF QaK QbA.
Import Qai.
Import QtJ.
Import QU.
Import QpL.
Import QaM.
Import QbR.
Import Ql7 QcX.
Import QDA QcB.
Import QDv.
Import QlS Qru QEr.
Import QjK Qan QlA.
Import QiQ Qbn QEj.
Import Qda Qaq QEM Qao.
Import QrH Qhb Qag.
Import QQ QyZ QGI QbL.

Import QlY QcY Qbo QbH Qne.
Import Qxm.
Import Qj4 QKI QjA QwC.
Import Q9O Qa4 Qsg QbS.
Import Qbf QbM Qau QY Qe6 Qac Qaj Qc2 QaB QbQ Qee Qg1 QmT QiO Qfs QiW Qec QJ QN QG Qmk Qug Qc5 QaF QaO QT Qaf.
Import Qmt.
Import QF8 Qa0 QaZ Qqq QGK Qu4 QpT QjL QC8.
Import ffi.
Import QQA Qjg.
Import Qm2.
Import Qp8 Qjw QxK.
Import Q9t QsD.
Import Qaaa QJt QRu Qdm Qng QtP.
Import Qdb QuH QUJ Qn8.
Import Qvz QUT QeE QiW QKG.
Import QaY.
Import Qsg QaP Qai QNw QiQ Qpk QfE.
Import Qiy QiJ QFM Qj8 QjU QcM Qap QdL QE6 QoS Qwb Qco.
Import Qcn QeY Q4c Qay Qa4 QbC QdO QbO.
Import QacQ QpQ Qc2 QjL Qbf.
Import QadG Q9k Qab7 QjA QaZ Qqy QlY QbN QaB Ql7 QaU Qc5.
Import Qg1 QF8 Q9G Qbc Qe6 Qec QbM QaK.
Import Qq0 Qbo QbH.
Import QC7 Qwy QR3 QbI.

Import QaF QaO QT QN Qaj Qa1.
Import QU QQ QY QhG Qaq QbD Qq2 QuC.
Import Qkf Qhf Qa6 Qa0 QaM.
Import Qo3 Qrr QmZ QaT Qau Qfn QrD.
Import Qlm Qr2 Qb7 Qcc QuK Qa5 Qbs Qat Qez Qcv Qem QlU Qao.
Import Qti.
Import Qu7 Qvv QvI Qaf Qab Qaa QbE QdT Qft Qak Qg8 Qjo QbL Qqe QG QbS QJ.
Import Qu8 Qtn.
Import Qt1 Qw6 Qwd Qvr Qad Qca.
Import QaW Qqw Qkq Qcu Qbi Qbg QqE Qvl Qv6 Qeg Qf8 Qc6 Qi7 Qv1 Qah ProtectedGlobal Qar QaX Qef Qb0.
Import Qyo QgV Qt3 Qy5 Qhb.
Import Qzy QfC.
Import QmQ Qzq Qks.
Import QrT.
Import Qac.
Import Qzr QmY Qjp.
Import Qur Qp7 QmM QaL Qbu Qqr.
Import Qxn Qb5 Qre Qxd Qan Qbt.
Import QwA QEC.
Import QJl QGY.
Import QIc Qic.
Import QXc.

Import QJp.
Import QdV QI7 QOi QcY Qej Qax Qk1.
Import Qag Qg0 QNA QAv QAM Qwm Qqj QHs QBf QaC QaI QbA Qc0.
Import QsF Qsv.
Import QZ QDD Qct QdN Qd6 QaG.
Open Scope N_scope.

Section Cells.
Context {F:Type}(s t:state 64 F)(parent rec:word 64).
Hypothesis Hi:forall a,w2n heap_limit<=w2n a ->memory t a=memory s a.
Hypothesis Keys:forall key,List.In key [strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "cur_cont";strlit "ev"] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Hypothesis Fp:frame_record parent.
Hypothesis Rlo:scratchStart<=w2n rec.
Hypothesis Rhi:w2n rec+104<=scratchEnd.

Lemma parent_cell_kept off:off<280 ->memory t(parent+n2w off)%w=memory s(parent+n2w off)%w.
Proof.
intros O;apply Hi;destruct Fp as(L & H & _).
assert(E:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite frame_slot_offset by lia;change(w2n heap_limit)with scratchStart;lia.
Qed.
Lemma rec_cell_kept off:off<=104 ->memory t(rec+n2w off)%w=memory s(rec+n2w off)%w.
Proof.
intros O;apply Hi.
assert(E:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite frame_slot_offset by lia;change(w2n heap_limit)with scratchStart;lia.
Qed.
Lemma placed_stack_kept:placed_stack s parent ->placed_stack t parent.
Proof.
intros(base & sp & cap & fp & top & R);exists base,sp,cap,fp,top;unfold gas_cell in *.
rewrite(parent_cell_kept 8),(parent_cell_kept 16),(parent_cell_kept 232) by lia.
rewrite(Keys(strlit "scratch_ptr"))by(cbn;tauto);rewrite(Keys(strlit "frame_mem_ptr"))by(cbn;tauto);exact R.
Qed.
Lemma placed_buffer_kept:placed_frame_buffer s parent ->placed_frame_buffer t parent.
Proof.
unfold placed_frame_buffer,load_table;intros R.
rewrite(parent_cell_kept 24),(parent_cell_kept 32),(parent_cell_kept 40) by lia.
rewrite(Keys(strlit "frame_mem_ptr"))by(cbn;tauto);exact R.
Qed.
Lemma suspended_kept:holds(suspended_output parent rec)(memory s) ->holds(suspended_output parent rec)(memory t).
Proof.
apply holds_local;intros a C;destruct C as[(i & I & ->)|(i & I & ->)].
- apply parent_cell_kept;destruct I as[<-|[<-|[]]];lia.
- apply rec_cell_kept;destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.
Lemma scratch_order_kept c:scratch_order c(globals s) ->scratch_order c(globals t).
Proof.
unfold scratch_order;rewrite(Keys(strlit "scratch_ptr"))by(cbn;tauto);rewrite(Keys(strlit "frame_mem_ptr"))by(cbn;tauto);exact(fun R=>R).
Qed.
End Cells.
End QNC.

Module QaQV.
Import Qb2p QbjO QamV Qq6.
Import QyY.
Import QalS QaQ.
Import Qad.
Import QaeL.
Import QboV.
Import QiZ Qqb Qam QMK.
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
Import QN Qaq QaG Qc6 QpV Qct Qr0 Qas Q2B QcY QED Qhl Qip QMP Qcu.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import QmN Qac Qaj QpT.
Import QaK QY QF6 QIy QQn QgR QNC Qae Qdm QZ.
Import QbE Q8G QaH QkA.
Lemma restored_links {F}(x s:state 64 F) child msg:
frame_record child ->epilogue_protected x s ->
(forall i,i=152 \/i=160 ->gas_cell s msg i=gas_cell x msg i) ->
child_message_links x child msg ->child_message_links s child msg.
Proof.
intros Fr(Hi & _) Cells.
assert(E:forall i,i<=176 ->gas_cell s child i=gas_cell x child i).
{ intros i L;unfold gas_cell;apply Hi;change(w2n heap_limit)with scratchStart.
destruct Fr as(Lo & Top & _);assert(S:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite frame_slot_offset by lia;lia. }
unfold child_message_links,load_table;unfold gas_cell in E,Cells;rewrite !E by lia;rewrite !Cells by auto;exact(fun H=>H).
Qed.
Import Qdd Qo6.

Lemma parked_packet {F}(x s:state 64 F)bs tx msg fence first p r:
epilogue_protected x s ->preserves_reservations x s bs tx msg fence first ->
reserved_chain x bs tx msg fence first [(p,r)] ->full_packet x p r ->
reserved_log x bs tx msg fence first p ->
(forall a,owned_packet_cell x p a ->w2n a<scratchStart ->memory s a=memory x a) ->
reserved_chain s bs tx msg fence first [(p,r)] /\full_packet s p r /\reserved_log s bs tx msg fence first p.
Proof.
intros(High & _ & D & Mono) Pres (owns & R & Seg) Full Log Low.
assert(K:forall a,owned_packet_cell x p a ->memory s a=memory x a).
{ intros a A;destruct(N.lt_ge_cases(w2n a)scratchStart)as[L|H];[exact(Low a A L)|exact(High a H)]. }
split.
- exists owns;split;[exact(Pres owns R)|].
intros q u [Eq|[]] b len T;injection Eq as <- <-.
exact(Seg p r (or_introl eq_refl)b len(relocated_back x s p r b len Full K T)).
- split;[exact(full_packet_frame x s p r Full D Mono K)|].
intros l data cap Slot Data Cap Small Heap.
destruct Full as(tab & keys & nodes & ord & max & size & stride & Tab & _).
assert(P:gas_cell x p 88=panSem.Word l).
{ rewrite <-Slot;unfold gas_cell;symmetry;apply K;left;exists tab;split;[exact Tab|now left]. }
assert(Hd:forall i,List.In i [0;8;16] ->gas_cell s l i=gas_cell x l i).
{ intros i I;unfold gas_cell;apply K;right;exists l;split;[exact P|exists i;auto]. }
rewrite Hd in Data,Cap by(cbn;auto).
destruct(Log l data cap P Data Cap Small Heap)as(B & X & T & O).
split;[exact B|exists X;exact(conj(Pres X T)O)].
Qed.

Section Parked.
Context {F:Type}(bs pl rows n bo arr tx log buf msg fence first:word 64).
Let builder:=BuilderKeyBuffer buf.
Definition beacon_message_entry (s:state 64 F):Prop:=
joint_live bs pl rows n bo arr tx log builder msg fence first s /\
exists child rec parent previous kind message,
startup_stack s child rec /\frame_link s rec parent previous kind message /\kind<>n2w 2 /\
w2n child+280<=w2n parent /\suspended_operand_stack s parent /\frame_record parent /\
scratchStart<=w2n previous /\w2n previous+104<=w2n parent /\
child_message_links s parent msg /\placed_frame_buffer s parent /\holds(suspended_output parent rec)(memory s) /\
reserved_chain s bs tx msg fence first [(parent,previous)] /\full_packet s parent previous /\
parent_log_owned s parent bs pl rows n bo arr tx log builder msg fence first /\log_above s parent fence /\
reserved_log s bs tx msg fence first parent.

 
Definition packet_seed (x:state 64 F):=forall owns,runtime_tables_owning x bs tx msg fence first owns ->
forall b len,owns b len ->journal_separated x tx log b len ->journal_group x log b len.

Definition saved_message_fields (x:state 64 F):=
joint_live bs pl rows n bo arr tx log builder msg fence first x /\
forall child rec parent previous kind message rest,
current_chain x child rec ((parent,previous)::rest) ->
frame_link x rec parent previous kind message ->kind<>n2w 2 ->
child_message_links x parent msg /\holds(suspended_output parent rec)(memory x) /\
reserved_log x bs tx msg fence first parent /\
(forall b len,relocated_segment x parent b len ->journal_separated x tx log b len \/undo_clear x tx log b len).

Definition saved_head_fields (x:state 64 F) address lo:=
joint_live bs pl rows n bo arr tx log builder msg fence first x /\
forall child rec parent previous kind message rest,
current_chain x child rec ((parent,previous)::rest) ->
frame_link x rec parent previous kind message ->kind<>n2w 2 ->
child_message_links x parent msg /\holds(suspended_output parent rec)(memory x) /\
reserved_log x bs tx msg fence first parent /\
(~packet_live x x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
packet_conflict x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
forall b len,relocated_segment x parent b len ->journal_separated x tx log b len \/undo_clear x tx log b len).

Lemma saved_head_restore x address lo:
floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
saved_head_fields x address lo ->saved_message_fields x.
Proof.
intros Live (J & Fields);split;[exact J|].
intros child rec parent prev kind message rest Chain Link Kind.
destruct(Fields child rec parent prev kind message rest Chain Link Kind)as(L & O & R & Keep).
refine(conj L(conj O(conj R _))).
destruct(classic(packet_live x x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo))as[Clear|Bad].
- intros b len Seg;left;exact(packet_journal x parent bs pl rows n bo arr tx log address builder msg fence first lo b len Clear(or_introl Seg)).
- apply(Keep Bad);destruct(packet_live_or_conflict x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo Live);tauto.
Qed.

Lemma saved_packet (start x s:state 64 F) child rec parent previous rest:
reserved_full_head start x bs tx msg fence first ->reserved_undo_words x s bs tx msg fence first log ->group_pass x s log ->packet_seed x ->
current_chain x child rec ((parent,previous)::rest) ->frame_record parent ->scratchStart<=w2n previous ->
(forall b len,relocated_segment x parent b len ->journal_separated x tx log b len \/undo_clear x tx log b len) ->
reserved_chain x bs tx msg fence first [(parent,previous)] /\full_packet x parent previous /\
(forall a,owned_packet_cell x parent a ->w2n a<scratchStart ->memory s a=memory x a).
Proof.
intros((_ & X) & CR) Words Pass Seed Ch Fr Low Keep.
destruct(X child rec _ Ch)as((l & _ & (_ & Tl & _) & _) & _).
pose proof(Tl parent previous(or_introl eq_refl))as P.
pose proof(CR child rec _ Ch)as C.
split.
- apply(reserved_chain_sub x bs tx msg fence first _ _ C).
intros q [Eq|[]];right;now left.
- split;[exact P|intros a A Small].
destruct C as(owns & Rt & Res).
pose proof Rt as(hp & os & fs & ws & H & _).
pose proof(full_pair x parent previous P)as Pair.
destruct(pair_cells_above x parent previous hp Pair H Fr a A)as[Bound|Bad];[|lia].
destruct(packet_heap_reserved x parent previous hp a Pair Fr H A Bound)as(b & len & R & Cont).
destruct(Res parent previous (or_intror(or_introl eq_refl))b len R)as(Own & _).
destruct(Keep b len R)as[Sep|Clear];[|exact(Words owns Rt b len Own Clear a Cont)].
pose proof(Seed owns Rt b len Own Sep)as Gr.
destruct Rt as(h & old & fresh & warm & Ph & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds b len Own)as(Lo & Size & Fit).
refine(proj2(Pass b len (fun _=>False) Lo Size _ Gr)a Cont).
intros u Hu;unfold heap_ptr_at in Ph,Hu;rewrite Ph in Hu;injection Hu as <-;exact Fit.
Qed.

Lemma parked_message (start x ep s:state 64 F):
banked_buffer_head start x ->reserved_full_head start x bs tx msg fence first ->eval ep kind_test=Some(ValWord(n2w 0)) ->
state_frame s=state_frame ep ->epilogue_protected x s ->
preserves_reservations x s bs tx msg fence first ->replay_extension x s bs tx msg ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
message_warm_order s msg ->reserved_undo_words x s bs tx msg fence first log ->group_pass x s log ->packet_seed x ->saved_message_fields x ->
(beacon_message_entry s /\
forall rc p,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rc) ->memory s rc=panSem.Word p ->
(exists child prev rest,current_chain x child rc ((p,prev)::rest)) /\
forall b len,packet_allocations s p b len ->packet_allocations x p b len /\
exists owns,runtime_tables_owning x bs tx msg fence first owns /\owns b len) \/exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\gas_cell s rec 16=panSem.Word(n2w 2).
Proof.
intros(child & rec & tail & root & stack & Ex & N & Ch & Launch & Pk & ActiveBuf & fp & Fm & Buf)
Head Test Same Protection Pres Replay Tables Order Words Pass Seed (Jx & Fields).
pose proof Protection as(Hi & Keys & _).
pose proof Ex as((Act & Cur & (ew & Empty) & Pl) & _ & (ev1 & rec1 & Act1 & Cur1 & Fr1 & Rlo & Rhi & _)).
unfold active_child in Act,Act1;rewrite Act in Act1;injection Act1 as <-;rewrite Cur in Cur1;injection Cur1 as <-.
assert(Keys4:forall k,List.In k [strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "cur_cont";strlit "ev"] ->
FLOOKUP(globals s)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
assert(Cs:FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Keys by(cbn;tauto);exact Cur).
assert(Ce:FLOOKUP(globals ep)(strlit "cur_cont")=Some(ValWord rec))by(
change(FLOOKUP(globals(state_frame ep))(strlit "cur_cont")=Some(ValWord rec));rewrite <-Same;exact Cs).
assert(Top:w2n rec+104<=scratchEnd)by(destruct Fr1 as(_ & End & _);lia).
assert(R:forall i,i<=104 ->gas_cell s rec i=gas_cell x rec i).
{ intros i L;unfold gas_cell;apply Hi;change(w2n heap_limit)with scratchStart.
assert(S:scratchEnd<dimword 64)by(vm_compute;reflexivity);rewrite frame_slot_offset by lia;lia. }
assert(Nz:gas_cell x rec 16<>panSem.Word(n2w 0)).
{ unfold kind_test in Test;cbn[eval]in Test.
destruct(eval ep (gas_load(strlit "cur_cont")16)) as [[[tag]| | ]|] eqn:L;try discriminate Test.
pose proof(read_cell_word _ _ _ _ (gas_address_eval ep _ rec 16 Ce) L)as E.
change(gas_cell(state_frame ep)rec 16=panSem.Word tag)in E;rewrite <-Same in E.
change(gas_cell s rec 16=panSem.Word tag)in E;rewrite R in E by lia.
intro Z;rewrite Z in E;injection E as <-;discriminate Test. }
destruct(parked_link_parent2 x root stack child rec tail N Ch Pk Nz)
as(parent & prev & kind & message & rest & -> & Link & Nk & Fc & Ord & Gap & Fp & Gp & Bank).
destruct(classic(kind=n2w 2))as[Eq|Kind].
{ right;exists rec;split;[exact Cs|rewrite R by lia;rewrite <-Eq;exact(proj1(proj2(proj2 Link)))]. }
left.
destruct(Fields child rec parent prev kind message rest (conj Act(conj Cur Ch))Link Kind)
as(ParentLinks & Out & Logx & Keep).
assert(Low:scratchStart<=w2n prev)by(destruct Fc as(L & _);lia).
destruct(saved_packet start x s child rec parent prev rest Head Words Pass Seed (conj Act(conj Cur Ch)) Fp Low Keep)as(Cx & Fullx & LowKeep).
destruct(parked_packet x s bs tx msg fence first parent prev Protection Pres Cx Fullx Logx LowKeep)as(C & Full & Logs).
pose proof C as(owns & (hp & os & fs & ws & _ & _ & Limit & _ & _ & FM & MF & FH & _) & _).
assert(FS:w2n fence<=scratchStart)by(change(w2n hp<=scratchStart)in Limit;lia).
destruct(reserved_log_facts s bs pl rows n bo arr tx log builder msg fence first parent prev Fp Full FM FS Logs)as(Own & Floor).
pose proof(proj1(parked_stack_placement x x child parent prev rest Pl ltac:(lia) Bank(fun _ _=>eq_refl)(fun _ _=>eq_refl)))as PlP.
pose proof(parked_parent_placed x fp child rec parent prev rest Fm Buf)as PB.
assert(St:startup_stack s child rec).
{ split;[unfold active_child;rewrite Keys by(cbn;tauto);exact Act|split;[exact Cs|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- exact(placed_stack_kept x s child rec Hi Keys4 Fc Rlo Top Pl). }
assert(Lk:frame_link s rec parent prev kind message).
{ unfold frame_link;rewrite !R by lia;rewrite Hi by exact Rlo;exact Link. }
destruct(Replay(joint_to_reads x bs pl rows n bo arr tx log builder msg fence first Jx))as(Reads & Cells).
pose proof(restored_links x s parent msg Fp Protection Cells ParentLinks)as Links.
assert(Active:child_message_links x child msg).
{ destruct Jx as(_ & (ev0 & r0 & a & b & _ & _ & _ & (Ev & _) & _ & _ & ChildLinks) & _).
unfold active_child in Ev;rewrite Act in Ev;now injection Ev as <-. }
pose proof(reads_to_joint s child rec bs pl rows n bo arr tx log builder msg fence first Tables Order Reads Fc Rlo Ord St
(placed_buffer_kept x s child rec Hi Keys4 Fc Rlo Top ActiveBuf)
(restored_links x s child msg Fc Protection Cells Active))as Joint.
split.
2:{ intros rc p C0 P0;rewrite Cs in C0;injection C0 as <-.
rewrite(proj1 Lk)in P0;injection P0 as <-.
split;[exists child,prev,rest;exact(conj Act(conj Cur Ch))|intros b len Alloc].
assert(K:forall a,owned_packet_cell x parent a ->memory s a=memory x a).
{ intros a A;destruct(N.lt_ge_cases(w2n a)scratchStart)as[L|H];[exact(LowKeep a A L)|exact(Hi a H)]. }
destruct Alloc as[T|(l & cap & Slot & Data & Cap & Small & Heap & ->)].
- pose proof(relocated_back x s parent prev b len Fullx K T)as Old.
destruct Cx as(O & Rt & Seg);split;[now left|exists O;exact(conj Rt(proj1(Seg parent prev(or_introl eq_refl)b len Old)))].
- destruct Fullx as(tab & keys & nodes & ord & max & size & stride & Tab & _).
assert(P:gas_cell x parent 88=panSem.Word l).
{ rewrite <-Slot;unfold gas_cell;symmetry;apply K;left;exists tab;split;[exact Tab|now left]. }
assert(Hd:forall i,List.In i [0;8;16] ->gas_cell s l i=gas_cell x l i).
{ intros i I;unfold gas_cell;apply K;right;exists l;split;[exact P|exists i;auto]. }
rewrite Hd in Data,Cap by(cbn;auto).
split;[right;exists l,cap;auto 8|exact(proj2(Logx l b cap P Data Cap Small Heap))]. }
split;[exact Joint|exists child,rec,parent,prev,kind,message].
assert(Above:w2n child+280<=w2n parent)by lia.
refine(conj St(conj Lk(conj Kind(conj Above(conj _ (conj Fp(conj Low(conj Gp(conj Links(conj _ (conj _ (conj C(conj Full(conj Own (conj Floor Logs))))))))))))))).
- apply suspend_placed_stack;exact(placed_stack_kept x s parent rec Hi Keys4 Fp Rlo Top PlP).
- exact(placed_buffer_kept x s parent rec Hi Keys4 Fp Rlo Top PB).
- exact(suspended_kept x s parent rec Hi Fp Rlo Top Out).
Qed.
End Parked.
End QaQV.

Module QcxQ.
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
Import QT QN QU Qlk Qng QQ QBk QyT Qa0 Qa1 Qm1 Qmh QgB.
Import asm.
Import panLang.
Open Scope N_scope.

Import QD6 Qli Qhx QtE QqZ Qrz Qvi QbV.

Import QvQ QcG QrL QrO QgF QaF QaO QdG.
Import QaT Qat Qfn Qaj QaC.
Import QaI Qa6.
Import Qhz.
Local Opaque evaluate.
Import Qmy.


Import QhG.

Import QY QZ QgP Qax QgO QgS QaM QfG.
Import alignment.
Local Opaque guest_table.

Import Qaq.

Import QcY.
Import QlY Qcn.
Import QwC QjA QlA QbH Qne QJ Qau.
Import Qc2.
Import Qac.
Import QIf QI3 Qcu QdN Qt8 QjJ QaK QbL QeP.
Import QED QNX Qvw Q3e QMN Qmt QjL QiW Qbf Qfs Qaa Qaf.
Import QqX Qg1 Qea Qcs Qel QdV QbC QaB Qba Qmd Qyn.
Import QLb QZ.
Import QNF QtP QsD Qnz Qab Q3V Ql7.
Import Qb5 QIP QaW Qbo Qah Qnu QY QZm.
Import Q5N QK6 Q5p QQa QLR Qwf QMU Q5w Qvg Qug Qm2.
Theorem valid_message_result_entry {F} root(start s t:state 64 F) p ev rec r bs pl rows n bo arr tx log builder msg fence first:
(p=failed_message_arm \/p=returned_message_arm) ->mapped s ->frame_record ev ->reached root start p s ->
(forall f u,(f=rollback_child_call \/f=incorporate_success_call) ->reached root start f s ->
evaluate(f,s)=(None,u) ->(indexed_stack_state u ev rec bs pl rows n bo arr tx log builder msg fence first /\ valid_return_buffer u ev bs pl rows n bo arr tx log builder msg fence first)) ->
evaluate(p,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
exists q u,(q=failed_message_result \/q=cleanup_result) /\reached root start q u /\
(indexed_stack_state u ev rec bs pl rows n bo arr tx log builder msg fence first /\ valid_return_buffer u ev bs pl rows n bo arr tx log builder msg fence first) /\evaluate(q,u)=(r,t).
Proof.
intros Which M Fr Site Keep Run Flow;destruct Which as[->| ->].
- rewrite failed_message_code in Run,Site.
destruct(cleanup_step_then rollback_child_call _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) Run Flow)as(a & Roll & After).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as AtRoll.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Roll))as AfterRoll.
pose proof(mapped_preserved _ _ _ _ Roll M)as Ma.
destruct(cleanup_step_then child_merge_call _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 Ma) After Flow)as(b & Merge & Next).
pose proof(reached_child _ _ _ _ _ _ AfterRoll(seq_right_run _ _ _ _ Merge))as AfterMerge.
destruct(cleanup_step_then refund_if_charged _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma)) Next Flow)as(c & Refund & End).
assert(Account:evaluate(failed_accounting,a)=(None,c)).
{ unfold failed_accounting;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
exists failed_message_result,c;split;[now left|split;[eapply reached_child;[exact AfterMerge|exact(seq_right_run _ _ _ _ Refund)]|split;[|exact End]]].
destruct(Keep _ a (or_introl eq_refl) AtRoll Roll)as(Ia & Va);split.
+ exact(failed_accounting_index a c ev rec None _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr Ia Account).
+ exact(accounting_valid_buffer a c None ev _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr (proj1(proj1 Ia)) Va Account).
- destruct(cleanup_step_then incorporate_success_call _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) Run Flow)as(a & Merge & End).
exists cleanup_result,a;split;[now right|split;[eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Merge)]|split;[|exact End]]].
apply(Keep incorporate_success_call a (or_intror eq_refl));[eapply reached_child;[exact Site|apply seq_left_run]|exact Merge].
Qed.

Theorem valid_message_arm {F} root(start s t:state 64 F) p child ev rec r bs pl rows n bo arr tx log builder msg fence first:
(p=failed_message_arm \/p=returned_message_arm) ->mapped start ->mapped s ->frame_record ev ->has_word s(strlit "child")child ->reached root start p s ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->valid_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->
(forall f u,((f=rollback_child_call /\ ~unchanged_access_tables s child) \/
(f=incorporate_success_call /\ ~empty_merge_collections s child ev)) ->reached root start f s ->
evaluate(f,s)=(None,u) -> indexed_stack_state u ev rec bs pl rows n bo arr tx log builder msg fence first /\ valid_return_buffer u ev bs pl rows n bo arr tx log builder msg fence first) ->
evaluate(p,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first /\ valid_return_buffer t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Which M0 M Fr Ch At I V Changed Run Flow.
destruct(valid_message_result_entry root start s t p ev rec r bs pl rows n bo arr tx log builder msg fence first Which M Fr At)as(q & u & Q & Visit & [Iu Vu] & Result);try assumption.
{ intros f u [->| ->] Site E.
- destruct(classic(unchanged_access_tables s child))as[[A B]|No].
+ split;[exact(unchanged_rollback_index s u child ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Ch A B I E)|exact(unchanged_rollback_valid s u ev child _ _ _ _ _ _ _ _ _ _ _ _ M Ch (conj A B) V E)].
+ apply(Changed rollback_child_call u);auto.
- destruct(classic(empty_merge_collections s child ev))as[Empty|No].
+ split;[destruct Empty as(Gap & logs & tab & L & T & LC & TC);exact(empty_success_call_index s u child ev rec logs tab _ _ _ _ _ _ _ _ _ _ _ _ M Ch Fr Gap L T LC TC I E)|exact(empty_success_valid s u ev child _ _ _ _ _ _ _ _ _ _ _ _ M Fr (proj1(proj1 I)) Ch Empty V E)].
+ apply(Changed incorporate_success_call u);auto. }
exact(message_result_valid_buffer u t q ev rec r _ _ _ _ _ _ _ _ _ _ _ _ Q (path_mapped _ _ _ _ M0 Visit) Fr Iu Vu Result Flow).
Qed.
End QcxQ.

Module Qdif.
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
Import QaF QaO QT QN Qqj Qg0 Qaj Qa1.
Open Scope N_scope.
Import QU QQ QY QhG Qc0 Qaq QbD Qq2 QuC.
Import Qkf Qhf QaI QaC Qa6 Qa0 QaM.
Import Qo3 Qrr QmZ QaT Qau QJ Qfn QrD.
Import Qlm Qqe Qr2 QaL Qbu Qb7 Qag Qcc QuK Qk1 QbA Qa5 Qbs Qat Qez Qcv Qem QlU Qao.
Import Qti.
Import alignment.
Import Qu7 Qvv QvI Qaf Qab Qaa Qax QbE QdT Qft Qak QZ Qg8 Qjo QbL Qqe QG QbS QJ.
Import SourceSemantics Parameters.
Import Qu8 Qtn.
Import Qt1 Qw6 Qwd Qvr Qad Qca.
Import QaW QcY Qqw Qkq Qcu Qbi Qbg QqE Qvl Qv6 Qeg Qf8 Qc6 Qi7 Qv1 Qah ProtectedGlobal Qar QaX Qef Qb0.
Import Qyo QgV Qt3 Qy5 Qhb.
Import Qzy QfC.
Import QmQ Qzq Qks.
Import QrT.
Import Qac Qag.
Import Qzr QmY Qjp.
Import Qur Qp7 QmM QaL Qbu Qqr.
Import Qxn Qb5 Qre Qxd Qan Qbt.
Import QwA QEC.
Import QJl QGY.
Import QIc Qic.
Import QXc.

Import QJp.
Import QaK Qmy QZ QU Qct QLb QdT QdN QbA Qc0.
Lemma requested_parent_copy_range {F}(s:state 64 F)parent size:
mapped s ->frame_record parent ->active_child s parent ->placed_stack s parent ->
has_word s(strlit "out_size")size ->
(size=n2w 0 \/eval s(child_gas_load 128)=Some(ValWord(n2w 0)) \/
(placed_frame_buffer s parent /\exists off,has_word s(strlit "out_start")off /\
w2n off+w2n size<=w2n(load_table(memory s)parent 32))) ->
selected_output_range s scratchStart(w2n parent).
Proof.
intros M Fr Active Stack Size Cases;exists size;split;[exact Size|intros len Len].
destruct Cases as[->|[Zero|((fp & Fp & Low & Length & Capacity) & off & Off & Fit)]].
- left;apply N.min_0_l.
- rewrite Zero in Len;injection Len as <-;left;apply N.min_0_r.
- destruct Stack as(b & sp & cap & saved & top & _ & _ & _ & _ & _ & _ & _ & _ & Saved & _ & Order & Roof).
rewrite Fp in Saved;injection Saved as <-.
set(base:=load_table(memory s)parent 24)in *.
right;exists base,off;split.
+ exact(frame_slot_read s parent 24 base Active (scalar_frame_access s parent 24 M Fr ltac:(lia) eq_refl)(load_cell_word s parent 24)).
+ split;[exact Off|].
assert(Add:w2n(base+off)%w=w2n base+w2n off).
{ rewrite <-(n2w_w2n off)at 1;apply frame_slot_offset;pose proof(w2n_lt parent);lia. }
rewrite Add;lia.
Qed.
End Qdif.

Module Qcai.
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
Import QN QU Qaq QQ QJ QZ QaK QaG Qnz Qc6 QpV Qmd Qct QLb QpX Qr0 Qas.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Q43 QcxQ Q5x Qdif Qy8 QgK QK6 QsD QbE Ql7 QY QPC QaF QaO QJE QtM QKt Qnu Q1d.
Theorem beacon_output_range {F}(head s u v:state 64 F) child parent previous rec p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
joint_live bs pl rows n bo arr tx log builder msg fence first s ->active_child s child ->
frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
child_message_links s parent msg ->
mapped u ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer u parent ->holds(suspended_output parent rec)(memory s) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G u ->
w2n child+280<=w2n parent ->
(forall hp old fresh warm,indexed_lookup_layout u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
let P:=beacon_success_cells bs tx msg ((old++fresh)++warm)parent fence in
owned_merge_log u parent P /\repayment_union_sites u P) ->
has_word u(strlit "out_start")(load_table(memory s)rec 72) ->has_word u(strlit "out_size")(load_table(memory s)rec 80) ->
(p=failed_message_arm \/p=returned_message_arm) ->evaluate(p,u)=(None,v) ->
selected_output_range v scratchStart(w2n parent).
Proof.
intros builder G Joint Ch Fr Low Gap Parent M Name Active Buf SO View Pl Bo Gu Above Sites Hoff Hsize Which Arm.
pose proof View as View';injection View' as Mem Dom Be.
destruct SO as(Zero & _ & Win).
assert(Valid:valid_return_buffer u parent bs pl rows n bo arr tx log builder msg fence first)
by(left;unfold gas_cell;rewrite Mem;exact Zero).
assert(Prefix:forall f z,(f=rollback_child_call \/f=incorporate_success_call) ->evaluate(f,u)=(None,z) ->
indexed_stack_state z parent previous bs pl rows n bo arr tx log builder msg fence first /\
valid_return_buffer z parent bs pl rows n bo arr tx log builder msg fence first /\parent_memory_preserved u z parent).
{ intros f z Case Run.
assert(Post:indexed_stack_state z parent previous bs pl rows n bo arr tx log builder msg fence first /\
valid_return_buffer z parent bs pl rows n bo arr tx log builder msg fence first /\
(forall i,buffer_offset i ->gas_cell z parent i=gas_cell u parent i)).
{ destruct Case as[->| ->].
- destruct(source_work_total statement_steps rollback_child_call u)as(k & W).
destruct(switched_access_rollback s u z child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Run W)as(_ & _ & Iz & Vz & High & _).
split;[exact Iz|split;[exact Vz|]].
pose proof Fr as(Pf & Roof & _);change(w2n parent+280<=2965299200)in Roof.
intros i Off;unfold gas_cell;rewrite Mem;apply High;destruct Off as[->|[->| ->]];
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(beacon_success_merge head u z child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
M Fr Above Name Active Pl Bo Gu Sites Run)as(_ & Iz & Fields).
split;[exact Iz|split].
+ left;rewrite Fields by(unfold success_parent_fields;cbn;tauto);unfold gas_cell;rewrite Mem;exact Zero.
+ intros i Off;apply Fields;destruct Off as[->|[->| ->]];unfold success_parent_fields;cbn;tauto. }
destruct Post as(Iz & Vz & B);split;[exact Iz|split;[exact Vz|split;[exact B|]]].
apply(buffer_fields_transfer u z parent);[|exact B].
exact(pre_keys f u z None(proj1 M) ltac:(destruct Case as[->| ->];cbn;tauto) Run _ (or_introl eq_refl)). }
destruct(message_arm_parent_memory u v p parent previous None bs pl rows n bo arr tx log builder msg fence first Which M Fr Prefix Arm (or_introl eq_refl))as(Fields & Transfer).
assert(Pair:indexed_stack_state v parent previous bs pl rows n bo arr tx log builder msg fence first /\valid_return_buffer v parent bs pl rows n bo arr tx log builder msg fence first).
{ refine(valid_message_arm p u u v p child parent previous None bs pl rows n bo arr tx log builder msg fence first Which M M Fr Name (reached_root _ _) Active Valid _ Arm (or_introl eq_refl)).
intros f z Case _ Run;destruct(Prefix f z ltac:(tauto) Run)as(A & B & _);auto. }
destruct Pair as(((Ev & Cur & Emp & StackP) & Handles) & Vw).
assert(Words:forall key,(key=strlit "out_start" \/key=strlit "out_size") ->FLOOKUP(locals v)key=FLOOKUP(locals u)key).
{ intros key Keys;refine(frame_slot_sound key p _ u v None Arm Logic.I);destruct Keys as[->| ->],Which as[->| ->];vm_compute;reflexivity. }
apply(requested_parent_copy_range v parent (load_table(memory s)rec 80) (mapped_preserved _ _ _ _ Arm M) Fr Ev StackP).
- unfold has_word;rewrite Words by auto;exact Hsize.
- destruct Win as[Z|Fit];[now left|right;right;split;[exact(Transfer Buf)|]].
exists(load_table(memory s)rec 72);split;[unfold has_word;rewrite Words by auto;exact Hoff|].
unfold load_table;unfold gas_cell in Fields;rewrite Fields by(unfold buffer_offset;auto);rewrite Mem;exact Fit.
Qed.
End Qcai.

Module Qafi.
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
Import QT QN QU Qlk Qng QQ QBk QyT Qa0 Qa1 Qm1 Qmh QgB.
Import asm.
Import panLang.
Open Scope N_scope.

Import QD6 Qli Qhx QtE QqZ Qrz Qvi QbV.

Import QvQ QcG QrL QrO QgF QaF QaO QdG.
Import QaT Qat Qfn Qaj QaC.
Import QaI Qa6.
Import Qhz.
Local Opaque evaluate.
Import Qmy.


Import QhG.

Import QY QZ QgP Qax QgO QgS QaM QfG.
Import alignment.
Local Opaque guest_table.

Import Qaq.

Import QcY.
Import QlY Qcn.
Import QwC QjA Ql7 QlA Qbo QbH Qne QJ Qau.
Import Qc2 Qnu.
Import Qac.
Import QIf QdT QbE.
Theorem message_parent_saved_words {F} (s t:state 64 F) child rec parent previous kind msg result :
result<>Error ->
FLOOKUP (globals s) (strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP (globals s) (strlit "ev")=Some(ValWord child) ->
frame_link s rec parent previous kind msg -> kind<>n2w 2 ->
evaluate(function_body guestFn_finish_child,s)=(Some result,t) ->
exists (u last:state 64 F),reached finish_body s finish_dispatch u /\FLOOKUP (globals u) (strlit "ev")=Some(ValWord parent) /\
FLOOKUP (globals u) (strlit "cur_cont")=Some(ValWord previous) /\
has_word u (strlit "child") child /\ has_word u (strlit "kind") kind /\
has_word u (strlit "msg") msg /\ state_frame u=state_frame(switch_parent s parent previous) /\
evaluate(finish_dispatch,u)=(Some result,last) /\ state_frame last=state_frame t /\
code u=code s /\ memaddrs u=memaddrs s /\
has_word u(strlit "child_mark")(load_table(memory s)rec 48) /\
has_word u(strlit "child_mem_mark")(load_table(memory s)rec 56) /\
has_word u(strlit "out_start")(load_table(memory s)rec 72) /\
has_word u(strlit "out_size")(load_table(memory s)rec 80) /\
(forall flag,gas_cell s rec 64=panSem.Word flag -> has_word u (strlit "new_account_charged") flag).
Proof.
intros OK Rec Child (Parent & Prev & Kind & Msg) NotCreate E.
pose proof(reached_root finish_body s) as Path.
destruct (decl_result_reached_frame _ _ _ _ _ _ _ _ _ OK Path E) as (r & z & R & Step & Body & M0);clear Path;rename Step into Path;change (FLOOKUP (globals s) (strlit "cur_cont")=Some r) in R;rewrite Rec in R;injection R as <-.
destruct (decl_result_reached_frame _ _ _ _ _ _ _ _ _ OK Path Body) as (c & z' & C & Step & Body' & M1);clear Path;rename Step into Path;change (FLOOKUP (globals s) (strlit "ev")=Some c) in C;rewrite Child in C;injection C as <-.
assert (P0:gas_cell s rec 0=panSem.Word parent) by (unfold gas_cell;rewrite (proj1 WORD_ADD_0);exact Parent).
Ltac read_saved_binding rec E i cell site ok :=
let val:=fresh "value" in let z:=fresh "result_state" in let V:=fresh "read" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct (decl_result_reached_frame _ _ _ _ _ _ _ _ _ ok site E) as (val & z & V & Step & T & Mem);clear site;rename Step into site;
lazymatch type of V with eval ?st _=Some _=>
let H:=fresh "record" in assert (H:has_word st (strlit "rec") rec) by
(unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);
pose proof (record_value st rec i _ val H cell V) as Eq;subst val;clear H V
end;clear E;rename T into E.
read_saved_binding rec Body' 0 P0 Path OK. read_saved_binding rec Body' 16 Kind Path OK. read_saved_binding rec Body' 40 Msg Path OK.
destruct (decl_result_reached_frame _ _ _ _ _ _ _ _ _ OK Path Body') as (refund & rz & ReadRefund & Step & RefundBody & RM);clear Path;rename Step into Path.
assert (Refund:forall flag,gas_cell s rec 64=panSem.Word flag -> refund=ValWord flag).
{ intros flag W;lazymatch type of ReadRefund with eval ?st _=Some _=>
apply (record_value st rec 64 flag refund);[unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact W|exact ReadRefund] end. }
clear Body';rename RefundBody into Body'.
read_saved_binding rec Body' 48 (load_cell_word s rec 48) Path OK.
read_saved_binding rec Body' 56 (load_cell_word s rec 56) Path OK.
read_saved_binding rec Body' 72 (load_cell_word s rec 72) Path OK.
read_saved_binding rec Body' 80 (load_cell_word s rec 80) Path OK.
do 1 (let val:=fresh "field" in let z:=fresh "last" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct (decl_result_reached_frame _ _ _ _ _ _ _ _ _ OK Path Body') as (val & z & _ & Step & T & Mem);clear Path;rename Step into Path;clear Body';rename T into Body').
lazymatch type of Body' with evaluate(_,?st)=_=>set (entry:=st) in Body' end.
assert (Words:has_word entry (strlit "rec") rec /\ has_word entry (strlit "child") child /\
has_word entry (strlit "kind") kind /\ has_word entry (strlit "msg") msg /\ has_word entry (strlit "parent") parent)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct Words as (Re & Ch & K & M & P).
assert (Skip:eval entry (Cmp Equal (Var Local(strlit "kind")) (Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn [eval];rewrite K;cbn [ValWord word_cmp];unfold bool_decide;destruct (decide _);congruence || reflexivity. }
assert(Pre:evaluate(creation_finish_prefix,entry)=(None,entry)).
{ unfold creation_finish_prefix;cbn[drop_declarations function_body guestFn_finish_child body];rewrite evaluate_eqn;cbn[evaluate_body];rewrite Skip;change(evaluate(panLang.Skip,entry)=(None,entry));rewrite evaluate_eqn;reflexivity. }
lazymatch type of Body' with evaluate(Seq ?q ?rest,_) = _ =>
change q with creation_finish_prefix in Body';
pose proof(reached_child _ _ _ _ _ _ Path (seq_right_run creation_finish_prefix rest entry entry Pre))as Visit end.
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate,Pre in Body';rename Body' into After.
lazymatch type of After with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_assignment_result _ _ _ rest entry _ _ OK After) as (u & SetEv & Next);pose proof(reached_child _ _ _ _ _ _ Visit (seq_right_run _ _ _ _ SetEv)) as V1 end.
rewrite evaluate_eqn in SetEv;cbn [evaluate_body eval] in SetEv;rewrite P in SetEv;destruct(is_valid_value _ _ _ _) in SetEv;[injection SetEv as <-|discriminate SetEv].
lazymatch type of Next with evaluate(Seq ?q ?rest,?ps)=_=>destruct(seq_assignment_result _ _ _ rest ps _ _ OK Next) as (d & SetRec & Dispatch);
pose proof(reached_child _ _ _ _ _ _ V1 (seq_right_run _ _ _ _ SetRec)) as V2 end.
rewrite evaluate_eqn in SetRec;cbn [evaluate_body] in SetRec.
lazymatch type of SetRec with context[eval ?st ?e]=>destruct(eval st e) as [v|] eqn:Read in SetRec end;[|discriminate SetRec].
pose proof(record_value _ rec 8 previous v Re Prev Read) as ->.
destruct(is_valid_value _ _ _ _) in SetRec;[injection SetRec as <-|discriminate SetRec].
lazymatch type of Dispatch with evaluate(_,?ds)=(_,?z)=>exists ds,z end.
split;[exact V2|];cbn [set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity;try congruence.
all:try solve[unfold has_word;cbn[set_kvar set_global set_globals locals];unfold entry;cbn[set_global set_globals set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity].
intros flag W;unfold has_word;cbn [set_kvar set_global set_globals locals];unfold entry;cbn [set_global set_globals set_var set_locals locals];rewrite !FLOOKUP_UPDATE;rewrite (Refund flag W);reflexivity.
Qed.
End Qafi.

Module QbV2.
Import Qa4k QaFJ QaXR Qap.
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
Import QN Qaq QQ QaG Qc6 QpV Qmd Qct QpX Qr0 Qas Q43 QgK QY QT Qcai Q2B Qafi QIf QcY QED Qc2 Qhl Qip QMP Qcu QaCe Q4y Qlj QeP Qby.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Theorem beacon_message_finish {F}(head s t:state 64 F) child rec parent previous kind message result bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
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
evaluate(function_body guestFn_finish_child,s)=(Some result,t) ->G t.
Proof.
intros builder G M Gs Joint Stack Link Kind Above Saved Fr Low Gap Parent Buf SO Pl Bo C Pk Logs Floor Flow Run.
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
assert(Gl:G last).
{ refine(beacon_owned_dispatch head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
finish_body s s u last kind child parent previous rec result (w2n parent) Joint (proj1 Stack) Fr Low Gap Parent Mu Ch Ev Iu Bu SO View
Pl Bo Gu Ki Kind At ltac:(change(dimword 64)with 18446744073709551616;lia) _ Above Sites Flow Dispatch).
intros p v Which _ Arm.
exact(beacon_output_range head s u v child parent previous rec p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Joint (proj1 Stack) Fr Low Gap Parent Mu Ch Iu Bu SO View Pl Bo Gu Above Sites Off Size Which Arm). }
split.
- eapply beacon_runtime_frame;[exact(eq_sym End)|exact(proj1 Gl)].
- exact(driver_orders_memory bs pl bo msg tx head last t (f_equal (@memory _ _) (eq_sym End))(proj2 Gl)).
Qed.
End QbV2.

Module Qdig.
Import QaE.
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
Import QY.
Import asm.
Import QQ.
Import Qad.
Import QZ.
Import Qar Qam QY.
Import alignment.
Import Qjd.
Import QcwO Qbe Qb8 QtD Qdi Qar Qam Qa2 Qaw Qa3 QaR QZ QY QaJ Qaq.
Import Parameters.
Import QpG Qq6 Qarl QEh.
Theorem floored_warm_truncate {F}(s t:state 64 F)child ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:
mapped s ->has_word s(strlit "child")child ->frame_record child ->
w2n log+journal_bytes<=w2n tx ->
floored_live s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->
linked_slot s msg 152 ->linked_slot s msg 160 ->
gas_cell s child 168=gas_cell s msg 152 ->gas_cell s child 176=gas_cell s msg 160 ->
evaluate(function_body guestFn_rollback_child_access,s)=(Some(panSem.Return ret),t) ->
floored_live t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros M Ch Fr After Live L152 L160 C168 C176 Run.
pose proof Live as(_ & (_ & _ & _ & _ & _ & _ & RT & _) & _).
set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Cover:forall b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->owns b len)by auto.
pose proof RT as(hp & old & fresh & warm & Hp & Al & Lim & BsTx & TxF & FM & MF & FH & Bs & Ts & Bo & Bf & Bw & G & U & OB).
unfold message_access_rows in Bw.
inversion Bw as[|xA wA lA wl RepA Bw2];subst.
inversion Bw2 as[|xK wK lK wl2 RepK Bw3];subst.
inversion Bw3;subst.
set(members:=(old++fresh)++[wA;wK])in *.
assert(Layout:runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh[wA;wK]).
{ refine(conj Hp(conj Al(conj Lim(conj BsTx(conj TxF(conj FM(conj MF(conj FH(conj Bs(conj Ts(conj Bo(conj Bf(conj Bw(conj(group_owners_weaken s hp _ _ _ Cover G)(conj U(fun b len X=>OB b len(Cover b len X))))))))))))))))). }
assert(IA:List.In wA members)by(apply in_or_app;right;left;reflexivity).
assert(IK:List.In wK members)by(apply in_or_app;right;right;left;reflexivity).
assert(Ne:table_address wA<>table_address wK)by exact(nodup_pair_distinct _ _ _ U).
pose proof RepA as((_ & SA0) & _ & _);pose proof RepK as((_ & SK0) & _ & _);cbn[record_offset]in SA0,SK0.

destruct(L152 hp Hp)as(r1 & S1 & T1).
assert(E1:r1=wA).
{ apply(nodup_same_member members);[exact U| |exact IA|].
- exact(linked_slot_in_items s bs pl rows n bo arr tx log _ msg fence first hp old fresh[wA;wK]msg 152 176 r1 Layout ltac:(cbn;tauto)S1(proj1 T1)).
- rewrite S1 in SA0;injection SA0 as E;exact E. }
subst r1.
destruct(L160 hp Hp)as(r2 & S2 & T2).
assert(E2:r2=wK).
{ apply(nodup_same_member members);[exact U| |exact IK|].
- exact(linked_slot_in_items s bs pl rows n bo arr tx log _ msg fence first hp old fresh[wA;wK]msg 160 176 r2 Layout ltac:(cbn;tauto)S2(proj1 T2)).
- rewrite S2 in SK0;injection SK0 as E;exact E. }
subst r2.
assert(SA:gas_cell s child 168=Word(table_address wA))by(rewrite C168;exact S1).
assert(SK:gas_cell s child 176=Word(table_address wK))by(rewrite C176;exact S2).
pose proof(frame_record_excludes_row s hp wA child Fr (proj1 T1) Lim)as K176.
destruct(rollback_access_runtime s t child ret hp owns members wA wK M Ch G U IA IK Ne T1 T2 SA SK K176 Run)as(Gt & TAt & TKt & Dt & Bt & Keep & Keys).
pose proof(rollback_access_writes s t child ret hp owns members wA wK M Ch G IA IK Ne T1 T2 SA SK K176 Run)as W.
assert(Hpt:heap_ptr_at t hp)by(unfold heap_ptr_at in *;rewrite Keys by(cbn;tauto);exact Hp).
assert(Bst:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Keys by(cbn;tauto);exact Bs).
assert(Tst:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Keys by(cbn;tauto);exact Ts).
assert(Ht0:forall hp0,heap_ptr_at t hp0 ->hp0=hp)by(intros hp0 H0;unfold heap_ptr_at in *;rewrite Hpt in H0;inversion H0;reflexivity).
assert(Fit80:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Fit72:w2n tx+72<=dimword 64)by(pose proof(w2n_lt fence);lia).
assert(Fit176:w2n msg+176<=dimword 64)by(pose proof(w2n_lt first);lia).
assert(OwnBs:owns bs 80)by(apply Cover;left;left;left;auto).
assert(OwnTx:owns tx 72)by(apply Cover;left;right;auto).
assert(OwnMsg:owns fence(w2n first-w2n fence))by(apply Cover;right;split;reflexivity).
assert(Fbs:table_bindings_frame s t bs 80)by(split;[exact Dt|intros a C;exact(Keep bs 80 a OwnBs C)]).
assert(Ftx:table_bindings_frame s t tx 72)by(split;[exact Dt|intros a C;exact(Keep tx 72 a OwnTx C)]).
assert(Fmsg:table_bindings_frame s t msg 176).
{ split;[exact Dt|intros a C;apply(Keep fence(w2n first-w2n fence)a OwnMsg);unfold contained_word in *;lia]. }
assert(Bot:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 Fit80);[|exact Fbs|exact Bo].
intros row Irow;apply in_app_or in Irow as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity]. }
assert(Bft:List.Forall2(represents_block_row t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 Fit72);[|exact Ftx|exact Bf].
intros row Irow;unfold tx_rows in Irow;cbn[List.In]in Irow;repeat destruct Irow as[<-|Irow];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Bwt:List.Forall2(represents_block_row t msg)message_access_rows[wA;wK]).
{ apply(transfer_table_bindings s t msg _ _ 176 Fit176);[|exact Fmsg|exact Bw].
intros row Irow;cbn[message_access_rows List.In]in Irow;destruct Irow as[<-|[<-|[]]];cbn;lia. }
assert(New:runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first hp old fresh [wA;wK]).
{ exact(conj Hpt(conj Al(conj Lim(conj BsTx(conj TxF(conj FM(conj MF(conj FH(conj Bst(conj Tst(conj Bot(conj Bft(conj Bwt(conj Gt(conj U OB))))))))))))))). }
destruct Live as(prior & (rn & L & Live) & Floor).
refine(floored_cold_rows s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp hp old fresh [wA;wK] L
(ex_intro _ prior(conj(ex_intro _ rn Live)Floor)) Layout New (N.le_refl _) After Dt Bt
(fun k I=>Keys k ltac:(cbn in I|-*;tauto)) (fun a=>Keep tx 72 a OwnTx)
(fun a=>Keep log journal_bytes a ltac:(apply Cover;left;left;right;right;right;left;right;split;reflexivity)) _).
intro Ext.
destruct(Ext hp old fresh [wA;wK] Layout)as(Gr & Sep).
assert(Cold:forall q,List.In q (L++fresh) ->forall b len cell,instance_segments q b len ->contained_word b len cell ->memory t cell=memory s cell).
{ intros q I.
assert(Q:List.In q(L++members)).
{ apply in_or_app;apply in_app_or in I as[I|I];[now left|right;apply in_or_app;left;apply in_or_app;now right]. }
assert(Diff:forall z,List.In z[wA;wK] ->table_address q<>table_address z).
{ intros z Z;apply in_app_or in I as[I|I].
- apply(Sep q z I);apply in_or_app;now right.
- apply(nodup_app_distinct (old++fresh)[wA;wK] q z U);[apply in_or_app;now right|exact Z]. }
exact(writes_apart_cells _ _ wA wK q W
(proj2 Gr q wA Q (in_or_app _ _ _(or_intror IA))(Diff wA ltac:(now left)))
(proj2 Gr q wK Q (in_or_app _ _ _(or_intror IK))(Diff wK ltac:(right;now left)))). }
split;[|exact Cold].
intros h o f w Lay.
pose proof Lay as(H & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tr & Wa & G2 & _).
rewrite(Ht0 h H)in *.
assert(O:o=old).
{ apply(rows_unique t bs _ hp hp o old Bl Bot);intros q I;
[refine(proj1(proj1 G2 q _))|refine(proj1(proj1 Gt q _))];apply in_or_app;left;apply in_or_app;now left. }
assert(Ff:f=fresh).
{ apply(rows_unique t tx _ hp hp f fresh Tr Bft);intros q I;
[refine(proj1(proj1 G2 q _))|refine(proj1(proj1 Gt q _))];apply in_or_app;left;apply in_or_app;now right. }
assert(Ww:w=[wA;wK]).
{ apply(rows_unique t msg _ hp hp w [wA;wK] Wa Bwt);intros q I;
[refine(proj1(proj1 G2 q _))|refine(proj1(proj1 Gt q _))];apply in_or_app;now right. }
subst o f w;split;[split;[|exact(proj2 Gr)]|exact Sep].
intros q I;apply in_app_or in I as[I|I];[|exact(proj1 Gt q I)].
destruct(proj1 Gr q(in_or_app _ _ _(or_introl I)))as((Base & Width & Wide & Rep) & Apart).
split;[|exact Apart];split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame s t hp hp _ _ _ (table_lanes q)_ Rep(N.le_refl _)Width eq_refl Dt Bt).
exact(Cold q(in_or_app _ _ _(or_introl I))).
Qed.
End Qdig.

Module QckF.
Import QbH.
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QLS QBt QGD QRL Qbt Qa4 QaK QbL QN QT QJ Qab QQ QaE QiL ProtectedGlobal QdO Qan Qaw Qas Qf2 Qkx QkK QbS Qad Qae Qaq.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qq6 QaFG QkW QeK QKL Qag Qn8.
Import Q2n.
Theorem floored_live_keys {F}(x y:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:
floored_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->
memory y=memory x ->memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs";strlit "heap_ptr"] ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
floored_live y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros Live Mem Dom Byt Keys Before After.
pose proof Live as(pr0 & (rn0 & L0 & N0 & C0 & D0 & T0 & R & O0) & _).
pose proof R as(hp & old & fresh & warm & H & Al & Lim & _).
apply(floored_live_heap x y hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Live);[|apply Keys;cbn;tauto..|exact Before|exact After].
constructor;try assumption.
- unfold heap_ptr_at in *;rewrite Keys by(cbn;tauto);exact H.
- split;[lia|exact Lim].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a _;rewrite Mem;reflexivity.
Qed.
Lemma floored_store_sound {F} root(start:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo de dv:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall x dst v,reached root start(panLang.Store de dv)x ->floored_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->
eval x de=Some(ValWord dst) ->eval x dv=Some v ->forall y,w2n y+8<=w2n heap_limit ->misses_words y dst(flatten v)) ->
preserves_phrase root start(fun x=>floored_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo)(panLang.Store de dv).
Proof.
intros Before After Placed x r z At L E Flow.
destruct r as[res|];[destruct res;cbn in Flow;try contradiction;
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;discriminate E|].
destruct(store_eval_frame x z de dv E)as(Lc & G & C & Keep).
pose proof L as(pr0 & (rn0 & L0 & N0 & C0 & D0 & T0 & R & O0) & _).
pose proof R as(hp & old & fresh & warm & Hp & Al & Lim & _).
apply(floored_live_heap x z hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L);[|rewrite G;reflexivity..|exact Before|exact After].
constructor;try assumption.
- unfold heap_ptr_at;rewrite G;exact Hp.
- split;[lia|exact Lim].
- rewrite G;reflexivity.
- rewrite G;reflexivity.
- exact(proj1(evaluate_invariants _ _ _ _ E)).
- exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))).
- intros a Ba;apply Keep;intros dst v De Dv;exact(Placed x dst v At L De Dv a ltac:(change(w2n hp<=w2n heap_limit)in Lim;lia)).
Qed.
Theorem floored_restore_invocation {F} root(start:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo site args:
mapped start ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->
message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
preserves_invocation root start(fun x=>floored_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo)
site(strlit "state_restore")args.
Proof.
intros Ms Tx Ord Low Regs Before After s p ls rt r t At Live En Run Fin.
pose proof(path_mapped _ _ _ _ Ms At)as M.
pose proof(restore_lookup s args p ls rt(proj1 M)En)as ->.
destruct r as[[| | | |v|tag exn|evt]|];cbn in Fin;try contradiction.
- destruct(restore_exit _ _ _ Run)as(w & W & _ & ->).
apply(floored_live_frame w(empty_locals w) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _);[reflexivity|].
match type of W with witer _ _ ?st _=>set(e:=st)in W end.
destruct(floored_live_frame s e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live)as(prior & (rn & L & N & Cap & D & T & R & O & E & Cv) & Floor).
exists prior;split;[|exact Floor].
assert(Me:mapped e)by exact M.
exact(restore_head_live_p e w tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first L
Me Tx Ord Low Cap N D T Regs Before After R O E Cv W).
- subst tag;exfalso.
refine(evm_free_sound(function_body guestFn_state_restore,set_locals ls(dec_clock s))(proj1 M)_ _ _ Run exn eq_refl).
exact(quiet_callee s _ args _ ls rt(proj1 M)En restore_quiet).
Qed.
Import Q1I Qmg Qa9 Qbc.
Local Definition binding_check f:=forallb(fun k=>globals_check k(routine_keeps_global k 6)(ep_bodyof f))journal_binding_keys.
Local Example nonjournal_finish:forallb(fun f=>match classify_finish f with
|finish_other=>true|_=>binding_check f end)finish_names=true.
Proof. vm_compute;reflexivity. Qed.

Section Finish.
Context {F:Type}(root:prog 64)(start:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)
(builder:builder_region)(msg fence first:word 64)(lo:N).
Let P:=fun x:state 64 F=>floored_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Lemma floored_transfer(x y:state 64 F):w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Proof.
intros Before After E D B L;apply(floored_live_keys x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L(f_equal fst E)D B);[|exact Before|exact After].
intros k _;rewrite(f_equal snd E:globals y=globals x);reflexivity.
Qed.
Definition floored_finish_sites:=
(forall site f args x body ls rt r z,finish_allow f=true ->lreach root start site x ->calls_here site f args ->
P x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->
finish_or_error r ->match classify_finish f with
|finish_free=>True|finish_other=>f<>strlit "state_restore" ->P z|_=>finish_layout x f args end) /\
(forall de dv x,return_store(panLang.Store de dv)=true ->lreach root start(panLang.Store de dv)x ->
P x ->exists ev,active_child x ev /\frame_record ev).

Theorem classified_floored_finish:mapped start ->empty_word start ->
88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->
message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
floored_finish_sites ->ProofBatch0063.Qmg.preserves_lexical_phrase root start P(function_body guestFn_finish_child).
Proof.
intros M Empty Tx Ord Low Regs Before After (Calls & Stores).
refine(lexical_finish_effects root start P M
(fun x y=>floored_transfer x y Before After)
(fun s t E=>floored_live_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E) _ _ _).
- intros k e K x r z Visit L E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[v|];[|injection E as <- <-;contradiction].
destruct(is_valid_value _ _ _ _);injection E as <- <-;[|contradiction].
apply(floored_live_keys x(set_global k v x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L eq_refl eq_refl eq_refl);[|exact Before|exact After].
intros key I;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE.
destruct(decide(k=key));[subst key|reflexivity];destruct K as[->| ->];cbn in I;
repeat destruct I as[I|I];try contradiction;injection I as I;discriminate I.
- intros de dv H x r z Visit Live E Flow.
refine(floored_store_sound (panLang.Store de dv) x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo de dv Before After _ x r z (reached_root _ _) Live E Flow).
intros u dst val At L Dst Val a Below.
destruct(reach_first _ _ _ _ At)as[(_ & <-)|(q & m & Edge & _)];[|inversion Edge].
destruct(Stores _ _ _ H Visit L)as(ev & Ev & Fr);destruct(reached_global_word _ _ _ _ _ (lreach_reached _ _ _ _ Visit) Empty)as(empty & Name).
cbn[return_store]in H;destruct(ev_offset de)as[k|]eqn:Off in H;[|discriminate H].
assert(Word:w2n k<280 /\exists w,val=ValWord w).
{ destruct dv;cbn[return_value]in H;try discriminate H.
- apply andb_true_iff in H as[O _];apply N.eqb_eq in O;split;[lia|exact(vw_const _ _ _ Val)].
- destruct v;cbn in H;try discriminate H;apply andb_true_iff in H as[O K];apply N.eqb_eq in O;apply bool_decide_spec in K;subst.
split;[lia|exact(vw_global _ _ _ Name _ Val)]. }
destruct Word as(Offset & w & ->);rewrite(ev_offset_eval x de k ev dst Off Ev Dst).
cbn;split;[apply(scratch_frame_slot_disjoint ev (w2n k) a Fr Offset);change(w2n a+8<=scratchStart)in Below;lia|exact Logic.I].
- intros site f args Pick Here x body ls rt r z At L En Run Flow.
pose proof(lreach_reached _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ M Path)as Mx.
pose proof(Calls site f args x body ls rt r z Pick At Here L En Run Flow)as Site.
destruct(decide(f=strlit "state_restore"))as[->|Other].
{ exact(floored_restore_invocation root start bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo site args
M Tx Ord Low Regs Before After x body ls rt r z Path L En Run Flow). }
destruct(classic(classify_finish f=finish_other))as[Special|Standard].
{ rewrite Special in Site;exact(Site Other). }
assert(Layout:finish_layout x f args).
{ destruct(classify_finish f)eqn:Kind;try contradiction;try exact Site.
unfold finish_layout;rewrite Kind;exact Logic.I. }
pose proof(laid_out_finish_frame x z f args body ls rt r Mx (reached_global_word _ _ _ _ _ Path Empty)En Layout Run Flow)as S.
destruct S as(Keys & Words);pose proof Pick as Choice;unfold finish_allow,QGD.finish_allow in Choice;
apply existsb_exists in Choice as(g & In & Same);apply bool_decide_spec in Same;subst g;
pose proof(proj1(forallb_forall _ _)nonjournal_finish f In)as Static;change(match classify_finish f with finish_other=>true|_=>binding_check f end=true)in Static;
assert(Bind:binding_check f=true)by(destruct(classify_finish f);try exact Static;contradiction);
apply(floored_dispatch_words bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Before After
(set_locals ls(dec_clock x))z body r (floored_live_frame x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl L)Run);
[intros key I;apply Keys;cbn in I|-*;tauto|
intros key I;pose proof(proj1(forallb_forall _ _)Bind key I)as Checked;
rewrite <-(ep_entry_body x f args body ls rt(proj1 Mx)En)in Checked;
exact(globals_check_sound key _ (routine_keeps_global_sound key 6)body Checked (set_locals ls(dec_clock x)) z r (proj1 Mx) Run)|exact Words].
Qed.
End Finish.
End QckF.

Module QckG.
Import QY.
Import Qdig QtD.
Import Qa4 Qan QJ Qab.
Import QckF QaFG Qq6 Qb1Q QJQ QRL QGD Qa9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaE Qas Qaq QaK QQ QaW Qvg QZq QIw Q2o Qo3 QbL Qf2 QT QN Qa4 QU QbS.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import alignment.
Import Qaj QaaX Qa8e QNH Qbk Qad Qae.
Section Footprints.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:builder_region)(msg fence first:word 64)(lo:N).
Let P:=fun x:state 64 F=>floored_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.

Lemma matched_access_floored_live (s t:state 64 F) child rv:
mapped s ->has_word s(strlit "child")child ->
snapshot_covers(memory s)child 168 264 ->snapshot_covers(memory s)child 176 272 ->
evaluate(function_body guestFn_rollback_child_access,s)=(Some(panSem.Return rv),t) ->P s ->P t.
Proof.
intros M Child A B Run L.
destruct(matched_access_frame s t child rv M Child A B Run)as(Keys & Words).
apply(floored_dispatch_words bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Before After s t _ _ L Run).
- intros k In;apply Keys;cbn in In|-*;tauto.
- intros k In;refine(full_globals_sound k _ (preserves_key_sound k 12)(function_body guestFn_rollback_child_access) _ s t _ (proj1 M) Run).
destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
- exact Words.
Qed.

Lemma empty_merge_floored_live (s t:state 64 F) ev rv:
mapped s ->active_child s ev ->frame_record ev ->empty_merge_input s ev ->
evaluate(function_body guestFn_incorporate_child_on_success,s)=(Some(panSem.Return rv),t) ->P s ->P t.
Proof.
intros M Ev Fr Input Run L.
destruct(empty_registered_merge s t ev rv M Ev Fr Input Run)as((_ & Words) & _).
destruct Input as(child & Ch & Gap & logs & tab & LogFit & TabFit & Logs & Table).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(empty_child_success_state s t ev child logs tab rv (proj1 M)Ev Ch
ltac:(change(dimword 64)with 18446744073709551616;lia) Gap LogFit TabFit Logs Table Run)as(G & _).
apply(floored_dispatch_words bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Before After s t _ _ L Run);
[intros;now rewrite G|intros;now rewrite G|exact Words].
Qed.

Lemma clear_retdata_floored_live (s t:state 64 F) ev rv:
active_child s ev ->frame_record ev ->empty_word s ->has_word s(strlit "n")(n2w 0) ->
evaluate(function_body guestFn_set_retdata,s)=(Some(panSem.Return rv),t) ->P s ->P t.
Proof.
intros Ev Fr (empty & Empty) Arg Run L.
destruct(clear_return_footprint s t ev empty rv Arg Ev Empty Run)as(G & Words).
apply(floored_dispatch_words bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Before After s t _ _ L Run);
[intros;now rewrite G|intros;now rewrite G|].
intros a Low;apply Words;intros i In;apply(scratch_frame_slot_disjoint ev i a Fr);
[destruct In as[<-|[<-|[<-|[]]]]|];lia.
Qed.
Theorem growing_retdata_floored_live(call z:state 64 F) ev len cap rv:
mapped call ->active_child call ev ->frame_record ev ->has_word call(strlit "n")len ->
eval call(gas_load(strlit "ev")216)=Some(ValWord cap) ->w2n cap<w2n len ->
evaluate(function_body guestFn_set_retdata,call)=(Some(panSem.Return rv),z) ->P call ->P z.
Proof.
intros M Ev Fr Arg Cap Grow Run L.
pose proof L as(prior & (rn & rows0 & _ & _ & _ & _ & (hp & old & fresh & warm & Ptr & Al & Max & _) & _) & _).
assert(Away:forall a,w2n a+8<=scratchStart ->forall i,List.In i [144;152;216] ->a<>(ev+n2w i)%w).
{ intros a Low i In;apply(scratch_frame_slot_disjoint ev i a Fr);[destruct In as[<-|[<-|[<-|[]]]]|];lia. }
pose proof(returned_retdata_body_length call z len rv M Arg Run)as Len.
assert(Small:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Len;change(dimword 64)with 18446744073709551616;lia).
pose proof Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi.
destruct(fresh_retdata_body call z ev hp len cap rv (proj1 M) Ev Ptr Max Lo ltac:(change(dimword 64)with 18446744073709551616;lia) Arg Cap Grow Small Run)
as(Keys & Bounds & Destination & Used & Capacity & W).
set(top:=grown_retdata_heap hp len)in *.
assert(Keep:forall a,w2n a+8<=w2n hp ->memory z a=memory call a).
{ intros a Low;apply W;[now left|apply Away;change(w2n hp<=scratchStart)in Max;lia]. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Frame:table_heap_frame call z hp top).
{ constructor;[exact Ptr|unfold heap_ptr_at;rewrite Keys,FLOOKUP_UPDATE;reflexivity|
unfold top,grown_retdata_heap,heap_next;apply aligned_align|lia|now rewrite Keys,FLOOKUP_UPDATE|
now rewrite Keys,FLOOKUP_UPDATE|exact Dom|exact Byte|exact Keep]. }
apply(floored_live_heap call z hp top bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Frame);
[now rewrite Keys,FLOOKUP_UPDATE|now rewrite Keys,FLOOKUP_UPDATE|now rewrite Keys,FLOOKUP_UPDATE|exact Before|exact After].
Qed.
End Footprints.

Import QcPx QpG Qnu Qdi QtM QKt.
Import QamV QyY Qmd Qhl Qip QF6 Qac.
Section Finish.
Context {F:Type}(root:prog 64)(start:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)
(builder:builder_region)(msg fence first:word 64)(lo:N).
Let P:=fun x:state 64 F=>floored_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.

Definition warm_return (s:state 64 F) body (result:option(panSem.result 64)):=
exists child rv,body=function_body guestFn_rollback_child_access /\result=Some(panSem.Return rv) /\
has_word s(strlit "child")child /\frame_record child /\linked_slot s msg 152 /\linked_slot s msg 160 /\
gas_cell s child 168=gas_cell s msg 152 /\gas_cell s child 176=gas_cell s msg 160.

 
Definition merge_return (x s:state 64 F) body (result:option(panSem.result 64)):=
exists child parent rv hp old fresh warm L,
body=function_body guestFn_incorporate_child_on_success /\result=Some(panSem.Return rv) /\
reached incorporate_success_call x(function_body guestFn_incorporate_child_on_success)s /\
frame_record parent /\w2n child+280<=w2n parent /\active_child s parent /\has_word s(strlit "child")child /\
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L /\
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm /\
let R:=merge_protected bs tx msg (L++(old++fresh)++warm)parent fence in
owned_merge_log s parent R /\repayment_union_sites x R.

Definition packet_return (x s:state 64 F) body (result:option(panSem.result 64)):=
exists child parent previous rv,
body=function_body guestFn_incorporate_child_on_success /\result=Some(panSem.Return rv) /\
reached incorporate_success_call x(function_body guestFn_incorporate_child_on_success)s /\
frame_record parent /\w2n child+280<=w2n parent /\has_word x(strlit "child")child /\has_word s(strlit "child")child /\
indexed_stack_state x parent previous bs pl rows n bo arr tx log builder msg fence first /\
reserved_chain x bs tx msg fence first [(parent,previous)] /\full_packet x parent previous /\
reserved_log x bs tx msg fence first parent /\
packet_live x s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.

Lemma packet_return_merge x s body result:mapped x ->state_frame s=state_frame x ->
packet_return x s body result ->merge_return x s body result.
Proof.
intros M Same(child & parent & prev & rv & -> & -> & Visit & Fr & Gap & Cx & Cs & Stack & Chain & Full & Logs & Live).
destruct(packet_live_rows x s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Live)as(L & Rows & Apart).
destruct(packet_merge_sites x s child parent prev bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
M Same Fr Gap Cx Stack Chain Full Logs Rows Apart)as(hp & old & fresh & warm & Lay & Both).
exists child,parent,rv,hp,old,fresh,warm,L.
assert(Ev:active_child s parent)by(unfold active_child;rewrite(f_equal (@globals 64 F)Same:globals s=globals x);exact(proj1(proj1 Stack))).
exact(conj eq_refl(conj eq_refl(conj Visit(conj Fr(conj Gap(conj Ev(conj Cs(conj Rows(conj Lay Both))))))))).
Qed.

Definition floored_local_sites:=
(forall site f args x body ls rt r z,finish_allow f=true ->Qa9.lreach root start site x ->calls_here site f args ->
P x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->
finish_or_error r ->match classify_finish f with
|finish_free=>True|finish_copy=>finish_copy_above x args|finish_other=>f<>strlit "state_restore" ->~handled_child_return (set_locals ls(dec_clock x)) body r ->~warm_return (set_locals ls(dec_clock x)) body r ->~merge_return x (set_locals ls(dec_clock x)) body r ->~packet_return x (set_locals ls(dec_clock x)) body r ->P z|_=>finish_layout x f args end) /\
(forall de dv x,return_store(panLang.Store de dv)=true ->Qa9.lreach root start(panLang.Store de dv)x ->
P x ->exists ev,active_child x ev /\frame_record ev).

Theorem floored_local_classified:mapped start ->empty_word start ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
floored_local_sites ->floored_finish_sites root start bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros M Empty Before After (Calls & Stores);split;[|exact Stores].
intros site f args x body ls rt r z Pick Path Here L En Run Flow.
pose proof(Calls site f args x body ls rt r z Pick Path Here L En Run Flow)as H.
apply Qa9.lreach_reached in Path.
destruct(classify_finish f)eqn:Kind;try exact H.
{ pose proof(classified_copy_name f Kind)as ->;change(finish_copy_layout x args).
exact(finish_copy_extent x z args body ls rt r (path_mapped _ _ _ _ M Path) En Run Flow H). }
intro Other;set(call:=set_locals ls(dec_clock x))in *.
assert(Mc:mapped call)by exact(path_mapped _ _ _ _ M Path).
assert(Ec:empty_word call)by exact(reached_global_word _ _ _ _ _ Path Empty).
assert(Lc:P call)by exact(floored_live_frame x call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl L).
destruct(classic(warm_return call body r))as[(child & rv & -> & -> & Ch & Fr & A & B & C & D)|Cold].
{ exact(floored_warm_truncate call z child rv bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo
Mc Ch Fr After Lc A B C D Run). }
destruct(classic(merge_return x call body r))as[(ch & p & rv & hp & old & fresh & warm & rows0 & -> & -> & Visit & Fr & Gap & Ev & Ch & Live & Lay & Own & Union)|NoMerge].
{ exact(floored_success_body x call z ch p rv bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp old fresh warm rows0
Mc eq_refl Visit Fr Gap Ev Ch After Live Lay Own Union Run). }
destruct(classic(handled_child_return call body r))as[Done|No];[|exact(H Other No Cold NoMerge (fun R=>NoMerge(packet_return_merge x call body r Mc eq_refl R)))].
destruct Done as[child rv Ch A B|ev rv Ev Fr Input|ev rv Ev Fr Arg|ev len cap rv Ev Fr Arg Cap Grow].
- exact(matched_access_floored_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After call z child rv Mc Ch A B Run Lc).
- exact(empty_merge_floored_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After call z ev rv Mc Ev Fr Input Run Lc).
- exact(clear_retdata_floored_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After call z ev rv Ev Fr Ec Arg Run Lc).
- exact(growing_retdata_floored_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After call z ev len cap rv Mc Ev Fr Arg Cap Grow Run Lc).
Qed.
End Finish.
End QckG.

Module Qa4v.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QxB QdR.
Import Qa9 QzM Qdv QlY QY Qan QN QT QU.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma message_no_create {F}(e u:state 64 F) q args rec kind:
FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell e rec 16=panSem.Word kind ->kind<>n2w 2 ->
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "create_finish")args ->False.
Proof.
intros Cur Tag Other R Here.
pose proof(Qa9.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[Rl|(wz & _ & _ & Rr)]];[notsite Here| |].
2:{ pose proof(allcalls_reach _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> & _)|(gwz & Test & Pb & Rb)];[notsite Here|].
change(FLOOKUP(globals e)(strlit "cur_cont")=Some v)in Ev;rewrite Cur in Ev;injection Ev as <-.
lazymatch type of Ev2 with eval ?sn _=Some ?a =>
assert(T:a=ValWord kind)by(apply(record_value sn rec 16 kind a);[unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Tag|exact Ev2]) end.
subst v2.
cbn[eval set_var set_locals locals]in Test;rewrite !FLOOKUP_UPDATE in Test.
change(Some(ValWord(if asm.word_cmp asm.Equal kind(n2w 2)then n2w 1 else n2w 0))=Some(ValWord gwz))in Test.
assert(Z:asm.word_cmp asm.Equal kind(n2w 2)=false)by(cbn[asm.word_cmp];unfold bool_decide;destruct(decide _);congruence || reflexivity).
rewrite Z in Test;injection Test as <-.
pose proof(allcalls_reach _ _ _ _ _ _ Rb Here)as I;vm_compute in I;exact I.
Qed.
End Qa4v.

Module Qdih.
Import QAl Q06.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qa9 Qnz QY Qaq QaK Qan QQ Qad QN QT QJ Qab.
Open Scope N_scope.
Import Qb0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import QAc.
Import QcxO Q5T QckG QbP QtD QdT Qc6 Qpz Qa4.
Import extra.
Lemma message_rollback_warm {F}(e x z:state 64 F) q args rec kind child msg body ls rt r:
mapped e ->active_child e child ->frame_record child ->
FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->gas_cell e rec 16=panSem.Word kind ->kind<>n2w 2 ->
child_message_links e child msg ->linked_slot e msg 152 ->linked_slot e msg 160 ->
lreach(function_body guestFn_finish_child)e q x ->calls_here q(strlit "rollback_child_access")args ->
QJ.entry_call x(strlit "rollback_child_access")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
warm_return msg (set_locals ls(dec_clock x))body r.
Proof.
intros M Ev Fr Cur Tag Kind (A & B) AA AK At Here Enter Run Flow.
pose proof(lreach_reached _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ M Path)as Mx.
destruct(finish_rollback_message_reach e x q args At Here)as[Bad|(ds & Ds & Mem & _ & Keys & -> & ->)].
{ exact(False_rect _ (no_creation_dispatch e rec kind Cur Tag Kind Bad)). }
cbn[calls_here rollback_child_call unary_statement]in Here;destruct Here as(_ & <-).
destruct Enter as(vs & Args & Lk & _);rewrite(proj1 Mx)in Lk.
assert(Fn:FLOOKUP guest_table(strlit "rollback_child_access")=Some([(strlit "child",One)],(function_body guestFn_rollback_child_access,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lk)as(m & -> & Lm & ->).
cbn[extra.OPT_MMAP eval]in Args;unfold active_child in Ev;rewrite(dispatch_child e ds Ds),Ev in Args;injection Args as <-.
set(en:=set_locals ls(dec_clock ds))in *.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 4)(function_body guestFn_rollback_child_access)ltac:(vm_compute;reflexivity)en z _(proj1 Mx)Run). }
assert(Link:forall off,linked_slot e msg off ->linked_slot en msg off).
{ intros off L hp H.
change(heap_ptr_at ds hp)in H;unfold heap_ptr_at in H;rewrite Keys in H by discriminate.
destruct(L hp H)as(row & Slot & R);exists row;split.
- unfold gas_cell;rewrite (Mem:memory en=memory e);exact Slot.
- exact(truncate_row_data e en hp row Mem(eq_trans(proj2 Mx)(eq_sym(proj2 M)))(reached_be _ _ _ _ Path)R). }
exists child,rv;refine(conj eq_refl(conj eq_refl(conj Lm(conj Fr(conj(Link 152 AA)(conj(Link 160 AK)_)))))).
split;rewrite !load_cell_word,(Mem:memory en=memory e);[now rewrite A|now rewrite B].
Qed.
End Qdih.
