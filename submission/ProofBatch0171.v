From Candidate Require Import ProofBatch0050 ProofBatch0044 ProofBatch0012 ProofBatch0000 ProofBatch0007 ProofBatch0036 ProofBatch0035 ProofBatch0003 ProofBatch0001 ProofBatch0029 ProofBatch0010 ProofBatch0026 ProofBatch0028 ProofBatch0039 ProofBatch0005 ProofBatch0024 ProofBatch0004 ProofBatch0025 ProofBatch0034 ProofBatch0032 ProofBatch0002 ProofBatch0030 ProofBatch0006 ProofBatch0040 ProofBatch0023 ProofBatch0013 ProofBatch0017 ProofBatch0047 ProofBatch0046 ProofBatch0045 ProofBatch0048 ProofBatch0049 ProofBatch0170 ProofBatch0060 ProofBatch0021 ProofBatch0008 ProofBatch0014 ProofBatch0018 ProofBatch0009 ProofBatch0059 ProofBatch0043 ProofBatch0031 ProofBatch0042 ProofBatch0011 ProofBatch0033 ProofBatch0027 ProofBatch0019 ProofBatch0041 ProofBatch0119 ProofBatch0154 ProofBatch0120 ProofBatch0155 ProofBatch0161 ProofBatch0022 ProofBatch0163 ProofBatch0020 ProofBatch0058 ProofBatch0093 ProofBatch0083 ProofBatch0086 ProofBatch0051 ProofBatch0071 ProofBatch0055 ProofBatch0068 ProofBatch0156 ProofBatch0076 ProofBatch0052 ProofBatch0070 ProofBatch0166 ProofBatch0061 ProofBatch0067 ProofBatch0169 ProofBatch0164 ProofBatch0159 ProofBatch0075 ProofBatch0160 ProofBatch0167 ProofBatch0053 ProofBatch0150 ProofBatch0015 ProofBatch0063 ProofBatch0065 ProofBatch0152 ProofBatch0153 ProofBatch0151 ProofBatch0157 ProofBatch0054 ProofBatch0080 ProofBatch0114 ProofBatch0104 ProofBatch0079 ProofBatch0085 ProofBatch0112 ProofBatch0105 ProofBatch0078 ProofBatch0062 ProofBatch0137 ProofBatch0072 ProofBatch0135 ProofBatch0115 ProofBatch0132 ProofBatch0126 ProofBatch0111 ProofBatch0057 ProofBatch0069 ProofBatch0074 ProofBatch0139 ProofBatch0103 ProofBatch0073 ProofBatch0077 ProofBatch0128 ProofBatch0133 ProofBatch0129 ProofBatch0125 ProofBatch0113 ProofBatch0134 ProofBatch0138 ProofBatch0095 ProofBatch0090 ProofBatch0056 ProofBatch0038 ProofBatch0037 ProofBatch0130 ProofBatch0091 ProofBatch0089 ProofBatch0140 ProofBatch0118 ProofBatch0082 ProofBatch0081 ProofBatch0096 ProofBatch0102 ProofBatch0088 ProofBatch0098 ProofBatch0092 ProofBatch0123 ProofBatch0097 ProofBatch0116 ProofBatch0141 ProofBatch0106 ProofBatch0087 ProofBatch0146 ProofBatch0094 ProofBatch0131 ProofBatch0142 ProofBatch0147 ProofBatch0066 ProofBatch0145 ProofBatch0158 ProofBatch0064 ProofBatch0127 ProofBatch0168 ProofBatch0165 ProofBatch0162 ProofBatch0143.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast GasLimit HostMemory Basic.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.list.src Require list.
From Stdlib Require Lia List Bool Classical_Prop.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Stdlib.Sorting Require Permutation.
From Galette.cakeml.semantics Require ast.
Module QdnX.
Import QaTk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX QbH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj Qt2 QaP.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QbL Qt2 Qw6 QaKr QaOb Qah QG Qaw QaKi.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qdm QaA Qa6Q Qak QaOZ QaKt QaZ QbB.
Local Opaque guestAst Yi evaluate.
Import QaOo.
Import QaTl QaTn QaTZ Qgh QaTY QaOk QdmG QdmB Qdm9 QafF QaUe Qdn2 Qdmz.
Local Opaque guestAst.
Import QafZ.
Definition separated_setter_effect `{pair_check:DescriptorPairCheck} {F}(start:state 64 F):=forall s t h arr n ptr len ret,reached QG.entry_call start setter_body s ->Ya s(strlit "m")h ->typed_root_handle s h ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->(YmM h ptr len/\len<>n2w 0) ->Yhb s arr h n ->w2n arr+16*n<=w2n h -> (exists out key,FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n arr) ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->typed_root_handle t h/\Yhb t arr h n.
Theorem separated_rows_via_setter input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in @separated_setter_effect YcgA _ start ->separated_index_rows start.
Proof.
intros D start Effect row t h arr n i Seen Hr Typed Ar Count Ix LT Bound Room Values(key&Key&Safe)Run.
pose proof(structural_typed_handle row h Typed)as Graph.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as Base.
destruct(YcIE _ _ _ _ _ _ _ Run)as(st&last&Bind&Tail& ->).
destruct(Ya2 _ _ _ _ Tail)as(done_&Step&Inc).
assert(Path:follows_route[binding_tail;seq_first]Yhm row indexed_set_call st).
{ do 2 eexists;split;[reflexivity|split;[exact Bind|]];do 2 eexists;split;[reflexivity|split;[apply seq_left_run|split;reflexivity]]. }
pose proof(YcHm _ _ _ _ _ _ _ Seen Path)as At.
destruct(YcWF start row st h(n2w i)M Base Seen Hr Ix Graph Path)as(H&Owned).
destruct(YbM _ _ _ _ _ Step Logic.I)as(vs&pc&ls&rt&v&mid&Args&Look&Call&_&EndState).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof(Yak _ _ _ _ _ _ _ _ _ C Yb25 Look)as ->.
assert(Enter:QJ.entry_call st(strlit "mpt_set")YcI8 setter_body ls rt)by(exists vs;split;[exact Args|split;[exact Look|eapply Ykz;exact Step]]).
assert(Visit:reached QG.entry_call start setter_body(set_locals ls(dec_clock st)))by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
assert(ArgLocal:forall k,k<>strlit "klen" ->FLOOKUP(locals st)k=FLOOKUP(locals row)k).
{ destruct Path as(b&en& [= <-] &Bind0&b2&en2& [= <-] &Edge&_& <-);inversion Edge;subst.
destruct(Yl0 _ _ _ _ _ _ _ _ _ _ index_encoder_path(YJ _ _(proj1 M)_ _ Seen)Bind0)as(pc0&ls0&rt0&val&z&_&_& ->).
intros name N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Ast:Ya st(strlit "slice_arr")arr)by(unfold Ya;rewrite ArgLocal by discriminate;exact Ar).
assert(Ist:Ya st(strlit "i")(n2w i))by(unfold Ya;rewrite ArgLocal by discriminate;exact Ix).
destruct(indexed_row_descriptor_frame row st h arr key(n2w i)n(YJ _ _(proj1 M)_ _ Seen)Ix Key Safe Room Values Typed Path)as(Fst&Vst&Gl).
destruct(YcWW start row Yhm M Base eq_refl Seen)as(out&dst&Hash&Dst&Range);rewrite Key in Dst;injection Dst as<-.
assert(Ord:exists out key,FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals st)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n arr)by(exists out,key;rewrite Gl;auto).
destruct(YcgD st arr h n i ls rt C Ast Ist Vst LT Enter)as(ptr&len&Ptr&Len&Good).
pose proof(YcWH st h(strlit "m")_ _ _ _ ls rt C H Enter)as Hin.
subst done_;destruct(YcZ _ _ _ _ Inc)as(val&_& ->).
exact(Effect(set_locals ls(dec_clock st))mid h arr n ptr len v Visit Hin(join_indexed_root_fields st h Owned Fst)Ptr Len Good Vst Room Ord Call).
Qed.
End QdnX.
Module QdnY.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN QaD QU Qt2 QaTk Qan QaKw QaLo QY9 Qgh QaTZ QbH QaM QQ QaUe QafY QaTp Qaf QuF QJ Qa1 QafZ Qzz QaTr QaTs QHO QEu QG QaU4 QaTY QaUa QgE QdmB Qdmz QdnW QdmI QdnX QdmK QdmS Qdm9 Qdmv.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qafa.
Definition internal_index_insertion `{pair_check:DescriptorPairCheck} {F}(start:state 64 F):=forall(s t:state 64 F)h node vp vl arr count,mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ysw s ->Ya s(strlit "m")h ->Ya s(strlit "root")node ->YKP s h ->memory s h=Word node ->node<>n2w 0 ->(theWord(memory s node)=n2w 2 \/theWord(memory s node)=n2w 3) ->typed_root_handle s h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vl ->YmM h vp vl ->Yhb s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Ysw,s)=(None,t) ->exists r,Ya t(strlit "m")h/\Ya t(strlit "root")r/\typed_returned_node t h r/\Yhb t arr h count.
Theorem separated_typed_setter_arm `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h arr n old ptr len:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YwZ s ->Ya s(strlit "m")h ->Ya s(strlit "root")old ->memory s h=Word old ->YKP s h ->typed_root_handle s h ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->YmM h ptr len ->len<>n2w 0 ->Yhb s arr h n ->w2n arr+16*n<=w2n h ->internal_index_insertion start ->evaluate(YwZ,s)=(None,t) ->exists r,Ya t(strlit "m")h/\Ya t(strlit "root")r/\typed_returned_node t h r/\Yhb t arr h n.
Proof.
intros M B At H R Cell Paths Typed P L Range Nonzero V Room Internal Run.
destruct(decide(old=n2w 0))as[->|Nz].
{ apply(tracked_typed_empty_path_arm start s t h arr n M B At H R Paths);[exists ptr,len;auto|exact Run]. }
assert(Pos:(n2w 0<+len)%w=true).
{ apply WORD_LO;change(0<w2n len);destruct(N.eq_dec(w2n len)0)as[Eq|Ne];[exfalso;apply Nonzero;rewrite<-(n2w_w2n len),Eq;reflexivity|lia]. }
assert(Ptr:ptr<>n2w 0).
{ intro Eq;subst ptr;destruct(proj2 Range Pos)as(_&Lo&_);change(w2n YG<=0)in Lo;vm_compute in Lo;lia. }
let g:=eval hnf in YwZ in lazymatch g with If ?guard _ _=>change(evaluate(If guard YyT Ysw,s)=(None,t))in Run;assert(G:eval s guard=Some(ValWord(n2w 0)))end.
{ cbn[eval extra.OPT_MMAP asm.word_cmp];rewrite P,L;cbn[ValWord];assert(X:bool_decide(ptr=n2w 0)=false)by(destruct(bool_decide(ptr=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]);assert(Y:bool_decide(len=n2w 0)=false)by(destruct(bool_decide(len=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]);rewrite X,Y;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ G))as Visit;rewrite(Ym8 _ _ _ _ G)in Run.
destruct(decide(theWord(memory s old)=n2w 1))as[Tag|Other].
- exact(tracked_typed_leaf_insert_update start s t h old ptr len arr n M B Visit H R Paths Cell Nz Tag Typed P L Range V Room Run).
- assert(Tags:theWord(memory s old)=n2w 2 \/theWord(memory s old)=n2w 3).
{ destruct Typed as(hp&r&live&kinds& (_&_&_&_&_&_&_&_&_&_&_&_&Graph&_) & (_&_&Edges) &Stored&Member).
rewrite Cell in Stored;injection Stored as<-;destruct Member as[Z|In];[contradiction|].
pose proof(proj1(Graph old In))as Tag;specialize(Edges old In);destruct(kinds old);cbn[YmN]in Tag;intuition congruence. }
exact(Internal s t h old ptr len arr n M B Visit H R Paths Cell Nz Tags Typed P L Range V Room Run).
Qed.
Theorem separated_descriptor_setter `{pair_check:DescriptorPairCheck} {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->internal_index_insertion start ->separated_setter_effect start.
Proof.
intros M B Internal s t h arr n ptr len ret At H Typed Ptr Len(Valid&Nz)V Size(out&dst&O&D&OL&DL)E.
pose proof(structural_typed_handle s h Typed)as Own.
destruct(YcIP _ _ _ _ _ _ _ _ E)as(en&last&Edge&Tail& ->).
pose proof(YcKG start s en h M B At H Own Edge)as(Hm&Data).
pose proof(YcgG start s setter_body M B eq_refl At out O)as Sponge.
assert(WS:YgK out<=w2n arr)by(unfold YgK;apply N.max_lub;lia).
destruct(tracked_setter_binding_fields start s en h arr n out M B At H Typed V O WS Size Edge)as(Fields&Ven).
assert(Args:Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")len).
{ destruct(Yl0 _ _ _ _ _ _ _ _ _ _ setter_binding_path(YJ _ _(proj1 M)_ _ At)Edge)as(pc&ls&rt&val&z&_&_& ->).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
pose proof(reached_child _ _ _ _ _ _ At Edge)as RootSite.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&end_&Read&Rest& ->).
destruct(YC8 _ _ _ _ _ _ _ _ _ RootSite Tail)as(v2&z&Read2&_&Parent&_).
rewrite Read in Read2;injection Read2 as<-.
destruct(YcFu en v Read)as(handle&old&Handle&Cell& ->).
unfold Ya in Handle;rewrite Hm in Handle;injection Handle as<-.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>destruct(YaE p q st end_ ret eq_refl Rest)as(before&Step&Store)end.
pose proof(reached_child _ _ _ _ _ _ Parent(seq_left_run _ _ _))as Site.
assert(Data':YKP(set_var(strlit "root")(ValWord old)en)h).
{ destruct Data as(hpv&o0&d0&root&sec&live&kinds&key&sz&Graph&Pair&More).
exists hpv,o0,d0,root,sec,live,kinds,key,sz;split;[exact Graph|split;[|exact More]].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pair. }
assert(HH:Ya(set_var(strlit "root")(ValWord old)en)(strlit "m")h)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hm).
assert(RR:Ya(set_var(strlit "root")(ValWord old)en)(strlit "root")old)by reflexivity.
destruct Args as(PtrE&LenE).
set(row:=set_var(strlit "root")(ValWord old)en)in*.
assert(Args':Ya row(strlit "vptr")ptr/\Ya row(strlit "vlen")len)by(unfold row,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct(separated_typed_setter_arm start row before h arr n old ptr len M B Site HH RR Cell Data' (join_indexed_root_fields row h(YcKF row h Data')Fields) (proj1 Args') (proj2 Args')Valid Nz Ven Size Internal Step)as(r&Hafter&Rafter&Node&Vafter).
exact(tracked_publish_full_index_handle before end_ h r ret arr n Hafter Rafter Node Vafter Size Store).
Qed.
End QdnY.
Module QdnZ.
Import Base.
Import words.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qafa QafZ QafF QaUc QaUZ QaTk QN Qah Qaw QaOC QdnY QdnX Qdn2 Qdmx Qdmu.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qafb.
Theorem execution_internal_index_insertion `{pair_check:DescriptorPairCheck} {F}(start:state 64 F):internal_index_insertion start.
Proof.
intros s t h node vp vl arr count M B At H Old Own Cell Nz Tags Typed P L Range Values Room Run.
exact(framed_tracked_typed_internal_insert_update false start s t h node vp vl arr count(n2w 0)M B At H Old Own Cell Nz Tags Typed P L Range Values Room(N.le_0_l _)I(framed_tracked_typed_extension_rows_closed false start h(n2w 0)arr count M B)Run).
Qed.
Theorem initialized_execution_index_rows input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->separated_index_rows(set_clock k s0).
Proof.
intros D;apply(separated_rows_via_setter input ctxt s0 k D).
apply separated_descriptor_setter.
- exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
- exact(Yac _ _ _ D).
- apply execution_internal_index_insertion.
Qed.
End QdnZ.
Module Qdna.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Import panLang.
Import QQ QT QJ.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Import ProtectedGlobal QnU.
Import Qaex QJ QQ QG Qzz.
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
Import QN QT QU QQ Qbb QaIk QnU QJ.
Import Parameters.
Import Qzz QJ QG QeL QaTW Qdm1 Qaew.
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
Import QT QU QN Qbb QQ.
Import alist.
Import QJ QU Qgb Qaf QQ Qaz Qnj Qb4 QbZ QG Qgf QdK4 QdK9 QnU Qfb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Import panLang.
Import QQ QT QJ.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qaf QaM.
Import Parameters.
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
Import QN QT QU Qbb QaIk.
Import QnU Qzz QQ.
Import ProtectedGlobal.
Import QG QJ.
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
Import QN QT QU QaM QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl.
Import alignment.
Import QaP Qoa Q1e QU.
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Import panLang.
Import QQ QT QJ.
Import Ast.
Import lemmas.
Import alist.
Import extra.
Import option.
Import panSem panProps.
Import QN QT QU QaM QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl.
Import alignment.
Import QaP Qoa Q1e QU.
Import SourceSemantics.
Import QnU.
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
Import QN QT QU QaM QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl.
Import alignment.
Import QaP Qoa Q1e QU.
Import SourceSemantics.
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
Import QN QT QU QaM QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl.
Import alignment.
Import QaP Qoa Q1e QU.
Import SourceSemantics.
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
Import QN QT QU QaM QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl.
Import alignment.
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
Import QN QT QU QaM QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl.
Import alignment.
Import QaP Qoa Q1e QU.
Import SourceSemantics.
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
Import QN QT QU QaM QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl.
Import alignment.
Import QaP Qoa Q1e QU.
Import SourceSemantics.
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
Import QN QT QU QaM QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl.
Import alignment.
Import QaP Qoa Q1e QU.
Import SourceSemantics.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ QdY Qfb Qik Qga Qoe Qpp QsA QrO.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import Qb4 QaR Qe9 QU Qaz QbZ QT QN QQ QdY QBG QDY Qs5 QES QsA Qpp QrO QB4 Qvr.
Import Qs5 QdIj.
Import IRBackCapDecoderItems Qab QdIm.
Import QaP Q78 Qzz QAn.
Import alist finite_map.
Import QdYP Qpp QrO Qbb.
Import QbIV Qbb QAn Q78 QdYP QOB QQ QdYR QdYT Qau QdYU QbL.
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
Import QN QT QU QQ Qb4 Qaz.
Import List Lia Bool.
Import Q1e QdYW QdYV QOB QdYR QdYY.
Import Qdm2 Qdm3.
Import Qdm2 Qdm3 Qdm4.
Import Qdm2 Qdm3 Qdm4 Qdm5.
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
Import QN QT QU QaM QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl.
Import alignment.
Import QaP Qoa Q1e QU.
Import SourceSemantics.
Import QnU.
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
Import QN QT QU QaM QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl.
Import alignment.
Import QaP Qoa Q1e QU.
Import SourceSemantics.
Import QnU.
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
Import QN QT QU QaM QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl.
Import alignment.
Import QnU Qzz Qdm2 Qdm3 Qdm4 Qdm5 Qdm6.
Import Qaew QnU Qdm8.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf2 QaTY QaTW QG SiteTracker QJ Qaf QT QN QU Qab QeL.
Import QQ Q1e Qdm9 Qdm1 Qdm2 Qdm4 Qdn5.
Import ListNotations.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Definition YlYw:=Yh guestFn_node_rlp.
Definition hash_code:=Yh guestFn_node_hash.
Definition root_code:=Yh guestFn_mpt_root.
Definition field_of i:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w i)]).
Definition YlYx e:exp 64:=Cmp NotEqual e(panLang.Const(n2w 0)).
Definition YlYy:prog 64:=match YlYw with Dec _ _ _(Seq(If _ p _)_)=>p|_=>panLang.Skip end.
Definition YlYz:prog 64:=match YlYw with Dec _ _ _(Seq _(Seq _(Seq _ p)))=>p|_=>panLang.Skip end.
Definition YlZ0:prog 64:=panLang.Call(Some(None,None))(strlit "mpt_fail")[panLang.Const(n2w 2)].
Definition YlZ1:prog 64:=panLang.Call(Some(None,None))(strlit "_node_rlp_fill")[Var Local(strlit "node")].
Definition YlZ2:exp 64:=YlYx(Var Local(strlit "cached")).
Definition YlZ3:exp 64:=Cmp Equal(field_of 0)(panLang.Const(n2w 0)).
Lemma YlZ4:YlYw=Dec(strlit "cached")One(field_of 8)(Seq(If YlZ2 YlYy panLang.Skip)(Seq(If YlZ3 YlZ0 panLang.Skip)(Seq YlZ1 YlYz))).
Proof. vm_compute;reflexivity. Qed.
Definition hash_rest:prog 64:=match hash_code with Dec _ _ _(Seq _(DecCall _ _ _ _ p))=>p|_=>panLang.Skip end.
Lemma hash_shape:hash_code=Dec(strlit "cached")One(field_of 24)(Seq(If YlZ2(panLang.Return(Var Local(strlit "cached")))panLang.Skip)(DecCall(strlit "r")(Comb[One;One])(strlit "node_rlp")[Var Local(strlit "node")]hash_rest)).
Proof. vm_compute;reflexivity. Qed.
Definition YlZ5:prog 64:=match root_code with Dec _ _ _(Seq(If _ p _)_)=>p|_=>panLang.Skip end.
Definition YlZ6:prog 64:=match root_code with Dec _ _ _(Seq _(DecCall _ _ _ _ p))=>p|_=>panLang.Skip end.
Lemma root_shape:root_code=Dec(strlit "root")One(panLang.Load One(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w 0)])) (Seq(If(Cmp Equal(Var Local(strlit "root"))(panLang.Const(n2w 0)))YlZ5 panLang.Skip)(DecCall(strlit "h")One(strlit "node_hash")[Var Local(strlit "root")]YlZ6)).
Proof. vm_compute;reflexivity. Qed.
Definition cell p:N:=match QdK9.cell_body QdYH.YNv p with Some n=>n|None=>0 end.
Definition YlZ7:N:=Eval vm_compute in cell(If YlZ2 YlYy panLang.Skip)+cell(If YlZ3 YlZ0 panLang.Skip)+cell YlYz.
Definition YlZ8:N:=Eval vm_compute in cell(If YlZ2(panLang.Return(Var Local(strlit "cached")))panLang.Skip)+cell hash_rest.
Definition YlZ9:N:=Eval vm_compute in cell(If(Cmp Equal(Var Local(strlit "root"))(panLang.Const(n2w 0)))YlZ5 panLang.Skip)+cell YlZ6.
Definition YlZA:N:=Eval vm_compute in YlXv+YlZ7+2000.
Definition YlZB:N:=Eval vm_compute in YlZA+YlZ8+2000.
Definition YlZC:N:=Eval vm_compute in YlZB+YlZ9+2000.
Print YlZ7.
Print YlZ8.
Print YlZ9.
Print YlZC.
Lemma YlZD:FLOOKUP Yi(strlit "_node_rlp_fill")=Some([(strlit "node",One)],(FB,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YlZE:FLOOKUP Yi(strlit "node_rlp")=Some([(strlit "node",One)],(YlYw,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma YlZF:FLOOKUP Yi(strlit "node_hash")=Some([(strlit "node",One)],(hash_code,One)).
Proof. vm_compute;reflexivity. Qed.
Section Root.
Context {F:Type}.
Local Abbreviation work:=(@Qb4.Ybr F).
Local Abbreviation top:=QG.entry_call.
Definition YlZG(start:state 64 F):=YdOw start/\YbGG top start.
Lemma cells s p n:mapped s ->(match QdK9.cell_body QdYH.YNv p with Some _=>true|None=>false end)=true ->cell p<=n ->work s p n.
Proof.
intros M Q B;apply piece;[exact M|];unfold cell in B;destruct(QdK9.cell_body QdYH.YNv p);[apply N.leb_le;exact B|discriminate Q].
Qed.
Lemma YlZH(s u:state 64 F)p:leaves p=true ->evaluate(If YlZ2 p panLang.Skip,s)=(None,u) ->u=s.
Proof. intros L E;exact(proj1(passed _ _ _ _ L E)). Qed.
Theorem YlZI(start s:state 64 F)h node:YlZG start ->reached top start YlYw s ->mapped s ->Ya s(strlit "node")node ->typed_encoding_root s h node ->work s YlYw YlZA.
Proof.
intros(Setup&Sites)At M Nd Typed;rewrite YlZ4 in At|-*.
refine(QdYR.work_most s _(YlXv+YlZ7+2000)_ _ _);[|vm_compute;discriminate].
refine(QdYR.work_most s _ _ _(QdYW.YNF s _ _ _ _(YlXv+YlZ7+1500)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros c C;destruct(QdLC.loaded_word s(strlit "node")node 8 _ C Nd)as(cw& -> &Cell).
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ C eq_refl))as A1.
match goal with|-Qb4.Ybr ?st _ _=>set(a:=st)in*end.
assert(Ma:mapped a)by exact M.
assert(Na:Ya a(strlit "node")node)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(Side:cell(If YlZ2 YlYy panLang.Skip)+cell(If YlZ3 YlZ0 panLang.Skip)+cell YlYz=YlZ7)by(vm_compute;reflexivity).
set(c1:=cell(If YlZ2 YlYy panLang.Skip))in Side;set(c2:=cell(If YlZ3 YlZ0 panLang.Skip))in Side;set(c3:=cell YlYz)in Side.
refine(QdYR.work_most a _ _ _(QOB.flat_seq a _ _ c1(YlXv+c2+c3+1000)_ _)_);[apply cells;[exact Ma|vm_compute;reflexivity|apply N.le_refl]| |lia].
intros u1 E1;pose proof(YlZH a u1 YlYy eq_refl E1)as ->.
refine(QdYR.work_most a _ _ _(QOB.flat_seq a _ _ c2(YlXv+c3+800)_ _)_);[apply cells;[exact Ma|vm_compute;reflexivity|apply N.le_refl]| |lia].
intros u2 E2;pose proof(YID _ _ _ _(proj1 Ma)E2)as ->.
assert(A2:reached top start YlZ1 a).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[exact A1|apply seq_right_run;exact E1]|apply seq_right_run;exact E2]|apply seq_left_run]. }
refine(QdYR.work_most a _ _ _(QOB.flat_seq a _ _(YlXv+100) (c3+100)_ _)_);[| |lia].
- refine(QdYR.work_most a _ _ _(QOB.flat_call a _ _ _ YlXv(or_intror eq_refl)_)_);[|vm_compute;discriminate].
intros b l r En;pose proof(reached_child _ _ _ _ _ _ A2(called_run _ _ _ _ _ _ _ En))as A3.
assert(Args:extra.OPT_MMAP(eval a)[Var Local(strlit "node")]=Some[ValWord node]).
{ unfold Ya in Na;cbn[extra.OPT_MMAP eval lookup_kvar];rewrite Na;reflexivity. }
destruct(entered a(strlit "_node_rlp_fill")_ b l r _ _ _ _(proj1 Ma)YlZD Args En)as(-> & ->).
destruct(Setup _ A3)as(Mx&Ax&Lx).
refine(YlXz top start _ Sites A3 _).
exists h,node;split;[exact Mx|split;[exact Ax|split;[reflexivity|split;[exact Typed|exact Lx]]]].
- intros u U;apply cells;[exact(YI _ _ _ _ U Ma)|vm_compute;reflexivity|lia].
Qed.
Theorem YlZJ(start s:state 64 F)h node:YlZG start ->reached top start hash_code s ->mapped s ->Ya s(strlit "node")node ->typed_encoding_root s h node ->work s hash_code YlZB.
Proof.
intros Ready At M Nd Typed;rewrite hash_shape in At|-*.
refine(QdYR.work_most s _(YlZA+YlZ8+2000)_ _ _);[|vm_compute;discriminate].
refine(QdYR.work_most s _ _ _(QdYW.YNF s _ _ _ _(YlZA+YlZ8+1500)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros c C;destruct(QdLC.loaded_word s(strlit "node")node 24 _ C Nd)as(cw& -> &Cell).
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ C eq_refl))as A1.
match goal with|-Qb4.Ybr ?st _ _=>set(a:=st)in*end.
assert(Ma:mapped a)by exact M.
assert(Na:Ya a(strlit "node")node)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(Side:cell(If YlZ2(panLang.Return(Var Local(strlit "cached")))panLang.Skip)+cell hash_rest=YlZ8)by(vm_compute;reflexivity).
set(c1:=cell(If YlZ2(panLang.Return(Var Local(strlit "cached")))panLang.Skip))in Side;set(c3:=cell hash_rest)in Side.
refine(QdYR.work_most a _ _ _(QOB.flat_seq a _ _ c1(YlZA+c3+1000)_ _)_);[apply cells;[exact Ma|vm_compute;reflexivity|apply N.le_refl]| |lia].
intros u1 E1;pose proof(YlZH a u1(panLang.Return(Var Local(strlit "cached")))eq_refl E1)as ->.
pose proof(reached_child _ _ _ _ _ _ A1(seq_right_run _ _ _ _ E1))as A2.
refine(QdYR.work_most a _ _ _(QOB.flat_bind a _ _ _ _ _ YlZA(c3+100)_ _)_);[| |match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
- intros b l r En;pose proof(reached_child _ _ _ _ _ _ A2(bound_run _ _ _ _ _ _ _ _ _ En))as A3.
assert(Args:extra.OPT_MMAP(eval a)[Var Local(strlit "node")]=Some[ValWord node]).
{ unfold Ya in Na;cbn[extra.OPT_MMAP eval lookup_kvar];rewrite Na;reflexivity. }
destruct(entered a(strlit "node_rlp")_ b l r _ _ _ _(proj1 Ma)YlZE Args En)as(-> & ->).
exact(YlZI start _ h node Ready A3 M eq_refl Typed).
- intros b l r v z En Run;apply cells;[exact(YI _ _ _ _ Run Ma)|vm_compute;reflexivity|lia].
Qed.
Theorem root_work(start s:state 64 F)h:YlZG start ->reached top start root_code s ->mapped s ->Ya s(strlit "m")h ->typed_root_handle s h ->work s root_code YlZC.
Proof.
intros Ready At M Hm Typed;rewrite root_shape in At|-*.
refine(QdYR.work_most s _(YlZB+YlZ9+2000)_ _ _);[|vm_compute;discriminate].
refine(QdYR.work_most s _ _ _(QdYW.YNF s _ _ _ _(YlZB+YlZ9+1500)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros c C;destruct(QdLC.loaded_word s(strlit "m")h 0 _ C Hm)as(node& -> &Cell).
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ C eq_refl))as A1.
change(memory s(h+n2w 0)%w=panSem.Word node)in Cell;rewrite(proj1 WORD_ADD_0)in Cell.
match goal with|-Qb4.Ybr ?st _ _=>set(a:=st)in*end.
assert(Ma:mapped a)by exact M.
assert(Na:Ya a(strlit "root")node)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Side:cell(If(Cmp Equal(Var Local(strlit "root"))(panLang.Const(n2w 0)))YlZ5 panLang.Skip)+cell YlZ6=YlZ9)by(vm_compute;reflexivity).
set(c1:=cell(If(Cmp Equal(Var Local(strlit "root"))(panLang.Const(n2w 0)))YlZ5 panLang.Skip))in Side;set(c3:=cell YlZ6)in Side.
refine(QdYR.work_most a _ _ _(QOB.flat_seq a _ _ c1(YlZB+c3+1000)_ _)_);[apply cells;[exact Ma|vm_compute;reflexivity|apply N.le_refl]| |lia].
intros u1 E1;destruct(passed a u1 _ YlZ5 eq_refl E1)as(-> &G).
assert(Nz:node<>n2w 0).
{ destruct(guard_reads _ _ G)as(x&X&Nx);cbn[eval lookup_kvar]in X;unfold Ya in Na;rewrite Na in X;injection X as<-;exact Nx. }
assert(T:typed_encoding_root a h node).
{ destruct Typed as(hp&rootnode&live&kinds&Pool&Data&Read&Child);rewrite Cell in Read;injection Read as<-.
destruct Child as[Z|In];[contradiction|];exists hp,live,kinds;exact(conj Pool(conj Data In)). }
pose proof(reached_child _ _ _ _ _ _ A1(seq_right_run _ _ _ _ E1))as A2.
refine(QdYR.work_most a _ _ _(QOB.flat_bind a _ _ _ _ _ YlZB(c3+100)_ _)_);[| |match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
- intros b l r En;pose proof(reached_child _ _ _ _ _ _ A2(bound_run _ _ _ _ _ _ _ _ _ En))as A3.
assert(Args:extra.OPT_MMAP(eval a)[Var Local(strlit "root")]=Some[ValWord node]).
{ unfold Ya in Na;cbn[extra.OPT_MMAP eval lookup_kvar];rewrite Na;reflexivity. }
destruct(entered a(strlit "node_hash")_ b l r _ _ _ _(proj1 Ma)YlZF Args En)as(-> & ->).
exact(YlZJ start _ h node Ready A3 M eq_refl T).
- intros b l r v z En Run;apply cells;[exact(YI _ _ _ _ Run Ma)|vm_compute;reflexivity|lia].
Qed.
End Root.
End Qdna.
Module Qdnb.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QQ QaP QG QaT Qaq Qah Qaw QkC QbY Qb7 QcE QaEx Qh5 Qaz Qap Qab Qw6 Qddq QY QJ QcK QcL Qy8 QfF QDa QEl QahB QafW.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QU QT Qbf Qb4 Qap QQ QN QbQ QbZ Qaz.
Import extra.
Import SourceSemantics Parameters.
Import list.
Import QJ Qw6 QuK QxZ Qddq QdlY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Import panLang.
Import QQ QT QJ Qap.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb QaZ Qa6 Qgb.
Import Parameters.
Import ProtectedGlobal.
Import QJ QQ QY QG Qzz.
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
Import QY QN QT QU QQ Qbb QaZ QaIk QJ.
Import Parameters.
Import Qzz QJ QG Qaq QeL.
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
Import QT QU QN Qbb QaZ QQ.
Import alist.
Import QJ QU QaZ Qgb QQ Qap Qaz Qnj Qb4 QbZ QbQ Qbf QG QcK QcL Qgf QdK4 QdK9 QdKA Qfb Qaw Qah Qdk Qx0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Import panLang.
Import QQ QT QJ Qap.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import QaM.
Import Parameters.
Import QY.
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
Import QY QN QT QU Qbb QaZ QaIk.
Import Qzz QQ.
Import ProtectedGlobal.
Import QG Qaq QJ.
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
Import QN QT QY QU QaM QJ QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl.
Import alignment.
Import QaP Qoa Q1e QU QaZ.
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Import panLang.
Import QQ QT QJ Qap.
Import Ast.
Import lemmas.
Import alist.
Import extra.
Import option.
Import panSem panProps.
Import QN QT QY QU QaM QJ QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl.
Import alignment.
Import QaP Qoa Q1e QU QaZ.
Import SourceSemantics.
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
Import QN QT QY QU QaM QJ QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl.
Import alignment.
Import QaP Qoa Q1e QU QaZ.
Import SourceSemantics.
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
Import QN QT QY QU QaM QJ QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl.
Import alignment.
Import QaP Qoa Q1e QU QaZ.
Import SourceSemantics.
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
Import QN QT QY QU QaM QJ QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl.
Import alignment.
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
Import QN QT QY QU QaM QJ QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl.
Import alignment.
Import QaP Qoa Q1e QU QaZ.
Import SourceSemantics.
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
Import QN QT QY QU QaM QJ QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl.
Import alignment.
Import QaP Qoa Q1e QU QaZ.
Import SourceSemantics.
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
Import QN QT QY QU QaM QJ QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl.
Import alignment.
Import QaP Qoa Q1e QU QaZ.
Import SourceSemantics.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qap QN QT QU QQ Qbf QbQ QdY Qfb Qik Qov Qga Qoe Qpp QsA QrO.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import Qb4 QaR Qe9 QU Qaz QbZ Qap QT QN QQ QdY Qbf QBG QDY Qs5 QES QsA Qpp QrO QB4 Qvr.
Import QbQ Qbf Qs5 QdIj.
Import IRBackCapDecoderItems Qab QdIm.
Import QaP Q78 Qzz QAn.
Import alist finite_map.
Import QdYP Qpp QrO Qbb.
Import QbIV Qbb QAn Q78 QdYP QOB QQ QdYR QdYT Qau QdYU QbL.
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
Import Qap QN QT QU QQ Qbf QbQ Qb4 Qaz.
Import List Lia Bool.
Import Q1e QdYW QdYV QOB QdYR QdYY.
Import Qdm2 Qdm3.
Import Qdm2 Qdm3 Qdm4.
Import Qdm2 Qdm3 Qdm4 Qdm5.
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
Import QN QT QY QU QaM QJ QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl.
Import alignment.
Import QaP Qoa Q1e QU QaZ.
Import SourceSemantics.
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
Import QN QT QY QU QaM QJ QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl.
Import alignment.
Import QaP Qoa Q1e QU QaZ.
Import SourceSemantics.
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
Import QN QT QY QU QaM QJ QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl.
Import alignment.
Import Qzz Qdm2 Qdm3 Qdm4 Qdm5 Qdm6.
Import Qdm8.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaTY QG SiteTracker QJ Qaq QT QN QU Qaw Qah Qab QeL.
Import QcE Qb7 QQ Q1e Qdm9 Qdn4 Qdm2 Qdm4 Qdn5.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qb4 QaR Qe9 QU Qaz QbZ Qap QT QN QQ QdY Qs5 QBG QB4 QdJ7 QjJ Qqo QdIm Qbf QbQ QbY QJ Qi2 QcK QcL Qgf Qx0 QdZY QdPe QdK9 Qaw QcE Qb7 Qdk Qddq Qdl7 Qdl9 QY QdnE QdnF QdnG QdnH QafW Qaf6 QxZ QdlI QdnV Qdm9 Qdn4 QdnZ Qdm4 Qdn5 Qdna.
Import ListNotations.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate.
  Theorem YlZK:covered_starts(fun _ _ s0 k=>Y7N(set_clock k s0)).
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd YkLM)).
intros input ctxt s0 k(D&Funds&Output&Next&Steps&Writers&Arrays&Withdrawals&Layout).
unfold start_setup in D;set(start:=set_clock k s0)in*.
assert(Roots:YdYA start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n&Pot&_);exists n;exact Pot).
pose proof(Ydyi input ctxt s0 k D Roots Next)as Records.
destruct(Yhs1 input ctxt s0 k D Output Layout Records)as(Sites&Zero).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yac _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
apply(YdWH input ctxt s0 k D Sites(Arrays Sites)).
exact(Withdrawals Sites).
Qed.
Theorem YlZL:covered_starts(fun _ _ s0 k=>YlZG(set_clock k s0)).
Proof.
refine(Ybk _ _ _(Yad _ _(Yad _ _ Ygd Ycw)Ykbb)).
intros input ctxt s0 k((D&Facts)&Sites);split;[|exact Sites].
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Pairs&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock k s0)M B(Yf7 _(proj1 M)Pairs))as(Un&P).
intros e At;destruct(YdPM _ e M B Un P At)as(Me&Ae&_&Le);exact(conj Me(conj Ae Le)).
Qed.
Local Opaque Yi source_work.
Definition YlZM:=Yh guestFn_build_mpt_indexed.
Definition root_call:prog 64:=panLang.Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "m");Var Local(strlit "out")].
Definition YlZN:prog 64:=match YlZM with DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Seq _(Seq _ p))))=>p|_=>panLang.Skip end.
Lemma Ya3r:YlZM=DecCall(strlit "mark")One(strlit "heap_mark")[](DecCall(strlit "m")One(strlit "mpt_new")[panLang.Const(n2w 0);panLang.Const(n2w 0)] (Dec(strlit "i")One(panLang.Const(n2w 0))(Seq ridge(Seq root_call YlZN)))).
Proof. vm_compute;reflexivity. Qed.
Definition mark_fee:N:=Eval vm_compute in call_price(strlit "heap_mark").
Definition YlZO:N:=Eval vm_compute in call_price(strlit "mpt_new").
Lemma YlZP:YaN QdYH.YNv(strlit "heap_mark")=Some mark_fee/\YaN QdYH.YNv(strlit "mpt_new")=Some YlZO.
Proof. vm_compute;split;reflexivity. Qed.
Definition YlZQ:N:=YE ridge.
Definition YlZR:N:=(340+set_price)+YlZQ+(YlZQ+row_fee nibble_price)*(1+10485760).
Definition YlZS:N:=Eval vm_compute in mark_fee+YlZO+cell YlZN.
Definition YlZT:N:=Eval vm_compute in YlZR+YlZC+YlZS+2000.
Print YlZT.
Print trie_price.
Lemma root_known:FLOOKUP Yi(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(root_code,One)).
Proof. vm_compute;reflexivity. Qed.
Section Builder.
Context {F:Type}.
Local Abbreviation work:=(@Qb4.Ybr F).
Local Abbreviation top:=QG.entry_call.
Definition YlZU(start:state 64 F):Prop:=forall en site caller args,reached top start YlZM en ->lreach YlZM en site caller ->YN site(strlit "mpt_root")args ->exists mark,Ya caller(strlit "m")mark/\typed_root_handle caller mark.
Lemma shaped_bind(s:state 64 F)key sh f args q a b: (forall body ls rt,QJ.entry_call s f args body ls rt ->work(set_locals ls(dec_clock s))body a) -> (forall body ls rt v z,QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->shape_of v=sh ->shape_of v=rt ->work(set_var key v(set_locals(locals s)z))q b) ->work s(DecCall key sh f args q) (YE(DecCall key sh f args q)+(a+b)).
Proof.
intros P Q r t k E good W.
rewrite YaS in W;cbn[work_layer]in W;unfold YgT in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;apply N.add_le_mono_l,N.le_0_l].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;apply N.add_le_mono_l,N.le_0_l].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(P _ _ _ En)as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaC YE body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Bd _ _ _ B Good J)as X.
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;try solve[injection W as<-;lazymatch goal with|-?m+(_+0)<=_=>change(m+(j+0)<=m+(a+b))end;lia].
destruct(andb _ _)eqn:Sh;[|injection W as<-;lazymatch goal with|-?m+(_+0)<=_=>change(m+(j+0)<=m+(a+b))end;lia].
apply andb_true_iff in Sh as(Sh1&Sh2);apply bool_decide_spec in Sh1;apply bool_decide_spec in Sh2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaC YE q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;injection E as<- <-;pose proof(Q _ _ _ _ _ En B Sh1 Sh2 o2 y h Qe good Hw)as X2 end.
injection W as<-;lazymatch goal with|-?m+_<=_=>change(m+(j+h)<=m+(a+b))end;lia.
Qed.
Theorem builder_work(start en:state 64 F):YlZG start ->YlZU start ->YbY top start ridge YlZR ->reached top start YlZM en ->mapped en ->work en YlZM YlZT.
Proof.
intros Ready Handles Loop At M;destruct YlZP as(Pm&Pn);pose proof(lr0 YlZM en)as L0.
rewrite Ya3r in L0 at 2;rewrite Ya3r at 1.
refine(QdYR.work_most en _(YlZR+YlZC+(mark_fee+YlZO+cell YlZN)+2000)_ _ _);[|vm_compute;discriminate].
refine(QdYR.work_most en _ _ _(shaped_bind en _ _ _ _ _ mark_fee(YlZR+YlZC+(YlZO+cell YlZN)+1800)_ _)_);[| |match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
{ intros b l r En;exact(QdYY.body_at _(QdYH.YlCT F)en _ _ b l r _ M Pm En). }
intros b1 l1 r1 v1 z1 En1 Run1 Sa1 Sb1;pose proof(YI _ _ _ _ Run1 M)as M1.
pose proof(lrs _ _ _ _ _ _ L0(l_cont _ _ _ _ _ _ _ _ _ _ _ En1 Run1 Sa1 Sb1))as L1.
match goal with|-Qb4.Ybr ?st _ _=>set(a:=st)in*end.
assert(Ma:mapped a)by exact M1.
refine(QdYR.work_most a _ _ _(shaped_bind a _ _ _ _ _ YlZO(YlZR+YlZC+cell YlZN+1600)_ _)_);[| |match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
{ intros b l r En;exact(QdYY.body_at _(QdYH.YlCT F)a _ _ b l r _ Ma Pn En). }
intros b2 l2 r2 v2 z2 En2 Run2 Sa2 Sb2;pose proof(YI _ _ _ _ Run2 Ma)as M2.
pose proof(lrs _ _ _ _ _ _ L1(l_cont _ _ _ _ _ _ _ _ _ _ _ En2 Run2 Sa2 Sb2))as L2.
match goal with|-Qb4.Ybr ?st _ _=>set(c:=st)in*end.
assert(Mc:mapped c)by exact M2.
refine(QdYR.work_most c _ _ _(QdYW.YNF c _ _ _ _(YlZR+YlZC+cell YlZN+1400)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros v V;cbn[eval]in V;injection V as<-.
pose proof(lrs _ _ _ _ _ _ L2(l_dec(strlit "i")One(panLang.Const(n2w 0)) (Seq ridge(Seq root_call YlZN))c(ValWord(n2w 0))eq_refl eq_refl))as L3.
match goal with|-Qb4.Ybr ?st _ _=>set(d:=st)in*end.
assert(Md:mapped d)by exact M2.
pose proof(lrs _ _ _ _ _ _ L3(l_seql _ _ _))as L4.
refine(QdYR.work_most d _ _ _(QOB.flat_seq d _ _ YlZR(YlZC+cell YlZN+1200)_ _)_);[| |lia].
{ intros r t k E Nt W;exact(Loop d r t k(reached_trans top start en YlZM At _ _(Yaa _ _ _ _ L4))Md E Nt W). }
intros u Eu;pose proof(YI _ _ _ _ Eu Md)as Mu.
pose proof(lrs _ _ _ _ _ _(lrs _ _ _ _ _ _ L3(l_seqr _ _ _ _ Eu))(l_seql _ _ _))as L5.
destruct(Handles en root_call u _ At L5(conj eq_refl eq_refl))as(mark&Hm&Typed).
refine(QdYR.work_most u _ _ _(QOB.flat_seq u _ _(YlZC+100) (cell YlZN+100)_ _)_);[| |lia].
- refine(QdYR.work_most u _ _ _(QOB.flat_call u _ _ _ YlZC(or_intror eq_refl)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros b l r En;pose proof(reached_child _ _ _ _ _ _(reached_trans top start en YlZM At _ _(Yaa _ _ _ _ L5))(called_run _ _ _ _ _ _ _ En))as A5.
pose proof En as(vs&Args&_);cbn[extra.OPT_MMAP]in Args.
assert(Ev:eval u(Var Local(strlit "m"))=Some(ValWord mark))by exact Hm.
rewrite Ev in Args;destruct(eval u(Var Local(strlit "out")))as[o|]eqn:Out;[|discriminate Args].
assert(A2:extra.OPT_MMAP(eval u)[Var Local(strlit "m");Var Local(strlit "out")]=Some[ValWord mark;o])by(cbn[extra.OPT_MMAP];rewrite Ev,Out;reflexivity).
destruct(entered u(strlit "mpt_root")_ b l r _ _ _ _(proj1 Mu)root_known A2 En)as(-> & ->).
exact(root_work start _ mark Ready A5 Mu eq_refl Typed).
- intros y Y;apply cells;[exact(YI _ _ _ _ Y Mu)|vm_compute;reflexivity|lia].
Qed.
End Builder.
Theorem YlZV:phase_ok PayloadTrie YlZT.
Proof.
refine(Ybk _ _ _(Yad _ _(Yad _ _(Yad _ _ Ygd(Yad _ _ Ycw live_inputs)) (Yad _ _ covered_setter_returns(Yad _ _ sharp_set sharp_root)))(Yad _ _ YlZL YlZK))).
intros input ctxt s0 k(((D&Facts&Live)&Setter&U&R)&Ready&Entries).
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock k s0)M B(Yf7 _(proj1 M)Sites))as(Un&P).
intros s r t w At Ms E Nt W.
refine(builder_work(set_clock k s0)s Ready _ _ At Ms r t w E Nt W).
- intros en site caller args A L C;exact(reached_builder_root_handle input ctxt s0 k en site caller args D Sites(initialized_execution_index_rows input ctxt s0 k D)Entries A L C).
- pose proof(YcA2 _ _ _ _ U R)as Env.
refine(QdlY.ridge_return_budget _ _(row_fee nibble_price) (340+set_price)_ _ _).
+exact(continuing_cost _ _ M B(priced_rows_via_setter _ _ _ _ _ D Setter)).
+intros st Here;split;[exact(YlNR _ _ 0 M B Un P(N.le_0_l _)Here)|exact(Live st Here)].
+exact(YMW _ _ _ _ Env Yhm _(YSz _) (YcA5 set_price root_price)).
Qed.
End Qdnb.
Module Qdnc.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qb4 QaR Qe9 Qaz QbZ Qap QT QN QQ QdY Qs5 QBG QB4 QdJ7 QjJ Qqo QdIm Qbf QJ Qi2 QcK QcL Qgf Qx0 QdZY QdPe QdK9 QxZ Qaw QcE Qb7 Qdk Qdl6 Qddq Qdl9 QY QdlI QdlL QdlW QdlZ Qdlb Qddw QcM Qc6 Qddo QbY Qdlk.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QQ QaP QG QaT Qaw QkC QbY Qb7 QcE QaEx Qh5 Qaz Qap Qab Qw6 Qddo Qddq QY QJ QcK QcL QafW.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qbf Qb4 Qap QQ QN QbZ Qaz.
Import extra.
Import SourceSemantics Parameters.
Import list.
Import QJ Qw6 QuK QxZ Qddq QdlY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Import panLang.
Import QQ QT QJ Qap.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb QaZ Qa6 Qgb.
Import Parameters.
Import ProtectedGlobal.
Import QJ QQ QY QG Qzz.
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
Import QY QN QT QQ Qbb QaZ QaIk QJ.
Import Parameters.
Import Qzz QJ QG QeL.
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
Import QT QN Qbb QaZ QQ.
Import alist.
Import QJ QaZ Qgb QQ Qap Qaz Qnj Qb4 QbZ Qbf QG QcK QcL Qgf QdK4 QdK9 Qfb Qaw Qdk Qx0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Import panLang.
Import QQ QT QJ Qap.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import QaM.
Import Parameters.
Import QY.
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
Import QY QN QT Qbb QaZ QaIk.
Import Qzz QQ.
Import ProtectedGlobal.
Import QG QJ.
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
Import QN QT QY QaM QJ QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl.
Import alignment.
Import QaP Qoa Q1e QaZ.
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Import panLang.
Import QQ QT QJ Qap.
Import Ast.
Import lemmas.
Import alist.
Import extra.
Import option.
Import panSem panProps.
Import QN QT QY QaM QJ QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl.
Import alignment.
Import QaP Qoa Q1e QaZ.
Import SourceSemantics.
Import QdYd.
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
Import QN QT QY QaM QJ QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl.
Import alignment.
Import QaP Qoa Q1e QaZ.
Import SourceSemantics.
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
Import QN QT QY QaM QJ QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl.
Import alignment.
Import QaP Qoa Q1e QaZ.
Import SourceSemantics.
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
Import QN QT QY QaM QJ QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl.
Import alignment.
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
Import QN QT QY QaM QJ QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl.
Import alignment.
Import QaP Qoa Q1e QaZ.
Import SourceSemantics.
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
Import QN QT QY QaM QJ QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl.
Import alignment.
Import QaP Qoa Q1e QaZ.
Import SourceSemantics.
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
Import QN QT QY QaM QJ QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl.
Import alignment.
Import QaP Qoa Q1e QaZ.
Import SourceSemantics.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qap QN QT QQ Qbf QdY Qfb Qik Qga Qoe Qpp QsA QrO.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import Qb4 QaR Qe9 Qaz QbZ Qap QT QN QQ QdY Qbf QBG QDY Qs5 QES QsA Qpp QrO QB4 Qvr.
Import Qbf Qs5 QdIj.
Import IRBackCapDecoderItems Qab QdIm.
Import QaP Q78 Qzz QAn.
Import alist finite_map.
Import QdYP Qpp QrO Qbb.
Import QbIV Qbb QAn Q78 QdYP QOB QQ QdYR QdYT Qau QdYU QbL.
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
Import Qap QN QT QQ Qbf Qb4 Qaz.
Import List Lia Bool.
Import Q1e QdYW QdYV QOB QdYR QdYY.
Import Qdm2 Qdm3.
Import Qdm2 Qdm3 Qdm4.
Import Qdm2 Qdm3 Qdm4 Qdm5.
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
Import QN QT QY QaM QJ QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl.
Import alignment.
Import QaP Qoa Q1e QaZ.
Import SourceSemantics.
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
Import QN QT QY QaM QJ QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl.
Import alignment.
Import QaP Qoa Q1e QaZ.
Import SourceSemantics.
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
Import QN QT QY QaM QJ QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl.
Import alignment.
Import Qzz Qdm2 Qdm3 Qdm4 Qdm5 Qdm6.
Import Qdm8.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QG SiteTracker QJ QT QN Qaw Qab QeL.
Import QcE Qb7 QQ Q1e Qdn4 Qdm2 Qdm4 Qdn5.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qb4 QaR Qe9 Qaz QbZ Qap QT QN QQ QdY Qs5 QBG QB4 QdJ7 QjJ Qqo QdIm Qbf QbY QJ Qi2 QcK QcL Qgf Qx0 QdZY QdPe QdK9 Qaw QcE Qb7 Qdk Qdl6 Qddq Qdl9 QY QdnE QdnF QdnG QdnH QafW QxZ QdlI Qdn4 QdnZ Qdm4 Qdn5 Qdna.
Import Qdlb QdnH Qdn5 Qdna Qdnb.
Import ListNotations.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Definition YlZW:N:=Eval vm_compute in YlZC+YlZS+2000.
Definition YlZX:N:=Eval vm_compute in row_fee nibble_price.
Print YlZW.
Print YlZX.
Definition YlZY limit:=Qdlb.ridge_work limit set_price YlZW YlZX.
Definition YlZZ {F}(start:state 64 F):=forall s,reached QG.entry_call start YFn s ->mapped s ->has_heap s ->YbY YFn s(Yh guestFn_build_mpt_indexed) (YlZY((Qc6.room s+6)/8)).
Section Builder.
Context {F:Type}.
Local Abbreviation work:=(@Qb4.Ybr F).
Local Abbreviation top:=QG.entry_call.
Theorem builder_at(start en:state 64 F)loop:YlZG start ->YlZU start ->(forall u,reached YlZM en ridge u ->mapped u ->work u ridge loop) ->reached top start YlZM en ->mapped en ->work en YlZM(loop+YlZW).
Proof.
intros Ready Handles Loop At M;destruct YlZP as(Pm&Pn);pose proof(lr0 YlZM en)as L0.
rewrite Ya3r in L0 at 2;rewrite Ya3r at 1.
refine(QdYR.work_most en _(loop+YlZC+(mark_fee+YlZO+cell YlZN)+2000)_ _ _);[|rewrite<-N.add_assoc,<-N.add_assoc;apply N.add_le_mono_l;vm_compute;discriminate].
refine(QdYR.work_most en _ _ _(shaped_bind en _ _ _ _ _ mark_fee(loop+YlZC+(YlZO+cell YlZN)+1800)_ _)_);[| |match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
{ intros b l r En;exact(QdYY.body_at _(QdYH.YlCT F)en _ _ b l r _ M Pm En). }
intros b1 l1 r1 v1 z1 En1 Run1 Sa1 Sb1;pose proof(YI _ _ _ _ Run1 M)as M1.
pose proof(lrs _ _ _ _ _ _ L0(l_cont _ _ _ _ _ _ _ _ _ _ _ En1 Run1 Sa1 Sb1))as L1.
match goal with|-Qb4.Ybr ?st _ _=>set(a:=st)in*end.
assert(Ma:mapped a)by exact M1.
refine(QdYR.work_most a _ _ _(shaped_bind a _ _ _ _ _ YlZO(loop+YlZC+cell YlZN+1600)_ _)_);[| |match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
{ intros b l r En;exact(QdYY.body_at _(QdYH.YlCT F)a _ _ b l r _ Ma Pn En). }
intros b2 l2 r2 v2 z2 En2 Run2 Sa2 Sb2;pose proof(YI _ _ _ _ Run2 Ma)as M2.
pose proof(lrs _ _ _ _ _ _ L1(l_cont _ _ _ _ _ _ _ _ _ _ _ En2 Run2 Sa2 Sb2))as L2.
match goal with|-Qb4.Ybr ?st _ _=>set(c:=st)in*end.
assert(Mc:mapped c)by exact M2.
refine(QdYR.work_most c _ _ _(QdYW.YNF c _ _ _ _(loop+YlZC+cell YlZN+1400)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros v V;cbn[eval]in V;injection V as<-.
pose proof(lrs _ _ _ _ _ _ L2(l_dec(strlit "i")One(panLang.Const(n2w 0)) (Seq ridge(Seq root_call YlZN))c(ValWord(n2w 0))eq_refl eq_refl))as L3.
match goal with|-Qb4.Ybr ?st _ _=>set(d:=st)in*end.
assert(Md:mapped d)by exact M2.
pose proof(lrs _ _ _ _ _ _ L3(l_seql _ _ _))as L4.
refine(QdYR.work_most d _ _ _(QOB.flat_seq d _ _ loop(YlZC+cell YlZN+1200)_ _)_);[| |lia].
{ intros r t k E Nt W;exact(Loop d(Yaa _ _ _ _ L4)Md r t k E Nt W). }
intros u Eu;pose proof(YI _ _ _ _ Eu Md)as Mu.
pose proof(lrs _ _ _ _ _ _(lrs _ _ _ _ _ _ L3(l_seqr _ _ _ _ Eu))(l_seql _ _ _))as L5.
destruct(Handles en root_call u _ At L5(conj eq_refl eq_refl))as(mark&Hm&Typed).
refine(QdYR.work_most u _ _ _(QOB.flat_seq u _ _(YlZC+100) (cell YlZN+100)_ _)_);[| |lia].
- refine(QdYR.work_most u _ _ _(QOB.flat_call u _ _ _ YlZC(or_intror eq_refl)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros b l r En;pose proof(reached_child _ _ _ _ _ _(reached_trans top start en YlZM At _ _(Yaa _ _ _ _ L5))(called_run _ _ _ _ _ _ _ En))as A5.
pose proof En as(vs&Args&_);cbn[extra.OPT_MMAP]in Args.
assert(Ev:eval u(Var Local(strlit "m"))=Some(ValWord mark))by exact Hm.
rewrite Ev in Args;destruct(eval u(Var Local(strlit "out")))as[o|]eqn:Out;[|discriminate Args].
assert(A2:extra.OPT_MMAP(eval u)[Var Local(strlit "m");Var Local(strlit "out")]=Some[ValWord mark;o])by(cbn[extra.OPT_MMAP];rewrite Ev,Out;reflexivity).
destruct(entered u(strlit "mpt_root")_ b l r _ _ _ _(proj1 Mu)root_known A2 En)as(-> & ->).
exact(root_work start _ mark Ready A5 Mu eq_refl Typed).
- intros y Y;apply cells;[exact(YI _ _ _ _ Y Mu)|vm_compute;reflexivity|lia].
Qed.
End Builder.
Theorem YlZa:covered_starts(fun _ _ s0 k=>YlZZ(set_clock k s0)).
Proof.
refine(Ybk _ _ _(Yad _ _(Yad _ _(Yad _ _ Ygd(Yad _ _ Ycw live_inputs)) (Yad _ _ covered_setter_returns(Yad _ _ sharp_set sharp_root)))(Yad _ _ YlZL YlZK))).
intros input ctxt s0 k(((D&Facts&Live)&Setter&U&R)&Ready&Entries)s At Map H.
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock k s0)M B(Yf7 _(proj1 M)Sites))as(Un&P).
intros en r t w Here Me E Nt W.
pose proof(reached_trans _ _ _ _ At _ _ Here)as Full.
set(limit:=(Qc6.room s+6)/8).
refine(QdYR.work_most en _((340+set_price)+YE ridge+(YE ridge+YlZX)*(1+limit)+YlZW)_ _ _ r t w E Nt W).
2:{ unfold YlZY,Qdlb.ridge_work;fold limit;change(YE ridge)with 4;lia. }
refine(builder_at(set_clock k s0)en _ Ready _ _ Full Me).
- intros e site caller args A L C;exact(reached_builder_root_handle input ctxt s0 k e site caller args D Sites(initialized_execution_index_rows input ctxt s0 k D)Entries A L C).
- intros u Ur Mu r1 t1 k1 E1 N1 W1.
pose proof(YcA2 _ _ _ _ U R)as Env.
refine(Qdla.ridge_return_budget YFn s YlZX(340+set_price)limit(set_clock k s0) (fun t=>tail_blocks s t Map H)_ _ _ u r1 t1 k1(reached_trans _ _ _ _ Here _ _ Ur)Mu E1 N1 W1).
+exact(continuing_cost _ _ M B(priced_rows_via_setter _ _ _ _ _ D Setter)).
+intros st Site;pose proof(reached_trans _ _ _ _ At _ _ Site)as Fu.
exact(conj(YlNR _ _ 0 M B Un P(N.le_0_l _)Fu)(conj(Live st Fu)Fu)).
+intros st r2 t2 j Site;exact(YMW _ _ _ _ Env Yhm _(YSz _) (YcA5 set_price root_price)st r2 t2 j(reached_trans _ _ _ _ At _ _ Site)).
Qed.
End Qdnc.
Module Qdnd.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe9 Qaz QbZ Qap QT QN QQ QdY Qs5 QBG QB4 QdJ7 QjJ Qqo QdIm QbY Qr8 QJ Qi2 Qgf QdPe QdK9 QxZ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import QdPf QmF QG QaW QdSe QdSf.
  Import Qdfu QcM QbY Qb8 Qgf QaD.
Definition silent(_:exp 64)(_:prog 64):option N:=None.
Lemma silent_checks {F} root(start:state 64 F):forall p,reached_loops root start silent p.
Proof.
fix IH 1;intro p;destruct p;cbn[reached_loops];try exact I;try solve[split;apply IH|apply IH|intros n H;discriminate].
destruct o as[[dst[[tag[key h]]|]]|];try exact I;apply IH.
Qed.
Definition from_beacon(n:N)(p:prog 64):option N:=if YkY "process_unchecked_system_transaction" p then Some n else None.
Example one_cut n:marked_regions(from_beacon n)Yi8=[(YaO,n)].
Proof. reflexivity. Qed.
Definition pre_quote n:=region_quote(from_beacon n)silent block_known Yi8.
Theorem priced_head(start:state 64 HostMemory.HostMemory)n k:YbY QG.entry_call start YaO n ->region_quote(from_beacon n)silent block_known Yi8=Some k ->YbY QG.entry_call start Yi8 k.
Proof.
intros R Q;refine(Y2r(from_beacon n)silent block_known(reached QG.entry_call start)(fun _=>true)_ _ Yi8 k _ _ Q).
- intros p s q u _ _ T Step;exact(reached_child _ _ _ _ _ _ T Step).
- intros f ps p sh z D H;apply(Ydz QG.entry_call start);exact(block_known_sound _ _ _ _ _ _ D H).
- apply YRQ;rewrite one_cut;intros q m[E|[]];injection E as<- <-;exact R.
- apply loops_checks,silent_checks.
Qed.
Import QY.
Definition new_bloom_price:N:=YE Yv5+180000000000000000000.
Definition cheaper_marks(p:prog 64):option N:=if YCP p then Some new_bloom_price else None.
Theorem priced_local(base:state 64 HostMemory.HostMemory)root(start:state 64 HostMemory.HostMemory)cost:reached QG.entry_call base root start ->mapped base ->YbY root start Yv5 new_bloom_price ->Yao2 root start cost ->forall p n,region_quote cheaper_marks silent(known_env cost)p=Some n ->YbY root start p n.
Proof.
intros Origin M Bloom Calls p0 n0 Quote.
refine(Y2r cheaper_marks silent(known_env cost)(reached root start)(fun _=>true)_ _ p0 n0 _ _ Quote).
- intros p s q u _ _ R Step;exact(reached_child _ _ _ _ _ _ R Step).
- intros f ps p sh n D;unfold known_env;destruct(existsb(fun k=>bool_decide(f=k))Yanr)eqn:H.
+intros[= <-];apply existsb_exists in H as(k&Mem&Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+intro Q;apply(Ydz root start);exact(block_known_sound _ _ _ _ _ _ D Q).
- apply marked_regions_hold;intros q n Q s r t k At Ms E Ok W;unfold cheaper_marks in Q;destruct(YCP q)eqn:Mk;[injection Q as<-|discriminate Q].
pose proof(reached_trans _ _ _ _ _ _ Origin At)as Site.
pose proof(Yc3 YCP _ _ _ _(proj1 M)Site Mk)as In;change(List.In q(YeM YCP QG.entry_call))in In;rewrite Yl3M in In;destruct In as[<-|[]].
exact(Bloom s r t k At Ms E Ok W).
- apply loops_checks,silent_checks.
Qed.
End Qdnd.
Module Qdne.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe9 Qaz QbZ Qap QT QN QQ QdY Qs5 QBG QB4 QdJ7 QjJ Qqo QdIm QbY Qr8 QJ Qi2 Qgf QdPe QdK9 QxZ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import QdPf QmF QG QaW QdSe QdSf.
  Import Qdfu QcM QbY Qb8 Qgf QaD.
Definition silent(_:exp 64)(_:prog 64):option N:=None.
Lemma silent_checks {F} root(start:state 64 F):forall p,reached_loops root start silent p.
Proof.
fix IH 1;intro p;destruct p;cbn[reached_loops];try exact I;try solve[split;apply IH|apply IH|intros n H;discriminate].
destruct o as[[dst[[tag[key h]]|]]|];try exact I;apply IH.
Qed.
Definition from_beacon(n:N)(p:prog 64):option N:=if YkY "process_unchecked_system_transaction" p then Some n else None.
Example one_cut n:marked_regions(from_beacon n)Yi8=[(YaO,n)].
Proof. reflexivity. Qed.
Definition pre_quote n:=region_quote(from_beacon n)silent block_known Yi8.
Theorem priced_head(start:state 64 HostMemory.HostMemory)n k:YbY QG.entry_call start YaO n ->region_quote(from_beacon n)silent block_known Yi8=Some k ->YbY QG.entry_call start Yi8 k.
Proof.
intros R Q;refine(Y2r(from_beacon n)silent block_known(reached QG.entry_call start)(fun _=>true)_ _ Yi8 k _ _ Q).
- intros p s q u _ _ T Step;exact(reached_child _ _ _ _ _ _ T Step).
- intros f ps p sh z D H;apply(Ydz QG.entry_call start);exact(block_known_sound _ _ _ _ _ _ D H).
- apply YRQ;rewrite one_cut;intros q m[E|[]];injection E as<- <-;exact R.
- apply loops_checks,silent_checks.
Qed.
Import QY.
Definition new_bloom_price:N:=YE Yv5+2150000000000000000000.
Definition cheaper_marks(p:prog 64):option N:=if YCP p then Some new_bloom_price else None.
Theorem priced_local(base:state 64 HostMemory.HostMemory)root(start:state 64 HostMemory.HostMemory)cost:reached QG.entry_call base root start ->mapped base ->YbY root start Yv5 new_bloom_price ->Yao2 root start cost ->forall p n,region_quote cheaper_marks silent(known_env cost)p=Some n ->YbY root start p n.
Proof.
intros Origin M Bloom Calls p0 n0 Quote.
refine(Y2r cheaper_marks silent(known_env cost)(reached root start)(fun _=>true)_ _ p0 n0 _ _ Quote).
- intros p s q u _ _ R Step;exact(reached_child _ _ _ _ _ _ R Step).
- intros f ps p sh n D;unfold known_env;destruct(existsb(fun k=>bool_decide(f=k))Yanr)eqn:H.
+intros[= <-];apply existsb_exists in H as(k&Mem&Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+intro Q;apply(Ydz root start);exact(block_known_sound _ _ _ _ _ _ D Q).
- apply marked_regions_hold;intros q n Q s r t k At Ms E Ok W;unfold cheaper_marks in Q;destruct(YCP q)eqn:Mk;[injection Q as<-|discriminate Q].
pose proof(reached_trans _ _ _ _ _ _ Origin At)as Site.
pose proof(Yc3 YCP _ _ _ _(proj1 M)Site Mk)as In;change(List.In q(YeM YCP QG.entry_call))in In;rewrite Yl3M in In;destruct In as[<-|[]].
exact(Bloom s r t k At Ms E Ok W).
- apply loops_checks,silent_checks.
Qed.
End Qdne.
Module Qdnf.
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
Import QN QT QU Qbb Qdc QbB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qqo QaY QaZ QaSE Qd9p.
Definition YlZb {F}(s:state 64 F):=exists i,Ya s(strlit "i")i/\ forall n,Ya s(strlit "len")n ->w2n i<=w2n n.
Lemma YlZc {F}(s:state 64 F)i n:Ya s(strlit "i")i ->Ya s(strlit "len")n ->eval s YcdG=Some(ValWord(if w2n n<? w2n(i+n2w 64)%w then n2w 0 else n2w 1)).
Proof.
intros I N;unfold YcdG;cbn[eval loc];rewrite(Ybg _ _ _ _ I),N.
cbn[asm.word_cmp ValWord];rewrite word_lo_w2n;destruct(_<? _);reflexivity.
Qed.
Lemma YlZd {F}(s t:state 64 F):Ya s(strlit "i")(n2w 0) ->evaluate(YcdH,s)=(None,t) ->exists i,Ya t(strlit "i")i/\ forall n,Ya t(strlit "len")n ->w2n i<=w2n n<w2n i+64.
Proof.
intros Z Run.
assert(V:YlZb s)by(exists(n2w 0);split;[exact Z|intros;apply N.le_0_l]).
assert(Step:forall(x y:state 64 F)w,YlZb x ->eval x YcdG=Some(ValWord w) ->w<>n2w 0 ->evaluate(YXw,dec_clock x)=(None,y) ->YlZb y).
{ intros x y w(i&I&Le)G NZ Row.
destruct(Ya2 _ _ _ _ Row)as(v&Call&Inc).
pose proof(Yig _ _ _ _ Call)as L.
assert(Iv:Ya v(strlit "i")i)by(unfold Ya;rewrite L;exact I).
destruct(YcZ _ _ _ _ Inc)as(z&Add& ->).
rewrite(Ybg _ _ _ _ Iv)in Add;injection Add as<-.
exists(i+n2w 64)%w;split;[reflexivity|]. intros n N.
unfold Ya in N;cbn[set_var set_locals locals]in N;rewrite FLOOKUP_UPDATE,L in N.
change(Ya x(strlit "len")n)in N.
rewrite(YlZc _ _ _ I N)in G.
destruct(N.ltb_spec(w2n n)(w2n(i+n2w 64)%w));[injection G as<-;contradiction|lia].
}
destruct(Qd9p.while_exit YlZb YcdG YXw eq_refl(fun x H=>H)Step s t V Run)as((i&I&Le)&G).
- exists i;split;[exact I|]. intros n N;split;[auto|].
rewrite(YlZc _ _ _ I N)in G.
destruct(N.ltb_spec(w2n n)(w2n(i+n2w 64)%w));[|discriminate G].
rewrite<-(n2w_w2n i),word_add_n2w,w2n_n2w in H.
eapply N.lt_le_trans;[exact H|apply N.mod_le;discriminate].
Qed.
End Qdnf.
Module Qdng.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QgV Qaz Qap QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import Qgf Qll QzV QaR QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QzZ QBk QxM QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QAB QBu QBd QBh.
Import QyQ Qfb FrameIterationWork.
Import QBS.
Import QiX QdY QC2 Qga QcM.
Import words.
Import QDf Qrk QdJH.
  Import QdaC QnZ Qoe QaM Qa6Y QxM Qdft QxI Qfb Qga QdaF.
Import QpE Qik.
Definition YlZe:state2:=List.fold_left(take[]) [Row 300 "memcpy" [top;top;(0,256)];Row 300 "memzero" [top;(0,256)]] (sharp_table|+ (strlit "sha256_finish",417),[]).
Definition YlZf:=match YaOZ with Dec _ _ _ p=>p|_=>panLang.Skip end.
Definition YlZg:renv:=[(strlit "rem",(0,63))].
Definition YlZh:=QdaF.all_price trial_text YlZe 100 YlZf YlZg.
Lemma YlZi F:good F YlZe.
Proof.
unfold YlZe;apply(plan_good F[] (List.Forall_nil _));split;[|constructor].
apply YwX;[exact(YkaV F)|].
intros ps p sh D;exact(Qdft.sha_env_sound F _ _ _ _ _ D eq_refl).
Qed.
Definition YlZj:N:=31726.
Theorem YlZk {F}(s:state 64 F):mapped s ->knows s YlZg ->forall r t k,evaluate(YlZf,s)=(r,t) ->r<>Some TimeOut ->source_work YE YlZf s=Some k ->k<=YlZj.
Proof.
intros M K r t k E Nt W.
assert(Q:match YlZh with Some o=>rc o=?YlZj|None=>false end=true)by(vm_compute;reflexivity).
unfold YlZh,all_price in Q;cbn[fst snd]in Q.
destruct(cost _ _ _ _ _)as[o|]eqn:H;[|discriminate Q].
apply N.eqb_eq in Q;rewrite<-Q.
exact(proj1(cost_sound _ _ _ _ s _ o(known_ok F _ _(proj1(YlZi F)) (proj2(YlZi F))) (QdaF.all_loops_ok F trial_text 100 _ _(trial_text_ok F) (proj1(YlZi F)) (proj2(YlZi F)))M K H r t k E Nt W)).
Qed.
End Qdng.
Module Qdnh.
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
Import QT QN QU QQ QdL.
Import asm.
Import panLang.
Open Scope N_scope.
Import Qqo Qbt Qap Qaz Qbf QSV QjJ Qb4 Qmv QbZ QpE Qdnf Qdng QdY Qfb QdJD Qdft QaSE.
Local Opaque evaluate Yi source_work.
Definition YlZl:exp 64:=Op asm.Sub[Var Local(strlit "len");Var Local(strlit "i")].
Lemma YlZm {F}(s t:state 64 F)v:Ya s(strlit "i")(n2w 0) ->evaluate(YcdH,s)=(None,t) ->eval t YlZl=Some v ->knows(set_var(strlit "rem")v t)YlZg.
Proof.
intros Z Run E.
destruct(YlZd _ _ Z Run)as(i&I&Q).
unfold YlZl in E;cbn[eval extra.OPT_MMAP]in E;rewrite I in E.
destruct(FLOOKUP(locals t)(strlit "len"))as[[[n]| |]|]eqn:N;try discriminate E.
specialize(Q n N);injection E as<-.
intros x a u A U;cbn[YlZg rassoc]in A.
destruct(Ydr x(strlit "rem"))as[->|];[|discriminate A].
injection A as<-;cbn[set_var set_locals locals]in U;rewrite FLOOKUP_UPDATE in U.
change(Some(ValWord(n-i)%w)=Some u)in U;injection U as<-.
change(0<=w2n(n-i)%w<=63);rewrite YkSf by lia;lia.
Qed.
Definition YlZn:=YaOb 52 sha_loop_work(4+YlZj).
Theorem YlZo F:@Yb9 F YE Y6L YlZn.
Proof.
intros s r t k M E G W.
revert r t k E G W.
change(Qb4.Ybr s(Seq YaOY(Dec(strlit "i")One(panLang.Const(n2w 0)) (Seq YcdH YaOZ))) (YaOb 52 sha_loop_work(4+YlZj))).
refine(Yr7 s _ _ 52 _(fun r t k=>Yeg _ YaOP YaOY 52(f_equal fst checked_sha_sides)s r t k M)_).
intros u Run;pose proof(YI _ _ _ _ Run M)as Mu.
intros r t k E ok W;refine(Yps _ _ _ _ _ _ _ _ _ _ E ok W).
intros v[= <-]vt vr vk;revert vr vt vk;set(entry:=set_var(strlit "i") (ValWord(n2w 0))u).
refine(Yr7 entry YcdH YaOZ sha_loop_work(4+YlZj) (fun r t k=>sha_loop_fine F entry r t k Mu)_).
intros z Loop;pose proof(YI _ _ _ _ Loop Mu)as Mz.
change(Qb4.Ybr z(Dec(strlit "rem")One YlZl YlZf) (4+YlZj)).
intros r' t' k' E' G' W';refine(Yps _ _ _ _ _ _ _ _ _ _ E' G' W').
intros x X tx rx j;exact(YlZk(set_var(strlit "rem")x z)Mz(YlZm entry z x eq_refl Loop X)rx tx j).
Qed.
End Qdnh.
Module Qdni.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe9 Qaz QbZ Qap QT QN Qbt QdY QhR Qs5 QBG QB4 QdJ7 QjJ Qqo QdIm.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdJ9.
  Import Qdft Qdnh.
Definition sha_price:N:=Eval vm_compute in YlZn.
Definition requests_table:specs:=[(strlit "heap_mark",Yfl 2);(strlit "heap_release",Yfl 5);(strlit "alloc",Yfl 84);(strlit "sha256",Yfl sha_price)].
Lemma requests_table_ok F:@specs_ok F requests_table.
Proof.
apply specs_cons;[apply(fixed_spec F _ _ _ _ _ mark_decl);vm_compute;reflexivity|].
apply specs_cons;[apply(fixed_spec F _ _ _ _ _ YkQr);vm_compute;reflexivity|].
apply specs_cons;[apply(fixed_spec F _ _ _ _ _ alloc_decl);vm_compute;reflexivity|].
apply specs_cons;[exact(Yu8 F _ _ _ _ _ sha_decl(YlZo F))|apply specs_nil].
Qed.
Local Opaque sha_price.
Definition slice_step:N:=sha_price+100.
Definition requests_hash_price:N:=slice_step*1944059872+sha_price+1000.
Definition slice_state a n(o:panSem.v 64)c m a0(l:env) (_:world) (k:N):Prop:=exists i,inside a(16*i) /\ l=[(strlit "i",ValWord(n2w i));(strlit "cat",ValWord c);(strlit "mark",ValWord m);(strlit "arr",ValWord a);(strlit "n",n);(strlit "out",o)] /\k<=a0+slice_step*i.
Lemma next_slice p i:inside p(16*i) ->ordinaryDomain(p+n2w i*n2w 16)%w ->ordinaryDomain(p+(n2w i*n2w 16+n2w 8))%w ->inside p(16*(i+1)).
Proof.
intros In A B;rewrite word_mul_n2w in*;pose proof(Y5M _ _ In)as Top;unfold Yhd in Top.
assert(V:w2n(n2w(i*16):word 64)=16*i)by(rewrite small_word;unfold wrap;lia).
destruct(Yhvx p(n2w(i*16))8 16 ltac:(rewrite V;exact In)eq_refl eq_refl A B)as[Next _].
rewrite V in Next;replace(16*(i+1))with(16*i+16)by lia;exact Next.
Qed.
Theorem requests_hash_work F:@Yb9 F YE(Yh guestFn_compute_requests_hash)requests_hash_price.
Proof.
refine(YqE F requests_table 30 _[strlit "arr";strlit "n";strlit "out"]_(requests_table_ok F)_).
intros vs w L;destruct vs as[|arr[|n[|o[|? ?]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=requests_hash_price);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=requests_hash_price).
assert(Hx:forall k,k<=requests_hash_price ->kx k)by(intros k H;exact H).
assert(Hr:forall v w' k,k<=requests_hash_price ->True ->kr v w' k)by(intros ? ? k H _;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=requests_hash_price)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
unfold guestFn_compute_requests_hash,requests_table;open_step;gwalk;try(apply Hx;unfold after,requests_hash_price in*;lia).
destruct arr as[[arr]|?|? ?].
all:match goal with| |- goes _ _(While _ _) [_;(_,panSem.Val(Word ?c));(_,panSem.Val(Word ?m));(_,panSem.Val(Word ?z));(_,?y);_]_ ?b _ _ _ _=>apply(Ye1(slice_state z y o c m b)) | |- goes _ _(While _ _) [_;(_,?c);(_,?m);(_,?z);(_,?y);_]_ ?b _ _ _ _=>apply(Ye1(fun l' _ a'=>(exists i:word 64,l'=[(strlit "i",panSem.Val(Word i));(strlit "cat",c);(strlit "mark",m);(strlit "arr",z);(strlit "n",y);(strlit "out",o)]) /\a'=b))end.
{ exists 0;split;[left;reflexivity|split;[reflexivity|lia]]. }
{ intros l u a(i&In& -> &Pay);pose proof(Y5M _ _ In)as Top;unfold Yhd in Top.
assert(Rest:a+slice_step<=requests_hash_price-900)by(unfold requests_hash_price,slice_step in*;unfold after in*;nia).
reduce;split;[apply Hx;unfold after,slice_step in*;lia|split;intro G].
- gwalk;try(apply Hx;unfold after,slice_step in*;lia).
match goal with A:ordinaryDomain(arr+n2w i*n2w 16)%w,B:ordinaryDomain(arr+(n2w i*n2w 16+n2w 8))%w|- _=>pose proof(next_slice arr i In A B)as In' end.
exists(i+1);split;[exact In'|split;[rewrite word_add_n2w;reflexivity|unfold after,slice_step in*;lia]].
- gwalk;first[apply Hx|apply Hr;[|exact I]];unfold after,slice_step in*;lia. }
all:try(split;[eexists;reflexivity|reflexivity]).
all:intros zz uz az[[iz ->] ->];reduce;split;[apply Hx;unfold after,requests_hash_price in*;lia|split;intro G];gwalk;first[apply Hx|apply Hr;[|exact I]];unfold after,requests_hash_price in*;lia.
Qed.
Eval vm_compute in(Qdft.requests_hash_price,requests_hash_price).
End Qdni.
Module Qdnj.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe9 Qaz QbZ QT QN QQ QdY Qs5 QBG QB4 QdJ7 QjJ Qqo QdIm Qbf QdJ9 QbY Qr8 QJ QtV Qi2 Qgf QdJA QdPe QdK9 QxZ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import QdPf QmF QG QaW QdSe QdSf.
  Import Qdfu QcM QbY Qgf.
Import QY Qdne.
Definition block_known(f:mlstring):=if bool_decide(f=strlit "compute_requests_hash")then Some Qdni.requests_hash_price else QdPf.block_known f.
Lemma block_known_sound F:@Yds F block_known.
Proof.
intros f args p sh n D Q;unfold block_known in Q;destruct(bool_decide _)eqn:B;[|exact(QdPf.block_known_sound F _ _ _ _ _ D Q)].
apply bool_decide_spec in B;subst f;injection Q as<-;rewrite QdJA.requests_decl in D;injection D as _<- _;exact(Qdni.requests_hash_work F).
Qed.
Definition known_symbol f:=if existsb(fun k=>bool_decide(f=k))Yanr then Some(0,[f])else option_map Y2S(block_known f).
Definition known_env(cost:mlstring->N)f:=if existsb(fun k=>bool_decide(f=k))Yanr then Some(cost f)else block_known f.
Theorem priced_local(base:state 64 HostMemory.HostMemory)root(start:state 64 HostMemory.HostMemory)cost:reached QG.entry_call base root start ->mapped base ->YbY root start Yv5 new_bloom_price ->Yao2 root start cost ->forall p n,region_quote cheaper_marks silent(known_env cost)p=Some n ->YbY root start p n.
Proof.
intros Origin M Bloom Calls p0 n0 Quote.
refine(Y2r cheaper_marks silent(known_env cost)(reached root start)(fun _=>true)_ _ p0 n0 _ _ Quote).
- intros p s q u _ _ R Step;exact(reached_child _ _ _ _ _ _ R Step).
- intros f ps p sh n D;unfold known_env;destruct(existsb(fun k=>bool_decide(f=k))Yanr)eqn:H.
+intros[= <-];apply existsb_exists in H as(k&Mem&Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+intro Q;apply(Ydz root start);exact(block_known_sound _ _ _ _ _ _ D Q).
- apply marked_regions_hold;intros q n Q s r t k At Ms E Ok W;unfold cheaper_marks in Q;destruct(YCP q)eqn:Mk;[injection Q as<-|discriminate Q].
pose proof(reached_trans _ _ _ _ _ _ Origin At)as Site.
pose proof(Yc3 YCP _ _ _ _(proj1 M)Site Mk)as In;change(List.In q(YeM YCP QG.entry_call))in In;rewrite Yl3M in In;destruct In as[<-|[]].
exact(Bloom s r t k At Ms E Ok W).
- apply loops_checks,silent_checks.
Qed.
End Qdnj.
Module Qdnk.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe9 Qaz QbZ QT QN QQ QdY Qs5 QBG QB4 QdJ7 QjJ Qqo QdIm QbY Qr8 QJ Qi2 Qgf QdPe QdK9 QxZ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import QdPf QmF QG QaW QdSe QdSf Qdfr.
  Import Qdfu QcM QbY Qb8 Qgf QaD.
Definition silent(_:exp 64)(_:prog 64):option N:=None.
Lemma silent_checks {F} root(start:state 64 F):forall p,reached_loops root start silent p.
Proof.
fix IH 1;intro p;destruct p;cbn[reached_loops];try exact I;try solve[split;apply IH|apply IH|intros n H;discriminate].
destruct o as[[dst[[tag[key h]]|]]|];try exact I;apply IH.
Qed.
Definition from_beacon(n:N)(p:prog 64):option N:=if YkY "process_unchecked_system_transaction" p then Some n else None.
Example one_cut n:marked_regions(from_beacon n)Yi8=[(YaO,n)].
Proof. reflexivity. Qed.
Definition pre_quote n:=region_quote(from_beacon n)silent block_known Yi8.
Theorem priced_head(start:state 64 HostMemory.HostMemory)n k:YbY QG.entry_call start YaO n ->region_quote(from_beacon n)silent block_known Yi8=Some k ->YbY QG.entry_call start Yi8 k.
Proof.
intros R Q;refine(Y2r(from_beacon n)silent block_known(reached QG.entry_call start)(fun _=>true)_ _ Yi8 k _ _ Q).
- intros p s q u _ _ T Step;exact(reached_child _ _ _ _ _ _ T Step).
- intros f ps p sh z D H;apply(Ydz QG.entry_call start);exact(block_known_sound _ _ _ _ _ _ D H).
- apply YRQ;rewrite one_cut;intros q m[E|[]];injection E as<- <-;exact R.
- apply loops_checks,silent_checks.
Qed.
Import QY.
Theorem priced_local(base:state 64 HostMemory.HostMemory)root(start:state 64 HostMemory.HostMemory)cost:reached QG.entry_call base root start ->mapped base ->YbY root start Yv5 bloom_call_price ->Yao2 root start cost ->forall p n,region_quote bloom_marks silent(known_env cost)p=Some n ->YbY root start p n.
Proof.
intros Origin M Bloom Calls p0 n0 Quote.
refine(Y2r bloom_marks silent(known_env cost)(reached root start)(fun _=>true)_ _ p0 n0 _ _ Quote).
- intros p s q u _ _ R Step;exact(reached_child _ _ _ _ _ _ R Step).
- intros f ps p sh n D;unfold known_env;destruct(existsb(fun k=>bool_decide(f=k))Yanr)eqn:H.
+intros[= <-];apply existsb_exists in H as(k&Mem&Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+intro Q;apply(Ydz root start);exact(block_known_sound _ _ _ _ _ _ D Q).
- apply marked_regions_hold;intros q n Q s r t k At Ms E Ok W;unfold bloom_marks in Q;destruct(YCP q)eqn:Mk;[injection Q as<-|discriminate Q].
pose proof(reached_trans _ _ _ _ _ _ Origin At)as Site.
pose proof(Yc3 YCP _ _ _ _(proj1 M)Site Mk)as In;change(List.In q(YeM YCP QG.entry_call))in In;rewrite Yl3M in In;destruct In as[<-|[]].
exact(Bloom s r t k At Ms E Ok W).
- apply loops_checks,silent_checks.
Qed.
End Qdnk.
Module Qdnl.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe9 Qaz QbZ QT QN QQ QdY Qs5 QBG QB4 QdJ7 QjJ Qqo QdIm QbY Qr8 QJ Qi2 Qgf QdPe QdK9 QxZ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import QG QdSe QdSf Qdfr.
  Import Qddw QY QcM Qc6 Qdnc.
Definition YlZp:=strlit "build_mpt_indexed".
Definition YlZq(c:mlstring->N)(n m:N) (x:mlstring):N:=if bool_decide(x=YlZp)then n else if bool_decide(x=strlit "compute_state_root")then m else c x.
Section EndPrice.
Variable start:state 64 HostMemory.HostMemory.
Variable c:mlstring->N.
Let root:=QG.entry_call.
Hypothesis M:mapped start.
Hypothesis Bloom:YbY root start Yv5 bloom_call_price.
Hypothesis Calls:Yao2 root start c.
Hypothesis Tails:Qdnc.YlZZ start.
Hypothesis Z:forall s,reached root start YFn s->mapped s->has_heap s->YbY YFn s(Yh guestFn_compute_state_root)(QdeK.YlOf s).
Lemma YlZr s:reached root start YFn s ->forall p n,YbY root start p n ->YbY YFn s p n.
Proof. intros At p n B u r t k Site;exact(B u r t k(reached_trans _ _ _ _ _ _ At Site)). Qed.
Definition YaIe(s:state 64 HostMemory.HostMemory):=YlZq c(YlZY((room s+6)/8)) (QdeK.YlOf s).
Lemma local_calls s:reached root start YFn s ->mapped s ->has_heap s ->Yao2 YFn s(YaIe s).
Proof.
intros Site Map Heap f ps p sh In Decl;unfold YaIe,YlZq.
destruct(bool_decide(f=YlZp))eqn:H.
- apply bool_decide_spec in H;subst f.
assert(D:FLOOKUP Yi YlZp=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
rewrite D in Decl;injection Decl as _<- _.
exact(Tails s Site Map Heap).
- destruct(bool_decide(f=strlit "compute_state_root"))eqn:J.
+apply bool_decide_spec in J;subst f.
assert(D:FLOOKUP Yi(strlit "compute_state_root")=Some([(strlit "out",One)],(Yh guestFn_compute_state_root,One)))by(vm_compute;reflexivity).
rewrite D in Decl;injection Decl as _<- _;exact(Z s Site Map Heap).
+exact(YlZr s Site _ _(Calls f ps p sh In Decl)).
Qed.
End EndPrice.
End Qdnl.
Module Qdnm.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QQ QaP QJ QaT QkC QbY QaEx Qh5 Qbt Qap Qab QkH.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import Qw6 Qddo Qddq Qbt QJ QcW QU Qdx.
Definition YlZs {F}(s:state 64 F)limit:=forall n,Ya s(strlit "n")n ->w2n n<=limit.
Theorem YlZt {F} root(start:state 64 F)limit b:(forall s,reached root start ridge s->YlZs s limit)->YbY root start Yhm b ->let g:=fst YanO in let c:=YE(While g Yhm)in YbY root start(While g Yhm) (c+(c+b)*(1+limit)).
Proof.
intros Limit Price g c s r t h Reached M E good W.
set(rank:=fun st:state 64 F=>1+(limit-Ya0G st(strlit "i"))).
assert(Bound:h<=c+(c+b)*rank s).
{ eapply(Yn7 YE g Yhm(fun st k=>mapped st/\ reached root start(While g Yhm)st/\ k=rank st)b); [|exact(conj M(conj Reached eq_refl))|exact E|exact good|exact W].
intros st k v res u[Map[At ->]]G nz clk B nt.
assert(Row:reached root start Yhm(dec_clock st))by(eapply reached_child;[exact At|eapply while_body_run;eassumption||lia]).
split;[intros j;exact(Price(dec_clock st)res u j Row Map B nt)|].
destruct res as[exit|];[destruct exit|];try solve[unfold rank;lia].
- exfalso;exact(YE4 Yhm eq_refl _ _ B).
- exists(rank u);split;[|split;[exact(YI _ _ _ _ B Map)|split;[|reflexivity]]].
2:{ eapply reached_child;[exact At|eapply while_next_run with(w:=v) (r:=None);[exact G|exact nz|lia|exact B|left;reflexivity]]. }
change(eval st(Cmp Lower(Var Local(strlit "i")) (Var Local(strlit "n")))=Some(ValWord v))in G.
destruct(lower_true _ _ _ _ G nz)as(i&n&I&Nn&Less).
pose proof(Limit st At n Nn)as Hi.
pose proof(Yhy(strlit "i")Yhm 1 eq_refl(dec_clock st)i I)as Next.
rewrite B in Next.
unfold rank;rewrite(Ya0I _ _ _ I),(Ya0I _ _ _ Next).
unfold word_add;rewrite !w2n_n2w.
pose proof(w2n_lt n)as Fit.
change(dimword 64)with 18446744073709551616 in*.
rewrite(N.mod_small 1)by lia;rewrite N.mod_small by lia;lia. }
eapply N.le_trans;[exact Bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold rank;lia.
Qed.
End Qdnm.
Module Qdnn.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qbf QN QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import list.
Import QJ Qw6 QuK QxZ Qddq Qddv Qdnm.
Section VariableRoom.
Variable limit:N.
Lemma YlZu {F} root(start:state 64 F)b: (forall s,reached root start ridge s->YlZs s limit)->YbY root start Yhm b ->reached_loops root start(ridge_extra limit b)(Yh guestFn_build_mpt_indexed).
Proof.
intros Lim Row;unfold Yh;cbn[guestFn_build_mpt_indexed body reached_loops];split;[|repeat split].
intros extra H;unfold ridge_extra in H;injection H as<-;exact(YlZt root start limit b Lim Row).
Qed.
Theorem YlZv {F} root(start:state 64 F)update digest: (forall s,reached root start ridge s->YlZs s limit)->YbY root start(Yh guestFn_mpt_set)update ->YbY root start(Yh guestFn_mpt_root)digest ->YbY root start(Yh guestFn_build_mpt_indexed)(ridge_work limit update digest).
Proof.
intros Lim U R;pose proof(YcA2 _ _ _ _ U R)as Env.
apply(YVZ root start(ridge_extra limit(340+update))(Y2M update digest)Env); [apply YlZu;[exact Lim|];exact(YMW root start _ _ Env Yhm _(YSz _) (YcA5 update digest))|exact(ridge_reflects limit update digest)].
Qed.
End VariableRoom.
End Qdnn.
Module Qdno.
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
Import QN QT QJ Qav SiteTracker.
Import QTJ Qey QU.
Open Scope N_scope.
Import Qddw.
Definition YlZw(p:prog 64):bool:=match p with|panLang.Call(Some(None,None))f[_;Var Local k;_]=>bool_decide(f=strlit "build_mpt_indexed") &&bool_decide(k=strlit "ntx") |_=>false end.
Definition YlZx(f:mlstring):=negb(existsb(fun g=>bool_decide(f=g)) [strlit "execute_block";strlit "run_attempt";strlit "attempt_l1";strlit "attempt_l2";strlit "attempt_l3";strlit "attempt_l4";strlit "attempt_l5";strlit "attempt_l6";strlit "attempt_l7";strlit "verify_stateless_new_payload";strlit "main"]).
Example counted_scope:forallb(YaF YlZw YlZx)(functions guestAst)=true/\ forallb(YaF(fun _=>false)YlZx)(functions guestAst)=true/\excludes_site(fun _=>false)YlZx YFn=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YlZy {F}(s:state 64 F):=forall w,Ya s(strlit "ntx")w ->w2n w<=8279.
Lemma counted_path {F}(s t:state 64 F)q:code s=Yi ->YlZy s ->reached YFn s q t ->YlZw q=true ->YlZy t.
Proof.
intros C Bound Site Mark n Word.
destruct counted_scope as(M&A&B).
pose proof(YNS _ _ _ _ _ _ M A B C Site Mark)as L.
pose proof(Yjq(strlit "ntx")YFn s q t eq_refl L)as Eq.
apply Bound;unfold Ya;rewrite<-Eq;exact Word.
Qed.
End Qdno.
Module Qdnp.
Import Q4g Qab.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import Qas QT QQ Qaf QJ QG Q2F Q6Q Q3y Qa8 Q4g QAN QTt Q4o Q3z Q3P Qu8 Qms QZQ Q99 QMJ Q0d QN QaT Qc9M QW0 Qau QdB QsN Qcpj Qcpp Qcpc Qcpq Qcq0 Qcpx QrT Q9k QPX Qcq2 QXe QdBg QdBh QdBi QdBs QMg QtQ.
Import HostMemory.
Import QRR QYa QQX QWW QVZ QAN QXX QMg Qsg QBv QBA.
Import QWd QYs QXF QKb QHB QYQ Q6Q.
Import Q9y.
Import Q64 Q3y Qchs QOc Q99 QcnQ Qcnb Qcis QT2 QXH Q4g.
Import Qfy QZK QCN QMw QWU Qeg QZL QZh QVa QaM Qc7 ProtectedGlobal QaX Qhf QiM Qiq QiI Qb8 Qid Qjg Qjj Qi9 Qgd Qfw Qbb Qms QJE QBR Qln Qh5 QmM Qhl Qgv Qj7 Qh7.
Import QaY QaW.
Import QLe.
Import QYL QZl.
Import QZB.
Import QOZ QZP QfQ QZ5 QUG Qvs Qrg QbY QeV QeB QdB Qab QdG QeW QdW QaP QT Qme QQ Qaf QJ QN QEK Qau Qit Qas QG QY QaT Qav QDz Qum Qbg QPS QXt QnI QZ2 QWI Q18 Qs9 Q2i Qa8.
Import Qc3G.
Import Qcpf Qcpd Qcpe.
Import Qcpi Qcpk QUZ QFr QVi Qcpo Q2F Qciw Qcnc Qciu QMJ QW0 Qcpq Qcpu Qcpw Q1S QQO Qt8 Qcpx Qcpc Qcpp Qcpj QsN Qcmo QQG QzX Qq7 QtQ QTt Q4o QQw Q3z QZQ Qu8 Qc9M Q3P QqU Q73 Qnq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import QT Qav QK4 QaY QQ Qaf QJ Qab QY Qau QG Qa8.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QDz QcXn QYg.
Local Opaque evaluate guestAst.
Import QDz QQ QsN Q0S Qcpb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdB Qq7 QJ Qab QQ QG QN QT Qaf QeB Qln QuD QfQ Qxa Qb8 Qgd.
Open Scope N_scope.
Import Qiz QwX Qa8 Qau QaT Q2B QBs QGi Q3i.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf QeL QJ SiteTracker QG QQ QN QT QY.
Import QbY Qc7 Qgn QaM Qab QXc Qav QGi QaP QZv QZy.
Import QY1 ProtectedGlobal.
Import HostMemory.
Import Q15 Q3u Qau QBs QDo Q3h.
Import Q0m Qas QIq QHR QMK Qkf Q4H Q4j QM8 QNX QbM Qbs Q2h QTy Qdc Q4R Q4I Q4T ReceiptHistoryRelocationStep Q3f ReceiptHistoryCoveredDestroy Q3Q QcB Qj5 Q2Z Q0K QE7 QUl Q4u Q4n Q4v QUk Q5g QzH Qwr QzI.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q44 Q5b Q41 Q4O Q3g QEm Q4G Q42 Q1N Q4C QVJ Q4P Qdu QIg.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5u Qp9 QE2 Qbg.
Import panLang.
Import Q5R Q4Z.
Import panLang.
Import Q3J QFk QyC QQA QTc QhP QcO Qmq Qpf QU4 QlD QJ5 Q3D QYS QSr QZ7 QEA Qt9 QHL QdW QZp Qum Qs9 Qme.
Import alist.
Import QdG QeW.
Import panLang.
Open Scope N_scope.
Import QCd QuD QzI Qwr QzH Qd3F QF0.
Open Scope N_scope.
Import Qt9 Qgd Qfw.
Local Opaque evaluate Yi guestAst.
Import QcrV Qau.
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
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QT QQ QbM Qaf QJ QY QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5D Qbg QaW QaM QcmF QcmD QaT Qas Qau Qg7 Qkf QccK Qab Q0s Qav.
Import Q8t QcqU QM8 Q9r QMK Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1A QbnF QcqZ.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqj Qcqk Qcql Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqy Qcqw QcrW Q7h QcmL QaM.
Import Q7h QcrX QcrY Qv8 Qab Qd2b Qd2c Qd2d Qwr QzH QzI QuD QUk QcB QN Q5f QF1 QIg QV6 Qd2i QEX Qd2j Q7J Qd3A Qau QPM Qcsj Q6D Qcs2 QaT Qcry Qcs1 QUi Qcmm Qcin Qcml Qcmn QnI Qms QC9 QT2 QfQ Qcmo QQ QM7 Qp9 Qu8 QcnN QcnO QL1 QsN QtQ QXH QMg.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import Qas Qfy QT QKb QJ Qab QqU Qsg QQX QBv QHB QRR QBA QN Qau QG QAN QP0 QIS QJk QaW Qav QAF QaX.
Import extra.
Import QYa Qnq Qln QWW QVZ QXX Qa8 QMJ QCN QdB QFr QWd QUZ QYs QXF QaT QYQ QUU QO2 Qtu Qic Qsg Qaf QY QIw QTt Q5f Qkf QC9 QtQ QsN Q2F Qcoh Qab QEX.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QIw QF1 Qcsj QUU QC9 Qcs3 Q6D QE2 Qcry Qcs1.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT Qum Qme Qq7 QQ Qaf QJ QN Qau QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import Qs9 Qau Qa8 QaP QaM QY QJ Qab QQ Qxa Qiz QzM Qaf.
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
Import SourceSemantics.
Import QaM QQ QbM QJ QN QG Q1f.
Open Scope N_scope.
Import Qic Qtu QU8 QC9 QO2 QnI QqU Qms Qsg QrT QzX QsN QF0 Qu8 Qnq QIw QW2 QL1 Qbg QaW Qb8 QfQ Qcrd QH7 QVP Qcrb QDo QAF Qp9 QM7 QPM Qcro Qcs5 Qcrn QOY Qt9 QdW QSO Qcsi Qcsc QuD QF1 QAm QY QkT.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN QQ QaM Qb8 Qp9 QcO QJ Qab QzM QCd Q9S QEA QV6 Qwr Q74.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QrT Qt9 Qcv8 Qcv9 QAJ QH7 QOY QUU Qic Qtu QfQ QVP QDo Qd2Y QPM Qd2Z Qd3B Qd3A Q7J Qd2X Q45 Q8O Q9g Qd3E QIg QCd QuD Qwr QzH QzI Qd2j QEX QF1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdB Qq7 QJ Qab QQ QG QN QT Qaf QeB Qln QuD QfQ Qxa Qb8 Qgd.
Open Scope N_scope.
Import Qiz QwX Qa8 Qau QaT Q2B QBs QGi Q3i.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf QeL QJ SiteTracker QG QQ QN QT QY.
Import QbY Qc7 Qgn QaM Qab QXc Qav QGi QaP QZv QZy.
Import QY1 ProtectedGlobal.
Import HostMemory.
Import Q15 Q3u Qau QBs QDo Q3h.
Import Q0m Qas QIq QHR QMK Qkf Q4H Q4j QM8 QNX QbM Qbs Q2h QTy Qdc Q4R Q4I Q4T ReceiptHistoryRelocationStep Q3f ReceiptHistoryCoveredDestroy Q3Q QcB Qj5 Q2Z Q0K QE7 QUl Q4u Q4n Q4v QUk Q5g QzH Qwr QzI.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q44 Q5b Q41 Q4O Q3g QEm Q4G Q42 Q1N Q4C QVJ Q4P Qdu QIg.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5u Qp9 QE2 Qbg.
Import panLang.
Import Q5R Q4Z.
Import panLang.
Import Q3J QFk QyC QQA QTc QhP QcO Qmq Qpf QU4 QlD QJ5 Q3D QYS QSr QZ7 QEA Qt9 QHL QdW QZp Qum Qs9 Qme.
Import alist.
Import QdG QeW.
Import panLang.
Open Scope N_scope.
Import QCd QuD QzI Qwr QzH Qd3F QF0.
Open Scope N_scope.
Import Qt9 Qgd Qfw Qd3G Qd3U QUJ Qic QrT QPX QXe QK4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3V QCd QuD QZp Qd3G Q9z QSY Qic QOY QUT QdG QSO QcHy Q6P Qt9 Qtu QrT QdW QeW QaW QQ.
Import Qfy QZK QCN QMw QWU Qeg QZL QZh QVa QaM Qc7 ProtectedGlobal QaX Qhf QiM Qiq QiI Qb8 Qid Qjg Qjj Qi9 Qgd Qfw Qbb Qnq Qms QJE QBR Qln Qh5 QmM Qhl Qgv Qj7 Qh7 QQO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qbg QG QQ QaY QY QaW.
Import SourceSemantics.
Import lemmas.
Import QeB.
Import alignment.
Import extra.
Import option.
Import Qas Qt8.
Import asm.
Import list.
Import alist.
Import ffi.
Import QLe.
Import QYL QZl.
Import QZB.
Import QPS QOZ QZP QfQ QZ5 QUG Qvs Qrg QbY QeV QeB QdB Qab QdG QeW QdW QaP QT Qme QQ Qaf QJ QN QEK Qau Qit Qas QG QY Qa8 QaT Qav Qs9 QDz Qq7 Qum Qbg.
Import HostMemory.
Import Qt8 QPS QXt QnI QZ2 QVi QQO QFr QWI Q1S Q18 QzX Qs9 Q2i Qa8 Qq7 QQG Qcq9 QG QJ QN QT QQ QY Qaf QdG QbY Qrg Qme Qvs QCt QeV Qav QwX Qiz Qcq5 Qcq6.
Import QPX QCt Qvs Qrg QrT Q0S Qcq2.
Open Scope N_scope.
Local Opaque Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdB Qq7 QJ Qab QQ QG QN QT Qaf QeB Qln QuD QfQ Qxa Qb8 Qgd.
Open Scope N_scope.
Import Qiz QwX Qa8 Qau QaT Q2B QBs QGi Q3i.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf QeL QJ SiteTracker QG QQ QN QT QY.
Import QbY Qc7 Qgn QaM Qab QXc Qav QGi QaP QZv QZy.
Import QY1 ProtectedGlobal.
Import HostMemory.
Import Q15 Q3u Qau QBs QDo Q3h.
Import Q0m Qas QIq QHR QMK Qkf Q4H Q4j QM8 QNX QbM Qbs Q2h QTy Qdc Q4R Q4I Q4T ReceiptHistoryRelocationStep Q3f ReceiptHistoryCoveredDestroy Q3Q QcB Qj5 Q2Z Q0K QE7 QUl Q4u Q4n Q4v QUk Q5g QzH Qwr QzI.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q44 Q5b Q41 Q4O Q3g QEm Q4G Q42 Q1N Q4C QVJ Q4P Qdu QIg.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5u Qp9 QE2 Qbg.
Import panLang.
Import Q5R Q4Z.
Import panLang.
Import Q3J QFk QyC QQA QTc QhP QcO Qmq Qpf QU4 QlD QJ5 Q3D QYS QSr QZ7 QEA Qt9 QHL QdW QZp Qum Qs9 Qme.
Import alist.
Import QdG QeW.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3B Qd2i QuD QzI QkT Qd2Z Q9g Qd3Y QCd QEX Qic Qtu QSY QF1 QcO.
Import Qd3d Q7J Qd3a Qd3Z Qd3X Qd3W Qd3V Q45 Q8O Qd3E Qd3G Qwr QzH Qd3F Q9k QcvI.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdBu QdBq QdER QdEZ Qd3e QdEQ.
Import Qd39 Qd3E QzH QSr QZ7 QzI Qd3W QdBi QdBr QdBv QdBw QdBx Qc3D Qcq2.
Import QN QT QJ Qaf QaM ProtectedGlobal Qav.
Import QQ QY QaT QG QaX QeV QdW QeW Qab QdG QaYi Qme.
Import QaYk Qrg.
Import Qc3Q.
Import Qc3S Qc3O QaZQ Qid QaY3 QeB Qc3P.
Import Qc3A Qc37 Qc3C Qc3B Qc3G Qc3U QkC Qc7 Qc3T.
Import QqP QK4 QwX Qc3b Qic QcvI QXe Qcq4 QPX Qcq3 QcO QdEJ QdEI QUJ Qbg QaW QdEK QdEL QdFs Qcpx QzX Qq7 Qb8.
Import QdB QEU Qc3E Qc3V QaY QWI QcXv Qms QQG QrT QsN Q0S QtQ Qcq1.
Import QdBt Qcq0 Qcpc QdSW QdSX QdSY QdSZ QdSa QdSb QdSc.
Local Opaque evaluate Yi guestAst.
Import QdEQ QdER SiteTracker Qag3 QbY Qrg.
Import Qbg QaW Qs2.
Import QdSd QdSe QTJ QP0 Qav Qc7.
Import QdSf.
Definition YlZz:list(exp 64):=[panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 56)]);panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 64)]);loc "rqh"].
Definition Y9z:prog 64:=discard "compute_requests_hash" YlZz.
Definition Yla0(p:prog 64):=match p with panLang.Call(Some(None,None))f(panLang.Load _ _::_)=>bool_decide(f=strlit "compute_requests_hash")|_=>false end.
Lemma Yla1:YeM Yla0 QG.entry_call=[Y9z].
Proof. vm_compute;reflexivity. Qed.
Example call_after_tail:forallb(cut_entry tail_mark Yla0 anywhere)(functions guestAst)=true/\ Yfu tail_mark Yla0 anywhere QG.entry_call=true/\Yfu tail_mark Yla0 anywhere Y9z=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example tail_marks:forallb(YaF allocation_mark tail_member)(functions guestAst)=true/\ forallb(YaF Yla0 tail_member)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example call_after_allocation:forallb(cut_entry allocation_mark Yla0 within)(functions guestAst)=true/\ Yfu allocation_mark Yla0 within YfC=true/\Yfu allocation_mark Yla0 within Y9z=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yla2(start s:S):mapped start ->reached QG.entry_call start Y9z s ->exists b last e,reached QG.entry_call start YaO b/\reached YaO b YfC last/\ lreach YfC last Yxr e/\lreach Yxr e Y9z s.
Proof.
intros M At;pose proof(proj1 M)as C.
destruct call_after_tail as(T1&I1&O1).
destruct(Yfz _ _ _ T1 _ _ _ _ C I1 O1 At)as(q1&last&Mark1&R1&S1).
pose proof(Yc3 tail_mark _ _ _ _ C R1 Mark1)as Z1;rewrite tail_sites in Z1;destruct Z1 as[<-|[]].
destruct tail_after_beacon as(T2&I2&O2).
destruct(Yfz _ _ _ T2 _ _ _ _ C I2 O2 R1)as(q2&b&Mark2&R2&S2).
pose proof(Yc3 YJK _ _ _ _ C R2 Mark2)as Z2;rewrite Yl3N in Z2;destruct Z2 as[<-|[]].
pose proof(YJ _ _ C _ _ R1)as Cl.
destruct call_after_allocation as(T3&I3&O3).
destruct(Yfz _ _ _ T3 _ _ _ _ Cl I3 O3 S1)as(q3&e&Mark3&R3&S3).
pose proof(Yc3 allocation_mark _ _ _ _ C(reached_trans _ _ _ _ _ _ R1 R3)Mark3)as Z3;rewrite Yl3O in Z3;destruct Z3 as[<-|[]].
destruct tail_scope as(Closed&Root&Inner);destruct tail_marks as(Alloc&Bloom).
exists b,last,e;split;[exact R2|split;[exact S2|split]].
- exact(YNS allocation_mark tail_member _ _ _ _ Alloc Closed Root Cl R3 Mark3).
- exact(YNS Yla0 tail_member _ _ _ _ Bloom Closed Inner(YJ _ _ Cl _ _ R3)S3 ltac:(vm_compute;reflexivity)).
Qed.
End Qdnp.
Module Qdnq.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QgV Qaz Qap QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork QbQ Qva Qa3 Qe4.
Import Qgf Qll QzV QaR QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QzZ QBk QxM QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QAB QBu QBd QBh.
Import QyQ Qfb FrameIterationWork Qbf.
Import QBS.
Import QiX QdY QC2 Qga QcM.
Import words.
Import QDf Qrk Qik QdJH.
  Import QdaC QnZ Qoe QaM Qa6Y QxM Qdft QxI Qfb Qga QdaF.
Definition request_map:=sharp_table|+ (strlit "sha256",sha_price).
Definition eight:renv:=[(strlit "n",(0,8))].
Definition req_body:=Yh guestFn_compute_requests_hash.
Definition req_cost:=QdaF.all_price trial_text(request_map,[])100 req_body eight.
Definition req_limit:=Eval vm_compute in match req_cost with Some o=>rc o|None=>0 end.
Print req_limit.
Lemma request_map_sound F:@Yds F(YaN request_map).
Proof.
apply YwX;[exact(YkaV F)|].
intros ps p sh D;cbn[fst snd]in D|-*;rewrite Qdft.sha_decl in D;injection D as _<- _;exact(sha_work F).
Qed.
Theorem Yla3 {F}(s:state 64 F):mapped s ->knows s eight ->forall r t k,evaluate(req_body,s)=(r,t) ->r<>Some TimeOut ->source_work YE req_body s=Some k ->k<=req_limit.
Proof.
intros M K r t k E Nt W.
assert(Q:match req_cost with Some o=>rc o=?req_limit|None=>false end=true)by(vm_compute;reflexivity).
unfold req_cost,all_price in Q;cbn[fst snd]in Q.
destruct(cost _ _ _ _ _)as[o|]eqn:H;[|discriminate Q].
apply N.eqb_eq in Q;rewrite<-Q.
exact(proj1(cost_sound _ _ _ _ s _ o(known_ok F request_map[] (request_map_sound F) (List.Forall_nil _)) (QdaF.all_loops_ok F trial_text 100 request_map[] (trial_text_ok F) (request_map_sound F) (List.Forall_nil _))M K H r t k E Nt W)).
Qed.
Print req_limit.
End Qdnq.
Module Qdnr.
Import Q4g Qab.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import Qas QT QQ QJ QG Q2F Q6Q Q3y Qa8 Q4g QAN QTt Q4o Q3z Q3P Qu8 Qms QZQ Q99 QMJ Q0d QN QaT Qc9M QW0 Qau QdB QsN Qcpj Qcpp Qcpc Qcpq Qcq0 Qcpx QrT Q9k QPX Qcq2 QXe QdBg QdBh QdBi QdBs QMg QtQ QZ.
Import HostMemory.
Import QRR QYa QQX QWW QVZ QAN QXX QMg Qsg QBv QBA.
Import QWd QYs QXF QKb QHB QYQ Q6Q.
Import Q9y.
Import Q64 Q3y Qchs QOc Q99 QcnQ Qcnb Qcis QT2 QXH Q4g.
Import Qfy QZK QCN QMw QWU Qeg QZL QZh QVa QaM Qc7 ProtectedGlobal QaX Qhf QiM Qiq QiI Qb8 Qid Qjg Qjj Qi9 Qgd Qfw Qbb Qms QJE QBR Qln Qh5 QmM Qhl Qgv Qj7 Qh7.
Import QaY.
Import QLe.
Import QYL QZl.
Import QZB.
Import QOZ QZP QfQ QZ5 QUG Qvs Qrg QbY QeV QeB QdB Qab QdG QeW QdW QaP QT Qme QQ QJ QN QEK Qau Qit QZ Qas QG QaT QDz Qum QPS QXt QnI QZ2 QWI Q18 Qs9 Q2i Qa8.
Import Qc3G.
Import Qcpf Qcpd Qcpe.
Import Qcpi Qcpk QUZ QFr QVi Qcpo Q2F Qciw Qcnc Qciu QMJ QW0 Qcpq Qcpu Qcpw Q1S QQO Qt8 Qcpx Qcpc Qcpp Qcpj QsN Qcmo QQG QzX Qq7 QtQ QTt Q4o QQw Q3z QZQ Qu8 Qc9M Q3P QqU Q73 Qnq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import QZ QT QK4 QaY QQ QJ Qab Qau QG Qa8.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QDz QcXn QYg.
Local Opaque evaluate guestAst.
Import QDz QQ QsN Q0S Qcpb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdB Qq7 QJ Qab QQ QG QN QT QeB Qln QuD QfQ Qxa Qb8 Qgd.
Open Scope N_scope.
Import QZ Qiz QwX Qa8 Qau QaT Q2B QBs QGi Q3i.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QeL QJ SiteTracker QG QQ QN QT.
Import QZ QbY Qc7 Qgn QaM Qab QXc QGi QaP QZv QZy.
Import QY1 ProtectedGlobal.
Import HostMemory.
Import Q15 Q3u Qau QBs QDo Q3h.
Import Q0m Qas QIq QHR QMK Qkf Q4H Q4j QM8 QNX QbM Qbs Q2h QTy Qdc Q4R Q4I Q4T ReceiptHistoryRelocationStep Q3f ReceiptHistoryCoveredDestroy Q3Q QcB Qj5 Q2Z Q0K QE7 QUl Q4u Q4n Q4v QUk Q5g QzH Qwr QzI.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q44 Q5b Q41 Q4O Q3g QEm Q4G Q42 Q1N Q4C QVJ Q4P Qdu QIg.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5u Qp9 QE2.
Import panLang.
Import Q5R Q4Z.
Import panLang.
Import Q3J QFk QyC QQA QTc QhP QcO Qmq Qpf QU4 QlD QJ5 Q3D QYS QSr QZ7 QEA Qt9 QHL QdW QZp Qum Qs9 Qme.
Import alist.
Import QdG QeW.
Import panLang.
Open Scope N_scope.
Import QCd QuD QzI Qwr QzH Qd3F QF0.
Open Scope N_scope.
Import Qt9 Qgd Qfw.
Local Opaque evaluate Yi guestAst.
Import QcrV Qau.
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
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QZ QT QQ QbM QJ QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5D QaM QcmF QcmD QaT Qas Qau Qg7 Qkf QccK Qab Q0s.
Import Q8t QcqU QM8 Q9r QMK Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1A QbnF QcqZ.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqj Qcqk Qcql Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqy Qcqw QcrW Q7h QcmL QaM.
Import Q7h QcrX QcrY Qv8 Qab Qd2b Qd2c Qd2d Qwr QzH QzI QuD QUk QcB QN Q5f QF1 QIg QV6 Qd2i QEX Qd2j Q7J Qd3A Qau QPM Qcsj Q6D Qcs2 QaT Qcry Qcs1 QUi Qcmm Qcin Qcml Qcmn QnI Qms QC9 QT2 QfQ Qcmo QQ QM7 Qp9 Qu8 QcnN QcnO QL1 QsN QtQ QXH QMg QZ.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import Qas Qfy QT QKb QJ Qab QqU Qsg QQX QBv QHB QRR QBA QN Qau QG QAN QIS QJk QAF QaX.
Import extra.
Import QYa Qnq Qln QWW QVZ QXX Qa8 QMJ QCN QdB QFr QWd QUZ QYs QXF QaT QYQ QUU QO2 Qtu Qic Qsg QIw QTt Q5f Qkf QC9 QtQ QsN Q2F Qcoh Qab QEX.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QIw QF1 Qcsj QUU QC9 Qcs3 Q6D QE2 Qcry Qcs1.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QZ QT Qum Qme Qq7 QQ QJ QN Qau QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import Qs9 Qau Qa8 QZ QaP QaM QJ Qab QQ Qxa Qiz QzM.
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
Import SourceSemantics.
Import QZ QaM QQ QbM QJ QN QG Q1f.
Open Scope N_scope.
Import Qic Qtu QU8 QC9 QO2 QnI QqU Qms Qsg QrT QzX QsN QF0 Qu8 Qnq QIw QW2 QL1 Qb8 QfQ Qcrd QH7 QVP Qcrb QDo QAF Qp9 QM7 QPM Qcro Qcs5 Qcrn QOY Qt9 QdW QSO Qcsi Qcsc QuD QF1 QAm QkT.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN QQ QZ QaM Qb8 Qp9 QcO QJ Qab QzM QCd Q9S QEA QV6 Qwr Q74.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QrT Qt9 Qcv8 Qcv9 QAJ QH7 QOY QUU Qic Qtu QfQ QVP QDo Qd2Y QPM Qd2Z Qd3B Qd3A Q7J Qd2X Q45 Q8O Q9g Qd3E QIg QCd QuD Qwr QzH QzI Qd2j QEX QF1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdB Qq7 QJ Qab QQ QG QN QT QeB Qln QuD QfQ Qxa Qb8 Qgd.
Open Scope N_scope.
Import QZ Qiz QwX Qa8 Qau QaT Q2B QBs QGi Q3i.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QeL QJ SiteTracker QG QQ QN QT.
Import QZ QbY Qc7 Qgn QaM Qab QXc QGi QaP QZv QZy.
Import QY1 ProtectedGlobal.
Import HostMemory.
Import Q15 Q3u Qau QBs QDo Q3h.
Import Q0m Qas QIq QHR QMK Qkf Q4H Q4j QM8 QNX QbM Qbs Q2h QTy Qdc Q4R Q4I Q4T ReceiptHistoryRelocationStep Q3f ReceiptHistoryCoveredDestroy Q3Q QcB Qj5 Q2Z Q0K QE7 QUl Q4u Q4n Q4v QUk Q5g QzH Qwr QzI.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q44 Q5b Q41 Q4O Q3g QEm Q4G Q42 Q1N Q4C QVJ Q4P Qdu QIg.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5u Qp9 QE2.
Import panLang.
Import Q5R Q4Z.
Import panLang.
Import Q3J QFk QyC QQA QTc QhP QcO Qmq Qpf QU4 QlD QJ5 Q3D QYS QSr QZ7 QEA Qt9 QHL QdW QZp Qum Qs9 Qme.
Import alist.
Import QdG QeW.
Import panLang.
Open Scope N_scope.
Import QCd QuD QzI Qwr QzH Qd3F QF0.
Open Scope N_scope.
Import Qt9 Qgd Qfw Qd3G Qd3U QUJ Qic QrT QPX QXe QK4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3V QCd QuD QZp Qd3G Q9z QSY Qic QOY QUT QdG QSO QcHy Q6P Qt9 Qtu QrT QdW QeW QQ.
Import Qfy QZK QCN QMw QWU Qeg QZL QZh QVa QaM Qc7 ProtectedGlobal QaX Qhf QiM Qiq QiI Qb8 Qid Qjg Qjj Qi9 Qgd Qfw Qbb Qnq Qms QJE QBR Qln Qh5 QmM Qhl Qgv Qj7 Qh7 QQO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaY.
Import SourceSemantics.
Import lemmas.
Import QZ QeB.
Import alignment.
Import extra.
Import option.
Import Qas Qt8.
Import asm.
Import list.
Import alist.
Import ffi.
Import QLe.
Import QYL QZl.
Import QZB.
Import QPS QOZ QZP QfQ QZ5 QUG Qvs Qrg QbY QeV QeB QdB Qab QdG QeW QdW QaP QT Qme QQ QJ QN QEK Qau Qit QZ Qas QG Qa8 QaT Qs9 QDz Qq7 Qum.
Import HostMemory.
Import Qt8 QPS QXt QnI QZ2 QVi QQO QFr QWI Q1S Q18 QzX Qs9 Q2i Qa8 Qq7 QQG Qcq9 QG QJ QN QT QQ QdG QbY Qrg Qme Qvs QCt QZ QeV QwX Qiz Qcq5 Qcq6.
Import QPX QCt Qvs Qrg QrT Q0S Qcq2.
Open Scope N_scope.
Local Opaque Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdB Qq7 QJ Qab QQ QG QN QT QeB Qln QuD QfQ Qxa Qb8 Qgd.
Open Scope N_scope.
Import QZ Qiz QwX Qa8 Qau QaT Q2B QBs QGi Q3i.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QeL QJ SiteTracker QG QQ QN QT.
Import QZ QbY Qc7 Qgn QaM Qab QXc QGi QaP QZv QZy.
Import QY1 ProtectedGlobal.
Import HostMemory.
Import Q15 Q3u Qau QBs QDo Q3h.
Import Q0m Qas QIq QHR QMK Qkf Q4H Q4j QM8 QNX QbM Qbs Q2h QTy Qdc Q4R Q4I Q4T ReceiptHistoryRelocationStep Q3f ReceiptHistoryCoveredDestroy Q3Q QcB Qj5 Q2Z Q0K QE7 QUl Q4u Q4n Q4v QUk Q5g QzH Qwr QzI.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q44 Q5b Q41 Q4O Q3g QEm Q4G Q42 Q1N Q4C QVJ Q4P Qdu QIg.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5u Qp9 QE2.
Import panLang.
Import Q5R Q4Z.
Import panLang.
Import Q3J QFk QyC QQA QTc QhP QcO Qmq Qpf QU4 QlD QJ5 Q3D QYS QSr QZ7 QEA Qt9 QHL QdW QZp Qum Qs9 Qme.
Import alist.
Import QdG QeW.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3B Qd2i QuD QzI QkT Qd2Z Q9g Qd3Y QCd QEX Qic Qtu QSY QF1 QcO.
Import Qd3d Q7J Qd3a Qd3Z Qd3X Qd3W Qd3V Q45 Q8O Qd3E Qd3G Qwr QzH Qd3F Q9k QcvI.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdBu QdBq QdER QdEZ Qd3e QdEQ.
Import Qd39 Qd3E QzH QSr QZ7 QzI Qd3W QdBi QdBr QdBv QdBw QdBx Qc3D Qcq2.
Import QN QT QJ QaM ProtectedGlobal.
Import QQ QaT QG QaX QeV QdW QeW Qab QdG QaYi Qme.
Import QaYk Qrg.
Import Qc3Q.
Import Qc3S Qc3O QaZQ Qid QaY3 QeB Qc3P.
Import Qc3A Qc37 Qc3C Qc3B Qc3G Qc3U QZ QkC Qc7 Qc3T.
Import QqP QK4 QwX Qc3b Qic QcvI QXe Qcq4 QPX Qcq3 QcO QdEJ QdEI QUJ QdEK QdEL QdFs Qcpx QzX Qq7 Qb8.
Import QdB QEU Qc3E Qc3V QaY QWI QcXv Qms QQG QrT QsN Q0S QtQ Qcq1.
Import QdBt Qcq0 Qcpc QdSW QdSX QdSY QdSZ QdSa QdSb QdSc.
Local Opaque evaluate Yi guestAst.
Import QdEQ QdER SiteTracker QbY Qrg.
Import Qs2.
Import QdSd QdSe Qc7.
Import Qf2 QaR Qcu Qao Qbq QaX.
Import Qqm Qab.
Import QaMt Qa4.
Import QaH Qex Qa3 QQ QG QT QN QJ QgV QmJ Qb8.
Import Qgf IRBackCapBuilderShift SiteTracker QdSf.
Import QcrC Qcr1 Qcr0 QdOu QdSg QdSn QdSs QdSt Qaz Qap.
Local Opaque evaluate Yi guestAst source_work.
Import Qdnq Qdnp QdSu Qfb.
Definition hash_price:=Qdnq.req_limit.
Lemma Yla4:FLOOKUP Yi(strlit "compute_requests_hash")=Some([(strlit "arr",One);(strlit "n",One);(strlit "out",One)],(Qdnq.req_body,One)).
Proof. vm_compute;reflexivity. Qed.
Definition at_call(s:S)(p:prog 64)(u:S):=(p=Y9z/\u=s) \/exists ls rt,QJ.entry_call s(strlit "compute_requests_hash")YlZz p ls rt/\u=set_locals ls(dec_clock s).
Definition hash_only(f:mlstring):option N:=if bool_decide(f=strlit "compute_requests_hash")then Some hash_price else None.
Definition Yla5:N:=YE Y9z+hash_price.
Lemma call_quote:Qbf.normal_quote_using(fun _ _=>None)hash_only Y9z=Some Yla5.
Proof. vm_compute;reflexivity. Qed.
Lemma Yla6(s:S): (forall p ls rt,QJ.entry_call s(strlit "compute_requests_hash")YlZz p ls rt ->Qb4.Ybr(set_locals ls(dec_clock s))p hash_price) ->mapped s ->Qb4.Ybr s Y9z Yla5.
Proof.
intros Body M r t k E Ok W.
refine(QJ.YaN4(at_call s)Yla0 _(fun _ _=>None)hash_only _ Y9z Yla5 _ call_quote s r t k(or_introl(conj eq_refl eq_refl))M E Ok W).
- intros p u q v Safe _[(-> & ->)|(ls&rt&En& ->)]Step.
+right;unfold Y9z,discard in Step;inversion Step;subst;do 2 eexists;split;[eassumption|reflexivity].
+exfalso;destruct En as(vs&_&L&_);rewrite(proj1 M)in L.
pose proof Yla4 as Fn.
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
clear -Safe;vm_compute in Safe;discriminate Safe.
- intros f ps p sh n D Q u r1 t1 k1 V Mu E1 Ok1 W1;unfold hash_only in Q;destruct(bool_decide(f=strlit "compute_requests_hash"))eqn:Eq;[injection Q as<-|discriminate Q].
destruct V as[(-> & ->)|(ls&rt&En& ->)].
+exfalso.
apply bool_decide_spec in Eq;subst f;rewrite Yla4 in D;discriminate D.
+exact(Body p ls rt En r1 t1 k1 E1 Ok1 W1).
- split;[vm_compute;reflexivity|exact I].
Qed.
Theorem hash_entry(s:S)bo idx:mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->Yl s bo 64=panSem.Word idx ->w2n idx<=8 ->Qb4.Ybr s Y9z Yla5.
Proof.
intros M Bo Cell Small;apply Yla6;[|exact M].
intros p ls rt(vs&Vals&Look&_).
assert(Ad:eval s(Op asm.Add[Var Global(strlit "bo");Const(n2w 64)])=Some(ValWord(bo+n2w 64)%w)).
{ cbn[eval lookup_kvar extra.OPT_MMAP];rewrite Bo;reflexivity. }
cbn[YlZz extra.OPT_MMAP]in Vals.
destruct(eval s(panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 56)])))as[x|]eqn:A;[|discriminate Vals].
destruct(eval s(panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 64)])))as[y|]eqn:Ld;[|discriminate Vals].
destruct(eval s(loc "rqh"))as[o|]eqn:O;[|discriminate Vals].
rewrite(loaded_value s _ _ _ y Ad Cell Ld)in Vals;injection Vals as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yla4 in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch goal with|- Qb4.Ybr ?en _ _=>refine(Qdnq.Yla3 en M _)end.
intros name a u;cbn[eight rassoc];destruct(QdY.Ydr name(strlit "n"))as[->|D];[|discriminate].
intros[= <-]L;change(Some(ValWord idx:panSem.v 64)=Some u)in L;injection L as<-.
change(0<=w2n idx/\ w2n idx<=8);lia.
Qed.
End Qdnr.
Module Qdns.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qaz QbZ Qap QT QQ.
Open Scope N_scope.
Import Qb4 QJ.
Lemma Yla7 {F} f args a(s:state 64 F) :mapped s -> (forall body ls rt,entry_call s f args body ls rt ->Ybr(set_locals ls(dec_clock s))body a) ->Ybr s(panLang.Call(Some(None,None))f args) (YE(panLang.Call(Some(None,None))f args)+a).
Proof.
intros M call r t k E good W.
rewrite YaS in W;cbn[work_layer]in W;unfold YgT in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;lia].
destruct(lookup_code(code s)f vs)as[[body[ls ret]]|]eqn:Look;[|injection W as<-;lia].
destruct(clock s=?0)eqn:Clock;[injection W as<-;lia|].
assert(Entry:entry_call s f args body ls ret)by(exists vs;split;[exact Args|split;[exact Look|apply N.eqb_neq;exact Clock]]).
rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?callee_body,?entry)] =>destruct(evaluate(callee_body,entry))as[res u]eqn:R;assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction);destruct(YaC YE callee_body entry)as[j J];rewrite J in W;pose proof(call body ls ret Entry)as paid;pose proof(paid res u j R ok J)as body_bound;pose proof(YI _ _ _ _ R(M:mapped entry))as mid end.
destruct res as[res|];[destruct res|];cbn beta iota in W;injection W as<-;lia.
Qed.
End Qdns.
Module Qdnt.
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
Import Qb9 QN QT QJ Qav Qlo SiteTracker.
Import QTJ Qey Qdnm Qdnn Qddq QU QQ Qddv.
Open Scope N_scope.
Local Definition tree:=Yh guestFn_build_mpt_indexed.
Definition Yla8:=Eval vm_compute in grow_preparation 16(source_callees tree).
Definition Yla9:=YdB Yla8.
Example tree_scope:forallb(YaF YlNQ Yla9)(functions guestAst)=true/\ forallb(YaF(fun _=>false)Yla9)(functions guestAst)=true/\excludes_site(fun _=>false)Yla9 tree=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YlaA {F}(en u:state 64 F)limit:code en=Yi ->YlZs en limit ->reached tree en ridge u ->YlZs u limit.
Proof.
intros C Bound Site n Word.
destruct tree_scope as(M&A&B).
pose proof(YNS _ _ _ _ _ _ M A B C Site eq_refl)as L.
pose proof(Yjq(strlit "n")tree en ridge u eq_refl L)as Eq.
apply Bound;unfold Ya;rewrite<-Eq;exact Word.
Qed.
Theorem YlaB {F}(en:state 64 F)limit update digest:mapped en ->YlZs en limit ->YbY tree en(Yh guestFn_mpt_set)update ->YbY tree en(Yh guestFn_mpt_root)digest ->YbY tree en tree(ridge_work limit update digest).
Proof.
intros M Bound;apply YlZv;intros u;exact(YlaA en u limit(proj1 M)Bound).
Qed.
End Qdnt.
Module Qdnu.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QJ QU QeL QaP QQ QSc.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QagC.
Import QY Qdns Qdnt Qdnm Qddv Qap Qb4.
Local Lemma YlaC {A B}(f:A->option B)x y z vs:OPT_MMAP f[x;y;z]=Some vs ->exists a b c,vs=[a;b;c] /\f y=Some b.
Proof.
cbn[OPT_MMAP];destruct(f x),(f y),(f z);try discriminate;intros[= <-];eauto 8.
Qed.
Definition YlaD(x z:exp 64):=panLang.Call(Some(None,None)) (strlit "build_mpt_indexed") [x;Var Local(strlit "ntx");z].
Theorem counted_call {F} root(start s:state 64 F)x z limit update digest:reached root start(YlaD x z)s ->mapped s -> (forall w,Ya s(strlit "ntx")w ->w2n w<=limit) ->YbY root start(Yh guestFn_mpt_set)update ->YbY root start(Yh guestFn_mpt_root)digest ->Ybr s(YlaD x z) (YE(YlaD x z)+ridge_work limit update digest).
Proof.
intros Site Map Small U R.
apply Yla7;[exact Map|].
intros body ls rt Entry.
pose proof(reached_child _ _ _ _ _ _ Site(called_run _ _ _ _ _ _ _ Entry))as At.
destruct Entry as(vs&A&Look&Clock).
destruct(YlaC _ _ _ _ _ A)as(a&b&c& -> &Ntx).
destruct(YdSH s _ _ _ _ _ _ _ _(proj1 Map)QSc.builder_decl Look)as(-> & -> & ->).
lazymatch type of At with reached _ _ _ ?st=>set(en:=st)in*end.
assert(Sz:YlZs en limit).
{ intros n Word;unfold en,Ya in Word;cbn[set_locals locals list.ZIP list.MAP List.map]in Word.
rewrite FLOOKUP_FUPDATE_LIST in Word;apply Small;unfold Ya;change(FLOOKUP(locals s)(strlit "ntx")=Some b)in Ntx;rewrite Ntx;exact Word. }
intros r t j;refine(YlaB en limit update digest Map Sz _ _ en r t j(reached_root _ _)Map).
- intros u o v k P;exact(U u o v k(reached_trans _ _ _ _ _ _ At P)).
- intros u o v k P;exact(R u o v k(reached_trans _ _ _ _ _ _ At P)).
Qed.
End Qdnu.
Module Qdnv.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe9 Qaz QbZ QT QN QQ QdY Qs5 QBG QB4 QdJ7 QjJ Qqo QdIm QbY Qr8 QJ Qi2 Qgf Qx0 QdPe QdK9 QxZ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import QdPf QmF QG QaW QdSe QdSf Qdfr.
  Import Qdfu QcM QbY Qgf.
Import QY Qdnd.
Import Qdnj Qdnp Qdnr Qddw Qdnu Qdno QdZY Qddv.
Definition indexed_fee:=Eval vm_compute in ridge_work 8279 set_price root_price.
Lemma shape q:YlZw q=true ->exists x z,q=YlaD x z.
Proof.
unfold YlZw;intro E.
repeat match type of E with context[match ?v with _=>_ end]=>is_var v;destruct v;try discriminate E end.
apply andb_true_iff in E as[A B];apply bool_decide_spec in A,B;subst;eexists;eexists;reflexivity.
Qed.
Definition YlaE(p:prog 64):option N:=if YCP p then Some Qdgw.bloom_call_price else if Yla0 p then Some Yla5 else None.
Local Abbreviation root:=YFn.
Theorem priced_local(base:state 64 HostMemory.HostMemory) (start:state 64 HostMemory.HostMemory)cost:reached QG.entry_call base root start ->mapped base ->YlZy start ->YbY root start(Yh guestFn_mpt_set)set_price ->YbY root start(Yh guestFn_mpt_root)root_price ->YbY root start Y9z Yla5 ->YbY root start Yv5 Qdgw.bloom_call_price ->Yao2 root start cost ->forall p n,region_quote YlaE silent(known_env cost)p=Some n ->YbY root start p n.
Proof.
intros Origin M Count U R0 Hash Bloom Calls p0 n0 Quote.
refine(Y2r YlaE silent(known_env cost)(reached root start)(fun _=>true)_ _ p0 n0 _ _ Quote).
- intros p s q u _ _ R Step;exact(reached_child _ _ _ _ _ _ R Step).
- intros f ps p sh n D;unfold known_env;destruct(existsb(fun k=>bool_decide(f=k))Yanr)eqn:H.
+intros[= <-];apply existsb_exists in H as(k&Mem&Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+intro Q;apply(Ydz root start);exact(block_known_sound _ _ _ _ _ _ D Q).
- apply marked_regions_hold;intros q n Q s r t k At Ms E Ok W;unfold YlaE in Q;destruct(YCP q)eqn:Mk.
2:{ destruct(Yla0 q)eqn:Hq;[injection Q as<-|discriminate Q].
pose proof(reached_trans _ _ _ _ _ _ Origin At)as Site.
pose proof(Yc3 Yla0 _ _ _ _(proj1 M)Site Hq)as Is;change(List.In q(YeM Yla0 QG.entry_call))in Is;rewrite Yla1 in Is;destruct Is as[<-|[]].
exact(Hash s r t k At Ms E Ok W). }
injection Q as<-.
pose proof(reached_trans _ _ _ _ _ _ Origin At)as Site.
pose proof(Yc3 YCP _ _ _ _(proj1 M)Site Mk)as In;change(List.In q(YeM YCP QG.entry_call))in In;rewrite Yl3M in In;destruct In as[<-|[]].
exact(Bloom s r t k At Ms E Ok W).
- apply loops_checks,silent_checks.
Qed.
End Qdnv.
Module Qdnw.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe9 Qaz QbZ QT QN QQ QdY Qs5 QBG QB4 QdJ7 QjJ Qqo QdIm QbY Qr8 QJ QtV Qi2 Qgf Qx0 QdPe QdK9 QxZ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import QdPf QmF QG QdSe QdSf Qdfr.
  Import Qdfu Qddw Qdfv QcM Qc6 QdZY Qddv Qdnc.
Import Qdnl.
Section Symbolic.
Variable YlaF:N.
Definition final_sites:=List.map strlit["build_block_access_list_rlp";"validate_block_access_list_gas_limit";"compute_state_root";"build_mpt_indexed";"build_mpt_indexed";"build_mpt_indexed"].
Hypothesis YlaG:forall cost,region_quote Qdnv.YlaE silent(Qdnj.known_env cost)YFn=Some(open_value cost(YlaF,final_sites)).
Definition YlaH c:=open_value(YlZq c(YlZY 0)QdeK.YlOe) (YlaF,final_sites).
Definition allowance c:=YlaH c+(12+3*YlZX).
Lemma YlaI c n m:open_value(YlZq c n m)(YlaF,final_sites)=YlaF+(c(strlit "build_block_access_list_rlp")+(c(strlit "validate_block_access_list_gas_limit")+(m+(n+(n+(n+0)))))).
Proof. reflexivity. Qed.
Section EndPrice.
Variable start:state 64 HostMemory.HostMemory.
Variable c:mlstring->N.
Let root:=QG.entry_call.
Hypothesis M:mapped start.
Hypothesis Hash:YbY root start Qdnp.Y9z Qdnr.Yla5.
Hypothesis Bloom:YbY root start Yv5 Qdgw.bloom_call_price.
Hypothesis Calls:Yao2 root start c.
Hypothesis U:YbY root start(Yh guestFn_mpt_set)set_price.
Hypothesis R:YbY root start(Yh guestFn_mpt_root)root_price.
Hypothesis Count:forall s,reached root start YFn s ->Qdno.YlZy s.
Hypothesis Tails:Qdnc.YlZZ start.
Hypothesis Z:forall s,reached root start YFn s->mapped s->has_heap s->YbY YFn s(Yh guestFn_compute_state_root)(QdeK.YlOf s).
Lemma YlaJ C:1722000000000<=C ->Qdl3.finish_paid C root start YFn(allowance c).
Proof.
intros Big s At Map H r t j E Nt W.
pose proof(Qdnv.priced_local start s(YaIe c s)At M(Count s At) (YlZr start s At _ _ U) (YlZr start s At _ _ R) (YlZr start s At _ _ Hash) (YlZr start s At _ _ Bloom) (local_calls start c Calls Tails Z s At Map H)_ _(YlaG(YaIe c s))s r t j(reached_root _ _)Map E Nt W)as Cost.
refine(N.le_trans _ _ _ Cost _).
unfold allowance,YlaH,YaIe;rewrite !YlaI.
set(n:=(room s+6)/8).
assert(B:n*8<=room s+6)by(unfold n;rewrite N.mul_comm;apply N.mul_div_le;discriminate).
unfold YlZY,Qdlb.ridge_work,YlZX,QdeK.YlOf,QdeC.YlOC;nia.
Qed.
End EndPrice.
End Symbolic.
End Qdnw.
Module Qdnx.
Import Q4g Qab.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import Qas QT Qag QQ Qaf QJ QG Qay Q2F Q6Q Qae Q3y Qa8 Q4g Qad QAN QTt Q4o Q3z Q3P Qu8 Qms QZQ Q99 QMJ Q0d QN QaT Qc9M QW0 Qau QdB QsN Qcpj Qcpp Qcpc Qcpq Qcq0 Qcpx QrT Q9k QPX Qcq2 QXe QdBg QdBh QdBi QdBs QMg QtQ QZ.
Import HostMemory.
Import QRR QYa QQX QWW QVZ QAN QXX QMg Qsg QBv QBA.
Import QWd QYs QXF QKb QHB QYQ Q6Q.
Import Q9y.
Import Q64 Q3y Qchs QOc Q99 QcnQ Qcnb Qcis QT2 QXH Q4g.
Import Qfy QZK QCN QMw QWU Qeg QZL QZh QVa QaM Qc7 ProtectedGlobal Qbx Qgy Qg4 QaX Qax Qhf QiM Qiq QiI Qb8 Qid Qjg Qjj Qi9 Qgd Qfw Qbb Qms QJE QBR Qln Q1h Qh5 QmM Qhl Qgv Qj7 Qh7.
Import Qay.
Import Qah Qaw QaD.
Import QhJ.
Import QLe.
Import QdO QYL QSB QZl.
Import QZB.
Import QOZ QZP QfQ QZ5 QUG Qvs Qrg QbY Qak Qac QaJ QeV QeB QdB Qab QdG QeW QdW QaP QT Qag QU Qme QQ Qaf Qc4 QJ QN QaA QEK Qau Qit QcJ QZ Qas QG QY Qae Qai QaT Qad QDz Qum QPS QXt QnI QZ2 QWI Q18 Qs9 Q2i Qa8.
Import Qc3R Qc3F QagT Qc3G.
Import Qcpf Qcpd Qcpe.
Import Qcpi Qcpk QUZ QFr QVi Qcpo Q2F Qciw Qcnc Qciu QMJ QW0 Qcpq Qcpu Qcpw Q1S QQO Qt8 Qcpx Qcpc Qcpp Qcpj QsN Qcmo QQG QzX Qq7 QtQ QTt Q4o QQw Q3z QZQ Qu8 Qc9M Q3P QqU Q73 Qnq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import QZ QT Qag QU QK4 QQ Qai Qaf QJ Qab QY Qau QG Qae Qa8.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QDz QcXn QYg Qac.
Local Opaque evaluate guestAst.
Import QDz QQ Qad QsN Q0S Qcpb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdB Qq7 QcJ QJ Qae Qaw QaJ Qai Qab QQ QG QN QT Qaf Qac Qad Qag QeB Qay Qln QuD QfQ Qxa Qb8 Qgd.
Open Scope N_scope.
Import QZ Qiz QwX Qa8 Qau QaT Q2B QBs QGi Q3i.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qah QeL QJ SiteTracker QU QG QQ QN QT QY Qaw Qai Qad Qae Qax.
Import QZ Qag QbY Qak Qac Qc7 Qgn QaM Qab QXc QdO QGi QaP QZv QZy.
Import QY1 ProtectedGlobal.
Import HostMemory.
Import Qag Q15 Q3u Qau QBs QDo Q3h.
Import Q0m Qas QIq QHR QMK Qkf Q4H Q4j QM8 QNX QaD QbM Qfn Qbs Q2h QTy QnN Q4R Q4I Q4T ReceiptHistoryRelocationStep Q3f ReceiptHistoryCoveredDestroy Q3Q QcB Qj5 Q2Z Q0K QE7 QUl Q4u Q4n Q4v QUk Q5g QzH Qwr QzI.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q44 Q5b Q41 Q4O Q3g QEm Q4G Q42 Q1N Q4C QVJ Q4P Qdu QIg.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5u Qp9 QE2.
Import panLang.
Import Q5R Q4Z.
Import panLang.
Import Q3J QFk QyC QQA QTc QhP QcO Qmq Qpf QU4 QlD QJ5 Q3D QYS QSr QZ7 QEA Qt9 QHL Qk7 QdW QZp Qum Qs9 Qc4 Qme.
Import alist.
Import QaA QdG QeW QpK.
Import panLang.
Open Scope N_scope.
Import QCd QuD QzI Qwr QzH Qd3F QF0.
Open Scope N_scope.
Import Qt9 Qgd Qfw.
Local Opaque evaluate Yi guestAst.
Import QcrV Qau.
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
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QZ QT Qag QU Qah QQ QbM Qac Qai Qaf QJ QnN QY QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5D QaA QaM QcmF QcmD QaT Qay Qas Qau Qg7 Qad QnN Qkf QccK Qab Q0s.
Import Q8t QcqU QM8 Q9r QMK Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1A QbnF QcqZ QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqj Qcqk Qcql Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqy Qcqw QcrW Q7h QcmL QaM.
Import Q7h QcrX QcrY Qv8 Qab Qd2b Qd2c Qaw Qd2d Qwr QzH QzI QuD QUk QcB QN Q5f QF1 QIg QV6 Qd2i QEX Qd2j Q7J Qd3A Qae Qau QPM Qcsj Q6D Qcs2 QaT Qcry Qcs1 QUi QaJ Qcmm Qcin Qcml Qcmn QnI Qms Qak Qac QC9 QT2 QfQ Qcmo QQ QNr QM7 Qp9 Qu8 QcnN QcnO QL1 QsN QtQ QXH QMg QZ.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import Qas Qfy QT QU QKb Qai QJ Qab QqU Qsg QQX QBv QHB QRR QBA QN Qau QG Qay QAN Qae QIS QJk QAF QaX.
Import extra.
Import QYa Qnq Qln QWW QVZ QXX Qa8 QMJ QCN QdB QFr QWd QUZ QYs QXF QaT QYQ QUU QO2 Qtu Qic Qsg Qaya Qag Qaf QY QIw QTt Q5f Qkf QC9 QtQ QsN Q2F Qcoh Qab QEX.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QIw QF1 Qcsj QUU QC9 Qae Qcs3 Q6D QE2 Qcry Qcs1.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QZ QT Qag QU Qum Qme Qq7 QQ Qai Qaf Qc4 QJ QN Qau QG Qae QaA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import Qs9 Qau Qa8 QZ QaP QaM QY QJ Qab QQ Qac Qak Qad QaD Qxa Qiz QzM Qaf.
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
Import SourceSemantics.
Import QaD QZ QaM QQ QbM Qac QJ Qfn QN QG Qak Q1f.
Open Scope N_scope.
Import Qic Qtu Qay QU8 QC9 QO2 QnI QqU Qms Qsg QrT QzX QsN QcJ QF0 Qaw Qah Qu8 Qnq QIw QW2 QNr QL1 Qk7 QAo Qbx Qag Qb8 QfQ Qcrd QH7 QVP Qcrb QDo QAF Qp9 QM7 QPM Qcro Qcs5 Qcrn QOY Qt9 QdW QSO Qcsi Qcsc QuD QF1 QAm QaJ QY QkT.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QZ QaM Qb8 Qp9 QcO Qak QJ Qab QzM QCd Q9S QEA QV6 Qwr Q74.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QrT Qt9 Qaw Qah Qac Qcv8 Qcv9 QAJ QH7 QOY QUU Qic Qtu QfQ QVP QDo Qd2Y QPM Qd2Z Qd3B Qd3A Q7J Qd2X Q45 Q8O Q9g Qd3E QIg QCd QuD Qwr QzH QzI Qd2j Qc4 QEX QF1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdB Qq7 QcJ QJ Qae Qaw QaJ Qai Qab QQ QG QN QT Qaf Qac Qad Qag QeB Qay Qln QuD QfQ Qxa Qb8 Qgd.
Open Scope N_scope.
Import QZ Qiz QwX Qa8 Qau QaT Q2B QBs QGi Q3i.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qah QeL QJ SiteTracker QU QG QQ QN QT QY Qaw Qai Qad Qae Qax.
Import QZ Qag QbY Qak Qac Qc7 Qgn QaM Qab QXc QdO QGi QaP QZv QZy.
Import QY1 ProtectedGlobal.
Import HostMemory.
Import Qag Q15 Q3u Qau QBs QDo Q3h.
Import Q0m Qas QIq QHR QMK Qkf Q4H Q4j QM8 QNX QaD QbM Qfn Qbs Q2h QTy QnN Q4R Q4I Q4T ReceiptHistoryRelocationStep Q3f ReceiptHistoryCoveredDestroy Q3Q QcB Qj5 Q2Z Q0K QE7 QUl Q4u Q4n Q4v QUk Q5g QzH Qwr QzI.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q44 Q5b Q41 Q4O Q3g QEm Q4G Q42 Q1N Q4C QVJ Q4P Qdu QIg.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5u Qp9 QE2.
Import panLang.
Import Q5R Q4Z.
Import panLang.
Import Q3J QFk QyC QQA QTc QhP QcO Qmq Qpf QU4 QlD QJ5 Q3D QYS QSr QZ7 QEA Qt9 QHL Qk7 QdW QZp Qum Qs9 Qc4 Qme.
Import alist.
Import QaA QdG QeW QpK.
Import panLang.
Open Scope N_scope.
Import QCd QuD QzI Qwr QzH Qd3F QF0.
Open Scope N_scope.
Import Qt9 Qgd Qfw Qd3G Qd3U QUJ Qic QrT QPX QXe QK4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3V QCd QuD QZp Qd3G Q9z QSY Qic QOY QUT QdG Qk7 QSO QcHy Q6P Qt9 Qtu QrT QdW QeW Qac QQ.
Import Qfy QZK QCN QMw QWU Qeg QZL QZh QVa QaM Qc7 ProtectedGlobal Qbx Qgy Qg4 QaX Qax Qhf QiM Qiq QiI Qb8 Qid Qjg Qjj Qi9 Qgd Qfw Qbb Qnq Qms QJE QBR Qln Q1h Qh5 QmM Qhl Qgv Qj7 Qh7 QQO.
Import Qay Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qag QU QG QaA QQ QY.
Import SourceSemantics.
Import Qac Qah.
Import lemmas.
Import Qaw QZ QaD QeB QcJ.
Import alignment.
Import QhJ.
Import extra.
Import option.
Import Qas Qt8.
Import asm.
Import list.
Import alist.
Import ffi.
Import QLe.
Import QdO QYL QSB QZl.
Import QZB.
Import QPS QOZ QZP QfQ QZ5 QUG Qvs Qrg QbY Qak Qac QaJ QeV QeB QdB Qab QdG QeW QdW QaP QT Qag QU Qme QQ Qaf Qc4 QJ QN QaA QEK Qau Qit QcJ QZ Qas QG QY Qa8 Qae Qai QaT Qad Qs9 QDz Qq7 Qum.
Import HostMemory.
Import Qt8 QPS QXt QnI QZ2 QVi QQO QFr QWI Q1S Q18 QzX Qs9 Q2i Qa8 Qq7 QQG Qcq9 QcJ QG QJ QN QT QU QQ Qac QY Qaw Qah Qaf Qai QaJ Qak QdG QbY Qrg Qme Qc4 Qvs QCt QZ Qae Qad QeV QwX Qiz Qcq5 Qcq6 QD9.
Import QPX Qc4 QCt Qvs Qrg QrT Q0S Qcq2.
Open Scope N_scope.
Local Opaque Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdB Qq7 QcJ QJ Qae Qaw QaJ Qai Qab QQ QG QN QT Qaf Qac Qad Qag QeB Qay Qln QuD QfQ Qxa Qb8 Qgd.
Open Scope N_scope.
Import QZ Qiz QwX Qa8 Qau QaT Q2B QBs QGi Q3i.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qah QeL QJ SiteTracker QU QG QQ QN QT QY Qaw Qai Qad Qae Qax.
Import QZ Qag QbY Qak Qac Qc7 Qgn QaM Qab QXc QdO QGi QaP QZv QZy.
Import QY1 ProtectedGlobal.
Import HostMemory.
Import Qag Q15 Q3u Qau QBs QDo Q3h.
Import Q0m Qas QIq QHR QMK Qkf Q4H Q4j QM8 QNX QaD QbM Qfn Qbs Q2h QTy QnN Q4R Q4I Q4T ReceiptHistoryRelocationStep Q3f ReceiptHistoryCoveredDestroy Q3Q QcB Qj5 Q2Z Q0K QE7 QUl Q4u Q4n Q4v QUk Q5g QzH Qwr QzI.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q44 Q5b Q41 Q4O Q3g QEm Q4G Q42 Q1N Q4C QVJ Q4P Qdu QIg.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5u Qp9 QE2.
Import panLang.
Import Q5R Q4Z.
Import panLang.
Import Q3J QFk QyC QQA QTc QhP QcO Qmq Qpf QU4 QlD QJ5 Q3D QYS QSr QZ7 QEA Qt9 QHL Qk7 QdW QZp Qum Qs9 Qc4 Qme.
Import alist.
Import QaA QdG QeW QpK.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3B Qd2i QuD QzI QkT Qd2Z Q9g Qd3Y QCd QEX Qic Qtu QSY QF1 QcO.
Import Qd3d Q7J Qd3a Qd3Z Qd3X Qd3W Qd3V Q45 Q8O Qd3E Qd3G Qwr QzH Qd3F Q9k QcvI.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdBu QdBq QdER QdEZ Qd3e QdEQ.
Import Qd39 Qd3E QzH QSr QZ7 QzI Qd3W QdBi QdBr QdBv QdBw QdBx Qc3D QsJ QsR Qcq2.
Import QN QT QJ Qaf QaM Qag ProtectedGlobal.
Import QaA QQ QY Qbx Qg4 Qad Qah QaT QG Qaw QU Qax Qac Qak QaX QeV QdW QeW Qab QdG Qc4 QaJ Qai QaYQ QaNR QaYi Qme.
Import QaYk Qrg.
Import Qc3Q.
Import Qc3S Qc3O QaZQ Qid QaY3 Qae QeB Qc3P Qc3N.
Import Qaam Qc3A QD9 Qc37 Qc3C Qc3B Qc3G Qc3U QZ QkC Qc7 Qc3T QcJ.
Import Qk7 QdO Qfn Qat1 QaD Q6j QqP QK4 QwX Qc3b Qc3R Qc3F Qic QcvI QXe Qcq4 QPX Qcq3 QcO QAo QdEJ QdEI QUJ Qgy QdEK QdEL QdFs Qcpx QzX Qq7 Qb8.
Import QdB QEU Qc3a Qc3E Qc3V Qc3W Qaya QWI QcXv Qms QQG QrT QsN Q0S Qc3Z QtQ Qcq1.
Import QdBt Qcq0 Qcpc QdSW QdSX QdSY QdSZ QdSa.
Local Opaque evaluate Yi guestAst.
Import QaZF Qax Q60.
Strategy opaque[Yrj sys_allowed].
Ltac base_const:=lazymatch type of @YhRW with context[base_addr _=n2w ?c]=>c end.
Local Definition sourceBase:N:=ltac:(let c:=base_const in exact c).
Local Abbreviation checked:=(Yh guestFn_process_checked_system_transaction).
Local Abbreviation unchecked:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation checked_body:=checked.
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Local Abbreviation Yg9:=(Yh guestFn_process_general_purpose_requests).
  Definition phase_start(start s0:S)bo arr pl rows n bs cell raw stable rcs:=w2n bs+80<=w2n(YD bs) /\w2n bs+80<=w2n bo/\ YvQ start bo arr pl rows n bs cell raw stable rcs s0/\Y04 s0 bo arr.
Lemma phase_apart(start s0 s:S)bo arr pl rows n bs cell raw stable rcs:phase_start start s0 bo arr pl rows n bs cell raw stable rcs ->YPb start bo arr pl rows n bs cell raw stable rcs s0 s ->Y04 s bo arr.
Proof.
intros(_&_&L&A)St b len J.
exact(A b len(proj2(Yl2t _ _ _ _ _ _ _ _ _ _ _ s0 s L St b len)J)).
Qed.
Section Kept.
Context(start:S)(bo arr pl rows n bs cell raw stable rcs:word 64)(s0:S).
Hypothesis Geo:phase_start start s0 bo arr pl rows n bs cell raw stable rcs.
  Definition band_state(s:S):=YnA start s bo arr pl rows n bs cell/\YPb start bo arr pl rows n bs cell raw stable rcs s0 s.
Local Abbreviation R s:=(band_state s).
Lemma band_state_frame(s t:S):mapped s ->Yj t=Yj s ->R s ->R t.
Proof.
intros M E(A&St);destruct Geo as(KeyLo&BoLo&L&_).
destruct(Yl2x start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo s t M E A(proj1 St))as(B&St2).
exact(conj B(YXK _ _ _ _ _ _ _ _ _ _ _ s0 s t L St St2)).
Qed.
Local Abbreviation level s:=(forall hp,Yn s hp ->aligned 3 hp).
Lemma alloc_band_state s t rv:mapped s ->Ya s(strlit "n")(n2w 8) ->level s ->evaluate(Yh guestFn_alloc,s)=(Some(panSem.Return rv),t) ->R s ->R t.
Proof.
intros M Arg Al Run(Cat&St);destruct Geo as(KeyLo&BoLo&L&_).
pose proof Cat as(((_& (idx&Journal) &_) &_) &_).
destruct Journal as(h&key&log&hdr&tab&H&_&_&_&_&_&_&_& (_&_& (q&Q&Fit&Hi) &_) &_).
unfold Yn in H;rewrite H in Q;injection Q as<-.
destruct(YdX s t(n2w 8)rv(proj1 M)Arg Run)as(p&Ptr&Grow&Limit&Out&Mem&G).
rewrite H in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
enough(X:YnA start t bo arr pl rows n bs cell/\YPb start bo arr pl rows n bs cell raw stable rcs s t)by exact(conj(proj1 X)(YXK _ _ _ _ _ _ _ _ _ _ _ s0 s t L St(proj2 X))).
refine(Yl2w start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo s t h(Yab h(n2w 8))M H _ _ _ D B _ _ Cat(proj1 St)).
- unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity.
- specialize(Grow Hi);lia.
- intros _;exact(Al h H).
- intros a _ _ _;exact(f_equal(fun m=>m a)Mem).
- intros name Member;rewrite G,FLOOKUP_UPDATE.
assert(name<>strlit "heap_ptr").
{ revert Member;clear;intros J ->;revert J;vm_compute;intuition discriminate. }
destruct(decide _);congruence.
Qed.
Lemma checked_ready_forward_band ready wrapper:mapped ready ->level ready ->follows_route Y9E YNt ready YVr wrapper ->R ready ->R wrapper.
Proof.
intros M Al Route Cat;pose proof(proj1 M)as C.
destruct Route as(p&mid& [= <-] &Step&q&after& [= <-] &Entry&_& ->).
change(child_run(Seq Ycvk Ycvl)ready Ycvl mid)in Step;inversion Step;subst.
match goal with H:evaluate(Ycvk,_)=(None,_) |- _=>apply Ycvm in H;subst end.
change(child_run(DecCall(strlit "empty")One(strlit "alloc")[panLang.Const(n2w 8)]YPv)ready YPv wrapper)in Entry.
inversion Entry;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Tick)end.
all:change(Some[ValWord(n2w 8)]=Some vs)in Args;injection Args as<-.
all:assert(Fn:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity);unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look].
- injection Look as Bad _ _;discriminate Bad.
- injection Look as BodyEq LocEq RtEq;subst.
lazymatch goal with Run:evaluate(_,?en)=(Some(panSem.Return ?rv),?fin) |- _=>change(evaluate(Yh guestFn_alloc,en)=(Some(panSem.Return rv),fin))in Run;assert(Se:R en)by(exact(band_state_frame ready en M eq_refl Cat));pose proof(alloc_band_state en fin rv M eq_refl Al Run Se)as Last;eapply(band_state_frame fin _(YI _ _ _ _ Run M));[reflexivity|exact Last]end.
Qed.
Definition ext_keeps_band s lower:=forall e fin rv,YLG s e ->reached checked s ext e ->evaluate(ext,e)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->R s ->R fin/\level fin.
Theorem checked_prefix_band s sys lower:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->ext_keeps_band s lower ->reached QG.entry_call start checked s ->reached checked s unchecked sys ->lower<=clock sys ->R s ->R sys.
Proof.
intros M B U P Ext At Visit Cut Cat.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YhQT s sys Ms Visit)as(wrapper&Way&Last).
pose proof(YhQg wrapper sys(YJ _ _(proj1 Ms)_ _(YdH _ _ _ _ _ Way))Last)as Exit.
pose proof(Yay _ _ _ _ Last)as Cw.
rewrite<-forward_site_shape in Way.
change(follows_route(seq_second::binding_tail::Y9E) (Seq QpK.fresh_tx_call Ycul)s YVr wrapper)in Way.
destruct Way as(b&mid& [= <-] &First&q&z& [= <-] &Binding&Rest).
pose proof(reached_child _ _ _ _ _ _(reached_root checked s)First)as MidPath.
inversion First;subst.
change(child_run(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]YNt)mid YNt z)in Binding.
pose proof(path_mapped _ _ _ _ Ms MidPath)as Mm.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))by(vm_compute;reflexivity).
assert(FreshAt:reached QG.entry_call start Qc4.fresh_tx_call s)by(eapply reached_child;[exact At|apply seq_left_run]).
assert(MidCut:lower<=clock mid).
{ pose proof(YdH _ _ _ _ _ Rest)as W.
pose proof(Yay _ _ _ _ W);pose proof(Yay _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ mid)Binding));lia. }
inversion Binding;subst;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as Ent;destruct E as(vs&Args&Look&Tick)end.
all:pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mm)Fn Look)as Eq.
- discriminate Eq.
- subst.
lazymatch goal with Run:evaluate(ext,?en)=(Some(panSem.Return ?rv),?fin) |- _=>assert(EAt:reached checked s ext en)by(eapply reached_child;[exact MidPath|eapply bound_run;exact Ent]);pose proof(Yay _ _ _ _(YdH _ _ _ _ _ Rest))as Time;change(clock wrapper<=clock fin)in Time;assert(Direct:YLG s en)by(unfold YLG;eexists mid,_,_;split;[eassumption|split;[exact Ent|reflexivity]]);destruct(Ext en fin rv Direct EAt Run ltac:(lia)Cat)as(Done&Level);pose proof(YI _ _ _ _ Run(path_mapped _ _ _ _ Ms EAt))as Mf;lazymatch type of Rest with follows_route _ _ ?ready _ _=>assert(Rc:R ready)by(exact(band_state_frame fin ready Mf eq_refl Done));assert(Mr:mapped ready)by(exact Mf);pose proof(checked_ready_forward_band ready wrapper Mr Level Rest Rc)as Wc;exact(band_state_frame wrapper sys(path_mapped _ _ _ _ Mr(YdH _ _ _ _ _ Rest))Exit Wc)end end.
Qed.
End Kept.
Theorem checked_return_band input ctxt d0 k entry t lower v bo arr pl rows n bs cell raw stable rcs s0 cap:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some d0 ->let start:=set_clock k d0 in phase_start start s0 bo arr pl rows n bs cell raw stable rcs ->reached QG.entry_call start checked entry ->evaluate(checked,entry)=(Some(panSem.Return v),t) ->lower<=clock t ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->ext_keeps_band start bo arr pl rows n bs cell raw stable rcs s0 entry lower -> (forall en fin rv,reached checked entry unchecked en ->evaluate(unchecked,en)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->Ysr en bo arr cap ->band_state start bo arr pl rows n bs cell raw stable rcs s0 en ->Ysr fin bo arr cap/\band_state start bo arr pl rows n bs cell raw stable rcs s0 fin) ->Ysr entry bo arr cap ->band_state start bo arr pl rows n bs cell raw stable rcs s0 entry ->Ysr t bo arr cap/\band_state start bo arr pl rows n bs cell raw stable rcs s0 t.
Proof.
intros D start Geo Root Run Cut U P Ext Return(idx&Small&Table)C.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst d0 D)|exact(YQ guestAst _ d0 D)]).
destruct(YhQb entry t v Run)as(w&last&Way&Body&Frame&Clock).
pose proof(YdH _ _ _ _ _ Way)as WayR.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root WayR))as Mw.
destruct(YhRT w last v Mw Body)as(en&fin&rv&Local&Eval&EntryFrame&FinFrame&SameClock).
pose proof(reached_trans _ _ _ _ _ _ WayR Local)as Reach.
pose proof(evaluate_clock _ _ _ _ Eval)as Time.
assert(Ce:band_state start bo arr pl rows n bs cell raw stable rcs s0 en).
{ exact(checked_prefix_band start bo arr pl rows n bs cell raw stable rcs s0 Geo entry en lower M(Yac _ _ _ D)U P Ext Root Reach ltac:(lia)C). }
pose proof(YhQd input ctxt d0 k entry w last v bo arr idx lower D Root Way Body ltac:(lia)U P Table)as Ordered.
rewrite<-forward_site_shape in Way.
pose proof(YhQM input ctxt d0 k entry w lower bo arr idx D Root Way ltac:(pose proof(evaluate_clock _ _ _ _ Body);lia)U P Ordered)as Tw.
assert(Te:Ysr en bo arr cap).
{ exists idx;split;[exact Small|].
exact(Ye6C w en bo arr idx(f_equal memory EntryFrame)(f_equal globals EntryFrame) (f_equal memaddrs EntryFrame)(f_equal be EntryFrame)Tw). }
destruct(Return en fin rv Reach Eval ltac:(lia)Te Ce)as(Tf&Cf).
assert(Final:Yj t=Yj fin)by(now rewrite Frame).
split;[exact(counted_same bo arr fin t cap(f_equal memory Final)(f_equal globals Final)(f_equal memaddrs Final)(f_equal be Final)Tf)|].
exact(band_state_frame start bo arr pl rows n bs cell raw stable rcs s0 Geo fin t(YI _ _ _ _ Eval(path_mapped _ _ _ _ Mw Local))Final Cf).
Qed.
Definition only_memcpy(f:mlstring):=bool_decide(f=strlit "memcpy").
Lemma memcpy_heap:forallb(entry_ok(strlit "heap_ptr")only_memcpy)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma payload_heap:keeps_key(strlit "heap_ptr")only_memcpy QaZF.YcxJ=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma append_leaves_aligned(s t:S)ret:mapped s ->evaluate(Yh guestFn_requests_append,s)=(Some(panSem.Return ret),t) ->forall hp,Yn t hp ->aligned 3 hp.
Proof.
intros M Run hp Hp.
change(evaluate(DecCall(strlit "blob")One(strlit "alloc")[QaZF.YcxH]QaZF.YcxJ,s)=(Some(panSem.Return ret),t))in Run.
destruct(Qax.Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&val&z&fin&Args&Look&Call&Payload& ->).
cbn[extra.OPT_MMAP]in Args.
destruct(eval s QaZF.YcxH)as[size|]eqn:Sz;[|discriminate Args].
injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yez in Look;destruct(_&&_)%bool eqn:Shape in Look;[injection Look as<- <- <-|discriminate Look].
assert(Word:exists w,size=ValWord w).
{ revert Sz;unfold QaZF.YcxH;clear;intro Sz;cbn[eval extra.OPT_MMAP]in Sz;repeat match type of Sz with context[match ?x with _=>_ end]=>destruct x;try discriminate Sz end;injection Sz as<-;eexists;reflexivity. }
destruct Word as(w& ->).
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdX en z w val(proj1 M)eq_refl Call)as(p&_&_&_&_&_&Gb)end.
set(b:=set_var(strlit "blob")val(set_locals(locals s)z))in*.
assert(Mb:mapped b)by(exact(YI _ _ _ _ Call M)).
pose proof(Yap(strlit "heap_ptr")only_memcpy memcpy_heap(QaZF.YcxJ,b)(proj1 Mb)payload_heap _ _ Payload)as Kh.
cbn[snd]in Kh;unfold Yn in Hp.
change(FLOOKUP(globals fin)(strlit "heap_ptr")=Some(ValWord hp))in Hp.
rewrite Kh in Hp;change(globals b)with(globals z)in Hp;rewrite Gb,FLOOKUP_UPDATE in Hp.
injection Hp as<-;exact(QlD.Ymf _ _).
Qed.
  Lemma guarded_append_aligned(s t:S)bo arr cap g args:mapped s ->cap<8 ->Ysr s bo arr cap ->(forall hp,Yn s hp ->aligned 3 hp) ->evaluate(If g(panLang.Call(Some(None,None))(strlit "requests_append")args)panLang.Skip,s)=(None,t) ->forall hp,Yn t hp ->aligned 3 hp.
Proof.
intros Ms _ _ Al Run hp Hp.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:Flag;[|rewrite evaluate_eqn in Run;injection Run as<-;exact(Al hp Hp)].
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "requests_append")=Some([(strlit "type_byte",One);(strlit "data",One);(strlit "n",One)],(Yh guestFn_requests_append,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
exact(append_leaves_aligned(set_locals ls(dec_clock s))z rv Ms Body hp Hp).
Qed.
Section Walk.
Context(start:state 64 HostMemory.HostMemory)(lower:N)(bo arr pl rows n bs cell raw stable rcs:word 64)(s0:S).
Hypothesis M:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis KeyLo:w2n bs+80<=w2n(YD bs).
Hypothesis BlockLow:w2n(YD bs)<=w2n bo.
Hypothesis PlBo:w2n pl+64<=w2n bo.
Hypothesis Geo:phase_start start s0 bo arr pl rows n bs cell raw stable rcs.
Local Abbreviation K s:=(band_state start bo arr pl rows n bs cell raw stable rcs s0 s).
Local Abbreviation counted s cap:=(Ysr s bo arr cap).
Lemma k_frame(s t:state 64 HostMemory.HostMemory):mapped s ->Yj t=Yj s ->K s ->K t.
Proof. exact(band_state_frame start bo arr pl rows n bs cell raw stable rcs s0 Geo s t). Qed.
Lemma count_frame(s t:state 64 HostMemory.HostMemory)cap:Yj t=Yj s ->counted s cap ->counted t cap.
Proof. intros E;exact(counted_same bo arr s t cap(f_equal memory E)(f_equal globals E)(f_equal memaddrs E)(f_equal be E)). Qed.
  Lemma guarded_append_band(s t:state 64 HostMemory.HostMemory)cap g args:let call:=panLang.Call(Some(None,None))(strlit "requests_append")args in mapped s ->cap<8 ->counted s cap ->(forall hp,Yn s hp ->aligned 3 hp) ->K s ->evaluate(If g call panLang.Skip,s)=(None,t) ->K t.
Proof.
intros call Ms Cap Count Al(A&St)Run.
pose proof(guarded_append_aligned s t bo arr cap g args Ms Cap Count Al Run)as AlT.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:Flag;[|rewrite evaluate_eqn in Run;injection Run as<-;exact(conj A St)].
unfold call in Run;destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "requests_append")=Some([(strlit "type_byte",One);(strlit "data",One);(strlit "n",One)],(Yh guestFn_requests_append,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(EnCount:counted en cap)by exact(counted_same bo arr s en cap eq_refl eq_refl eq_refl eq_refl Count).
assert(Bound:forall idx,YFw en bo arr idx ->w2n idx<8)by(intros idx J;pose proof(YhRQ en bo arr cap idx EnCount J);lia).
pose proof(k_frame s en Ms eq_refl(conj A St))as(Aen&Sen).
pose proof(Yl2z start en z bo arr pl rows n bs cell raw stable rcs rv Ms PlBo BlockLow KeyLo Bound Al AlT Body(phase_apart start s0 en bo arr pl rows n bs cell raw stable rcs Geo Sen)Aen(proj1 Sen))as St2.
pose proof(Yj9K start en z bo arr pl rows n bs cell rv Ms PlBo BlockLow KeyLo Bound Al Body Aen)as Az.
refine(k_frame z(set_locals(locals s)z)(YI _ _ _ _ Body Ms)eq_refl(conj Az _)).
exact(YXK _ _ _ _ _ _ _ _ _ _ _ s0 en z(proj1(proj2(proj2 Geo)))Sen St2).
Qed.
Definition tail_ok cap(p:prog 64):=forall(s t:state 64 HostMemory.HostMemory)v,reached QG.entry_call start p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->lower<=clock t ->counted s cap ->K s ->counted t 8/\ K t.
Lemma tail_guard cap g args q:cap<8 ->tail_ok(cap+1)q ->tail_ok cap(Seq(If g(panLang.Call(Some(None,None))(strlit "requests_append")args)panLang.Skip)q).
Proof.
intros Small Tail s t v At Run Cut C V;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YaE(If g(panLang.Call(Some(None,None))(strlit "requests_append")args)panLang.Skip)q s t v eq_refl Run)as(u&First&Rest).
assert(AtG:reached QG.entry_call start(If g(panLang.Call(Some(None,None))(strlit "requests_append")args)panLang.Skip)s)by(eapply reached_child;[exact At|apply seq_left_run]).
assert(AtQ:reached QG.entry_call start q u)by(eapply reached_child;[exact At|apply seq_right_run;exact First]).
refine(Tail u t v AtQ Rest Cut(YhQh s u bo arr cap g args Ms Small C First) (guarded_append_band s u cap g args Ms Small C _ V First)).
exact(Yj9g start s(If g(panLang.Call(Some(None,None))(strlit "requests_append")args)panLang.Skip)M Base ltac:(vm_compute;reflexivity)AtG).
Qed.
Hypothesis Checked:forall cap(s t:state 64 HostMemory.HostMemory)rv,cap<=4 ->reached QG.entry_call start checked_body s ->evaluate(checked_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->counted s cap ->K s ->counted t cap/\K t.
Lemma tail_checked cap k args q:cap<=4 ->tail_ok cap q ->tail_ok cap(DecCall k One(strlit "process_checked_system_transaction")args q).
Proof.
intros Small Tail s t v At Run Cut C V;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Yff _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&rv&mid&last&Args&Look&AtC&Body&AtQ&Rest&Fr&Cl).
assert(Fn:FLOOKUP Yi(strlit "process_checked_system_transaction")=Some([(strlit "target",One)],(checked_body,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
assert(Tm:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Rest)as Q;change(clock last<=clock mid)in Q;lia).
destruct(Checked cap _ mid rv Small AtC Body Tm(count_frame s(set_locals ls(dec_clock s))cap eq_refl C)(k_frame s(set_locals ls(dec_clock s))Ms eq_refl V))as(Cm&Vm).
pose proof(YI _ _ _ _ Body Ms)as Mm.
pose proof(Tail _ last v AtQ Rest ltac:(lia)(count_frame mid(set_var k rv(set_locals(locals s)mid))cap eq_refl Cm)(k_frame mid(set_var k rv(set_locals(locals s)mid))Mm eq_refl Vm))as Vl.
exact(conj(count_frame last t 8 Fr(proj1 Vl)) (k_frame last t(YI _ _ _ _ Rest Mm)Fr(proj2 Vl))).
Qed.
Lemma tail_return cap e:cap<=8 ->tail_ok cap(panLang.Return e).
Proof.
intros Lim s t v At Run Cut C V;split;[|exact(k_frame s t(path_mapped _ _ _ _ M At)(Ykd _ _ _ _ Run)V)].
apply(count_frame s t 8(Ykd _ _ _ _ Run));destruct C as(i&Hi&St);exists i;split;[lia|exact St].
Qed.
Lemma tail_requests:tail_ok 0 Ysu.
Proof.
let p:=eval vm_compute in Ysu in change Ysu with p.
repeat first[apply tail_guard;[lia|]|apply tail_checked;[lia|]|apply tail_return;lia].
Qed.
Lemma request_body_keeps_band(s t:state 64 HostMemory.HostMemory)v:reached QG.entry_call start Yg9 s ->evaluate(Yg9,s)=(Some(panSem.Return v),t) ->lower<=clock t ->counted s 0 ->K s ->counted t 8/\ K t.
Proof.
intros At Run Cut C V;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ At Run)as(x1&z1&_&A1&E1& ->).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A1 E1)as(x2&z2&_&A2&E2& ->).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A2 E2)as(x3&z3&_&A3&E3& ->).
lazymatch type of A3 with reached _ _ _ ?st=>set(s1:=st)in*end.
assert(Ms1:mapped s1)by exact Ms.
assert(V1:K s1)by exact(k_frame s s1 Ms eq_refl V).
assert(C1:counted s1 0)by exact(count_frame s s1 0 eq_refl C).
destruct(Yff _ _ _ _ _ _ _ _ _ _ A3 E3)as(vs&pc&ls&rt&value&fin&last&Args&Look&_&Body&AtQ&Rest&Fr&Cl).
change(Some[ValWord(n2w 8)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
assert(LsN:FLOOKUP ls(strlit "n")=Some(ValWord(n2w 8))).
{ unfold lookup_code in Look;rewrite(proj1 Ms1),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as _<- _;reflexivity|discriminate Look]. }
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms1)Fn Look)as ->.
lazymatch type of Body with evaluate(_,?e)=_=>destruct(YdX e fin(n2w 8)value(proj1 Ms1)LsN Body)as(hp&H&Grow&Hi& -> &Mem&G)end.
pose proof V1 as((((_& (idx&Journal) &_) &_) &_) &St1).
pose proof Journal as(old&key&lg&owner&tab&Ptr&_&_&_&_&_&_&BoArr&Out&_).
destruct Out as(_&_& (base&Pb&End&Lim) &_).
change(Yn s1 hp)in H;unfold Yn in H,Ptr;rewrite H in Ptr,Pb;injection Ptr as<-;injection Pb as<-;specialize(Grow Lim).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ AtQ Rest)as(y1&w1& [= <-] &B1&F1& ->).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ B1 F1)as(y2&w2& [= <-] &B2&F2& ->).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ B2 F2)as(y3&w3& [= <-] &B3&F3& ->).
lazymatch type of B3 with reached _ _ _ ?st=>set(en:=st)in*end.
assert(Men:mapped en)by exact(path_mapped _ _ _ _ M B3).
assert(Inv:Yd32 s1 en hp).
{ exists hp,(n2w 0),(n2w 0),(Yab hp(n2w 8)).
split;[unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split;[unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split;[unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split]]].
- constructor;change(w2n(n2w 0:word 64))with 0 in*;lia.
- split;[exact G|intros a _;exact(f_equal(fun m=>m a)Mem)]. }
change(evaluate(Seq QaYk.request_loop Ysu,en)=(Some(panSem.Return v),w3))in F3.
assert(Split:exists u,evaluate(QaYk.request_loop,en)=(None,u) /\evaluate(Ysu,u)=(Some(panSem.Return v),w3)).
{ rewrite evaluate_eqn in F3;cbn[evaluate_body]in F3;rewrite fix_clock_evaluate in F3.
destruct(evaluate(QaYk.request_loop,en))as[[x|]u]eqn:Loop in F3.
- pose proof(YfF QaYk.request_loop ltac:(vm_compute;reflexivity)_ _ _ Loop)as Flow;injection F3 as -> <-;exact(False_rect _ Flow).
- exists u;exact(conj Loop F3). }
destruct Split as(u&Loop&Tail).
destruct(YhRG HostMemory.HostMemory s1 en u hp Men Inv Loop)as(d&used&cap&next&_&_&_&Bounds&Frame).
destruct(evaluate_invariants _ _ _ _ Loop)as(Dom&_&Byte&_).
destruct(evaluate_invariants _ _ _ _ Body)as(DomA&_&ByteA&_).
assert(AtU:reached QG.entry_call start Ysu u)by(eapply reached_child;[exact B3|apply seq_right_run;exact Loop]).
assert(DomU:memaddrs u=memaddrs s1)by exact(eq_trans Dom DomA).
assert(ByteU:be u=be s1)by exact(eq_trans Byte ByteA).
assert(Cu:counted u 0).
{ destruct C1 as(j&Small&State);exists j;split;[exact Small|].
apply(Yd33 s1 u bo arr j hp next H State Frame);[destruct Bounds;lia|exact DomU|exact ByteU]. }
destruct Frame as(Globals&Keep).
assert(Top:Yn u next)by(unfold Yn;rewrite Globals,FLOOKUP_UPDATE;reflexivity).
assert(Alv:aligned 3 hp)by(lazymatch type of A3 with reached _ _ ?site _=>exact(Yj9g start s1 site M Base ltac:(vm_compute;reflexivity)A3 hp H)end).
assert(Vu:K u).
{ pose proof Geo as(_&BoLo&L&_).
enough(X:YnA start u bo arr pl rows n bs cell/\YPb start bo arr pl rows n bs cell raw stable rcs s1 u)by exact(conj(proj1 X)(YXK _ _ _ _ _ _ _ _ _ _ _ s0 s1 u L St1(proj2 X))).
refine(Yl2w start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo s1 u hp next Ms1 H Top _ _ DomU ByteU _ _(proj1 V1)(proj1 St1)).
- destruct Bounds;lia.
- intros _;exact Alv.
- intros a _ Below _;exact(Keep a Below).
- intros name Member;rewrite Globals,FLOOKUP_UPDATE.
assert(name<>strlit "heap_ptr").
{ revert Member;clear;intros J ->;revert J;vm_compute;intuition discriminate. }
destruct(decide _);congruence. }
assert(Cw:lower<=clock w3)by(change(lower<=clock z3)in Cut;rewrite Cl in Cut;exact Cut).
pose proof(tail_requests u w3 v AtU Tail Cw Cu Vu)as Vw.
pose proof(YI _ _ _ _ Tail(path_mapped _ _ _ _ M AtU))as Mw.
split;[refine(count_frame w3 _ 8 _(proj1 Vw))|refine(k_frame w3 _ Mw _(proj2 Vw))];exact Fr.
Qed.
End Walk.
Theorem request_vectors_kept input ctxt s0 k high b s t v bo arr pl rows n bs cell raw stable rcs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start high ->YA QG.entry_call start high ->YbR start high ->Yl2l start bo arr pl rows n bs cell raw stable rcs ->reached QG.entry_call start YaO b ->reached YaO b Yg9 s ->evaluate(Yg9,s)=(Some(panSem.Return v),t) ->high+1<=clock t ->Yl s bo 64=panSem.Word(n2w 0) ->YnA start s bo arr pl rows n bs cell ->YvQ start bo arr pl rows n bs cell raw stable rcs s ->Y04 s bo arr ->Ysr t bo arr 8/\ YnA start t bo arr pl rows n bs cell/\YPb start bo arr pl rows n bs cell raw stable rcs s t.
Proof.
intros D start U0 P0 Seeds VecAt Rb0 Path Run Cut Zero State Loop Apart.
pose proof(YwI input ctxt s0 k high D U0 P0 Seeds)as Systems.
pose proof(Yl33 input ctxt s0 k high D U0 P0 Seeds)as Vectors.
destruct VecAt as(Places&first&Rfirst&CatFirst&Praw&Pstable&Prcs).
pose proof Places as(b1&Rb&Pl&Ws&Bs&Sw&Low&SpPl&KeyLo&BoLo).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as Base.
pose proof(Yfo start b b1(proj1 M)Rb0 Rb)as<-.
pose proof(Yfo start b first(proj1 M)Rb0 Rfirst)as<-.
assert(U:YB QG.entry_call start(high+1)).
{ intros p st f args bd ls sh Full R Call Entry Time A0;exact(U0 p st f args bd ls sh Full R Call Entry ltac:(lia)A0). }
assert(P:YA QG.entry_call start(high+1)).
{ intros tag st scratch frame R Time X Y;exact(P0 tag st scratch frame R ltac:(lia)X Y). }
pose proof(reached_trans _ _ _ _ _ _ Rb Path)as At.
assert(Tb:high+1<=clock b)by(pose proof(Yay _ _ _ _ Path);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(Yn4 input ctxt s0 k b(high+1)D U P Tb Rb)as(pl0&_&_&_&_&Order&_&Pl0&_).
assert(pl0=pl)by(unfold Ya in Pl,Pl0;rewrite Pl in Pl0;injection Pl0 as E;exact(eq_sym E));subst pl0.
pose proof(proj1(proj1 State))as Cat.
assert(Dim:w2n(YD bs)+64<=w2n bo/\w2n pl+64<=w2n bs).
{ pose proof Cat as((Bs1&_&PlB&_) & (idx&h&key&j&block&tab&_&Sk&J1&_&_&K1&K2&K3&_) &_).
destruct(request_output_ancestor start s(proj1 M)At)as(out&Out&Site).
destruct(Yo1 input ctxt s0 k out Yg9 s D Out Site)as(bs0&Bs0&Ad).
rewrite Bs1 in Bs0;injection Bs0 as<-;rewrite Ad in Sk;injection Sk as<-.
split;[lia|exact PlB]. }
destruct Dim as(G1&G3).
assert(Geo:phase_start start s bo arr pl rows n bs cell raw stable rcs)by exact(conj KeyLo(conj BoLo(conj Loop Apart))).
assert(Ks:band_state start bo arr pl rows n bs cell raw stable rcs s s)by exact(conj State(Yl2k _ _ _ _ _ _ _ _ _ _ _ _ Loop)).
destruct(fun Checked=>request_body_keeps_band start(high+1)bo arr pl rows n bs cell raw stable rcs s M Base KeyLo ltac:(lia)ltac:(lia)Geo Checked s t v At Run Cut(YhRe s bo arr pl rows n bs cell(n2w 0)Cat Zero)Ks)as(Ct&St&Wt);[|exact(conj Ct(conj St Wt))].
intros cap e f rv Small AtC RunC CutC Ce Ke.
refine(checked_return_band input ctxt s0 k e f(high+1)rv bo arr pl rows n bs cell raw stable rcs s cap D Geo AtC RunC CutC U P _ _ Ce Ke).
- intros x y w Direct Visit RunX CutX(Sx&Lx).
destruct(YUX start e checked_body(proj1 M)eq_refl eq_refl AtC)as(out&Out&Site).
destruct(YhRU start e x(high+1)bo arr pl rows n bs cell M Base U P ltac:(pose proof(evaluate_clock _ _ _ _ RunX);pose proof(Yay _ _ _ _ Visit);lia)AtC Direct(proj1(proj1 Sx))Low)as(tx&lg&buf&dir&floor&target&_&_&_&_&_&_&Tg&_).
destruct(Yj9Y start e target M Base AtC Tg)as(Al&Nibs).
destruct(Nibs _ _ Visit)as(nib&Nib&Lown).
destruct(Yl31 input ctxt s0 k out e x y(high+1)w bo arr pl rows n bs cell nib target raw stable rcs D Out Site U P SpPl Order Low KeyLo Tg Nib Lown Al Direct Visit RunX CutX BoLo Sx(proj1 Lx))as(Sy&Ly&Vy).
split;[|exact Ly].
exact(conj Sy(YXK _ _ _ _ _ _ _ _ _ _ _ s e y Loop Lx Vy)).
- intros q g w Vq Eq Tq Cq(Sq&Lq).
pose proof(reached_trans _ _ _ _ _ _ AtC Vq)as Rq.
destruct(Systems bo arr pl rows n bs cell q g w Places Rq Eq Tq Sq)as(Early&Join&Mark&Link&Refresh&Passed).
destruct(Yj9H input ctxt s0 k b q g w(high+1)bs pl rows n bo arr cell D U P Rb Pl Rq Eq Tq ltac:(lia)Low KeyLo Early Join Mark Link(proj1(proj1 Sq))Refresh Passed(proj2(proj2 Sq)))as(Sg&Gf).
split;[|split;[exact Sg|]].
+destruct Cq as(idx&Bound&Out);exists idx;split;[exact Bound|].
exact(YPu g bo arr pl rows n bs cell idx(proj1(proj1 Sg))(eq_trans Gf(Yedo q bo arr idx Out))).
+refine(YXK _ _ _ _ _ _ _ _ _ _ _ s q g Loop Lq _).
refine(Vectors bo arr pl rows n bs cell raw stable rcs b q g w Places Rb CatFirst Praw Pstable Prcs _ Eq Tq Sq(proj1 Lq)).
destruct(Y0y q g w(YJ _ _(proj1 M)_ _ Rq)Eq)as(target&Target).
destruct(Y0M input ctxt s0 k q high target D Rq Target ltac:(pose proof(evaluate_clock _ _ _ _ Eq);lia)U0 P0)as(b2&B2&Path2&_).
pose proof(Yfo start b b2(proj1 M)Rb B2)as<-;exact Path2.
Qed.
End Qdnx.
Module Qdny.
Import Q4g Qab.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import Qb2 Qas QT QQ QJ QG Q2F Q6Q Qae Q3y Qa8 Q4g QAN QTt Q4o Q3z Q3P Qu8 Qms QZQ Q99 QMJ Q0d QN QaT Qc9M QW0 Qau QdB QsN Qcpj Qcpp Qcpc Qcpq Qcq0 Qcpx QrT Q9k QPX Qcq2 QXe QdBg QdBh QdBi QdBs QMg QtQ.
Import HostMemory.
Import QRR QYa QQX QWW QVZ QAN QXX QMg Qsg QBv QBA.
Import QWd QYs QXF QKb QHB QYQ Q6Q.
Import Q9y.
Import Q64 Q3y Qchs QOc Q99 QcnQ Qcnb Qcis QT2 QXH Q4g.
Import Qfy QZK QCN QMw QWU Qeg QZL QZh QVa QaM Qc7 ProtectedGlobal QaX Qhf QiM Qiq QiI Qb8 Qid Qjg Qjj Qi9 Qgd Qfw Qbb Qms QJE QBR Qln Qb2 Qh5 QmM Qhl Qgv Qj7 Qh7.
Import Qah.
Import QcY.
Import QLe.
Import QYL QZl.
Import QZB.
Import QOZ QZP QfQ QZ5 QUG Qvs Qrg QbY Qak QcV Qac QaJ QeV QeB QdB Qab Qdm QdG QeW QdW QaP QT QU Qme QQ QJ QN QaA QEK Qau Qit Qas QG QY Qae Qai QaT Qd1 QDz Qum QPS QXt QnI QZ2 QWI Q18 Qs9 Q2i Qa8.
Import Qc3F QagT Qc3G Qcc.
Import Qcpf Qcpd Qcpe.
Import Qcpi Qcpk QUZ QFr QVi Qcpo Q2F Qciw Qcnc Qciu QMJ QW0 Qcpq Qcpu Qcpw Q1S QQO Qt8 Qcpx Qcpc Qcpp Qcpj QsN Qcmo QQG QzX Qq7 QtQ QTt Q4o QQw Q3z QZQ Qu8 Qc9M Q3P QqU Q73 Qnq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import QT QU QK4 QQ Qai QJ Qab QY Qau QG Qae Qa8.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QDz QcXn QYg Qac Qb2.
Local Opaque evaluate guestAst.
Import QDz QQ QsN Q0S Qcpb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdB Qb2 Qq7 QJ Qae QaJ Qai Qab QQ QG QN QT Qac QeB Qln QuD QfQ Qxa Qb8 Qgd.
Open Scope N_scope.
Import Qcc Qiz QwX Qa8 Qau QaT Qb2 Q2B QBs QGi Q3i.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qah QcV QeL QJ SiteTracker QU QG QQ QN QT QY Qai Qae.
Import QbY Qak Qac Qc7 Qgn QaM Qab QXc QGi QaP QZv QZy.
Import QY1 ProtectedGlobal Qcc.
Import HostMemory.
Import Q15 Q3u Qau QBs QDo Q3h.
Import Q0m Qas QIq QHR QMK Qkf Q4H Q4j QM8 QNX QbM Qbs Q2h QTy QnN Q4R Q4I Q4T ReceiptHistoryRelocationStep Q3f ReceiptHistoryCoveredDestroy Q3Q QcB Qj5 Q2Z Q0K QE7 QUl Q4u Q4n Q4v QUk Q5g QzH Qwr QzI.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q44 Q5b Q41 Q4O Q3g QEm Q4G Q42 Q1N Q4C QVJ Q4P Qdu QIg.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5u Qp9 QE2.
Import panLang.
Import Q5R Q4Z.
Import panLang.
Import Q3J QFk QyC QQA QTc QhP QcO Qmq Qpf QU4 QlD QJ5 Q3D QYS QSr QZ7 QEA Qt9 QHL QdW QZp Qum Qs9 Qme.
Import alist.
Import QaA Qdm QdG QeW.
Import panLang.
Open Scope N_scope.
Import QCd QuD QzI Qwr QzH Qd3F QF0.
Open Scope N_scope.
Import Qt9 Qgd Qfw.
Local Opaque evaluate Yi guestAst.
Import QcrV Qau.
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
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QT QU Qah QQ QbM Qac Qai QJ QnN QY QN QG Qae Qd1 QcY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5D QaA QaM QcmF QcmD QaT Qas Qau Qg7 QnN Qkf QccK Qab Q0s.
Import Q8t QcqU QM8 Q9r QMK Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1A QbnF QcqZ QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqj Qcqk Qcql Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqy Qcqw QcrW Q7h QcmL QaM.
Import Q7h QcrX QcrY Qv8 Qab Qd2b Qd2c Qd2d Qwr QzH QzI QuD QUk QcB QN Q5f QF1 QIg QV6 Qd2i QEX Qd2j Q7J Qd3A Qae Qau Qb2 QPM Qcsj Q6D Qcs2 QaT Qcry Qcs1 QUi Qcc QaJ Qcmm Qcin Qcml Qcmn QnI Qms Qak Qac QC9 QT2 QfQ Qcmo QQ QM7 Qp9 Qu8 QcnN QcnO QL1 QsN QtQ QXH QMg.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import Qb2 Qas Qfy QT QU QKb QcY Qai QJ Qab QqU Qsg QQX QBv QHB QRR QBA QN Qau QG QAN Qae QIS QJk QAF QaX.
Import extra.
Import QYa Qnq Qln QWW QVZ QXX Qa8 QMJ QCN QdB QFr QWd QUZ QYs QXF QaT QYQ Qd1 QUU QO2 Qtu Qic Qsg QY QIw QTt Q5f Qkf QC9 QtQ QsN Q2F Qcoh Qab QEX.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QIw QF1 Qcsj QUU QC9 Qae Qcs3 Q6D QE2 Qcry Qcs1.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT QU Qcc Qum Qme Qq7 QQ Qai QJ QN Qau QG Qae QaA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import Qs9 Qau Qa8 QaP QaM QY QJ Qab QQ Qac Qak Qxa Qiz QzM.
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
Import SourceSemantics.
Import QaM QQ QbM Qac QJ QN QG Qak Q1f.
Open Scope N_scope.
Import Qic Qtu Qb2 QU8 QC9 QO2 QnI QqU Qms Qsg QrT QzX QsN QF0 Qah Qu8 Qnq QIw QW2 QL1 Qb8 QfQ Qcrd QH7 QVP Qcrb QDo QAF Qp9 QM7 QPM Qcro Qcs5 Qcrn QOY Qt9 QdW QSO Qcsi Qcsc QuD QF1 QAm QaJ QY QkT.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QaM Qb8 Qcc Qp9 QcO Qak QJ Qab QzM QCd Q9S QEA QV6 Qwr Q74.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QrT Qt9 Qah Qac Qcv8 Qcv9 QAJ QH7 QOY QUU Qic Qtu QfQ QVP QDo Qd2Y QPM Qd2Z Qd3B Qd3A Q7J Qd2X Q45 Q8O Q9g Qd3E QIg QCd QuD Qwr QzH QzI Qd2j QEX QF1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdB Qb2 Qq7 QJ Qae QaJ Qai Qab QQ QG QN QT Qac QeB Qln QuD QfQ Qxa Qb8 Qgd.
Open Scope N_scope.
Import Qcc Qiz QwX Qa8 Qau QaT Qb2 Q2B QBs QGi Q3i.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qah QcV QeL QJ SiteTracker QU QG QQ QN QT QY Qai Qae.
Import QbY Qak Qac Qc7 Qgn QaM Qab QXc QGi QaP QZv QZy.
Import QY1 ProtectedGlobal Qcc.
Import HostMemory.
Import Q15 Q3u Qau QBs QDo Q3h.
Import Q0m Qas QIq QHR QMK Qkf Q4H Q4j QM8 QNX QbM Qbs Q2h QTy QnN Q4R Q4I Q4T ReceiptHistoryRelocationStep Q3f ReceiptHistoryCoveredDestroy Q3Q QcB Qj5 Q2Z Q0K QE7 QUl Q4u Q4n Q4v QUk Q5g QzH Qwr QzI.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q44 Q5b Q41 Q4O Q3g QEm Q4G Q42 Q1N Q4C QVJ Q4P Qdu QIg.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5u Qp9 QE2.
Import panLang.
Import Q5R Q4Z.
Import panLang.
Import Q3J QFk QyC QQA QTc QhP QcO Qmq Qpf QU4 QlD QJ5 Q3D QYS QSr QZ7 QEA Qt9 QHL QdW QZp Qum Qs9 Qme.
Import alist.
Import QaA Qdm QdG QeW.
Import panLang.
Open Scope N_scope.
Import QCd QuD QzI Qwr QzH Qd3F QF0.
Open Scope N_scope.
Import Qt9 Qgd Qfw Qd3G Qd3U QUJ Qic QrT QPX QXe QK4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3V QCd QuD QZp Qd3G Q9z QSY Qic QOY QUT QdG QSO QcHy Q6P Qt9 Qtu QrT QdW QeW Qcc Qac QQ.
Import Qfy QZK QCN QMw QWU Qeg QZL QZh QVa QaM Qc7 ProtectedGlobal QaX Qhf QiM Qiq QiI Qb8 Qid Qjg Qjj Qi9 Qgd Qfw Qbb Qnq Qms QJE QBR Qln Qb2 Qh5 QmM Qhl Qgv Qj7 Qh7 QQO.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QU QG QaA QQ QY Qdm.
Import SourceSemantics.
Import Qac Qah.
Import lemmas.
Import QeB.
Import alignment.
Import extra.
Import option.
Import Qcc Qas Qt8.
Import asm.
Import list.
Import alist.
Import QcY.
Import ffi.
Import QLe.
Import QYL QZl.
Import QZB.
Import QPS QOZ QZP QfQ QZ5 QUG Qvs Qrg QbY Qak QcV Qac QaJ QeV QeB QdB Qab Qdm QdG QeW QdW QaP QT QU Qcc Qme QQ QJ QN QaA QEK Qau Qit Qas QG QY Qa8 Qae Qai QaT Qd1 Qs9 QDz Qq7 Qum.
Import HostMemory.
Import Qt8 QPS QXt QnI QZ2 QVi QQO QFr QWI Q1S Q18 QzX Qs9 Q2i Qa8 Qq7 QQG Qcq9 QcqA QG QJ QN QT QU QQ Qac QY Qah Qai QcV QaJ Qak QdG QbY Qrg Qme Qcc Qvs QCt Qae QeV QwX Qiz Qcq5 Qcq6.
Import QPX Qd1 Qcc QCt Qvs Qrg QrT Q0S Qcq2.
Open Scope N_scope.
Local Opaque Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdB Qb2 Qq7 QJ Qae QaJ Qai Qab QQ QG QN QT Qac QeB Qln QuD QfQ Qxa Qb8 Qgd.
Open Scope N_scope.
Import Qcc Qiz QwX Qa8 Qau QaT Qb2 Q2B QBs QGi Q3i.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qah QcV QeL QJ SiteTracker QU QG QQ QN QT QY Qai Qae.
Import QbY Qak Qac Qc7 Qgn QaM Qab QXc QGi QaP QZv QZy.
Import QY1 ProtectedGlobal Qcc.
Import HostMemory.
Import Q15 Q3u Qau QBs QDo Q3h.
Import Q0m Qas QIq QHR QMK Qkf Q4H Q4j QM8 QNX QbM Qbs Q2h QTy QnN Q4R Q4I Q4T ReceiptHistoryRelocationStep Q3f ReceiptHistoryCoveredDestroy Q3Q QcB Qj5 Q2Z Q0K QE7 QUl Q4u Q4n Q4v QUk Q5g QzH Qwr QzI.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q44 Q5b Q41 Q4O Q3g QEm Q4G Q42 Q1N Q4C QVJ Q4P Qdu QIg.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5u Qp9 QE2.
Import panLang.
Import Q5R Q4Z.
Import panLang.
Import Q3J QFk QyC QQA QTc QhP QcO Qmq Qpf QU4 QlD QJ5 Q3D QYS QSr QZ7 QEA Qt9 QHL QdW QZp Qum Qs9 Qme.
Import alist.
Import QaA Qdm QdG QeW.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3B Qd2i QuD QzI QkT Qd2Z Q9g Qd3Y QCd QEX Qic Qtu QSY QF1 QcO.
Import Qd3d Q7J Qd3a Qd3Z Qd3X Qd3W Qd3V Q45 Q8O Qd3E Qd3G Qwr QzH Qd3F Q9k QcvI.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdBu QdBq QdER QdEZ Qd3e QdEQ.
Import Qd39 Qd3E QzH QSr QZ7 QzI Qd3W QdBi QdBr QdBv QdBw QdBx Qc3D Qcq2.
Import QN QT QJ QaM ProtectedGlobal.
Import QaA QQ QY Qdm Qah QaT QG QU Qac Qak QaX QeV QdW QeW Qab QdG QaJ Qai QaYi Qme.
Import QaYk Qrg.
Import Qc3Q.
Import Qc3S Qc3O QaZQ Qid QaY3 Qae QeB Qc3P.
Import Qc3A Qc37 Qc3C Qc3B Qc3G Qc3U QkC Qc7 Qc3T.
Import QqP QK4 QwX Qc3b Qc3F Qic QcvI QXe Qcq4 QPX Qcq3 QcO QdEJ QdEI QUJ QdEK QdEL QdFs Qcpx QzX Qq7 Qb8.
Import QdB QEU Qc3E Qc3V Qcc Qd1 QcY QWI QcXv Qms QQG QrT QsN Q0S QtQ Qcq1.
Import QdBt Qcq0 Qcpc QdSW QdSX QdSY QdSZ QdSa Qdnx.
Local Opaque evaluate Yi guestAst.
Import QdEQ QdER SiteTracker Qag3 QbY Qrg.
Strategy opaque[Yrj sys_allowed].
Local Abbreviation Yg9:=(Yh guestFn_process_general_purpose_requests).
  Lemma tail_shape:YfC=Seq YHO(Seq panLang.Skip(Seq YiM(Seq panLang.Skip(Seq YvU Yu6)))).
Proof. vm_compute;reflexivity. Qed.
Definition plain_leaf(a:prog 64):bool:=match a with Assign _ _ _|panLang.Skip|panLang.Call(Some(None,None))_ _=>true|_=>false end.
  Lemma past_leaf(a b:prog 64)(s e:S):plain_leaf a=true ->lreach(Seq a b)s Yxr e ->exists w,evaluate(a,s)=(None,w) /\lreach b w Yxr e.
Proof.
intros Leaf R;destruct(QeL.lreach_seq _ _ _ _ _ R)as[(E&_)|[L|X]];[vm_compute in E;discriminate E| |exact X].
exfalso;destruct(lreach_first _ _ _ _ L)as[(E&_)|(q&t&Edge&_)].
- revert Leaf;first[rewrite E|rewrite<-E];vm_compute;discriminate.
- destruct a;try discriminate Leaf;inversion Edge;subst;cbn[plain_leaf]in Leaf;repeat match type of Leaf with context[match ?x with _=>_ end]=>destruct x end;discriminate Leaf.
Qed.
Import Qc3F Qc3G.
Theorem loop_tail_to_requests input ctxt s0 k high b last e bo arr pl rows n bs cell raw stable rcs nib:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start high ->YA QG.entry_call start high ->YbR start high ->Yl2m start(high+1) ->Yl2l start bo arr pl rows n bs cell raw stable rcs ->reached QG.entry_call start YaO b ->reached YaO b YfC last ->Ya last(strlit "pl")pl ->FLOOKUP(globals last)YaG=Some(ValWord nib) ->FLOOKUP(globals(YcJ start))YaG=Some(ValWord nib) ->w2n nib+64<=w2n cell ->w2n nib+64<=w2n pl ->Y5m start last bo arr pl rows n bs cell ->YvQ start bo arr pl rows n bs cell raw stable rcs last ->Y04 last bo arr ->lreach YfC last Yxr e ->high+1<=clock e ->exists z,reached YaO b Yu6 z/\lreach Yu6 z Yxr e/\ Ysr z bo arr 8/\YnA start z bo arr pl rows n bs cell/\YPb start bo arr pl rows n bs cell raw stable rcs last z.
Proof.
intros D start U0 P0 Seeds Withdraw VecAt Rb Tail Pl Nib Nib0 NibC NibPl Count Loop Apart Way Cut.
pose proof VecAt as(Places&_).
pose proof Places as(b1&_&_&_&_&Sw&Low&SpPl&KeyLo&BoLo).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(U:YB QG.entry_call start(high+1)).
{ intros p st f args bd ls sh Full R Call Entry Time A0;exact(U0 p st f args bd ls sh Full R Call Entry ltac:(lia)A0). }
assert(P:YA QG.entry_call start(high+1)).
{ intros tag st scratch frame R Time X Y;exact(P0 tag st scratch frame R ltac:(lia)X Y). }
pose proof(reached_trans _ _ _ _ _ _ Rb Tail)as At.
pose proof(path_mapped _ _ _ _ M At)as Ml.
rewrite tail_shape in Way,At,Tail.
destruct(past_leaf YHO _ _ _ ltac:(vm_compute;reflexivity)Way)as(s1&E1&W1).
destruct(past_leaf panLang.Skip _ _ _ ltac:(vm_compute;reflexivity)W1)as(s2&E2&W2).
destruct(past_leaf YiM _ _ _ ltac:(vm_compute;reflexivity)W2)as(s3&E3&W3).
destruct(past_leaf panLang.Skip _ _ _ ltac:(vm_compute;reflexivity)W3)as(s4&E4&W4).
destruct(past_leaf YvU _ _ _ ltac:(vm_compute;reflexivity)W4)as(z&E5&W5).
rewrite evaluate_eqn in E2;cbn[evaluate_body]in E2;injection E2 as<-.
rewrite evaluate_eqn in E4;cbn[evaluate_body]in E4;injection E4 as<-.
assert(T1:reached YaO b(Seq panLang.Skip(Seq YiM(Seq panLang.Skip(Seq YvU Yu6))))s1)by(eapply reached_child;[exact Tail|apply seq_right_run;exact E1]).
assert(T2:reached YaO b(Seq YiM(Seq panLang.Skip(Seq YvU Yu6)))s1)by(eapply reached_child;[exact T1|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
assert(T3:reached YaO b(Seq panLang.Skip(Seq YvU Yu6))s3)by(eapply reached_child;[exact T2|apply seq_right_run;exact E3]).
assert(T4:reached YaO b(Seq YvU Yu6)s3)by(eapply reached_child;[exact T3|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
assert(T5:reached YaO b Yu6 z)by(eapply reached_child;[exact T4|apply seq_right_run;exact E5]).
assert(Cz:high+1<=clock z)by(pose proof(Yay _ _ _ _(Yaa _ _ _ _ W5));lia).
pose proof(evaluate_clock _ _ _ _ E5)as C5.
assert(M1:mapped s1)by exact(YI _ _ _ _ E1 Ml).
assert(M3:mapped s3)by exact(YI _ _ _ _ E3 M1).
  pose proof(Yk5s start bo arr pl rows n bs cell BoLo KeyLo last s1 Ml E1 Count)as Count1.
assert(Pl1:Ya s1(strlit "pl")pl)by(unfold Ya in*;exact(eq_trans(YeN(strlit "pl")(YHO,last)eq_refl _ _ E1(or_introl eq_refl))Pl)).
assert(G1:exists v,s1=set_global(strlit "bal_index")v last).
{ change YHO with(Assign Global(strlit "bal_index")(Op asm.Add[Var Local(strlit "ntx");panLang.Const(n2w 1)]):prog 64)in E1.
rewrite evaluate_eqn in E1;cbn[evaluate_body]in E1;destruct(eval last(Op asm.Add[Var Local(strlit "ntx");panLang.Const(n2w 1)]))as[v|]in E1;[|discriminate E1].
destruct(is_valid_value _ _ _ _)in E1;[injection E1 as<-;exists v;reflexivity|discriminate E1]. }
destruct G1 as(v1&G1).
assert(Keys1:forall key,List.In key(YaG::strlit "heap_ptr"::strlit "ws"::Yag true::Yhh) ->FLOOKUP(globals s1)key=FLOOKUP(globals last)key).
{ assert(No:~List.In(strlit "bal_index")(YaG::strlit "heap_ptr"::strlit "ws"::Yag true::Yhh))by(vm_compute;intuition discriminate).
intros key In;rewrite G1;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[subst key;contradiction|reflexivity]. }
pose proof(YjyU _ _ _ _ _ _ _ _ _(proj1 Count))as State0.
assert(Step1:YPb start bo arr pl rows n bs cell raw stable rcs last s1).
{ destruct(Yk5p start bo arr pl rows n bs cell BoLo KeyLo last Count)as(hp&H&Lim&_).
refine(proj2(Yl2w start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo last s1 hp hp Ml H _(conj(N.le_refl _)Lim)(fun A=>A)_ _ _ _ State0 Loop)).
- unfold Yn in*;rewrite(Keys1 _(or_intror(or_introl eq_refl)));exact H.
- rewrite G1;reflexivity.
- rewrite G1;reflexivity.
- intros a _ _ _;rewrite G1;reflexivity.
- intros key In;exact(Keys1 key(or_intror(or_intror In))). }
pose proof(eq_trans(Keys1 _(or_introl eq_refl))Nib)as Nib1.
  assert(At3:reached QG.entry_call start YiM s1)by(eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Rb T2)|apply seq_left_run]).
assert(ArrLo:w2n bs+80<=w2n arr).
{ pose proof(proj1(proj1 State0))as(_& (i2&h2&k2&l2&o2&t2&_&_&_&_&_&_&_&G2&_) &_);lia. }
destruct(Yj9s start s1 bo arr pl rows n bs cell ArrLo(YjyU _ _ _ _ _ _ _ _ _(proj1 Count1)))as(_&Cat48&Cat56).
destruct(Yjzi input ctxt s0 k s1 s3(high+1)bo arr pl rows n bs cell nib D U P At3 E3 ltac:(lia)Pl1 Sw Low Nib1 Nib0 NibC SpPl NibPl KeyLo Cat48 Cat56(proj1 Count1))as(Q3&Z3&_).
assert(Count3:Y5m start s3 bo arr pl rows n bs cell)by exact(conj Q3(eq_trans Z3(proj2 Count1))).
pose proof(Withdraw bo arr pl rows n bs cell raw stable rcs nib s1 s3 VecAt At3 E3 ltac:(lia)Pl1 Nib1 Nib0 NibC NibPl Count1 Count3(proj1 Step1))as Step3.
pose proof(YXK _ _ _ _ _ _ _ _ _ _ _ last s1 s3 Loop Step1 Step3)as Upto3.
pose proof(YjyU _ _ _ _ _ _ _ _ _ Q3)as State3.
  assert(Pos:clock s3<>0)by exact(Ykz _ _ _ _ E5).
pose proof E5 as Run5.
destruct(YbM _ _ _ _ _ Run5 Logic.I)as(vs&pc&ls&rt&v&y&Vals&Look&Body&_&Ez).
assert(Fn:exists ps rt0,FLOOKUP Yi(strlit "process_general_purpose_requests")=Some(ps,(Yg9,rt0)))by(vm_compute;do 2 eexists;reflexivity).
destruct Fn as(ps&rt0&Fn);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M3)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s3))in*.
assert(Path:reached YaO b Yg9 en).
{ eapply reached_child;[eapply reached_child;[exact T4|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;exact(conj Vals(conj Look Pos)). }
destruct(Yl2x start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo s3 en M3 eq_refl State3(proj1 Step3))as(StateE&StepE).
pose proof(YXK _ _ _ _ _ _ _ _ _ _ _ last s3 en Loop Upto3 StepE)as UptoE.
assert(ApartE:Y04 en bo arr).
{ exact(phase_apart start last en bo arr pl rows n bs cell raw stable rcs(conj KeyLo(conj BoLo(conj Loop Apart)))UptoE). }
assert(Cy:high+1<=clock y)by(rewrite Ez in Cz;exact Cz).
destruct(request_vectors_kept input ctxt s0 k high b en y v bo arr pl rows n bs cell raw stable rcs D U0 P0 Seeds VecAt Rb Path Body Cy(proj2 Count3)StateE(proj1 StepE)ApartE)as(CountY&StateY&StepY).
pose proof(YXK _ _ _ _ _ _ _ _ _ _ _ last en y Loop UptoE StepY)as UptoY.
assert(My:mapped y)by exact(YI _ _ _ _ Body M3).
destruct(Yl2x start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo y z My ltac:(rewrite Ez;reflexivity)StateY(proj1 StepY))as(StateZ&StepZ).
exists z;split;[exact T5|split;[exact W5|split;[rewrite Ez;exact(Qc3G.counted_same bo arr y _ 8 eq_refl eq_refl eq_refl eq_refl CountY)|split;[exact StateZ|]]]].
exact(YXK _ _ _ _ _ _ _ _ _ _ _ last y z Loop UptoY StepZ).
Qed.
End Qdny.
Module Qdnz.
Import Q4g Qab.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import Qas QT Qag QQ QJ QG Q2F Q6Q Qae Q3y Qa8 Q4g Qad QAN QTt Q4o Q3z Q3P Qu8 Qms QZQ Q99 QMJ Q0d QN QaT Qc9M QW0 Qau QdB QsN Qcpj Qcpp Qcpc Qcpq Qcq0 Qcpx QrT Q9k QPX Qcq2 QXe QdBg QdBh QdBi QdBs QMg QtQ QZ Qaa.
Import HostMemory.
Import QRR QYa QQX QWW QVZ QAN QXX QMg Qsg QBv QBA.
Import QWd QYs QXF QKb QHB QYQ Q6Q.
Import Q9y.
Import Q64 Q3y Qchs QOc Q99 QcnQ Qcnb Qcis QT2 QXH Q4g.
Import Qfy QZK QCN QMw QWU Qeg QZL QZh QVa QaM Qe8 Qc7 Qdo ProtectedGlobal QaX Qhf QiM Qiq QiI Qb8 Qid Qjg Qjj Qi9 Qgd Qfw Qbb Qms QJE QBR Qln Qh5 QmM Qhl Qgv Qj7 Qh7.
Import Qah.
Import QLe.
Import QYL QZl.
Import QZB.
Import QOZ QZP QfQ QZ5 QUG Qvs Qrg QbY Qac QaJ QeV QeB QdB Qab QdG QeW QdW QaP QT Qag Qan Qme QQ QJ QN QEK Qau Qit QZ Qaa Qas QG QY Qae Qai QaT Qav Qad QDz Qum QPS QXt QnI QZ2 QWI Q18 Qs9 Q2i Qa8.
Import Qc3G.
Import Qcpf Qcpd Qcpe.
Import Qcpi Qcpk QUZ QFr QVi Qcpo Q2F Qciw Qcnc Qciu QMJ QW0 Qcpq Qcpu Qcpw Q1S QQO Qt8 Qcpx Qcpc Qcpp Qcpj QsN Qcmo QQG QzX Qq7 QtQ QTt Q4o QQw Q3z QZQ Qu8 Qc9M Q3P QqU Q73 Qnq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import QZ QT Qag Qav Qan Qaa QK4 QQ Qai QJ Qab QY Qau QG Qae Qa8.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QDz QcXn QYg Qac.
Local Opaque evaluate guestAst.
Import QDz QQ Qad QsN Q0S Qcpb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdB Qq7 QJ Qae Qaa QaJ Qai Qab Qan QQ QG QN QT Qac Qad Qag QeB Qln QuD QfQ Qxa Qb8 Qgd.
Open Scope N_scope.
Import QZ Qiz QwX Qa8 Qau QaT Q2B QBs QGi Q3i.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qah QSs QeL QJ SiteTracker QG QQ QN QT QY Qai Qb7 Qad Qae.
Import QZ Qan QgF Qag Qaa QbY Qac Qdo Qc7 Qgn QaM Qab QdP QXc Qav QGi QaP QZv QZy.
Import QY1 ProtectedGlobal.
Import HostMemory.
Import Qag Q15 Q3u Qau QBs QDo Q3h.
Import Q0m Qas QIq QHR QMK Qkf Q4H Q4j QM8 QNX QbM Qbs Q2h QTy Q4R Q4I Q4T ReceiptHistoryRelocationStep Q3f ReceiptHistoryCoveredDestroy Q3Q QcB Qj5 Q2Z Q0K QE7 QUl Q4u Q4n Q4v QUk Q5g QzH Qwr QzI.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q44 Q5b Q41 Q4O Q3g QEm Q4G Q42 Q1N Q4C QVJ Q4P Qdu QIg.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5u Qp9 QE2.
Import panLang.
Import Q5R Q4Z.
Import panLang.
Import Q3J QFk QyC QQA QTc QhP QcO Qmq Qpf QU4 QlD QJ5 Q3D QYS QSr QZ7 QEA Qt9 QHL QdW QZp Qum Qs9 Qme.
Import alist.
Import QdG QeW.
Import panLang.
Open Scope N_scope.
Import QCd QuD QzI Qwr QzH Qd3F QF0.
Open Scope N_scope.
Import Qt9 Qgd Qfw.
Local Opaque evaluate Yi guestAst.
Import QcrV Qau.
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
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QZ QT Qag Qan Qah QQ QbM Qac Qai QJ QY QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5D QaM QcmF QcmD QaT Qas Qau Qg7 Qad Qkf QccK Qab Q0s Qav.
Import Q8t QcqU QM8 Q9r QMK Qbs Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1A QbnF QcqZ.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqj Qcqk Qcql Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqy Qcqw QcrW Q7h QcmL QaM.
Import Q7h QcrX QcrY Qv8 Qab Qd2b Qd2c Qd2d Qwr QzH QzI QuD QUk QcB QN Q5f QF1 QIg QV6 Qd2i QEX Qd2j Q7J Qd3A Qae Qau QPM Qcsj Q6D Qcs2 QaT Qan Qcry Qcs1 QUi QaJ Qcmm Qcin Qcml Qcmn QnI Qms Qac QC9 QT2 Qaa QfQ Qcmo QQ QM7 Qp9 Qu8 QcnN QcnO QL1 QsN QtQ QXH QMg QZ.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import Qas Qfy QT Qan QKb Qai QJ Qab QqU Qsg QQX QBv QHB QRR QBA QN Qau QG QAN Qae QIS QJk Qav QAF QaX.
Import extra.
Import QYa Qnq Qln QWW QVZ QXX Qa8 QMJ QCN QdB QFr QWd QUZ QYs QXF QaT QYQ QUU QO2 Qtu Qic Qsg Qag QY QIw QTt Q5f Qkf QC9 QtQ QsN Q2F Qcoh Qab QEX.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QIw QF1 Qcsj QUU QC9 Qae Qcs3 Q6D QE2 Qan Qcry Qcs1.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QZ QT Qag Qan Qum Qme Qq7 QQ Qai QJ QN Qau QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import Qs9 Qau Qa8 QZ QaP QaM QY QJ Qab QQ Qac Qad Qxa Qiz QzM.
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
Import SourceSemantics.
Import QZ QaM QQ QbM Qac QJ QN QG Q1f.
Open Scope N_scope.
Import Qic Qtu QU8 QC9 QO2 QnI QqU Qms Qsg QrT QzX QsN QF0 Qah Qu8 Qnq QIw QW2 QL1 Qag Qb8 QfQ Qcrd QH7 QVP Qcrb QDo QAF QgF Qaa Qp9 QM7 QPM Qcro Qcs5 Qcrn QOY Qt9 QdW QSO Qcsi Qcsc QuD QF1 QAm QaJ QY QkT.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QZ QaM Qb8 Qp9 QcO QJ Qab QzM QCd Q9S QEA QV6 Qwr Q74.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QrT Qt9 Qah Qac Qcv8 Qcv9 QAJ QH7 QOY QUU Qic Qtu QfQ QVP QDo Qd2Y QPM Qd2Z Qd3B Qd3A Q7J Qd2X Q45 Q8O Q9g Qd3E QIg QCd QuD Qwr QzH QzI Qd2j QEX QF1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdB Qq7 QJ Qae Qaa QaJ Qai Qab Qan QQ QG QN QT Qac Qad Qag QeB Qln QuD QfQ Qxa Qb8 Qgd.
Open Scope N_scope.
Import QZ Qiz QwX Qa8 Qau QaT Q2B QBs QGi Q3i.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qah QSs QeL QJ SiteTracker QG QQ QN QT QY Qai Qb7 Qad Qae.
Import QZ Qan QgF Qag Qaa QbY Qac Qdo Qc7 Qgn QaM Qab QdP QXc Qav QGi QaP QZv QZy.
Import QY1 ProtectedGlobal.
Import HostMemory.
Import Qag Q15 Q3u Qau QBs QDo Q3h.
Import Q0m Qas QIq QHR QMK Qkf Q4H Q4j QM8 QNX QbM Qbs Q2h QTy Q4R Q4I Q4T ReceiptHistoryRelocationStep Q3f ReceiptHistoryCoveredDestroy Q3Q QcB Qj5 Q2Z Q0K QE7 QUl Q4u Q4n Q4v QUk Q5g QzH Qwr QzI.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q44 Q5b Q41 Q4O Q3g QEm Q4G Q42 Q1N Q4C QVJ Q4P Qdu QIg.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5u Qp9 QE2.
Import panLang.
Import Q5R Q4Z.
Import panLang.
Import Q3J QFk QyC QQA QTc QhP QcO Qmq Qpf QU4 QlD QJ5 Q3D QYS QSr QZ7 QEA Qt9 QHL QdW QZp Qum Qs9 Qme.
Import alist.
Import QdG QeW.
Import panLang.
Open Scope N_scope.
Import QCd QuD QzI Qwr QzH Qd3F QF0.
Open Scope N_scope.
Import Qt9 Qgd Qfw Qd3G Qd3U QUJ Qic QrT QPX QXe QK4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3V QCd QuD QZp Qd3G Q9z QSY Qic QOY QUT QdG QSO QcHy Q6P Qt9 Qtu QrT QdW QeW Qac QQ.
Import Qfy QZK QCN QMw QWU Qeg QZL QZh QVa QaM Qe8 Qc7 Qdo ProtectedGlobal QaX Qhf QiM Qiq QiI Qb8 Qid Qjg Qjj Qi9 Qgd Qfw Qbb Qnq Qms QJE QBR Qln Qh5 QmM Qhl Qgv Qj7 Qh7 QQO.
Import Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qag QG QQ QY.
Import SourceSemantics.
Import Qac Qah.
Import lemmas.
Import QZ Qan QeB.
Import alignment.
Import extra.
Import option.
Import Qas Qt8.
Import asm.
Import list.
Import alist.
Import ffi.
Import QLe.
Import QYL QZl.
Import QZB.
Import QPS QOZ QZP QfQ QZ5 QUG Qvs Qrg QbY Qac QaJ QeV QeB QdB Qab QdG QeW QdW QaP QT Qag Qan Qme QQ QJ QN QEK Qau Qit QZ Qaa Qas QG QY Qa8 Qae Qai QaT Qav Qad Qs9 QDz Qq7 Qum.
Import HostMemory.
Import Qt8 QPS QXt QnI QZ2 QVi QQO QFr QWI Q1S Q18 QzX Qs9 Q2i Qa8 Qq7 QQG Qcq9 QG QJ QN QT QQ Qac QY Qah Qai QaJ QdG QbY Qrg Qme Qvs QCt QZ Qae Qad QeV Qav QwX Qiz Qcq5 Qcq6.
Import QPX QCt Qvs Qrg QrT Q0S Qcq2.
Open Scope N_scope.
Local Opaque Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdB Qq7 QJ Qae Qaa QaJ Qai Qab Qan QQ QG QN QT Qac Qad Qag QeB Qln QuD QfQ Qxa Qb8 Qgd.
Open Scope N_scope.
Import QZ Qiz QwX Qa8 Qau QaT Q2B QBs QGi Q3i.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qah QSs QeL QJ SiteTracker QG QQ QN QT QY Qai Qb7 Qad Qae.
Import QZ Qan QgF Qag Qaa QbY Qac Qdo Qc7 Qgn QaM Qab QdP QXc Qav QGi QaP QZv QZy.
Import QY1 ProtectedGlobal.
Import HostMemory.
Import Qag Q15 Q3u Qau QBs QDo Q3h.
Import Q0m Qas QIq QHR QMK Qkf Q4H Q4j QM8 QNX QbM Qbs Q2h QTy Q4R Q4I Q4T ReceiptHistoryRelocationStep Q3f ReceiptHistoryCoveredDestroy Q3Q QcB Qj5 Q2Z Q0K QE7 QUl Q4u Q4n Q4v QUk Q5g QzH Qwr QzI.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q44 Q5b Q41 Q4O Q3g QEm Q4G Q42 Q1N Q4C QVJ Q4P Qdu QIg.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5u Qp9 QE2.
Import panLang.
Import Q5R Q4Z.
Import panLang.
Import Q3J QFk QyC QQA QTc QhP QcO Qmq Qpf QU4 QlD QJ5 Q3D QYS QSr QZ7 QEA Qt9 QHL QdW QZp Qum Qs9 Qme.
Import alist.
Import QdG QeW.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3B Qd2i QuD QzI QkT Qd2Z Q9g Qd3Y QCd QEX Qic Qtu QSY QF1 QcO.
Import Qd3d Q7J Qd3a Qd3Z Qd3X Qd3W Qd3V Q45 Q8O Qd3E Qd3G Qwr QzH Qd3F Q9k QcvI.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdBu QdBq QdER QdEZ Qd3e QdEQ.
Import Qd39 Qd3E QzH QSr QZ7 QzI Qd3W QdBi QdBr QdBv QdBw QdBx Qc3D Qcq2.
Import QN QT QJ QaM Qe8 Qag Qdo ProtectedGlobal Qav.
Import QQ QY Qad Qah QaT QG Qaa Qac QaX QeV QdW QeW Qab QdG QaJ Qai QaYi Qme.
Import QaYk Qrg.
Import Qc3Q.
Import Qc3S Qc3O QaZQ Qid QaY3 Qae QeB Qc3P.
Import Qc3A Qc37 Qc3C Qc3B Qc3G Qc3U Qan QZ QkC Qc7 Qc3T.
Import QqP QK4 QwX Qc3b Qic QcvI QXe Qcq4 QPX Qcq3 QcO QdEJ QdEI QUJ QgF QdEK QdEL QdFs Qcpx QzX Qq7 Qb8.
Import QdB QEU Qc3E Qc3V QWI QcXv Qms QQG QrT QsN Q0S QtQ Qcq1.
Import QdBt Qcq0 Qcpc QdSW QdSX QdSY QdSZ QdSa QdSb Qdny.
Local Opaque evaluate Yi guestAst.
Import QdEQ QdER SiteTracker Qag3 QbY Qrg.
Import QSs Qg6 Qs2 Qpg QdP Qb7.
Import QdSd QdSe Qav Qdo Qe8 Qc7.
  Definition bloom_binding(p:prog 64):=match p with DecCall k _ _ _ _=>bool_decide(k=strlit "bloom")|_=>false end.
Example bloom_binding_writers:forallb(YaF bloom_binding Qc7.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example tail_floor:YD7 YfC=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YlaK input ctxt s0 k high b last e:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start high ->YA QG.entry_call start high ->YbR start high ->Yl2m start(high+1) ->Yg7 start -> (forall b,reached QG.entry_call start YaO b ->YlE YaO b(Yjf start)Y58) -> (forall entry,reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry ->YdQ9 start entry) ->Yl39 start ->Yl38 start(high+1) ->reached QG.entry_call start YaO b ->reached YaO b YfC last ->lreach YfC last Yxr e ->high+1<=clock e ->exists bo idx he,reached QG.entry_call start Yxr e/\Yn e he/\w2n he<=w2n Yy/\ FLOOKUP(globals e)(strlit "bo")=Some(ValWord bo) /\ w2n bo+88<=w2n he/\ w2n idx<=8/\ Yl e bo 64=panSem.Word idx/\ w2n YG<=w2n bo/\ Y0L start(bo+n2w 64)%w.
Proof.
intros D start U P Seeds Withdraw Pairs Calls Inputs List Exit Rb Tail Way Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Rb Tail)as At.
pose proof(path_mapped _ _ _ _ M At)as Ml.
assert(Cl:clock e<=clock last)by exact(Yay _ _ _ _(Yaa _ _ _ _ Way)).
destruct(Exit b last Rb Tail ltac:(lia))as(bo&arr&pl&rows&n&bs&c&raw&stable&rcs&nib&data&m&cap&VecAt&Pl&Nib&Nib0&NibC&NibPl&Count&Loop&Apart&Rows).
destruct(loop_tail_to_requests input ctxt s0 k high b last e bo arr pl rows n bs c raw stable rcs nib D U P Seeds Withdraw VecAt Rb Tail Pl Nib Nib0 NibC NibPl Count Loop Apart Way Cut)as(z&Rz&Wz&Small&Req&Step).
pose proof Step as(Lz&Kz).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Rb Rz))as Mz.
pose proof Rows as(hl&Hl&Raw&RawLo& ((V0&V8&V16) &Pos&Fit&Room&Lim) &Each).
assert(Hz:exists hz,Yn z hz).
{ destruct(Yl2s _ _ _ _ _ _ _ _ _ _ _ z Lz)as(? & ? & ? & ? & ? & ? &h&Hh&_);exists h;exact Hh. }
destruct Hz as(hz&Hz).
destruct(Yl3K input ctxt s0 k b z e bo arr pl rows n bs c raw stable rcs hz D Pairs Calls Inputs List(proj1 VecAt)Rb Rz Hz Lz Wz)as(Ae& (he&He&Hze&Le) &Rec&Area).
assert(Floor:exists h,FLOOKUP(globals e)(strlit "heap_ptr")=Some(ValWord h) /\w2n hl<=w2n h<=w2n Yy).
{ refine(YpP bloom_binding YfC last e Yxr(w2n hl)bloom_binding_writers(proj1 Ml)tail_floor _(Yaa _ _ _ _ Way)_).
- exists hl;split;[exact Hl|lia].
- vm_compute;reflexivity. }
destruct Floor as(h1&H1&Lo&_);unfold Yn in He;rewrite He in H1;injection H1 as<-.
assert(BoL:FLOOKUP(globals last)(strlit "bo")=Some(ValWord bo) /\w2n bo+88<=w2n arr).
{ destruct Loop as((rd&rn&rc&sd&sn&sc&_&_&_&top&_& (_& (_& (idx&hj&kj&lj&bj&tj&_&_&_&_&_&_&_&Gj& (B&_) &_) &_) &_) &_) &_);exact(conj B Gj). }
destruct BoL as(BoL&BoArr).
destruct Small as(idx&Bound&hp&buf&bs1&tab&PhRay&_&_&FitBo& (_&_& (ptr&Hptr&Lptr&_) &Fields) &_).
unfold Yn in Hz;rewrite Hz in Hptr;injection Hptr as<-.
destruct(Fields 64 idx(or_intror(or_introl eq_refl)))as(_&_&Cell).
exists bo,idx,he;split;[exact Ae|split;[exact He|split;[exact Le|split]]].
{ rewrite(proj2(Yai _ _(proj1 block_output_name_checked)YfC last Yxr e(proj1 Ml)ltac:(vm_compute;reflexivity)(Yaa _ _ _ _ Way)));exact BoL. }
split;[lia|split;[exact Bound|]].
split.
{ unfold Yl in*;rewrite Rec;[exact Cell| |];rewrite Yo by(pose proof(w2n_lt arr);lia);lia. }
destruct(proj1 VecAt)as(b1&_&_&_&_&Sw&Low&_&_&BoLo).
assert(KeyNow:FLOOKUP(globals z)(strlit "bs")=Some(ValWord bs)).
{ destruct Lz as((rd&rn&rc&sd&sn&sc&_&_&_&top&_& (_&Cat&_) &_) &_);exact(proj1(proj1 Cat)). }
split;[lia|].
refine(Yl3J input ctxt s0 k z bs _ D(reached_trans _ _ _ _ _ _ Rb Rz)KeyNow _).
rewrite Yo by(pose proof(w2n_lt arr);lia);lia.
Qed.
End Qdnz.
Module Qdo0.
Import Q4g Qab.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import Qas QT QQ QJ QG Q2F Q6Q Qae Q3y Qa8 Q4g Qad QAN QTt Q4o Q3z Q3P Qu8 Qms QZQ Q99 QMJ Q0d QN QaT Qc9M QW0 Qau QdB QsN Qcpj Qcpp Qcpc Qcpq Qcq0 Qcpx QrT Q9k QPX Qcq2 QXe QdBg QdBh QdBi QdBs QMg QtQ.
Import HostMemory.
Import QRR QYa QQX QWW QVZ QAN QXX QMg Qsg QBv QBA.
Import QWd QYs QXF QKb QHB QYQ Q6Q.
Import Q9y.
Import Q64 Q3y Qchs QOc Q99 QcnQ Qcnb Qcis QT2 QXH Q4g.
Import Qfy QZK QCN QMw QWU Qeg QZL QZh QVa QaM Qc7 ProtectedGlobal QaX Qax Qhf QiG QiM Qiq QiI Qb8 Qid Qjg Qjj Qi9 Qgd Qfw Qbb Qms QJE QBR Qln Qh5 QmM Qhl Qgv Qj7 Qh7.
Import Qah Qaw.
Import QLe.
Import QYL QZl.
Import QZB.
Import QOZ QZP QfQ QZ5 QUG Qvs Qrg QbY Qac QeV QeB QdB Qab QdG QeW QdW QaP QT QU Qan Qme QQ QJ QN QEK Qau Qit Qas QG QY Qae QaT Qad QDz Qum QPS QXt QnI QZ2 QWI Q18 Qs9 Q2i Qa8.
Import Qc3G.
Import Qcpf Qcpd Qcpe.
Import Qcpi Qcpk QUZ QFr QVi Qcpo Q2F Qciw Qcnc Qciu QMJ QW0 Qcpq Qcpu Qcpw Q1S QQO Qt8 Qcpx Qcpc Qcpp Qcpj QsN Qcmo QQG QzX Qq7 QtQ QTt Q4o QQw Q3z QZQ Qu8 Qc9M Q3P QqU Q73 Qnq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import QT QU Qan QK4 QQ QJ Qab QY Qau QG Qae Qa8.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QDz QcXn QYg Qac.
Local Opaque evaluate guestAst.
Import QDz QQ Qad QsN Q0S Qcpb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdB Qq7 QJ Qae Qaw Qab Qan QQ QG QN QT Qac Qad QeB Qln QuD QfQ Qxa Qb8 Qgd.
Open Scope N_scope.
Import Qiz QwX Qa8 Qau QaT Q2B QBs QGi Q3i.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qah QSs QeL QJ SiteTracker QU QG QQ QN QT QY Qaw Qb7 Qad Qae Qax.
Import Qan QbY Qac Qc7 Qgn QaM Qab QXc QGi QaP QZv QZy.
Import QY1 ProtectedGlobal.
Import HostMemory.
Import Q15 Q3u Qau QBs QDo Q3h.
Import Q0m Qas QIq QHR QMK Qkf QlS Q4H Q4j QM8 QNX QbM Qbs Q2h QTy Qdc QnN Q4R Q4I Q4T ReceiptHistoryRelocationStep Q3f ReceiptHistoryCoveredDestroy Q3Q QcB Qj5 QgL Q2Z Q0K QE7 QUl Q4u Q4n Q4v QUk Q5g QzH Qwr QzI.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q44 Q5b Q41 Q4O Q3g QEm Q4G Q42 Q1N Q4C QVJ Q4P Qdu QIg.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5u Qp9 QE2.
Import panLang.
Import Q5R Q4Z.
Import panLang.
Import Q3J QFk QyC QQA QTc QhP QcO Qmq Qpf QU4 QlD QJ5 Q3D QYS QSr QZ7 QEA Qt9 QHL QdW QZp Qum Qs9 Qme.
Import alist.
Import QdG QeW.
Import panLang.
Open Scope N_scope.
Import QCd QuD QzI Qwr QzH Qd3F QF0.
Open Scope N_scope.
Import Qt9 Qgd Qfw.
Local Opaque evaluate Yi guestAst.
Import QcrV Qau.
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
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QT QU Qan Qah QQ QbM Qac QJ QnN QY QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5D QaM QcmF QcmD QaT QlS Qas Qau Qg7 Qad QnN Qkf QccK Qab Q0s.
Import Q8t QcqU QM8 Q9r QMK Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1A QbnF QcqZ QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqj Qcqk Qcql Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqy Qcqw QcrW Q7h QcmL QaM.
Import Q7h QcrX QcrY Qv8 Qab Qd2b Qd2c Qaw Qd2d Qwr QzH QzI QuD QUk QcB QN Q5f QF1 QIg QV6 Qd2i QEX Qd2j Q7J Qd3A Qae Qau QPM Qcsj Q6D Qcs2 QaT Qan Qcry Qcs1 QUi Qcmm Qcin Qcml Qcmn QnI Qms Qac QC9 QT2 QfQ Qcmo QQ QM7 Qp9 Qu8 QcnN QcnO QL1 QsN QtQ QXH QMg.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import Qas Qfy QT QU Qan QKb QJ Qab QqU Qsg QQX QBv QHB QRR QBA QN Qau QG QAN Qae QIS QJk QAF QaX.
Import extra.
Import QYa Qnq Qln QWW QVZ QXX Qa8 QMJ QCN QdB QFr QWd QUZ QYs QXF QaT QYQ QUU QO2 Qtu Qic Qsg QY QIw QTt Q5f Qkf QC9 QtQ QsN Q2F Qcoh Qab QEX.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QIw QF1 Qcsj QUU QC9 Qae Qcs3 Q6D QE2 Qan Qcry Qcs1.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT QU Qan Qum Qme Qq7 QQ QJ QN Qau QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import Qs9 Qau Qa8 QaP QaM QY QJ Qab QQ Qac Qad Qxa Qiz QzM.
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
Import SourceSemantics.
Import QaM QQ QbM Qac QJ QN QG Q1f.
Open Scope N_scope.
Import Qic Qtu QU8 QC9 QO2 QnI QqU Qms Qsg QrT QzX QsN QF0 Qaw Qah Qu8 Qnq QIw QW2 QL1 Qb8 QfQ Qcrd QH7 QVP Qcrb QDo QAF Qp9 QM7 QPM Qcro Qcs5 Qcrn QOY Qt9 QdW QSO Qcsi Qcsc QuD QF1 QAm QY QkT.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN QQ QaM Qb8 Qp9 QcO QJ Qab QzM QCd Q9S QEA QV6 Qwr Q74.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QrT Qt9 Qaw Qah Qac Qcv8 Qcv9 QAJ QH7 QOY QUU Qic Qtu QfQ QVP QDo Qd2Y QPM Qd2Z Qd3B Qd3A Q7J Qd2X Q45 Q8O Q9g Qd3E QIg QCd QuD Qwr QzH QzI Qd2j QEX QF1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdB Qq7 QJ Qae Qaw Qab Qan QQ QG QN QT Qac Qad QeB Qln QuD QfQ Qxa Qb8 Qgd.
Open Scope N_scope.
Import Qiz QwX Qa8 Qau QaT Q2B QBs QGi Q3i.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qah QSs QeL QJ SiteTracker QU QG QQ QN QT QY Qaw Qb7 Qad Qae Qax.
Import Qan QbY Qac Qc7 Qgn QaM Qab QXc QGi QaP QZv QZy.
Import QY1 ProtectedGlobal.
Import HostMemory.
Import Q15 Q3u Qau QBs QDo Q3h.
Import Q0m Qas QIq QHR QMK Qkf QlS Q4H Q4j QM8 QNX QbM Qbs Q2h QTy Qdc QnN Q4R Q4I Q4T ReceiptHistoryRelocationStep Q3f ReceiptHistoryCoveredDestroy Q3Q QcB Qj5 QgL Q2Z Q0K QE7 QUl Q4u Q4n Q4v QUk Q5g QzH Qwr QzI.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q44 Q5b Q41 Q4O Q3g QEm Q4G Q42 Q1N Q4C QVJ Q4P Qdu QIg.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5u Qp9 QE2.
Import panLang.
Import Q5R Q4Z.
Import panLang.
Import Q3J QFk QyC QQA QTc QhP QcO Qmq Qpf QU4 QlD QJ5 Q3D QYS QSr QZ7 QEA Qt9 QHL QdW QZp Qum Qs9 Qme.
Import alist.
Import QdG QeW.
Import panLang.
Open Scope N_scope.
Import QCd QuD QzI Qwr QzH Qd3F QF0.
Open Scope N_scope.
Import Qt9 Qgd Qfw Qd3G Qd3U QUJ Qic QrT QPX QXe QK4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3V QCd QuD QZp Qd3G Q9z QSY Qic QOY QUT QdG QSO QcHy Q6P Qt9 Qtu QrT QdW QeW Qac QQ.
Import Qfy QZK QCN QMw QWU Qeg QZL QZh QVa QaM Qc7 ProtectedGlobal QaX Qax Qhf QiG QiM Qiq QiI Qb8 Qid Qjg Qjj Qi9 Qgd Qfw Qbb Qnq Qms QJE QBR Qln Qh5 QmM Qhl Qgv Qj7 Qh7 QQO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QU QG QQ QY.
Import SourceSemantics.
Import Qac Qah.
Import lemmas.
Import Qaw Qan QeB.
Import alignment.
Import extra.
Import option.
Import Qas Qt8.
Import asm.
Import list.
Import alist.
Import ffi.
Import QLe.
Import QYL QZl.
Import QZB.
Import QPS QOZ QZP QfQ QZ5 QUG Qvs Qrg QbY Qac QeV QeB QdB Qab QdG QeW QdW QaP QT QU Qan Qme QQ QJ QN QEK Qau Qit Qas QG QY Qa8 Qae QaT Qad Qs9 QDz Qq7 Qum.
Import HostMemory.
Import Qt8 QPS QXt QnI QZ2 QVi QQO QFr QWI Q1S Q18 QzX Qs9 Q2i Qa8 Qq7 QQG Qcq9 QG QJ QN QT QU QQ Qac QY Qaw Qah QdG QbY Qrg Qme Qvs QCt Qae Qad QeV QwX Qiz Qcq5 Qcq6.
Import QPX QCt Qvs Qrg QrT Q0S Qcq2.
Open Scope N_scope.
Local Opaque Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdB Qq7 QJ Qae Qaw Qab Qan QQ QG QN QT Qac Qad QeB Qln QuD QfQ Qxa Qb8 Qgd.
Open Scope N_scope.
Import Qiz QwX Qa8 Qau QaT Q2B QBs QGi Q3i.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qah QSs QeL QJ SiteTracker QU QG QQ QN QT QY Qaw Qb7 Qad Qae Qax.
Import Qan QbY Qac Qc7 Qgn QaM Qab QXc QGi QaP QZv QZy.
Import QY1 ProtectedGlobal.
Import HostMemory.
Import Q15 Q3u Qau QBs QDo Q3h.
Import Q0m Qas QIq QHR QMK Qkf QlS Q4H Q4j QM8 QNX QbM Qbs Q2h QTy Qdc QnN Q4R Q4I Q4T ReceiptHistoryRelocationStep Q3f ReceiptHistoryCoveredDestroy Q3Q QcB Qj5 QgL Q2Z Q0K QE7 QUl Q4u Q4n Q4v QUk Q5g QzH Qwr QzI.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q44 Q5b Q41 Q4O Q3g QEm Q4G Q42 Q1N Q4C QVJ Q4P Qdu QIg.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5u Qp9 QE2.
Import panLang.
Import Q5R Q4Z.
Import panLang.
Import Q3J QFk QyC QQA QTc QhP QcO Qmq Qpf QU4 QlD QJ5 Q3D QYS QSr QZ7 QEA Qt9 QHL QdW QZp Qum Qs9 Qme.
Import alist.
Import QdG QeW.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3B Qd2i QuD QzI QkT Qd2Z Q9g Qd3Y QCd QEX Qic Qtu QSY QF1 QcO.
Import Qd3d Q7J Qd3a Qd3Z Qd3X Qd3W Qd3V Q45 Q8O Qd3E Qd3G Qwr QzH Qd3F Q9k QcvI.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdBu QdBq QdER QdEZ Qd3e QdEQ.
Import Qd39 Qd3E QzH QSr QZ7 QzI Qd3W QdBi QdBr QdBv QdBw QdBx Qc3D Qcq2.
Import QN QT QJ QaM ProtectedGlobal.
Import QQ QY Qad Qah QaT QG Qaw QU Qax Qac QaX QeV QdW QeW Qab QdG QaYi Qme.
Import QaYk Qrg.
Import Qc3Q.
Import Qc3S Qc3O QaZQ Qid QaY3 Qae QeB Qc3P.
Import Qc3A Qc37 Qc3C Qc3B Qc3G Qc3U Qan QkC Qc7 Qc3T.
Import QqP QK4 QwX Qc3b Qic QcvI QXe Qcq4 QPX Qcq3 QcO QdEJ QdEI QUJ QdEK QdEL QdFs Qcpx QzX Qq7 Qb8.
Import QdB QEU Qc3E Qc3V QWI QcXv Qms QQG QrT QsN Q0S QtQ Qcq1.
Import QdBt Qcq0 Qcpc QdSW QdSX QdSY QdSZ QdSa QdSb QdSc.
Local Opaque evaluate Yi guestAst.
Import Qax.
Import QdEQ QdER SiteTracker Qag3 QbY Qrg.
Import QagD QSs Qs2 Qb7.
Import QdSd QdSe Qc7.
Import Parameters.
Import QdSf Qdnp QagQ QagD QdSe QcM.
Lemma YlaL key size q(s e:S)hp:w2n(n2w size:word 64)=size ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->lreach(YdRx key size q)s Y9z e ->exists u,lreach(YdRx key size q)s q u/\lreach q u Y9z e/\mapped u/\Ya u(strlit key)hp/\ memory u=memory s/\Yn u(Yab hp(n2w size)) /\ w2n hp+size<=w2n(Yab hp(n2w size)) /\w2n(Yab hp(n2w size))<=w2n Yy.
Proof.
intros Off M Hp Cap Path;pose proof(proj1 M)as C.
destruct(Qkm.Ygc _ _ _ _ _ _ _ _ Path)as[(Bad&_)|(body&ls&rt&val&z&Entry&Run&Shape&Srt&Rest)];[discriminate Bad|].
assert(A:extra.OPT_MMAP(eval s)[Const(n2w size)]=Some[ValWord(n2w size)])by reflexivity.
destruct(Yoy s _ _ _ _ _ _ _ _ _ C Yez Entry A)as(-> & ->).
pose proof(YI _ _ _ _ Run M)as Mz.
lazymatch type of Run with evaluate(_,?en)=_=>destruct(YdX en z _ val C eq_refl Run)as(ptr&P&Space&Limit& -> &Mem&G)end.
change(Yn s ptr)in P;unfold Yn in Hp,P;rewrite Hp in P;injection P as<-.
lazymatch type of Rest with lreach _ ?next _ _=>exists next end.
split;[eapply lrs;[apply lr0|eapply l_cont;[exact Entry|exact Run|exact Shape|exact Srt]]|].
split;[exact Rest|split;[exact Mz|split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit key=strlit key));congruence|split;[exact Mem|split;[|split;[specialize(Space Cap);rewrite Off in Space;exact Space|exact Limit]]]]]].
unfold Yn;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
Definition YlaM:=match Qag3.withdrawal_root_allocation with DecCall _ _ _ _(Seq _(DecCall _ _ _ _(Seq _ q)))=>q|_=>panLang.Skip end.
Definition wa:exp 64:=Var Global(strlit "wd_rlp_slices").
Definition wb:exp 64:=panLang.Load One(Op asm.Add[loc "pl";Const(n2w 56)]).
Definition trie:=YdRy[wa;wb;loc "wroot"].
Lemma YlaN:Qag3.withdrawal_root_allocation=YdRx "wroot" 32(Seq trie(YdRx "rqh" 32(Seq Y9z YlaM))).
Proof. vm_compute;reflexivity. Qed.
Definition seek:=Qkm.hasc(strlit "compute_requests_hash").
Lemma YlaO a b(s e:S):seek a=false ->lreach(Seq a b)s Y9z e ->exists w,evaluate(a,s)=(None,w) /\ lreach b w Y9z e.
Proof.
intros Off Path;destruct(QeL.lreach_seq _ _ _ _ _ Path)as[(Eq&_)|[L|X]];[discriminate Eq| |exact X].
exfalso;unfold seek in Off;rewrite(Qkm.YeOE(strlit "compute_requests_hash")_ _ _ _ L ltac:(vm_compute;reflexivity))in Off;discriminate.
Qed.
Lemma YlaP(s e:S):lreach(Seq Y9z YlaM)s Y9z e ->e=s.
Proof.
intro Path;destruct(QeL.lreach_seq _ _ _ _ _ Path)as[(Eq&_)|[L|(w&_&R)]];[discriminate Eq| |].
- destruct(lreach_first _ _ _ _ L)as[(_&A)|(q&t&Edge&_)];[congruence|inversion Edge].
- pose proof(Qkm.YeOE(strlit "compute_requests_hash")_ _ _ _ R ltac:(vm_compute;reflexivity))as Bad;vm_compute in Bad;discriminate.
Qed.
Lemma YlaQ:floor_ok Yv5=true.
Proof. vm_compute;reflexivity. Qed.
Import QagQ QagD QdSe QcM QdSf Qdnp.
Theorem YlaR input ctxt s0 k(s e:S)hp a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start -> (forall entry,reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry ->YdQ9 start entry) ->reached QG.entry_call start Yxr s ->lreach Yxr s Y9z e ->Yn s hp ->w2n hp<=w2n Yy ->w2n YG<=w2n a ->w2n a+8<=w2n hp ->Y0L start a ->memory e a=memory s a.
Proof.
intros D start Pairs Inputs At Path H Cap Low High Key.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yac _ _ _ D)as Base.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct final_execution_builder_shapes as(_&_&Shape).
rewrite Shape in At,Path.
destruct(YlaL "bloom" 256 _ s e hp eq_refl Ms H Cap Path)as(u&U&Wu&Mu&Out&Mem&Hu&Du&Lu).
destruct(YlaO Yv5 _ _ _ eq_refl Wu)as(z&Bloom&Wz).
pose proof(reached_trans _ _ _ _ _ _ At(Yaa _ _ _ _ U))as Au.
assert(B:reached QG.entry_call start Yv5 u)by(eapply reached_child;[exact Au|apply seq_left_run]).
set(F:=Yl3I(fun x=>x=a)(memory s)).
assert(Phys:w2n Yy<=heapEnd)by(vm_compute;discriminate||reflexivity).
assert(HeldZ:holds F(memory z)).
{ refine(YdSs start u z(panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]))hp(Yab hp(n2w 256))F M Base B Out Hu Lu ltac:(lia)_ _ Bloom).
- intros x Cx;change(x=a)in Cx;subst x;lia.
- rewrite Mem;intros x _;reflexivity. }
assert(Az:reached QG.entry_call start Qag3.withdrawal_root_allocation z)by(eapply reached_child;[exact Au|apply seq_right_run;exact Bloom]).
pose proof(YI _ _ _ _ Bloom Mu)as Mz.
assert(HU:has_heap u)by(exists 0,(Yab hp(n2w 256));split;[exact Hu|lia]).
destruct(YeB Yv5 u z None YlaQ Mu HU Bloom eq_refl)as(R&l&hz&Hz&_&Lz).
rewrite(YvV u _ Hu Lu),(YvV z _ Hz Lz)in R.
rewrite YlaN in Az,Wz.
destruct(YlaL "wroot" 32 _ z e hz eq_refl Mz Hz Lz Wz)as(w&Pw&Ww&Mw&Ow&Memw&Hw&Dw&Lw).
destruct(YlaO trie _ _ _ eq_refl Ww)as(t&Build&Wt).
pose proof(reached_trans _ _ _ _ _ _ Az(Yaa _ _ _ _ Pw))as Aw.
assert(Ac:reached QG.entry_call start trie w)by(eapply reached_child;[exact Aw|apply seq_left_run]).
destruct(YdSJ input ctxt s0 k w t wa wb(strlit "wroot")hz(Yab hz(n2w 32))F D Pairs Ac)as(Ht&Pt).
- intros ls Enter;apply Inputs;eapply reached_child;[exact Ac|apply called_run with(rt:=One);exact Enter].
- exact Ow.
- exact Hw.
- pose proof(w2n_lt(Yab hz(n2w 32)));lia.
- intros x Cx;change(x=a)in Cx;subst x;split;[exact Low|split;[lia|split;[exact Key|left;lia]]].
- rewrite Memw;exact HeldZ.
- exact Build.
- destruct(YlaL "rqh" 32 _ t e(Yab hz(n2w 32))eq_refl(YI _ _ _ _ Build Mw)Pt Lw Wt)as(y&_&Wy&_&_&Memy&_).
rewrite(YlaP _ _ Wy),Memy;exact(Ht a eq_refl).
Qed.
End Qdo0.
Module Qdo1.
Import Q4g Qab.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import Qas QT Qag QQ QJ QG Q2F Q6Q Q3y Qa8 Q4g QAN QTt Q4o Q3z Q3P Qu8 Qms QZQ Q99 QMJ Q0d QN QaT Qc9M QW0 Qau QdB QsN Qcpj Qcpp Qcpc Qcpq Qcq0 Qcpx QrT Q9k QPX Qcq2 QXe QdBg QdBh QdBi QdBs QMg QtQ QZ Qaa.
Import HostMemory.
Import QRR QYa QQX QWW QVZ QAN QXX QMg Qsg QBv QBA.
Import QWd QYs QXF QKb QHB QYQ Q6Q.
Import Q9y.
Import Q64 Q3y Qchs QOc Q99 QcnQ Qcnb Qcis QT2 QXH Q4g.
Import Qfy QZK QCN QMw QWU Qeg QZL QZh QVa QaM Qc7 ProtectedGlobal QaX Qhf QiM Qiq QiI Qb8 Qid Qjg Qjj Qi9 Qgd Qfw Qbb Qms QJE QBR Qln Qh5 QmM Qhl Qgv Qj7 Qh7.
Import Qah Qaw.
Import QLe.
Import QYL QZl.
Import QZB.
Import QOZ QZP QfQ QZ5 QUG Qvs Qrg QbY Qac QaJ QeV QeB QdB Qab QdG QeW QdW QaP QT Qag Qme QQ QJ QN QEK Qau Qit QZ Qaa Qas QG QaT QDz Qum QPS QXt QnI QZ2 QWI Q18 Qs9 Q2i Qa8.
Import Qc3G.
Import Qcpf Qcpd Qcpe.
Import Qcpi Qcpk QUZ QFr QVi Qcpo Q2F Qciw Qcnc Qciu QMJ QW0 Qcpq Qcpu Qcpw Q1S QQO Qt8 Qcpx Qcpc Qcpp Qcpj QsN Qcmo QQG QzX Qq7 QtQ QTt Q4o QQw Q3z QZQ Qu8 Qc9M Q3P QqU Q73 Qnq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import QZ QT Qag Qaa QK4 QQ QJ Qab Qau QG Qa8.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QDz QcXn QYg Qac.
Local Opaque evaluate guestAst.
Import QDz QQ QsN Q0S Qcpb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdB Qq7 QJ Qaa Qaw QaJ Qab QQ QG QN QT Qac Qag QeB Qln QuD QfQ Qxa Qb8 Qgd.
Open Scope N_scope.
Import QZ Qiz QwX Qa8 Qau QaT Q2B QBs QGi Q3i.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qah QeL QJ SiteTracker QG QQ QN QT Qaw QcE Qb7.
Import QZ QgF Qag Qaa QbY Qac Qc7 Qgn QaM Qab QXc QGi QaP QZv QZy.
Import QY1 ProtectedGlobal.
Import HostMemory.
Import Qag Q15 Q3u Qau QBs QDo Q3h.
Import Q0m Qas QIq QHR QMK Qkf QlS Q4H Q4j QM8 QNX QbM Qbs Q2h QTy Q4R Q4I Q4T ReceiptHistoryRelocationStep Q3f ReceiptHistoryCoveredDestroy Q3Q QcB Qj5 QgL Q2Z Q0K QE7 QUl Q4u Q4n Q4v QUk Q5g QzH Qwr QzI.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q44 Q5b Q41 Q4O Q3g QEm Q4G Q42 Q1N Q4C QVJ Q4P Qdu QIg.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5u Qp9 QE2.
Import panLang.
Import Q5R Q4Z.
Import panLang.
Import QbS Q3J QFk QyC QQA QTc QhP QcO Qmq Qpf QU4 QlD QJ5 Q3D QYS QSr QZ7 QEA Qt9 QHL QdW QZp Qum Qs9 Qme.
Import alist.
Import QdG QeW.
Import panLang.
Open Scope N_scope.
Import QCd QuD QzI Qwr QzH Qd3F QF0.
Open Scope N_scope.
Import Qt9 Qgd Qfw.
Local Opaque evaluate Yi guestAst.
Import QcrV Qau.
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
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QZ QT Qag Qah QQ QbM Qac QJ QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5D QaM QcmF QcmD QaT QlS Qas Qau Qg7 Qkf QccK Qab Q0s.
Import Q8t QcqU QM8 Q9r QMK Qbs Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1A QbnF QcqZ.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqj Qcqk Qcql Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqy Qcqw QcrW Q7h QcmL QaM.
Import Q7h QcrX QcrY Qv8 Qab Qd2b Qd2c Qaw Qd2d Qwr QzH QzI QuD QUk QcB QN Q5f QF1 QIg QV6 Qd2i QEX Qd2j Q7J Qd3A Qau QPM Qcsj Q6D Qcs2 QaT Qcry Qcs1 QUi QaJ Qcmm Qcin Qcml Qcmn QnI Qms Qac QC9 QT2 Qaa QfQ Qcmo QQ QM7 Qp9 Qu8 QcnN QcnO QL1 QsN QtQ QXH QMg QZ.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import Qas Qfy QT QKb QJ Qab QqU Qsg QQX QBv QHB QRR QBA QN Qau QG QAN QIS QJk QAF QaX.
Import extra.
Import QYa Qnq Qln QWW QVZ QXX Qa8 QMJ QCN QdB QFr QWd QUZ QYs QXF QaT QYQ QUU QO2 Qtu Qic Qsg Qag QIw QTt Q5f Qkf QC9 QtQ QsN Q2F Qcoh Qab QEX.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QIw QF1 Qcsj QUU QC9 Qcs3 Q6D QE2 Qcry Qcs1.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QZ QT Qag Qum Qme Qq7 QQ QJ QN Qau QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import Qs9 Qau Qa8 QZ QaP QaM QJ Qab QQ Qac Qxa Qiz QzM.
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
Import SourceSemantics.
Import QZ QaM QQ QbM Qac QJ QN QG Q1f.
Open Scope N_scope.
Import Qic Qtu QU8 QC9 QO2 QnI QqU Qms Qsg QrT QzX QsN QF0 Qaw Qah Qu8 Qnq QIw QW2 QL1 Qag Qb8 QfQ Qcrd QH7 QVP Qcrb QDo QAF QgF Qaa Qp9 QM7 QPM Qcro Qcs5 Qcrn QOY Qt9 QdW QSO Qcsi Qcsc QuD QF1 QAm QbS QaJ QkT.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN QQ QZ QaM Qb8 Qp9 QcO QJ Qab QzM QCd Q9S QEA QV6 Qwr Q74.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QrT Qt9 Qaw Qah Qac Qcv8 Qcv9 QAJ QH7 QOY QUU Qic Qtu QfQ QVP QDo Qd2Y QPM Qd2Z Qd3B Qd3A Q7J Qd2X Q45 Q8O Q9g Qd3E QIg QCd QuD Qwr QzH QzI Qd2j QEX QF1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdB Qq7 QJ Qaa Qaw QaJ Qab QQ QG QN QT Qac Qag QeB Qln QuD QfQ Qxa Qb8 Qgd.
Open Scope N_scope.
Import QZ Qiz QwX Qa8 Qau QaT Q2B QBs QGi Q3i.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qah QeL QJ SiteTracker QG QQ QN QT Qaw QcE Qb7.
Import QZ QgF Qag Qaa QbY Qac Qc7 Qgn QaM Qab QXc QGi QaP QZv QZy.
Import QY1 ProtectedGlobal.
Import HostMemory.
Import Qag Q15 Q3u Qau QBs QDo Q3h.
Import Q0m Qas QIq QHR QMK Qkf QlS Q4H Q4j QM8 QNX QbM Qbs Q2h QTy Q4R Q4I Q4T ReceiptHistoryRelocationStep Q3f ReceiptHistoryCoveredDestroy Q3Q QcB Qj5 QgL Q2Z Q0K QE7 QUl Q4u Q4n Q4v QUk Q5g QzH Qwr QzI.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q44 Q5b Q41 Q4O Q3g QEm Q4G Q42 Q1N Q4C QVJ Q4P Qdu QIg.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5u Qp9 QE2.
Import panLang.
Import Q5R Q4Z.
Import panLang.
Import QbS Q3J QFk QyC QQA QTc QhP QcO Qmq Qpf QU4 QlD QJ5 Q3D QYS QSr QZ7 QEA Qt9 QHL QdW QZp Qum Qs9 Qme.
Import alist.
Import QdG QeW.
Import panLang.
Open Scope N_scope.
Import QCd QuD QzI Qwr QzH Qd3F QF0.
Open Scope N_scope.
Import Qt9 Qgd Qfw Qd3G Qd3U QUJ Qic QrT QPX QXe QK4 QbS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3V QCd QuD QZp Qd3G Q9z QSY Qic QOY QUT QdG QSO QbS QcHy Q6P Qt9 Qtu QrT QdW QeW Qac QQ.
Import Qfy QZK QCN QMw QWU Qeg QZL QZh QVa QaM Qc7 ProtectedGlobal QaX Qhf QiM Qiq QiI Qb8 Qid Qjg Qjj Qi9 Qgd Qfw Qbb Qnq Qms QJE QBR Qln Qh5 QmM Qhl Qgv Qj7 Qh7 QQO.
Import Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qag QG QQ.
Import SourceSemantics.
Import Qac Qah.
Import lemmas.
Import Qaw QZ QeB.
Import alignment.
Import extra.
Import option.
Import Qas Qt8.
Import asm.
Import list.
Import alist.
Import ffi.
Import QLe.
Import QYL QZl.
Import QZB.
Import QPS QOZ QZP QfQ QZ5 QUG Qvs Qrg QbY Qac QaJ QeV QeB QdB Qab QdG QeW QdW QaP QT Qag Qme QQ QJ QN QEK Qau Qit QZ Qaa Qas QG Qa8 QaT Qs9 QDz Qq7 Qum.
Import HostMemory.
Import Qt8 QPS QXt QnI QZ2 QVi QQO QFr QWI Q1S Q18 QzX Qs9 Q2i Qa8 Qq7 QQG Qcq9 QG QJ QN QT QQ Qac Qaw Qah QaJ QdG QbY Qrg Qme Qvs QCt QZ QeV QwX Qiz Qcq5 Qcq6.
Import QPX QCt Qvs Qrg QrT Q0S Qcq2.
Open Scope N_scope.
Local Opaque Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdB Qq7 QJ Qaa Qaw QaJ Qab QQ QG QN QT Qac Qag QeB Qln QuD QfQ Qxa Qb8 Qgd.
Open Scope N_scope.
Import QZ Qiz QwX Qa8 Qau QaT Q2B QBs QGi Q3i.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qah QeL QJ SiteTracker QG QQ QN QT Qaw QcE Qb7.
Import QZ QgF Qag Qaa QbY Qac Qc7 Qgn QaM Qab QXc QGi QaP QZv QZy.
Import QY1 ProtectedGlobal.
Import HostMemory.
Import Qag Q15 Q3u Qau QBs QDo Q3h.
Import Q0m Qas QIq QHR QMK Qkf QlS Q4H Q4j QM8 QNX QbM Qbs Q2h QTy Q4R Q4I Q4T ReceiptHistoryRelocationStep Q3f ReceiptHistoryCoveredDestroy Q3Q QcB Qj5 QgL Q2Z Q0K QE7 QUl Q4u Q4n Q4v QUk Q5g QzH Qwr QzI.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q44 Q5b Q41 Q4O Q3g QEm Q4G Q42 Q1N Q4C QVJ Q4P Qdu QIg.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5u Qp9 QE2.
Import panLang.
Import Q5R Q4Z.
Import panLang.
Import QbS Q3J QFk QyC QQA QTc QhP QcO Qmq Qpf QU4 QlD QJ5 Q3D QYS QSr QZ7 QEA Qt9 QHL QdW QZp Qum Qs9 Qme.
Import alist.
Import QdG QeW.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3B Qd2i QuD QzI QkT Qd2Z Q9g Qd3Y QCd QEX Qic Qtu QSY QF1 QcO.
Import Qd3d Q7J Qd3a Qd3Z Qd3X Qd3W Qd3V Q45 Q8O Qd3E Qd3G Qwr QzH Qd3F Q9k QcvI.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdBu QdBq QdER QdEZ Qd3e QdEQ.
Import Qd39 Qd3E QzH QSr QZ7 QzI Qd3W QdBi QdBr QdBv QdBw QdBx Qc3D Qcq2.
Import QN QT QJ QaM Qag ProtectedGlobal.
Import QQ Qah QaT QG Qaw Qaa Qac QaX QeV QdW QeW Qab QdG QaJ QaYi Qme.
Import QaYk Qrg.
Import Qc3Q.
Import Qc3S Qc3O QaZQ Qid QaY3 QeB Qc3P.
Import Qc3A Qc37 Qc3C Qc3B Qc3G Qc3U QZ QkC Qc7 Qc3T.
Import QqP QK4 QwX Qc3b Qic QcvI QXe Qcq4 QPX Qcq3 QcO QdEJ QdEI QUJ QgF QdEK QdEL QdFs Qcpx QzX Qq7 Qb8.
Import QdB QEU Qc3E Qc3V QWI QcXv Qms QQG QrT QsN Q0S QtQ Qcq1.
Import QdBt Qcq0 Qcpc QdSW QdSX QdSY QdSZ QdSa QdSb QdSc.
Local Opaque evaluate Yi guestAst.
Import QdEQ QdER SiteTracker Qag3 QbY Qrg.
Import QafW Qs2 Qb7.
Import QdSd QdSe Qc7.
Import QEl.
Import Qf2 QaR Qcu Qao Qbq QaX.
Import Qqm Qab.
Import QaMt Qaw QcE Qa4.
Import QfF QaH Qex Qa3 QQ QG QT QN QJ Qah QgV Qb7 QmJ Qb8.
Import QDa QahB QafW.
Import QcL Qy8 QeT Qgf IRBackCapBuilderShift QaJ SiteTracker Qahg QdSf.
Import QcrC Qcr1 Qcr0 QdOu QdSg QdSn QdSs QdSt Qaz.
Local Opaque evaluate Yi guestAst source_work.
Import QdSu Qdnp Qdnr Qdnz Qdo0 QdSw.
Theorem YlaS d:2<=d ->covered_exit_facts_late d ->Yjy Y9z Yla5.
Proof.
intros Two Exits;refine(Ykjj d _ _ _).
refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _ YkLM(Yad _ _ YeF Exits)))).
intros input ctxt s0 k(D& (Funds&Output&Next&Steps&Writers&Arrays&Withdrawals&Layout) & (Meter&_) &Exit)Late s r t j As Ms E Ok W.
unfold start_setup in D;cbv zeta in Meter.
set(start:=set_clock k s0)in*.
assert(Roots:YdYA start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n&Pot&_);exists n;exact Pot).
pose proof(Ydyi input ctxt s0 k D Roots Next)as Records.
destruct(Yhs1 input ctxt s0 k D Output Layout Records)as(Sites&Zero).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yac _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
assert(Entries:Y7N start).
{ apply(YdWH input ctxt s0 k D Sites(Arrays Sites)).
exact(Withdrawals Sites). }
pose proof(YdY7 input ctxt s0 k D Sites Entries)as Inputs.
destruct(Yf6 start M B(Yf7 _(proj1 M)Sites))as(U&P).
destruct(Ycm QG.entry_call start 0 U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as((_&Inside) &_);destruct(Inside(N.le_0_l _))as((Seeds&_) &_).
destruct(Yla2 start s M As)as(b&last&e&Rb&Tail&Way&Rest).
assert(Ce:1+1<=clock e).
{ pose proof(Ykjk d s0 k _ s r t Late As E)as X.
pose proof(evaluate_clock _ _ _ _ E)as Y;pose proof(Yay _ _ _ _(Yaa _ _ _ _ Rest))as Z;lia. }
destruct(YlaK input ctxt s0 k 1 b last e D U1 P1 Seeds(Yl3g input ctxt s0 k 1 D U1 P1)Sites Writers Inputs(fun u z x y ls v bo arr pl rows n bs c raw stable rcs vs p ls1 rt rv hp=>Yl3j start u z x y ls v bo arr pl rows n bs c raw stable rcs vs p ls1 rt rv hp M B) (Exit Late)Rb Tail Way Ce)as(bo&idx&he&Ae&He&Le&Bo&Bound&Small&Cell&Low&Key).
assert(Bs:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo)).
{ pose proof(path_mapped _ _ _ _ M Ae)as Me.
rewrite(proj2(Yai _ _(proj1 block_output_name_checked)Yxr e Y9z s(proj1 Me)ltac:(vm_compute;reflexivity)(Yaa _ _ _ _ Rest)));exact Bo. }
refine(hash_entry s bo idx Ms Bs _ Small r t j E Ok W).
unfold Yl in*;refine(eq_trans(YlaR input ctxt s0 k e s he(bo+n2w 64)%w D Sites Inputs Ae Rest He Le _ _ Key)Cell);rewrite Yo by(pose proof(w2n_lt he);lia);lia.
Qed.
End Qdo1.
Module Qdo2.
Import Q4g Qab.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import Qas QT QQ QJ QG Q2F Q6Q Qae Q3y Qa8 Q4g Qad QAN QTt Q4o Q3z Q3P Qu8 Qms QZQ Q99 QMJ Q0d QN QaT Qc9M QW0 Qau QdB QsN Qcpj Qcpp Qcpc Qcpq Qcq0 Qcpx QrT Q9k QPX Qcq2 QXe QdBg QdBh QdBi QdBs QMg QtQ.
Import HostMemory.
Import QRR QYa QQX QWW QVZ QAN QXX QMg Qsg QBv QBA.
Import QWd QYs QXF QKb QHB QYQ Q6Q.
Import Q9y.
Import Q64 Q3y Qchs QOc Q99 QcnQ Qcnb Qcis QT2 QXH Q4g.
Import Qfy QZK QCN QMw QWU Qeg QZL QZh QVa QaM Qc7 ProtectedGlobal QaX Qax Qhf QiG QiM Qiq QiI Qb8 Qid Qjg Qjj Qi9 Qgd Qfw Qbb Qms QJE QBR Qln Qh5 QmM Qhl Qgv Qj7 Qh7.
Import QaY Qah Qaw.
Import QLe.
Import QYL QZl.
Import QZB.
Import QOZ QZP QfQ QZ5 QUG Qvs Qrg QbY Qac QaJ QeV QeB QdB Qab QdG QeW QdW QaP QT QU Qan Qme QQ QJ QN QEK Qau Qit Qas QG Qae QaT Qad QDz Qum QPS QXt QnI QZ2 QWI Q18 Qs9 Q2i Qa8.
Import Qc3G.
Import Qcpf Qcpd Qcpe.
Import Qcpi Qcpk QUZ QFr QVi Qcpo Q2F Qciw Qcnc Qciu QMJ QW0 Qcpq Qcpu Qcpw Q1S QQO Qt8 Qcpx Qcpc Qcpp Qcpj QsN Qcmo QQG QzX Qq7 QtQ QTt Q4o QQw Q3z QZQ Qu8 Qc9M Q3P QqU Q73 Qnq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import QT QU Qan QK4 QaY QQ QJ Qab Qau QG Qae Qa8.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QDz QcXn QYg Qac.
Local Opaque evaluate guestAst.
Import QDz QQ Qad QsN Q0S Qcpb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdB Qq7 QJ Qae Qaw QaJ Qab Qan QQ QG QN QT Qac Qad QeB Qln QuD QfQ Qxa Qb8 Qgd.
Open Scope N_scope.
Import Qiz QwX Qa8 Qau QaT Q2B QBs QGi Q3i.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qah QeL QJ SiteTracker QU QG QQ QN QT Qaw QcE Qb7 Qad Qae Qax.
Import Qan QbY Qac Qc7 Qgn QaM Qab QXc QGi QaP QZv QZy.
Import QY1 ProtectedGlobal.
Import HostMemory.
Import Q15 Q3u Qau QBs QDo Q3h.
Import Q0m Qas QIq QHR QMK Qkf Q4H Q4j QM8 QNX QbM Qbs Q2h QTy Qdc QnN Q4R Q4I Q4T ReceiptHistoryRelocationStep Q3f ReceiptHistoryCoveredDestroy Q3Q QcB Qj5 Q2Z Q0K QE7 QUl Q4u Q4n Q4v QUk Q5g QzH Qwr QzI.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q44 Q5b Q41 Q4O Q3g QEm Q4G Q42 Q1N Q4C QVJ Q4P Qdu QIg.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5u Qp9 QE2.
Import panLang.
Import Q5R Q4Z.
Import panLang.
Import QbS Q3J QFk QyC QQA QTc QhP QcO Qmq Qpf QU4 QlD QJ5 Q3D QYS QSr QZ7 QEA Qt9 QHL QdW QZp Qum Qs9 Qme.
Import alist.
Import QdG QeW.
Import panLang.
Open Scope N_scope.
Import QCd QuD QzI Qwr QzH Qd3F QF0.
Open Scope N_scope.
Import Qt9 Qgd Qfw.
Local Opaque evaluate Yi guestAst.
Import QcrV Qau.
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
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QT QU Qan Qah QQ QbM Qac QJ QnN QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5D QaM QcmF QcmD QaT Qas Qau Qg7 Qad QnN Qkf QccK Qab Q0s.
Import Q8t QcqU QM8 Q9r QMK Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1A QbnF QcqZ QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqj Qcqk Qcql Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqy Qcqw QcrW Q7h QcmL QaM.
Import Q7h QcrX QcrY Qv8 Qab Qd2b Qd2c Qaw Qd2d Qwr QzH QzI QuD QUk QcB QN Q5f QF1 QIg QV6 Qd2i QEX Qd2j Q7J Qd3A Qae Qau QPM Qcsj Q6D Qcs2 QaT Qan Qcry Qcs1 QUi QaJ Qcmm Qcin Qcml Qcmn QnI Qms Qac QC9 QT2 QfQ Qcmo QQ QM7 Qp9 Qu8 QcnN QcnO QL1 QsN QtQ QXH QMg.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import Qas Qfy QT QU Qan QKb QJ Qab QqU Qsg QQX QBv QHB QRR QBA QN Qau QG QAN Qae QIS QJk QAF QaX.
Import extra.
Import QYa Qnq Qln QWW QVZ QXX Qa8 QMJ QCN QdB QFr QWd QUZ QYs QXF QaT QYQ QUU QO2 Qtu Qic Qsg QIw QTt Q5f Qkf QC9 QtQ QsN Q2F Qcoh Qab QEX.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QIw QF1 Qcsj QUU QC9 Qae Qcs3 Q6D QE2 Qan Qcry Qcs1.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT QU Qan Qum Qme Qq7 QQ QJ QN Qau QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import Qs9 Qau Qa8 QaP QaM QJ Qab QQ Qac Qad Qxa Qiz QzM.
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
Import SourceSemantics.
Import QaM QQ QbM Qac QJ QN QG Q1f.
Open Scope N_scope.
Import Qic Qtu QU8 QC9 QO2 QnI QqU Qms Qsg QrT QzX QsN QF0 Qaw Qah Qu8 Qnq QIw QW2 QL1 Qb8 QfQ Qcrd QH7 QVP Qcrb QDo QAF Qp9 QM7 QPM Qcro Qcs5 Qcrn QOY Qt9 QdW QSO Qcsi Qcsc QuD QF1 QAm QbS QaJ QkT.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN QQ QaM Qb8 Qp9 QcO QJ Qab QzM QCd Q9S QEA QV6 Qwr Q74.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QrT Qt9 Qaw Qah Qac Qcv8 Qcv9 QAJ QH7 QOY QUU Qic Qtu QfQ QVP QDo Qd2Y QPM Qd2Z Qd3B Qd3A Q7J Qd2X Q45 Q8O Q9g Qd3E QIg QCd QuD Qwr QzH QzI Qd2j QEX QF1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdB Qq7 QJ Qae Qaw QaJ Qab Qan QQ QG QN QT Qac Qad QeB Qln QuD QfQ Qxa Qb8 Qgd.
Open Scope N_scope.
Import Qiz QwX Qa8 Qau QaT Q2B QBs QGi Q3i.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qah QeL QJ SiteTracker QU QG QQ QN QT Qaw QcE Qb7 Qad Qae Qax.
Import Qan QbY Qac Qc7 Qgn QaM Qab QXc QGi QaP QZv QZy.
Import QY1 ProtectedGlobal.
Import HostMemory.
Import Q15 Q3u Qau QBs QDo Q3h.
Import Q0m Qas QIq QHR QMK Qkf Q4H Q4j QM8 QNX QbM Qbs Q2h QTy Qdc QnN Q4R Q4I Q4T ReceiptHistoryRelocationStep Q3f ReceiptHistoryCoveredDestroy Q3Q QcB Qj5 Q2Z Q0K QE7 QUl Q4u Q4n Q4v QUk Q5g QzH Qwr QzI.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q44 Q5b Q41 Q4O Q3g QEm Q4G Q42 Q1N Q4C QVJ Q4P Qdu QIg.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5u Qp9 QE2.
Import panLang.
Import Q5R Q4Z.
Import panLang.
Import QbS Q3J QFk QyC QQA QTc QhP QcO Qmq Qpf QU4 QlD QJ5 Q3D QYS QSr QZ7 QEA Qt9 QHL QdW QZp Qum Qs9 Qme.
Import alist.
Import QdG QeW.
Import panLang.
Open Scope N_scope.
Import QCd QuD QzI Qwr QzH Qd3F QF0.
Open Scope N_scope.
Import Qt9 Qgd Qfw Qd3G Qd3U QUJ Qic QrT QPX QXe QK4 QbS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3V QCd QuD QZp Qd3G Q9z QSY Qic QOY QUT QdG QSO QbS QcHy Q6P Qt9 Qtu QrT QdW QeW Qac QQ.
Import Qfy QZK QCN QMw QWU Qeg QZL QZh QVa QaM Qc7 ProtectedGlobal QaX Qax Qhf QiG QiM Qiq QiI Qb8 Qid Qjg Qjj Qi9 Qgd Qfw Qbb Qnq Qms QJE QBR Qln Qh5 QmM Qhl Qgv Qj7 Qh7 QQO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QU QG QQ QaY.
Import SourceSemantics.
Import Qac Qah.
Import lemmas.
Import Qaw Qan QeB.
Import alignment.
Import extra.
Import option.
Import Qas Qt8.
Import asm.
Import list.
Import alist.
Import ffi.
Import QLe.
Import QYL QZl.
Import QZB.
Import QPS QOZ QZP QfQ QZ5 QUG Qvs Qrg QbY Qac QaJ QeV QeB QdB Qab QdG QeW QdW QaP QT QU Qan Qme QQ QJ QN QEK Qau Qit Qas QG Qa8 Qae QaT Qad Qs9 QDz Qq7 Qum.
Import HostMemory.
Import Qt8 QPS QXt QnI QZ2 QVi QQO QFr QWI Q1S Q18 QzX Qs9 Q2i Qa8 Qq7 QQG Qcq9 QG QJ QN QT QU QQ Qac Qaw Qah QaJ QdG QbY Qrg Qme Qvs QCt Qae Qad QeV QwX Qiz Qcq5 Qcq6.
Import QPX QCt Qvs Qrg QrT Q0S Qcq2.
Open Scope N_scope.
Local Opaque Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdB Qq7 QJ Qae Qaw QaJ Qab Qan QQ QG QN QT Qac Qad QeB Qln QuD QfQ Qxa Qb8 Qgd.
Open Scope N_scope.
Import Qiz QwX Qa8 Qau QaT Q2B QBs QGi Q3i.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qah QeL QJ SiteTracker QU QG QQ QN QT Qaw QcE Qb7 Qad Qae Qax.
Import Qan QbY Qac Qc7 Qgn QaM Qab QXc QGi QaP QZv QZy.
Import QY1 ProtectedGlobal.
Import HostMemory.
Import Q15 Q3u Qau QBs QDo Q3h.
Import Q0m Qas QIq QHR QMK Qkf Q4H Q4j QM8 QNX QbM Qbs Q2h QTy Qdc QnN Q4R Q4I Q4T ReceiptHistoryRelocationStep Q3f ReceiptHistoryCoveredDestroy Q3Q QcB Qj5 Q2Z Q0K QE7 QUl Q4u Q4n Q4v QUk Q5g QzH Qwr QzI.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q44 Q5b Q41 Q4O Q3g QEm Q4G Q42 Q1N Q4C QVJ Q4P Qdu QIg.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5u Qp9 QE2.
Import panLang.
Import Q5R Q4Z.
Import panLang.
Import QbS Q3J QFk QyC QQA QTc QhP QcO Qmq Qpf QU4 QlD QJ5 Q3D QYS QSr QZ7 QEA Qt9 QHL QdW QZp Qum Qs9 Qme.
Import alist.
Import QdG QeW.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3B Qd2i QuD QzI QkT Qd2Z Q9g Qd3Y QCd QEX Qic Qtu QSY QF1 QcO.
Import Qd3d Q7J Qd3a Qd3Z Qd3X Qd3W Qd3V Q45 Q8O Qd3E Qd3G Qwr QzH Qd3F Q9k QcvI.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdBu QdBq QdER QdEZ Qd3e QdEQ.
Import Qd39 Qd3E QzH QSr QZ7 QzI Qd3W QdBi QdBr QdBv QdBw QdBx Qc3D Qcq2.
Import QN QT QJ QaM ProtectedGlobal.
Import QQ Qad Qah QaT QG Qaw QU Qax Qac QaX QeV QdW QeW Qab QdG QaJ QaYi Qme.
Import QaYk Qrg.
Import Qc3Q.
Import Qc3S Qc3O QaZQ Qid QaY3 Qae QeB Qc3P.
Import Qc3A Qc37 Qc3C Qc3B Qc3G Qc3U Qan QkC Qc7 Qc3T.
Import QqP QK4 QwX Qc3b Qic QcvI QXe Qcq4 QPX Qcq3 QcO QdEJ QdEI QUJ QdEK QdEL QdFs Qcpx QzX Qq7 Qb8.
Import QdB QEU Qc3E Qc3V QaY QWI QcXv Qms QQG QrT QsN Q0S QtQ Qcq1.
Import QdBt Qcq0 Qcpc QdSW QdSX QdSY QdSZ QdSa QdSb QdSc.
Local Opaque evaluate Yi guestAst.
Import Qax.
Import QdEQ QdER SiteTracker Qag3 QbY Qrg.
Import QafW Qs2 Qb7.
Import QdSd QdSe Qc7.
Import QEl.
Import Qf2 QaR Qcu Qao Qbq QaX.
Import Qqm QU Qab.
Import QaMt Qaw QcE Qa4.
Import QfF QaH Qex Qa3 QQ QG QT QN QJ Qah QgV Qb7 QmJ Qb8.
Import QDa QahB QafW.
Import QcK QcL Qy8 QeT Qgf IRBackCapBuilderShift QaJ SiteTracker Qahg QagP QdSf Qdg3.
Import QcrC Qcr1 Qcr0 QdOu QdSg QdSn QdSs QdSt Qaz Qap.
Local Opaque evaluate Yi guestAst source_work.
  Import Qdgk.
Definition bloom_price:N:=180000000000000000000.
Lemma bloom_lookup:FLOOKUP Yi(strlit "logs_bloom")=Some([(strlit "logs",One);(strlit "out",One)],(Yh guestFn_logs_bloom,One)).
Proof. vm_compute;reflexivity. Qed.
Example no_bloom_table:forallb(fun d:funname*(list(varname*shape)*(prog 64*shape))=>negb(YCP(fst(snd(snd d)))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Transparent Yi.
Lemma no_bloom_body f ps p sh:FLOOKUP Yi f=Some(ps,(p,sh)) ->YCP p=false.
Proof.
intro D;unfold Yi in D;pose proof no_bloom_table as T.
rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _)as[v|]eqn:E;[|discriminate D];injection D as ->.
apply ALOOKUP_In,List.in_rev in E;rewrite forallb_forall in T;specialize(T _ E);cbn[fst snd]in T.
now apply Bool.negb_true_iff in T.
Qed.
Local Opaque Yi.
  Definition at_call(s:S)(p:prog 64)(u:S):=(p=Yv5/\u=s) \/exists ls rt,QJ.entry_call s(strlit "logs_bloom")[panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]);loc "bloom"]p ls rt/\u=set_locals ls(dec_clock s).
Definition bloom_only(f:mlstring):option N:=if bool_decide(f=strlit "logs_bloom")then Some bloom_price else None.
Definition bloom_call_price:N:=YE Yv5+bloom_price.
Lemma call_quote:Qbf.normal_quote_using(fun _ _=>None)bloom_only Yv5=Some bloom_call_price.
Proof. vm_compute;reflexivity. Qed.
Lemma bloom_call_work(s:S): (forall p ls rt,QJ.entry_call s(strlit "logs_bloom")[panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]);loc "bloom"]p ls rt ->Qb4.Ybr(set_locals ls(dec_clock s))p bloom_price) ->mapped s ->Qb4.Ybr s Yv5 bloom_call_price.
Proof.
intros Body M r t k E Ok W.
refine(QJ.YaN4(at_call s)YCP _(fun _ _=>None)bloom_only _ Yv5 bloom_call_price _ call_quote s r t k(or_introl(conj eq_refl eq_refl))M E Ok W).
- intros p u q v Safe _[(-> & ->)|(ls&rt&En& ->)]Step.
+right;unfold Yv5,discard in Step;inversion Step;subst;do 2 eexists;split;[eassumption|reflexivity].
+exfalso;destruct En as(vs&_&L&_);rewrite(proj1 M)in L.
pose proof bloom_lookup as Fn.
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
clear -Safe;vm_compute in Safe;discriminate Safe.
- intros f ps p sh n D Q u r1 t1 k1 V Mu E1 Ok1 W1;unfold bloom_only in Q;destruct(bool_decide(f=strlit "logs_bloom"));[injection Q as<-|discriminate Q].
destruct V as[(-> & ->)|(ls&rt&En& ->)].
+exfalso.
pose proof(no_bloom_body f ps Yv5 sh D)as X;clear -X;vm_compute in X;discriminate X.
+exact(Body p ls rt En r1 t1 k1 E1 Ok1 W1).
- split;[vm_compute;reflexivity|exact I].
Qed.
Lemma loaded_value(s:S)addr p w v:eval s addr=Some(ValWord p) ->memory s p=panSem.Word w ->eval s(panLang.Load One addr)=Some v ->v=ValWord w.
Proof.
intros A R E;cbn[eval]in E;rewrite A in E;cbn[ValWord mem_load mem_load_f]in E.
destruct(is_wf_shape _ _)in E;try discriminate E;destruct(classical_dec _)in E;try discriminate E.
rewrite R in E;injection E as<-;reflexivity.
Qed.
Example call_not_later:forallb(fun p=>negb(YCP p))(Qcf.subs withdrawal_root_allocation)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma layout_order(t:S)raw safe:Yl36 t raw safe ->Yl3Q t raw safe.
Proof.
intros(A&B&C&R);split;[exact A|split;[exact B|split;[exact C|]]].
intros i I;cbv zeta;rewrite(N.mul_comm i 8);exact(R i I).
Qed.
  Theorem bloom_call_entry(start e s:S)he bo raw data m cap:mapped start ->base_addr start=n2w 2701131776 ->reached QG.entry_call start Yxr e ->reached QG.entry_call start Yv5 s ->Yn e he ->w2n he<=w2n Yy ->FLOOKUP(globals e)(strlit "bo")=Some(ValWord bo) ->m<=8388608 ->Yl34 e bo raw data m cap ->lreach Yxr e Yv5 s ->Qb4.Ybr s Yv5 bloom_call_price.
Proof.
intros M Base Ae As He Le Bo Small Rows R.
pose proof(path_mapped _ _ _ _ M Ae)as Me;pose proof(path_mapped _ _ _ _ M As)as Ms.
pose proof(YdSr start s Yv5 M Base ltac:(vm_compute;reflexivity)As)as Scratch.
rewrite(proj2(proj2 final_execution_builder_shapes))in R.
destruct(QeL.Yl9 _ _ _ _ _ _ _ _ R)as[(Bad&_)|(pc&ls&sh&val&z& (vs&Args&Look&_) &Call&_&Rest)];[discriminate Bad|].
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Me),Yez in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdX en z(n2w 256)val(proj1 Me)eq_refl Call)as(p&Hp&Room&Limit& -> &Mem&Gl)end.
change(Yn e p)in Hp;unfold Yn in He,Hp;rewrite He in Hp;injection Hp as<-;specialize(Room Le).
change(w2n(n2w 256:word 64))with 256 in Room.
lazymatch type of Rest with lreach _ ?x _ _=>set(b:=x)in*end.
assert(Sb:s=b).
{ destruct(QeL.lreach_seq _ _ _ _ _ Rest)as[(Bad&_)|[Left|(w&_&Right)]];[discriminate Bad| |].
- destruct(QeL.lreach_first _ _ _ _ Left)as[(_&E)|(q&u&E&_)];[exact E|inversion E].
- exfalso;pose proof(Qcf.lreach_sub _ _ _ _ Right)as X;pose proof call_not_later as Y;rewrite forallb_forall in Y;specialize(Y _ X);vm_compute in Y;discriminate Y. }
rewrite Sb in*;clear Sb s.
assert(Lb:Ya b(strlit "bloom")he)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Gb:globals b=globals e|+(strlit "heap_ptr",ValWord(Yab he(n2w 256))))by(unfold b;cbn[set_var set_locals globals];exact Gl).
assert(Mb:memory b=memory e)by exact Mem.
assert(Bb:FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo))by(rewrite Gb,FLOOKUP_UPDATE;destruct(decide _)as[X|_];[discriminate X|exact Bo]).
assert(Raw:memory b(bo+n2w 40)%w=panSem.Word raw)by(rewrite Mb;destruct Rows as(h&_&X&_);exact X).
apply bloom_call_work;[|exact Ms].
intros q ls rt(vs&Vals&Look&_).
assert(Vs:vs=[ValWord raw;ValWord he]).
{ assert(Ad:eval b(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)])=Some(ValWord(bo+n2w 40)%w)).
{ cbn[eval lookup_kvar extra.OPT_MMAP];rewrite Bb;reflexivity. }
change(match eval b(panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]))with Some x=>match match eval b(loc "bloom")with Some y=>Some[y]|None=>None end with Some l=>Some(x::l)|None=>None end|None=>None end=Some vs)in Vals.
destruct(eval b(panLang.Load One _))as[x|]eqn:Ld;[|discriminate Vals].
rewrite(loaded_value b _ _ _ x Ad Raw Ld)in Vals.
assert(Lo:eval b(loc "bloom")=Some(ValWord he))by exact Lb.
rewrite Lo in Vals;injection Vals as<-;reflexivity. }
subst vs.
pose proof bloom_lookup as Fn.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
match goal with|- Qb4.Ybr ?x _ _=>set(entry:=x)end.
assert(O:Ya entry(strlit "out")he)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(L:Ya entry(strlit "logs")raw)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hb:Yn entry(Yab he(n2w 256))).
{ change(FLOOKUP(globals b)(strlit "heap_ptr")=Some(ValWord(Yab he(n2w 256))));rewrite Gb,FLOOKUP_UPDATE;reflexivity. }
assert(Setup:YNm entry(Yab he(n2w 256))he Yc1 Yc0 YG).
{ unfold YNm;split;[exact Ms|split;[exact O|split;[exact Hb|split;[exact Scratch|split;[exact Limit|split;[|exact Room]]]]]].
refine(N.le_trans _ _ _ Le _);apply N.leb_le;vm_compute;reflexivity. }
destruct(Yl37 e entry bo raw data m cap he He Rows(fun a _ _=>eq_trans(eq_refl:memory entry a=memory b a) (f_equal(fun mem=>mem a)Mb)))as(Count&_&Cells).
refine(priced_short_bloom entry _ he _ _ _ raw Setup L(layout_order _ _ _ Cells)_).
rewrite Count.
destruct Rows as(h&_&_&Front& (_&_&Fits&Low&High&Top) &_).
change(w2n Yy)with 2952790016 in Top.
change(w2n YG)with 2701132496 in Front;lia.
Qed.
Definition covered_exit_facts_late d:=covered_starts(fun _ _ s0 k=>Yf3 d s0 k ->YlQ2(set_clock k s0)(1+1)).
Theorem covered_bloom_call_late d:2<=d ->covered_exit_facts_late d ->Yjy Yv5 bloom_call_price.
Proof.
intros Two Exits;refine(Ykjj d _ _ _).
refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _ YkLM(Yad _ _ YeF Exits)))).
intros input ctxt s0 k(D& (Funds&Output&Next&Steps&Writers&Arrays&Withdrawals&Layout) & (Meter&_) &Exit)Late s r t j As Ms E Ok W.
unfold start_setup in D;cbv zeta in Meter.
set(start:=set_clock k s0)in*.
assert(Roots:YdYA start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n&Pot&_);exists n;exact Pot).
pose proof(Ydyi input ctxt s0 k D Roots Next)as Records.
destruct(Yhs1 input ctxt s0 k D Output Layout Records)as(Sites&Zero).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yac _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
assert(Entries:Y7N start).
{ apply(YdWH input ctxt s0 k D Sites(Arrays Sites)).
exact(Withdrawals Sites). }
pose proof(YdY7 input ctxt s0 k D Sites Entries)as Inputs.
destruct(Yf6 start M B(Yf7 _(proj1 M)Sites))as(U&P).
destruct(Ycm QG.entry_call start 0 U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as((_&Inside) &_);destruct(Inside(N.le_0_l _))as((Seeds&_) &_).
destruct(Yl3P start s M As)as(b&last&e&Rb&Tail&Way&Rest).
assert(Ce:1+1<=clock e).
{ pose proof(Ykjk d s0 k _ s r t Late As E)as X.
pose proof(evaluate_clock _ _ _ _ E)as Y;pose proof(Yay _ _ _ _(Yaa _ _ _ _ Rest))as Z;lia. }
destruct(YlQ3 input ctxt s0 k 1 b last e D U1 P1 Seeds(Yl3g input ctxt s0 k 1 D U1 P1)Sites Writers Inputs(fun u z x y ls v bo arr pl rows n bs c raw stable rcs vs p ls1 rt rv hp=>Yl3j start u z x y ls v bo arr pl rows n bs c raw stable rcs vs p ls1 rt rv hp M B) (Exit Late)Rb Tail Way Ce)as(bo&raw&data&m&cap&he&Ae&He&Le&Bo&Small&Rows).
exact(bloom_call_entry start e s he bo raw data m cap M B Ae As He Le Bo Small Rows Rest r t j E Ok W).
Qed.
End Qdo2.
Module Qdo3.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe9 Qaz QbZ QT QN QdY Qs5 QBG QB4 QdJ7 QjJ Qqo QdIm QbQ QbY Qr8 QJ QtV Qi2 Qgf QdPe QdK9 QxZ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import QdPf QmF QdSe.
  Import Qdfu Qddw Qdfv Qdnj Qdnv.
Definition final_sites:=List.map strlit["build_block_access_list_rlp";"validate_block_access_list_gas_limit";"compute_state_root";"build_mpt_indexed";"build_mpt_indexed";"build_mpt_indexed"].
Definition YlaF:N:=Eval vm_compute in match marked_open YlaE(fun _ _=>None)known_symbol YFn with Some(n,_)=>n|None=>0 end.
Print YlaF.
Lemma YlaT:marked_open YlaE(fun _ _=>None)known_symbol YFn=Some(YlaF,final_sites).
Proof. vm_compute;reflexivity. Qed.
Theorem YlaG cost:region_quote YlaE silent(known_env cost)YFn=Some(open_value cost(YlaF,final_sites)).
Proof.
refine(marked_correct _ _ _ _ _ _ _ _ _ _ YlaT).
- intros g b t H;discriminate H.
- intro f;unfold known_symbol,known_env;destruct(existsb _ _);[apply named_quote|apply Yamm].
Qed.
End Qdo3.
Module Qdo4.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QQ QaP Qad Qae QJ QY QG QaT QkC QbY Qac Qar QdJO QaEx Qh5 Qaz Qap Qab Qai Qaj.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QdJP Qdkw QDx Qdkx.
Definition row_bytes:=28368.
Theorem iteration_grows {F}(start st u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->reached QG.entry_call start YdI st ->evaluate(YdI,st)=(None,u) ->sourceBase<=YSN st/\YSN st+row_bytes<=YSN u<=w2n Yy.
Proof.
intros M B U P At Run;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YkVo start st 0 M B U P(N.le_0_l _)At)as(h&fp&sp&Ptr&Ord).
pose proof(proj1 Ptr)as Ph;pose proof Ord as(Low&High&_);change(Yn st h)in Ph.
destruct(YaC YE YdI st)as(k&W).
destruct(YaiE st u k(proj1 Ms)Run W)as(decode&dend&entry&z&tx&rv&d&j&Dec&_&De&Dd&Dc&Dg&Eg&Tg&Tx&Ce&_&To&_).
pose proof(f_equal snd Dg)as G1;pose proof(f_equal snd Eg)as G2;pose proof(f_equal snd Tg)as G3;cbn[Yx snd]in G1,G2,G3.
assert(Hd:Yn decode h)by(unfold Yn;rewrite G1;exact Ph).
assert(Pd:YaI decode h fp sp)by(unfold YaI;rewrite G1;exact Ptr).
assert(Md:mapped decode)by(split;[exact(eq_trans Dc(proj1 Ms))|rewrite Dd;exact(proj2 Ms)]).
destruct(YcqC decode dend h fp sp tx(n2w 0)Md Pd Ord ltac:(change(0+8<=w2n h);change(2701131776<=w2n h)in Low;lia)Dec)as(h1& (H1&_) &_&Grow1&_).
pose proof(reached_trans _ _ _ _ _ _ At To)as En.
destruct(YkVe start entry 0 M B U P(N.le_0_l _)En)as(h2&fp2&sp2&Ptr2&Ord2).
assert(h2=h1).
{ pose proof(proj1 Ptr2)as X;change(Yn entry h2)in X;unfold Yn in X;rewrite G2 in X;rewrite H1 in X;now injection X. }
subst h2.
destruct(body_grows start entry z h1 fp2 sp2 rv M B U P En(path_mapped _ _ _ _ M En)Ptr2 Ord2 Tx)as(h3&H3&Grow3).
assert(Hu:Yn u h3)by(unfold Yn;rewrite G3;exact H3).
rewrite(YkVr _ _ Ph),(YkVr _ _ Hu);split;[exact Low|change(w2n h1+27968<=w2n h3<=w2n Yy)in Grow3;unfold row_bytes;lia].
Qed.
  Definition heap_rank {F}(s:state 64 F):=(w2n Yy-N.max sourceBase(YSN s))/row_bytes.
Lemma heap_rank_step {F}(s u:state 64 F):sourceBase<=YSN s ->YSN s+row_bytes<=YSN u<=w2n Yy ->heap_rank u+1<=heap_rank s.
Proof.
unfold heap_rank,row_bytes;change(w2n Yy)with 2952790016;unfold sourceBase;intros A B.
rewrite !N.max_r by lia.
rewrite<-(N.div_add(2952790016-YSN u)1 28368)by lia.
apply N.Div0.div_le_mono;lia.
Qed.
End Qdo4.
Module Qdo5.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qap QQ QN QbZ Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import list.
Import QuK Qqo Qi2 Qe4 QCo.
Import QaS Qfe QJ Qe9 Qap QaO Qhz QaR Qpu Qc6 Qch QbI Qav Qfj.
Import Classical.
Open Scope N_scope.
Local Opaque evaluate Yi root_lookup.
  Definition resumes(r:option(panSem.result 64)):bool:=match r with Some Error|Some TimeOut|Some(FinalFFI _)=>false|_=>true end.
Definition has_heap {F} (s:state 64 F):=exists low,YaK low(globals s).
Definition floor_ok(p:prog 64):bool:=check_marks[]p&&Yg5 p&&excludes_site YmH YmR p.
Import QcM.
Section VariableRounds.
Context {F:Type}.
Variable C:N.
Theorem YlaU root(start:state 64 F)g body(inv:state 64 F ->N ->Prop): (forall s n v r u,reached root start(While g body)s ->mapped s ->has_heap s ->inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->exists price,Yd8 C(dec_clock s)body price/\ match r with None|Some panSem.Continue=>exists m,m<n/\ inv u m/\ YE(While g body)+price+m<=n|_=>price<=n end) ->forall n s,reached root start(While g body)s ->mapped s ->has_heap s ->inv s n ->Yd8 C s(While g body) (YE(While g body)+n).
Proof.
intros step;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s Re M H I r t k E good W.
rewrite YaS in W;cbn[work_layer]in W;unfold Yan in W.
pose proof(evaluate_eqn(While g body)s)as E0;rewrite E in E0;cbn[evaluate_body]in E0;rewrite fix_clock_evaluate in E0.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E0,W;[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|intros _;exact H]|].
destruct(clock s=?0)eqn:K;[injection E0 as -> ->;contradiction|apply N.eqb_neq in K].
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E0 as ->_;contradiction).
destruct(step _ _ _ _ _ Re M H I G Nz ltac:(lia)B nt)as(price&Pay&next).
destruct(YaC YE body(dec_clock s))as[j J].
destruct(Pay _ _ _ B nt J)as(X&Y);change(room(dec_clock s))with(room s)in X.
rewrite<-YaS,J in W.
destruct res as[res|];[destruct res|];cbn[Yku]in W;cbn[owed resumes]in X;try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];nia|first[discriminate|intros _;exact(Y eq_refl)]]].
all:destruct next as(m&smaller&next&cost);destruct(YaC YE(While g body)u)as[h Hw];destruct(IH _ smaller u(reached_child _ _ _ _ _ _ Re(while_next_run g body s v _ u G Nz K B ltac:(auto))) (YI _ _ _ _ B M) (Y eq_refl)next _ _ _(eq_sym E0)good Hw)as(X2&Y2);rewrite Hw in W;injection W as<-;split;[nia|exact Y2].
Qed.
End VariableRounds.
End Qdo5.
Module Qdo6.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT Qa6 Qa3D Qa3E.
Open Scope N_scope.
Import Qdc.
Definition YlaV(gas:word 64):=N.min 16777216(w2n gas).
Definition YlaW(limit:N)(a b gas:word 64):=w2n a+YlaV gas<=limit/\ w2n b+w2n gas<=limit.
Definition charge(gas left bank sg floor:word 64):=YTs false(gas-left-bank-sg)%w floor.
Definition allowance(limit:N)(a b:word 64):=2*limit-(w2n a+w2n b).
  Lemma YlaX limit(a b gas left bank sg floor intrinsic regular:word 64)spill:limit<=200000000 ->YlaW limit a b gas ->w2n intrinsic<=w2n gas ->w2n regular<=w2n intrinsic ->w2n regular<=16777216 ->w2n floor<=YlaV gas ->let launch:=w2n(Yadu gas intrinsic regular)in let reserve:=w2n(Yadv gas intrinsic regular)in w2n bank<=reserve+w2n intrinsic ->w2n left+w2n bank<=w2n gas ->w2n left+spill<=launch+w2n regular ->w2n sg=reserve+(w2n intrinsic-w2n regular)+spill-w2n bank ->let u:=launch-w2n left in let a':=(a+charge gas left bank sg floor)%w in let b':=(b+sg)%w in u<=16777216/\w2n a'<=limit/\w2n b'<=limit/\ allowance limit a' b'+u<=allowance limit a b.
Proof.
intros Low(A&B)Paid Part Cap Floor launch reserve Bank Left Rem State u x y.
destruct(Yadw _ _ _ Paid Cap)as(L&G);fold launch reserve in L,G.
unfold YlaV in A,Floor.
assert(Used:w2n(gas-left-bank)%w=w2n gas-w2n left-w2n bank).
{ rewrite !word_sub_w2n by(apply WORD_LS;try rewrite word_sub_w2n by(apply WORD_LS;lia);lia);lia. }
assert(Net:w2n sg<=w2n(gas-left-bank)%w)by(clear - Rem Left Used G State Part;lia).
assert(C:w2n(charge gas left bank sg floor)=N.max(w2n(gas-left-bank)%w-w2n sg)(w2n floor)).
{ unfold charge;rewrite Yadl,word_sub_w2n by(apply WORD_LS;lia);reflexivity. }
assert(Max:w2n(charge gas left bank sg floor)<=N.min 16777216(w2n gas))by(clear - L G State Part C Used Floor Cap;lia).
assert(Regular:w2n a+w2n(charge gas left bank sg floor)<=limit)by(clear - A Max;lia).
assert(Storage:w2n b+w2n sg<=limit)by(clear - B Used Net;lia).
assert(Charge:u<=w2n(charge gas left bank sg floor)+w2n sg).
{ unfold u;clear - C Used G Bank;lia. }
assert(Small:u<=16777216)by(unfold u;clear - L;lia).
clear - Low Regular Storage Small Charge.
unfold allowance,x,y;rewrite !Qs5.sum_value by(unfold Qs5.wrap;lia);lia.
Qed.
End Qdo6.
Module Qdo7.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT Qa6 Qa3D Qa3E.
Open Scope N_scope.
Definition YlaY(w:word 64):word 64:=if word_lt w(n2w 0)then n2w 0 else w.
Lemma YlaZ(w bank:word 64)n:w2n bank<=200000000 ->n<=200000000 ->(w+bank)%w=n2w n ->w2n(YlaY w)=n-w2n bank.
Proof.
intros B Cap Sum.
assert(L:word_lt w(n2w 0)=(2^63<=?w2n w)).
{ pose proof(WORD_LT w(n2w 0))as L;rewrite !word_msb_w2n in L;change(INT_MIN 64)with(2^63)in L;change(w2n(n2w 0:word 64))with 0 in L;change(2^63<=?0)with false in L.
destruct(2^63<=?w2n w),(word_lt w(n2w 0));try reflexivity;exfalso.
- assert(X:false=true)by(apply(proj2 L);right;split;[reflexivity|intro H;discriminate H]);discriminate X.
- destruct(proj1 L eq_refl)as[(_&H)|(H&_)];[lia|discriminate H]. }
unfold YlaY;rewrite L.
pose proof(Qs5.Yhvr w bank)as Cases.
rewrite Sum,w2n_n2w,!N.mod_small in Cases by(change(dimword 64)with 18446744073709551616;lia).
unfold Qs5.wrap in Cases;clear Sum;pose proof(w2n_lt w)as Lt;change(dimword 64)with 18446744073709551616 in Lt.
change(2^63)with 9223372036854775808.
destruct(N.leb_spec 9223372036854775808(w2n w));[change(w2n(n2w 0:word 64))with 0|];lia.
Qed.
End Qdo7.
Module Qdo8.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QU Qam Qa6 Qa3D Qa3E QaN QZ Qaj.
Open Scope N_scope.
Import Qde QJ QaM.
  Theorem Ylaa {F} (s t:state 64 F)bo before state_gas floor tail ret:code s=Yi ->FLOOKUP(globals s) (strlit "bo")=Some(ValWord bo) ->Ya s(strlit "used_before_refund")before ->Ya s(strlit "tx_state_gas_nat")state_gas ->eval s(RField 2(Var Local(strlit "intrinsic")))=Some(ValWord floor) ->evaluate(Yadp tail,s)=(Some(panSem.Return ret),t) ->exists(v last:state 64 F)a b,Yl s bo 0=panSem.Word a/\Yl s bo 8=panSem.Word b/\ reached(Yadp tail)s tail v/\ evaluate(tail,v)=(Some(panSem.Return ret),last) /\ FLOOKUP(globals v)(strlit "bo")=Some(ValWord bo) /\ Yl v bo 0=panSem.Word(a+YTs false(before-state_gas)%w floor)%w/\ Yl v bo 8=panSem.Word(b+state_gas)%w.
Proof.
intros C Bo Before State Floor E.
destruct(Yzh _ _ _ _ _ _ _ _ _ _(reached_root _ s)E)as(args&p&ls&sh&val&z&last&A&L&_&Max&At&Body).
rewrite C in L.
assert(V:val=ValWord(YTs false(before-state_gas)%w floor)).
{ assert(Sub:eval s(Op Sub[Var Local(strlit "used_before_refund");Var Local(strlit "tx_state_gas_nat")])=Some(ValWord(before-state_gas)%w))by(cbn[eval extra.OPT_MMAP];rewrite Before,State;reflexivity).
pose proof A as H;unfold Yado in H;cbn[extra.OPT_MMAP]in H;rewrite Sub,Floor in H;injection H as<-.
exact(Yadk false _ _ _ _ _(dec_clock s)_ _ L Max). }
subst val;set(charged:=YTs false(before-state_gas)%w floor)in*.
pose proof(Yads _ _ _ _ L(set_locals ls(dec_clock s))_ _ C Max)as Inv;unfold Yx in Inv;injection Inv as M G.
lazymatch type of Body with evaluate(_,?start)=_=>set(entry:=start)in*end.
assert(Bo':FLOOKUP(globals entry)(strlit "bo")=Some(ValWord bo))by(change(FLOOKUP(globals z) (strlit "bo")=Some(ValWord bo));rewrite G;exact Bo).
assert(Ch:Ya entry(strlit "tx_regular_gas")charged)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Sg:Ya entry(strlit "tx_state_gas_nat")state_gas)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact State).
destruct(YcV _ _ _ _ _ _ Body)as(u&First&Rest).
destruct(YcV _ _ _ _ _ _ Rest)as(v&Second&End).
destruct(Yadr _ _ _ _ _ _ Bo' Ch First)as(a&Old&NewCell&Other).
destruct(Ybm _ _ _ _ First)as(Loc&Gl).
assert(Bu:FLOOKUP(globals u) (strlit "bo")=Some(ValWord bo))by(rewrite Gl;exact Bo').
assert(Su:Ya u(strlit "tx_state_gas_nat")state_gas)by(unfold Ya;rewrite Loc;exact Sg).
destruct(Yadr _ _ _ _ _ _ Bu Su Second)as(b&Old' &NewCell' &Other').
assert(D:(bo+n2w 0)%w<>(bo+n2w 8)%w)by(intro X;apply(proj1(YdC bo 0 8 ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)))in X;discriminate).
exists v,last,a,b.
split;[unfold Yl;rewrite<-M;exact Old|].
split;[unfold Yl;rewrite<-M;unfold Yl in Old';rewrite Other in Old' by congruence;exact Old'|].
split.
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;exact First]|apply seq_right_run;exact Second]. }
split;[exact End|].
split;[rewrite(proj2(Ybm _ _ _ _ Second));exact Bu|].
split;[unfold Yl;rewrite Other' by exact D;exact NewCell|exact NewCell'].
Qed.
End Qdo8.
Module Qdo9.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QU Qa6 Qa3D Qa3E QZ.
Open Scope N_scope.
Import Qde QJ QaM Qdc Qdo6 Qdo7 Qdo8.
Definition counters {F} (s:state 64 F)bo a b:=FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\ Yl s bo 0=panSem.Word a/\Yl s bo 8=panSem.Word b.
Definition Ylab(gas left bank intrinsic regular sg:word 64):=let launch:=w2n(Yadu gas intrinsic regular)in let reserve:=w2n(Yadv gas intrinsic regular)in w2n bank<=reserve+w2n intrinsic/\ w2n left+w2n bank<=w2n gas/\ exists spill(raw:word 64),w2n left+spill<=launch+w2n regular/\ (raw+bank)%w=n2w(reserve+(w2n intrinsic-w2n regular)+spill) /\ sg=YlaY raw.
Lemma Ylac {F} limit(s t:state 64 F)bo a b gas left bank sg floor intrinsic regular ret:limit<=200000000 ->YlaW limit a b gas ->w2n intrinsic<=w2n gas ->w2n regular<=w2n intrinsic ->w2n regular<=16777216 ->w2n floor<=YlaV gas ->Ylab gas left bank intrinsic regular sg ->code s=Yi ->counters s bo a b ->Ya s(strlit "used_before_refund") (gas-left-bank)%w ->Ya s(strlit "tx_state_gas_nat")sg ->eval s(RField 2(Var Local(strlit "intrinsic")))=Some(ValWord floor) ->evaluate(Yadp charge_tail,s)=(Some(panSem.Return ret),t) ->let u:=w2n(Yadu gas intrinsic regular)-w2n left in exists v last a' b',reached(Yadp charge_tail)s charge_tail v/\ evaluate(charge_tail,v)=(Some(panSem.Return ret),last) /\counters v bo a' b' /\ u<=16777216/\ w2n a'<=limit/\w2n b'<=limit/\ allowance limit a' b'+u<=allowance limit a b.
Proof.
intros Low Room Paid Part Cap Floor(Bank&Left&spill&raw&Rem&Eq& ->)C(Bo&A&B)Gross State Fl E u.
destruct(Ylaa _ _ _ _ _ _ _ _ C Bo Gross State Fl E)as(v&last&x&y&X&Y&R&End&Bv&Xv&Yv).
rewrite A in X;rewrite B in Y;injection X as<-;injection Y as<-.
exists v,last;do 2 eexists;split;[exact R|split;[exact End|split;[exact(conj Bv(conj Xv Yv))|]]].
refine(YlaX _ _ _ _ _ _ _ _ _ _ spill Low Room Paid Part Cap Floor Bank Left Rem _).
apply YlaZ;[| |exact Eq];destruct Room as(_&G);pose proof(proj2(Yadw _ _ _ Paid Cap));lia.
Qed.
End Qdo9.
Module QdoA.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QU Qa6 Qa3D Qa3E QZ.
Open Scope N_scope.
Import Qde QJ QaM Qdc Qdo6 QWs Qak QbY QG Qdo9 QU.
Local Opaque evaluate Yi.
Section Rows.
Context {F:Type} (start:state 64 F) (limit:N) (debit:state 64 F ->N ->Prop).
Definition Ylad(s:state 64 F):=reached QG.entry_call start Yet s.
Definition residual(s:state 64 F)left:=forall bo a b,counters s bo a b ->allowance limit a b<=left.
Definition charge_site s t entry pay:=Ylad s/\ reached QG.entry_call start YdI(dec_clock s) /\ evaluate(YdI,dec_clock s)=(None,t) /\ reached YdI(dec_clock s)Yaf entry/\reached Yaf entry(Yadp charge_tail)pay.
Definition charge_inputs:=forall s t entry pay settled out gas left bank sg floor,charge_site s t entry pay ->reached Yaf entry Yao9 settled ->Ya settled(strlit "gas")gas ->Ya settled(strlit "out")out ->Yl settled out 0=panSem.Word left ->Yl settled out 56=panSem.Word bank ->Ya pay(strlit "used_before_refund") (gas-left-bank)%w ->Ya pay(strlit "tx_state_gas_nat")sg ->eval pay(RField 2(Var Local(strlit "intrinsic")))=Some(ValWord floor) ->exists bo a b intrinsic regular,counters pay bo a b/\YlaW limit a b gas/\ w2n intrinsic<=w2n gas/\w2n regular<=w2n intrinsic/\w2n regular<=16777216/\ w2n floor<=YlaV gas/\Ylab gas left bank intrinsic regular sg/\ debit(dec_clock s) (w2n(Yadu gas intrinsic regular)-w2n left).
End Rows.
End QdoA.
Module QdoB.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QU Qa6 Qa3D Qa3E.
Open Scope N_scope.
Import Qde QJ QaM QWs Qak Qdc Qdo7.
Definition Ylae:prog 64:=If(Cmp Less(loc "tx_state_gas")(panLang.Const(n2w 0))) (Assign Local(strlit "tx_state_gas_nat")(panLang.Const(n2w 0)))panLang.Skip.
Definition Ylaf:exp 64:=Op Add[RField 1(loc "intrinsic");Yao6 72].
Definition Ylag:=Dec(strlit "tx_state_gas")One Ylaf(Dec(strlit "tx_state_gas_nat")One(loc "tx_state_gas")(Seq Ylae(Yadp charge_tail))).
Lemma Ylah:prefix_target(Yaez "tx_state_gas") [strlit "used_before_refund";strlit "out";strlit "intrinsic"]Yao8=Some Ylag.
Proof. reflexivity. Qed.
Lemma Ylai {F} (s t:state 64 F)w:Ya s(strlit "tx_state_gas")w ->Ya s(strlit "tx_state_gas_nat")w ->evaluate(Ylae,s)=(None,t) ->Ya t(strlit "tx_state_gas_nat")(YlaY w) /\memory t=memory s/\ forall k,k<>strlit "tx_state_gas_nat" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof.
intros R S E;destruct(Qi7.YdHB _ _ _ _ _ E)as(v&G&Eq).
unfold loc in G;cbn[eval]in G;unfold Ya in R;rewrite R in G.
change(Some(ValWord(if word_lt w(n2w 0)then n2w 1 else n2w 0:word 64))=Some(ValWord v))in G.
injection G as<-;unfold YlaY.
destruct Eq as[(Z& ->)|(NZ&x&X& ->)].
- destruct(word_lt w(n2w 0));[discriminate Z|auto].
- destruct(word_lt w(n2w 0));[|congruence];injection X as<-.
unfold Ya;cbn[set_var set_locals memory locals];rewrite FLOOKUP_UPDATE.
split;[reflexivity|split;[reflexivity|intros k K;rewrite FLOOKUP_UPDATE;destruct(decide _);congruence]].
Qed.
End QdoB.
Module QdoC.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QU Qa6 QeR Qa1 Qa3D Qa3E QZ.
Open Scope N_scope.
Import Qde QJ QaM QWs Qak Qdc QaD Qdo7.
Import QdoB Qgn.
Theorem Ylaj {F} (s t:state 64 F)ret:evaluate(Yaf,s)=(Some(panSem.Return ret),t) ->exists(settled charge last:state 64 F)out gas left bank state_fee delta,reached Yaf s Yao9 settled/\ Ya settled(strlit "gas")gas/\ Ya settled(strlit "out")out/\ Yl settled out 0=panSem.Word left/\ Yl settled out 56=panSem.Word bank/\ reached Yaf s(Yadp charge_tail)charge/\ Ya charge(strlit "used_before_refund") (gas-left-bank)%w/\ Ya charge(strlit "out")out/\Yl charge out 72=panSem.Word delta/\ eval charge(RField 1(loc "intrinsic"))=Some(ValWord state_fee) /\ Ya charge(strlit "tx_state_gas_nat") (YlaY(state_fee+delta)%w) /\ evaluate(Yadp charge_tail,charge)=(Some(panSem.Return ret),last).
Proof.
intro Run;destruct(checked_prefix _ _ _ _ settlement_path _ _ _ _ _(reached_root _ s)Run)as(u&z&R&_&D).
destruct(YC8 _ _ _ _ _ _ _ _ _ R D)as(v&endst&V&_&Reach&Tail).
destruct(Yxx _ _ _ _ V)as(used& ->).
destruct(Ya8Y _ _ _ _ V)as(mid&bank&A&B& ->).
destruct(Ya8Y _ _ _ _ A)as(gas&left&G&L& ->).
destruct(FLOOKUP(locals u)(strlit "out"))as[[[out]| | ]|]eqn:Ptr;try solve[unfold Yao6,increment in L;cbn[eval extra.OPT_MMAP is_wf_shape]in L;rewrite Ptr in L;discriminate].
destruct(checked_prefix _ _ _ _ Ylah _ _ _ _ _ Reach Tail)as(b&z1&At&Kept&Raw).
assert(Out:Ya b(strlit "out")out).
{ unfold Ya;rewrite(Kept _(or_intror(or_introl eq_refl)));cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ptr. }
destruct(YC8 _ _ _ _ _ _ _ _ _ At Raw)as(val&z2&Add&_&Next&Run2).
destruct(YBt _ _ _ _ Add)as(fee&delta&Fee&DeltaRead& ->).
pose proof(YmE _ _ _ _(Ybg b _ _(n2w 72)Out)DeltaRead)as Cell.
destruct(YC8 _ _ _ _ _ _ _ _ _ Next Run2)as(v&last&Val&_&SeqAt&Run3).
unfold loc in Val;cbn[eval set_var set_locals locals]in Val;rewrite FLOOKUP_UPDATE in Val.
change(Some(ValWord(fee+delta)%w)=Some v)in Val;injection Val as<-.
destruct(YaE Ylae _ _ _ _ eq_refl Run3)as(charge&Clip&End).
destruct(Ylai(set_var(strlit "tx_state_gas_nat")(ValWord(fee+delta)%w)(set_var(strlit "tx_state_gas")(ValWord(fee+delta)%w)b))charge(fee+delta)%w ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)Clip)as(Sg&Mem&Slots).
exists u,charge,last,out,gas,left,bank,fee,delta;repeat first[assumption|split].
- exact(YmE _ _ _ _(Ybg u _ _(n2w 0)Ptr)L).
- exact(YmE _ _ _ _(Ybg u _ _(n2w 56)Ptr)B).
- eapply reached_child;[exact SeqAt|apply seq_right_run;exact Clip].
- unfold Ya;rewrite Slots by discriminate;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(FLOOKUP(locals b)(strlit "used_before_refund")=Some(ValWord(gas-left-bank)%w));rewrite(Kept _(or_introl eq_refl));cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold Ya;rewrite Slots by discriminate;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Out.
- unfold Yl;rewrite Mem;exact Cell.
- unfold loc;cbn[eval];rewrite Slots by discriminate;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fee.
Qed.
End QdoC.
Module QdoD.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN Qa6 Qa3D Qa3E.
Open Scope N_scope.
Import QJ QaM Qdc Qdo7 QbY Qdo9.
Local Opaque evaluate Yi.
Import Qdo7.
Definition on_return(gas left bank intrinsic regular fee delta:word 64):=w2n fee=w2n intrinsic-w2n regular/\ w2n bank<=w2n(Yadv gas intrinsic regular)+w2n intrinsic/\ w2n left+w2n bank<=w2n gas/\ exists spill,w2n left+spill<=w2n(Yadu gas intrinsic regular)+w2n regular/\ (delta+bank)%w=n2w(w2n(Yadv gas intrinsic regular)+spill).
Lemma Ylak gas left bank intrinsic regular fee delta:on_return gas left bank intrinsic regular fee delta ->Ylab gas left bank intrinsic regular(YlaY(fee+delta)%w).
Proof.
intros(E&B&L&spill&Rem&S).
split;[exact B|split;[exact L|exists spill,(fee+delta)%w;split;[exact Rem|split;[|reflexivity]]]].
rewrite<-WORD_ADD_ASSOC,S.
rewrite<- (n2w_w2n fee)at 1;rewrite word_add_n2w,E;f_equal;lia.
Qed.
Section Rows.
Context {F:Type} (start:state 64 F) (limit:N) (debit:state 64 F ->N ->Prop).
End Rows.
End QdoD.
Module QdoE.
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
Import QT QN QJ QDx QbY Qaz Qap Qaj Qac QQ Qar Qai Qc7 Qaa Qak QG.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q8A QvC Qdo9 QZ QaZO Qmz Qix Qag.
Theorem Ylal {F}(start s t:state 64 F)lower k:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YdI s ->lower<=clock s ->evaluate(YdI,s)=(None,t) ->source_work YE YdI s=Some k ->exists entry z rv,reached YdI s Yaf entry/\ evaluate(Yaf,entry)=(Some(panSem.Return rv),z) /\ (forall bo a b,counters entry bo a b<->counters s bo a b) /\Yx t=Yx z.
Proof.
intros M B Prior Saved At Time Run Work.
destruct(YS7 Yew5 YdI start s lower decoder_after_block_record M B Prior Saved At Time)as(bo&initial&Bo&_).
destruct(Yew6 start s lower bo M B Prior Saved At Time Bo)as(hp&fp&sp&Ptr&Ord&Room).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YaiE s t k(proj1 Ms)Run Work)as(d&dz&en&z&tx&rv&cost&proc&Decode&_&_&Dom&Code&InMem&OutMem&EndMem&Exec&_&_&Reach&_).
assert(Md:mapped d)by(split;[rewrite Code;apply Ms|rewrite Dom;apply Ms]).
assert(Pd:YaI d hp fp sp)by(unfold YaI;rewrite(f_equal snd InMem:globals d=globals s);exact Ptr).
exists en,z,rv;split;[exact Reach|split;[exact Exec|split;[|exact EndMem]]].
assert(Ge:FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo)).
{ rewrite(f_equal snd OutMem:globals en=globals dz).
rewrite(Yap _ _(proj1 output_tail_keeps_record) (_,d)(proj1 Md)(eq_refl:keeps_key(strlit "bo")Ycw1 Ym9=true)_ _ Decode).
rewrite<-(f_equal snd InMem:globals d=globals s)in Bo;exact Bo. }
assert(Con:forall off,off+8<=88 ->Yl en bo off=Yl s bo off).
{ intros off Small;unfold Yl.
destruct(YcqC d dz hp fp sp tx(bo+n2w off)%w Md Pd Ord ltac:(rewrite Yo by(pose proof(w2n_lt hp);lia);lia)Decode)as(_&_&_&_&Keep).
rewrite(f_equal fst OutMem:memory en=memory dz),Keep.
exact(f_equal(fun g=>fst g(bo+n2w off)%w)InMem). }
intros p a b;unfold counters;rewrite Ge,Bo;split;intros(H&A&B0);injection H as<-; [rewrite(Con 0 ltac:(lia))in A;rewrite(Con 8 ltac:(lia))in B0|rewrite(Con 0 ltac:(lia)),(Con 8 ltac:(lia))];auto.
Qed.
End QdoE.
Module QdoF.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN Qa6 Qa3D Qa3E.
Open Scope N_scope.
Import Qde QJ QaM Qdo6 Qak QbY QG Qdo9.
Local Opaque evaluate Yi.
Import Parameters.
Section LocalCharge.
Context {F:Type} (start:state 64 F) (limit:N) (debit:state 64 F ->N ->Prop).
Definition body_tail:=forall entry z ret pay last v fin bo a b,reached QG.entry_call start Yaf entry ->evaluate(Yaf,entry)=(Some(panSem.Return ret),z) ->reached Yaf entry(Yadp charge_tail)pay ->evaluate(Yadp charge_tail,pay)=(Some(panSem.Return ret),last) ->reached(Yadp charge_tail)pay charge_tail v ->evaluate(charge_tail,v)=(Some(panSem.Return ret),fin) ->counters v bo a b ->counters z bo a b.
Definition funded(s:state 64 F)fuel:=exists bo a b,counters s bo a b/\ w2n a<=limit/\ w2n b<=limit/\ allowance limit a b<=fuel.
End LocalCharge.
End QdoF.
Module QdoG.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN Qa6 Qa3D Qa3E.
Open Scope N_scope.
Import QJ QaM QbY.
Local Opaque evaluate Yi.
Import Parameters.
Import QVe.
Import extra.
Lemma Ylam {F}(s t:state 64 F):evaluate(YdI,dec_clock s)=(None,t) ->2<=clock s.
Proof.
intros E;destruct(N.eq_dec(clock(dec_clock s))0)as[Zero|Pos];[|change(clock s-1<>0)in Pos;lia].
unfold YdI in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate E].
rewrite Zero in E;discriminate E.
Qed.
Section History.
Context {F:Type} (start:state 64 F) (limit:N) (debit:state 64 F ->N ->Prop).
End History.
End QdoG.
Module QdoH.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QQ QaP Qad QJ QG QaT QkC QbY Qac QaEx Qh5 Qaz Qap Qab Qai.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QN QT QG QQ QJ Qai Qe4 QiD Qfy Qgf QVt.
Open Scope N_scope.
Import QN QT QG QQ QJ Qai Qe4 QiD Qfy QVt QdJ4 QdJ5 Qgf QaR QbZ QdJP Qc6 QcM.
Open Scope N_scope.
Local Opaque inner_limit YgE evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import Qad.
Import Qdl1 QdJP Qdkx Qdo4.
Definition env:=state 64 HostMemory.HostMemory.
Import QGu QaR QcW.
Local Opaque evaluate.
Lemma Ylan(start s t:env)ds js:mapped start ->base_addr start=n2w 2701131776 ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->block_transactions s t ds js ->reached QG.entry_call start Yet s ->N.of_nat(List.length ds)+heap_rank t<=heap_rank s.
Proof.
intros M B U P Trace;induction Trace;intro At.
- cbn[List.length N.of_nat];lia.
- unfold Yan in H.
destruct(eval s tx_guard)as[[[w]| | ]|]eqn:G;try discriminate H.
apply Bool.andb_true_iff in H as[Nz Tick].
apply Bool.negb_true_iff in Nz,Tick;apply N.eqb_neq in Tick.
assert(Ne:w<>n2w 0)by(intro Eq;subst w;discriminate Nz).
assert(Row:reached QG.entry_call start YdI(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;eassumption||lia]).
assert(Next:reached QG.entry_call start Yet u).
{ eapply reached_child;[exact At|eapply while_next_run with(w:=w)(r:=None);[exact G|exact Ne|lia|exact H0|left;reflexivity]]. }
destruct(iteration_grows start(dec_clock s)u M B U P Row H0)as(Lo&Up).
pose proof(heap_rank_step s u Lo Up).
specialize(IHTrace Next);cbn[List.length];rewrite Nat2N.inj_succ;lia.
Qed.
Theorem Ylao input ctxt s0 k s t n:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->base_addr start=n2w 2701131776 ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->reached QG.entry_call start Yet s ->evaluate(Yet,s)=(None,t) ->Ya s(strlit "i") (n2w 0) ->Ya s(strlit "ntx")n ->YeQ n - YeQ(n2w 0)<=8279.
Proof.
intros D start M Base U P At Run I Ntx.
destruct(YaC YE Yet s)as[j Work].
destruct(proj2(YaiG s t None j(proj1(path_mapped _ _ _ _ M At))Run Work)eq_refl)as(ds&js&Trace&_).
rewrite<-(Ycp9 _ _ _ _ _ _ Trace I Ntx).
pose proof(Ylan _ _ _ _ _ M Base U P Trace At)as Bound.
destruct(YlWV input ctxt s0 k s D M U P At)as(hp&Ph&Low&High).
assert(Cap:heap_rank s<=8279).
{ unfold heap_rank,row_bytes;rewrite(YkVr s hp Ph);change(w2n Yy)with 2952790016.
transitivity((2952790016-2717909712)/28368);[apply N.Div0.div_le_mono;lia|vm_compute;discriminate]. }
lia.
Qed.
End QdoH.
Module QdoI.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QagW QJ SiteTracker QG Qah QQ Qb7 QcE QU Qaw QT QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import lemmas.
Import finite_map.
Import panLang.
Import QdoH QaXJ QoW QbY QcW QaO.
Theorem Ylap input ctxt s0 k init last w:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start ->reached QG.entry_call start(Seq Yet YfC)init ->evaluate(Yet,init)=(None,last) ->Ya last(strlit "ntx")w ->w2n w<=8279.
Proof.
intros D start Sites At Run End.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Yf6 start M(Yac _ _ _ D)(Yf7 _(proj1 M)Sites))as[Pr Sv].
destruct(YcpL start init M At)as(u&Pub&_&Eq).
assert(Ntx:Ya init(strlit "ntx")w).
{ unfold Ya in End;rewrite(Ybf(strlit "ntx")Yet eq_refl init last None Run I)in End;exact End. }
assert(N:Ya u(strlit "ntx")w)by(unfold Ya;rewrite<-Eq;exact Ntx).
pose proof(YcpD start init M At)as First.
assert(Head:reached QG.entry_call start Yet init)by(eapply reached_child;[exact At|apply seq_left_run]).
pose proof(Ylao input ctxt s0 k init last w D M(Yac _ _ _ D)Pr Sv Head Run First Ntx)as Small.
destruct(YdTJ start u w M Pub N)as(s&si&AtS&Late&Si&Transfer).
destruct(YdTL input ctxt s0 k 0 D Pr Sv s si AtS(N.le_0_l _)Si)as(hp&fp&sp&pl&P&O&SiFit&Obj&PlFit&n&Bound&Word).
pose proof(Transfer _ _ _ _ P O SiFit Obj PlFit)as Stored;unfold Yl in Stored;rewrite Word in Stored;injection Stored as<-.
clear -Small Bound. change(YeQ(n2w 0))with 9223372036854775808 in Small. unfold YeQ in Small.
change(INT_MIN 64)with 9223372036854775808 in Small.
change(dimword 64)with 18446744073709551616 in Small.
rewrite !w2n_n2w in*;change(dimword 64)with 18446744073709551616 in*.
change(2^32)with 4294967296 in Bound.
rewrite(N.mod_small n)in Small by lia. rewrite N.mod_small in Small by lia.
rewrite N.mod_small by lia;lia.
Qed.
End QdoI.
Module QdoJ.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QJ SiteTracker QG Qb7 QU QT.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import lemmas.
Import finite_map.
Import panLang.
Import QbY QaO.
Import QdoI Qdno Qddw QaX.
Definition Ylaq(p:prog 64):=match p with|Seq panLang.Skip(DecCall _ _ f _ _)=>bool_decide(f=strlit "build_block_access_list_rlp") |_=>false end.
Definition rights:=List.repeat seq_second 5.
Lemma list_route:unique_route(seq_second::rights)Ylaq(Seq Yet YfC)YFn.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition before(j:nat):=match rest_after j YfC with Seq a _=>a|_=>panLang.Skip end.
Lemma Ylar {F} p q ds(s u:state 64 F):framed(strlit "ntx")p=true ->follows_route(seq_second::ds) (Seq p q)s YFn u ->YlZy s ->exists t,follows_route ds q t YFn u/\YlZy t.
Proof.
intros Frame(body&t&Eq&Step&Rest)Small.
change(Some q=Some body)in Eq;injection Eq as<-.
exists t;split;[exact Rest|].
inversion Step;subst;try assumption.
intros w Ntx;apply Small;unfold Ya in*.
match goal with Run:evaluate(_,_)= (None,_) |- _=>rewrite<-(Ybf _ _ Frame _ _ None Run I);exact Ntx end.
Qed.
Theorem Ylas input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start ->reached QG.entry_call start YFn u ->YlZy u.
Proof.
intros D start Sites Site.
destruct(YeW _ _ _ _ start u list_route(evaluate_decls_functions _ guestAst s0 D)Site)as(init&At&body&last&Eq&Edge&Tail).
change(Some YfC=Some body)in Eq;injection Eq as<-.
assert(Run:evaluate(Yet,init)=(None,last))by(inversion Edge;subst;assumption).
assert(Small:YlZy last)by(intros w W;exact(Ylap input ctxt s0 k init last w D Sites At Run W)).
destruct(Ylar(before 0%nat) (rest_after 1%nat YfC) (List.repeat seq_second 4)_ _ eq_refl Tail Small)as(t1&R1&S1).
destruct(Ylar(before 1%nat) (rest_after 2%nat YfC) (List.repeat seq_second 3)_ _ eq_refl R1 S1)as(t2&R2&S2).
destruct(Ylar(before 2%nat) (rest_after 3%nat YfC) (List.repeat seq_second 2)_ _ eq_refl R2 S2)as(t3&R3&S3).
destruct(Ylar(before 3%nat) (rest_after 4%nat YfC) (List.repeat seq_second 1)_ _ eq_refl R3 S3)as(t4&R4&S4).
destruct(Ylar(before 4%nat) (rest_after 5%nat YfC) (List.repeat seq_second 0)_ _ eq_refl R4 S4)as(t5&R5&S5).
change(YFn=YFn/\ t5=u)in R5;destruct R5 as(_& ->);exact S5.
Qed.
End QdoJ.
Module QdoK.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgy QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QcH Qac Qhf QaJ QbY QdW Qb8 QhF QdG Qab Qcg Qay Qhi QaZM QeB QaZP QaE.
Definition journal_output_regions key log bo arr b n:=YL7 key bo arr b n \/ (b=log/\n=YP).
Import Qk7.
Definition Ylat {F}(start:state 64 F):=forall b bs,reached QG.entry_call start YaO b ->FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) ->w2n bs<=2732371776.
Theorem journal_floor input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->forall st,reached QG.entry_call start YaO st ->YaK 2717909712(globals st) /\ (Ylat start \/YaK 2749148992(globals st)).
Proof.
intros D start Sys Cut U P st Seen;destruct(YcxX input ctxt s0 k sys lower D Sys Cut U P)as(b&hdr&bo&arr&Visit&Next&Layout&Gap&Out).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yctu Yk7 Yon b sys(path_mapped _ _ _ _ M Visit)Next)as(first&At&Frame&Which).
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Root.
assert(L:YJL first hdr bo)by(change(YJL(Yj first)hdr bo);rewrite Frame;exact Layout).
assert(O:Yph first bo(w2n arr+128)[(56,arr);(64,n2w 0)])by(change(Yph(Yj first)bo(w2n arr+128)[(56,arr);(64,n2w 0)]);rewrite Frame;exact Out).
destruct L as(Bog&Low&Floor&Table).
destruct(Ym4 input ctxt s0 k first _ first D Root(reached_root _ _))as(bs&B&K).
pose proof Table as(q&tab&G&Slot&Sp&TabGap&Fit&_&Tight&Empty);rewrite B in G;injection G as<-.
set(key:=YD bs)in*.
assert(Initial:YcB first key)by(exists bs,tab;exact(conj B(conj Slot(conj Sp(conj TabGap(conj Tight(conj Empty(conj Tight Empty)))))))).
destruct(proj1(proj2(proj2 O)))as(hp&H&Fits&High).
destruct(Ycxe input ctxt s0 k first lower D Root ltac:(destruct Which as[->|(v&m&u&R&_&Eq&_&Reach)];[exact Cut|pose proof(evaluate_clock _ _ _ _ R);pose proof(Yay _ _ _ _ Reach);lia])U P)as(key0&log&bo0&Sk&J&Cap&Bo0&Before&Past).
rewrite K in Sk;injection Sk as<-;rewrite Bog in Bo0;injection Bo0 as<-.
pose proof(Yfo start st b(proj1 M)Seen Visit)as ->.
assert(Limit:w2n log+16777216<=w2n bo)by exact Past.
assert(HighFloor:YaK 2717909712(globals b)).
{ change(YaK 2717909712(globals(Yj b)));rewrite<-Frame.
exists hp;split;[exact H|split;[|exact High]].
change(2701132496<=w2n bs)in Sp;lia. }
split;[exact HighFloor|]. destruct(N.le_gt_cases(w2n bs)2732371776)as[Small|Large].
- left;intros x r X R. pose proof(Yfo start x b(proj1 M)X Visit)as ->.
change(FLOOKUP(globals(Yj b))(strlit "bs")=Some(ValWord r))in R;rewrite<-Frame in R.
change(FLOOKUP(globals first)(strlit "bs")=Some(ValWord r))in R;rewrite B in R;injection R as<-;exact Small.
- right;change(YaK 2749148992(globals(Yj b)));rewrite<-Frame.
exists hp;split;[exact H|split;[lia|exact High]].
Qed.
End QdoK.
Module QdoL.
Import words.
Import lemmas.
Import asm.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QU QZ Qab QaM QaX QaP Qau QaCn ProtectedGlobal Qap Qaz.
Import QN QT QQ QJ Qe4 Qfy Qgf QyB.
Open Scope N_scope.
Import QN QT QQ QJ Qe4 Qfy QyB QdIu QdJ4 QdJ5 Qgf.
Open Scope N_scope.
Import QbY QdJ4 QdJ6 QdJC Qi2 Qbf FrameIterationWork.
Import QU QQ QdIn ProtectedGlobal Qap Qaz QbZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Qa8 Qau QT QU QQ QN Qhl Qab QaT QJ.
Import Qeg.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import Qit QZ QaP.
Import QbL QaM.
Import Qb4 QqJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation listing:=(listed(YkSI++YkSG)).
Import QmF Qasa QTf Qll.
Open Scope N_scope.
  Import QdXa.
Definition merge_program:prog 64:=Yh guestFn_merge_tx_into_block.
Definition cap_stage(p:prog 64):bool:=match p with Dec k _(panLang.Load One _)(Dec i _ _ _)=>bool_decide(k=strlit "cap") &&bool_decide(i=strlit "i")|_=>false end.
Fixpoint stage_of(p:prog 64):prog 64:=if cap_stage p then p else match p with Seq _ q|Dec _ _ _ q=>stage_of q|_=>Skip end.
Definition merge_stage:prog 64:=Eval vm_compute in stage_of merge_program.
Definition merge_scan:prog 64:=match merge_stage with Dec _ _ _(Dec _ _ _(Seq l _))=>l|_=>Skip end.
Definition merge_round:prog 64:=match merge_scan with While _ b=>b|_=>Skip end.
Local Abbreviation merge_guard:=(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap"))).
Local Abbreviation finish:=(panLang.Return(Const(n2w 0))).
Example merge_stage_shape:merge_stage=Dec(strlit "cap")One(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)])) (Dec(strlit "i")One(Const(n2w 0))(Seq(While merge_guard merge_round)finish)).
Proof. reflexivity. Qed.
  Definition merge_callee(x:N)(f:mlstring):option N:=if decide(f=strlit "htab_union_into")then Some x else if decide(f=strlit "htab_item")then Some 53 else if decide(f=strlit "htab_get")then Some 1255862677210 else if decide(f=strlit "htab_new")then Some 441 else if decide(f=strlit "htab_set")then Some 51638118288547 else None.
  Definition merge_step:N:=52893980966300.
Definition merge_counted n M:N:=100+5*union_counted n+(merge_step+union_counted n)*M.
Lemma merge_listing f n x:merge_callee x f=Some n ->f<>strlit "htab_union_into" ->listing f=Some n.
Proof.
unfold merge_callee;intros H N;destruct(decide _)as[E|_];[contradiction|].
repeat(destruct(decide _)as[->|_];[injection H as<-;vm_compute;reflexivity|]);discriminate H.
Qed.
Lemma unmarked {F}(valid:prog 64 ->state 64 F ->Prop):forall p,region_checks valid no_marks p.
Proof.
fix rec 1;intros p;destruct p;cbn[region_checks no_marks];try exact Logic.I;try solve[apply rec|split;apply rec].
destruct o as[[dst[[tag[key h]]|]]|];try exact Logic.I;apply rec.
Qed.
Section Count.
Context {F:Type}(s:state 64 F)(n:N).
Definition union_sites(n:N):Prop:=forall u,reached merge_program s Yw4 u ->exists src c,Ya u(strlit "src")src/\Yl u src 24=panSem.Word c/\w2n c<=n.
Lemma merge_env:n<2^63 ->union_sites n ->@Yh1 F merge_program s(merge_callee(union_counted n)).
Proof.
intros Small Sites f ps p sh k D P;destruct(decide(f=strlit "htab_union_into"))as[->|N].
- unfold merge_callee in P;destruct(decide _)as[_|X]in P;[injection P as<-|contradiction].
assert(E:p=Yw4).
{ assert(D0:FLOOKUP Yi(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(Yw4,One)))by(vm_compute;reflexivity).
rewrite D0 in D;injection D as _<- _;reflexivity. }
subst p;intros u r t k At M;destruct(Sites u At)as(src&c&Src&C&Le).
exact(counted_union_work u src c n M Src C Le Small r t k).
- exact(Ydz _ _ _ _(YF8 _ _ _ _ _ D(merge_listing f k _ P N))).
Qed.
Definition outer_entries(M:N):Prop:=forall u v,reached merge_program s merge_stage u ->eval u(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)]))=Some v ->exists c,v=ValWord c/\w2n c<=M.
Lemma round_quote x:exists k,region_quote no_marks no_loops(merge_callee x)merge_round=Some k/\k+4<=merge_step+x.
Proof.
eexists;split;[cbv -[N.max N.add N.mul];reflexivity|unfold merge_step;lia].
Qed.
Lemma round_budget:n<2^63 ->union_sites n ->YbY merge_program s merge_round(merge_step+union_counted n-4).
Proof.
intros Small Sites;destruct(round_quote(union_counted n))as(k&Q&Le).
intros u r t j At M E Good W.
pose proof(YMZ merge_program s no_marks _ _ _(merge_env Small Sites)(unmarked _ _)Q u r t j At M E Good W);lia.
Qed.
Lemma stage_budget M:n<2^63 ->union_sites n ->outer_entries M ->YbY merge_program s merge_stage(20+(merge_step+union_counted n)*M).
Proof.
intros Small Sites Outer u r t k At Map;revert r t k.
assert(Go:Qb4.Ybr u merge_stage(20+(merge_step+union_counted n)*M));[|exact Go].
pose proof At as At0;rewrite merge_stage_shape in At0|-*.
set(row:=merge_step+union_counted n)in*.
assert(Exact:Qb4.Ybr u(Dec(strlit "cap")One(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)])) (Dec(strlit "i")One(Const(n2w 0))(Seq(While merge_guard merge_round)finish))) ((1+operand_steps(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)]):exp 64))+((1+operand_steps(Const(n2w 0):exp 64))+ (1+((YE(While merge_guard merge_round)+(YE(While merge_guard merge_round)+(row-4))*M)+2))))).
{ apply YkTx;intros v V.
destruct(Outer u v At V)as(c& -> &Le).
pose proof(reached_child _ _ _ _ _ _ At0(dec_run _ _ _ _ _ _ V eq_refl))as A1.
apply YkTx;intros z Z;cbn[eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ A1(dec_run(strlit "i")One(Const(n2w 0))(Seq(While merge_guard merge_round)finish)(set_var(strlit "cap")(ValWord c)u)(ValWord(n2w 0))eq_refl eq_refl))as A2.
set(x:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord c)u))in*.
assert(Mx:mapped x)by exact Map.
apply(YGq _ finish _ 2 x Mx);[|exact(@Yeg F _ YF8 finish 2 eq_refl)].
intros r t k Run Good W.
pose proof(reached_child _ _ _ _ _ _ A2(seq_left_run _ _ _))as A3.
eapply N.le_trans;[|apply N.add_le_mono_l,N.mul_le_mono_l;exact(N.le_trans _ _ _(Ye5h c)Le)].
refine(@Ye5i F merge_program s(strlit "i")(strlit "cap")merge_round(row-4)(fun _=>True)_ _ _ _ x t(n2w 0)c r k A3 Mx Logic.I _ _ _ Run Good W).
- intros;exact Logic.I.
- intros;exact Logic.I.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- unfold x,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- unfold x,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros st v Rs Ms _ _ _ _ r1 t1 j1 E1 G1 W1;exact(round_budget Small Sites st r1 t1 j1 Rs Ms E1 G1 W1). }
intros r t k Run Good W;pose proof(Exact r t k Run Good W)as B.
assert(S1:operand_steps(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)]):exp 64)=4)by reflexivity.
assert(S2:operand_steps(Const(n2w 0):exp 64)=1)by reflexivity.
assert(S3:YE(While merge_guard merge_round)=4)by reflexivity.
rewrite S1,S2,S3 in B;assert(4<=row)by(unfold row,merge_step;lia).
replace(4+(row-4))with row in B by lia;lia.
Qed.
Definition stage_mark(k:N)(p:prog 64):option N:=if cap_stage p then Some k else None.
Lemma program_quote k x:exists m,region_quote(stage_mark k)no_loops(merge_callee x)merge_program=Some m/\m<=80+5*x+k.
Proof.
eexists;split;[cbv -[N.max N.add N.mul];reflexivity|lia].
Qed.
  Theorem merge_counted_work M:mapped s ->n<2^63 ->union_sites n ->outer_entries M ->Qb4.Ybr s merge_program(merge_counted n M).
Proof.
intros Map Small Sites Outer r t j E Good W.
set(k:=20+(merge_step+union_counted n)*M).
destruct(program_quote k(union_counted n))as(m&Q&Le).
assert(Marks:region_checks(reached merge_program s)(stage_mark k)merge_program).
{ apply YRQ;intros q c In.
assert(L:marked_regions(stage_mark k)merge_program=[(merge_stage,k)])by reflexivity.
rewrite L in In;destruct In as[X|[]];injection X as<- <-;exact(stage_budget M Small Sites Outer). }
pose proof(YMZ merge_program s(stage_mark k)_ _ _(merge_env Small Sites)Marks Q s r t j(reached_root _ _)Map E Good W)as B.
unfold merge_counted,k in*;lia.
Qed.
End Count.
End QdoL.
Module QdoM.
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
Import Qj7 QN QT QJ.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_merge_tx_into_block).
Import asm.
Import Qar4 QEK Qarv QMw Qeg.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QWU QaT Qa0 QEK Qfy QaM Qab QdIW QQ Qcq Qau Qa8.
Local Opaque Yi evaluate.
Import Qw1 Qay Qhj QdQq QdQs QdL4 QdL9 QG Qb4 Qac.
Theorem wd_merge_bound {F}(initial x:state 64 F)bs pl rows n bo arr tx log builder:mapped initial ->reached QG.entry_call initial merge_program x ->Ya3 x bs pl rows n bo arr tx log builder ->Yqk x ->Ybr x merge_program QdXa.YlBt.
Proof.
intros M A Tables Empty.
destruct(Ykzr x bs pl rows n bo arr tx log builder Tables)as(hp&old&fresh&Top&_).
pose proof(Ykzy initial x hp _ bs tx _ old fresh M A Top Empty)as Zero.
pose proof(YkjN initial x hp _ bs tx _ old fresh M A Top Zero)as Sites.
exact(QdoL.merge_counted_work x 3145727 0(path_mapped _ _ _ _ M A)ltac:(vm_compute;reflexivity)Sites Zero).
Qed.
End QdoM.
Module QdoN.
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
Import QdY Qfb Qik Qga Qoe Qlx Qn1 QkI QJ QQ QN QT Qb4.
Open Scope N_scope.
Import QdhH.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Import QbQ Qaz Qap Qbt.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
  Definition count_new:N:=Eval vm_compute in Qdbc.count_steps Qs5.Yhd.
Definition item_new:N:=Eval vm_compute in Qdbd.item_cost.
Definition fully_new:N:=Eval vm_compute in Qdbd.decode_cost.
Definition lookup_new:N:=Eval vm_compute in Q78.trie_lookup_price.
  Definition leaf_new:N:=QdYQ.leaf_steps.
Lemma leaf_new_price F:@Yb9 F YE(Yh guestFn_ws_account_leaf)leaf_new.
Proof. exact(QdYQ.Y5T F). Qed.
Definition decoder_rows:=[(strlit "ws_account_leaf",leaf_new);(strlit "trie_lookup",lookup_new);(strlit "rlp_list_count",count_new);(strlit "rlp_item",item_new);(strlit "rlp_decode_fully",fully_new)].
Section Rows.
Context {F:Type} (root:prog 64) (start:state 64 F).
Lemma decoder_given:List.Forall(Ya0 root start)decoder_rows.
Proof.
unfold decoder_rows;repeat apply List.Forall_cons;[..|apply List.Forall_nil].
- refine(Qkw.YdM root start "ws_account_leaf" _ leaf_new _(Ydz _ _ _ _(leaf_new_price F)));vm_compute;reflexivity.
- refine(Qkw.YdM root start "trie_lookup" _ lookup_new _(Ydz _ _ _ _(Q78.trie_lookup_work F)));vm_compute;reflexivity.
- refine(Qkw.YdM root start "rlp_list_count" _ count_new _(Ydz _ _ _ _(Qdbd.count_price F)));vm_compute;reflexivity.
- refine(Qkw.YdM root start "rlp_item" _ item_new _(Ydz _ _ _ _(Qdbd.item_price F)));vm_compute;reflexivity.
- refine(Qkw.YdM root start "rlp_decode_fully" _ fully_new _(Ydz _ _ _ _(Qdbd.decode_price F)));vm_compute;reflexivity.
Qed.
End Rows.
Definition wd_clear:=(strlit "destroy_storage",8000000000000)::(strlit "decode_account_from_leaf",Qdiv.leaf_cost)::(strlit "htab_set",6349299548827)::decoder_rows.
Definition names_wd:=List.map strlit["record_pre_state_read";"jset";"set_account";"ws_get_account_optional";"get_pre_state_account_optional";"get_account_optional";"get_account";"destroy_account";"modify_state_commit"].
Definition wd_map P:=List.fold_left(Ykek P)names_wd(YDV P).
Lemma wd_env_ok {F} root(start:state 64 F)P:List.Forall(Ya0 root start)P ->Yh1 root start(YaN(wd_map P)).
Proof.
intro G;unfold wd_map;apply(YkVH(Ykek P) (fun w=>Yh1 root start(YaN w)) (fun w f=>Y0W root start P w f)).
exact(YMC root start P G).
Qed.
Definition wd_cost P(p:prog 64):option N:=option_map Qfb.rc(Qga.cost(Qfb.known(wd_map P)sharp_rows)Yey 40 p[]).
Definition wd_credit_quote:=wd_cost wd_clear credit_body.
Definition wd_credit_price:N:=Eval vm_compute in match wd_credit_quote with Some n=>n|None=>0 end.
Print wd_credit_price.
Example wd_credit_check:wd_cost wd_clear credit_body=Some wd_credit_price.
Proof. vm_compute;reflexivity. Qed.
Lemma wd_cost_sound {F} root(start:state 64 F)P p n:List.Forall(Ya0 root start)P ->wd_cost P p=Some n ->YbY root start p n.
Proof.
intros G Q;unfold wd_cost in Q;destruct(Qga.cost _ _ _ _ _)as[o|]eqn:C;[injection Q as<-|discriminate Q].
exact(Qga.YakI root start YoV Yey YGc Yken sharp_rows _ 40 _ o(YP5 F) (wd_env_ok _ _ _ G)C).
Qed.
Local Opaque wd_cost.
Lemma wd_create {F}(s:state 64 F):mapped s ->YlSb credit_body s ->Qb4.Ybr s credit_body wd_credit_price.
Proof.
intros M D.
assert(G:List.Forall(Ya0 credit_body s)wd_clear).
{ constructor;[|constructor;[|constructor;[|apply decoder_given]]].
intros ps p sh Lookup.
assert(E:FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(Yh guestFn_destroy_storage,One)))by(vm_compute;reflexivity).
cbn[fst]in Lookup;rewrite E in Lookup;injection Lookup as<- <- <-.
intros u r t k At _;exact(D u At r t k).
refine(Qkw.YdM credit_body s "decode_account_from_leaf" _ _ _(Ydz _ _ _ _(@Qdiv.account_price F))).
vm_compute;reflexivity.
refine(Qkw.YdM credit_body s "htab_set" _ _ _(Ydz _ _ _ _(QdVI.YUS F))).
vm_compute;reflexivity. }
intros r t k;exact(wd_cost_sound credit_body s wd_clear credit_body wd_credit_price G wd_credit_check s r t k(reached_root _ _)M).
Qed.
End QdoN.
Module QdoO.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Qbt Qap Qaz.
Import string.
Import mlstring.
Import Ast.
Import Qbt Qap Qaz QT.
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
Import QN QT.
Open Scope N_scope.
Import Qap Qaz QbQ Qbf Qbt FrameIterationWork QJ QbZ.
Import QaM QdY Qfb Qik Qga Qoe QdJH Qgf.
Import list.
Import finite_map.
Import SourceSemantics.
Import QcM Qxb.
Open Scope N_scope.
Import QbZ QDw.
Open Scope N_scope.
Import IRPreSettled QdKg QdKh Qfb Qga QdJH.
Local Opaque evaluate Yi guestAst source_work.
Import Qfy.
Import QdVI QdXZ Qpn QbQ.
Definition Ylau:=(fst accounted|+ (strlit "htab_set",YLk)).
Definition YJQ:=Ydp(YaN Ylau) (Yh guestFn_get_code).
Definition code_price:=Eval vm_compute in match YJQ with Some n=>n|None=>0 end.
Print code_price.
Eval vm_compute in List.map(fun f=>YaN Ylau(strlit f))["memeq";"htab_get";"sk_make";"ws_get_code";"htab_set"].
Lemma code_budget {F}:@Yb9 F YE(Yh guestFn_get_code)code_price.
Proof.
refine(Yeg _(YlM _ _ _ _ _ _(proj1(accounted_good F))set_declared(YUS F))_ _ _).
vm_compute;reflexivity.
Qed.
End QdoO.
Module QdoP.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbt Qap QT QU Qbf QbQ QdY Qfb Qik Qga Qoe Qlx Qn1 QdKg.
Open Scope N_scope.
Import QXC Qaz QbZ Qap QT Qbt Qbf QbQ Qva QpJ QTU Qasa QaM QU QiD QJ Qfy QxN QB8.
Open Scope N_scope.
  Definition credited:=YoV|+ (strlit "ws_account_leaf",QdYQ.leaf_steps) |+ (strlit "decode_account_from_leaf",QdZ9.leaf_cost) |+ (strlit "htab_set",QdVI.YLk) |+ (strlit "get_code",QdoO.code_price).
Lemma credited_good F:@Yds F(YaN credited).
Proof.
unfold credited.
eapply QFh.YkTk;[|vm_compute;reflexivity|exact(@QdoO.code_budget F)].
eapply QFh.YkTk;[|vm_compute;reflexivity|exact(QdVI.YUS F)].
eapply QFh.YkTk;[| |exact(@QdZ9.account_price F)].
- eapply QFh.YkTk;[exact YGc| |exact(QdYQ.Y5T F)].
vm_compute;reflexivity.
- vm_compute;reflexivity.
Qed.
Definition account_plan:list step:=[Sink 300 "ws_get_account_optional";Row 40 "u256_byte_length" [top];Sink 300 "htab_item";Sink 300 "lst_new";Sink 300 "lst_push";Sink 300 "bal_ensure_account";Row 40 "memcpy" [top;top;(40,40)];Row 40 "memcpy" [top;top;(24,24)];Row 40 "memcpy" [top;top;(16,16)];Row 60 "lst_upsert_idx" [top;(40,40);top];Row 60 "lst_upsert_idx" [top;(24,24);top];Row 60 "bal_list_remove_idx" [top;(40,40);top];Row 60 "bal_list_remove_idx" [top;(16,16);top];Row 60 "bal_list_remove_idx" [top;(24,24);top];Row 60 "bal_remove_change" [top;(16,16);(40,40);top];Row 60 "bal_remove_change" [top;(24,24);(16,16);top];Row 60 "bal_remove_change" [top;(32,32);(24,24);top];Sink 300 "add_balance_change";Sink 300 "add_nonce_change";Sink 300 "add_code_change";Sink 300 "bal_remove_change";Sink 300 "get_pre_tx_account";Sink 300 "idx_start_account"].
Definition accounted:state2:=List.fold_left(Ykgy trial_text)account_plan(credited,sharp_rows).
Definition row_price:option N:=option_map rc(cost(known(fst accounted) (snd accounted)) (Ykgw trial_text(fst accounted) (snd accounted)60)60 Ycz[]).
Definition account_row_price:N:=Eval vm_compute in match row_price with Some n=>n|None=>0 end.
Print account_row_price.
Lemma row_price_checked:match row_price with Some n=>n=?account_row_price|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque account_plan YoV sharp_rows cost known Ykgw Ycz.
Lemma row_price_eq:row_price=Some account_row_price.
Proof. pose proof row_price_checked as H;destruct row_price as[n|];[|discriminate H];apply N.eqb_eq in H;rewrite H;reflexivity. Qed.
Lemma accounted_good F:good F accounted.
Proof. unfold accounted;apply(Ykh0 F _(trial_text_ok F));split;[exact(credited_good F)|exact(YP5 F)]. Qed.
Theorem account_row_work F:@Yb9 F YE Ycz account_row_price.
Proof.
intros s r t k M E Nt W;pose proof row_price_eq as Q;unfold row_price in Q;destruct(cost _ _ _ _ _)as[o|]eqn:C;[|discriminate Q];cbn[option_map]in Q;injection Q as<-.
destruct(accounted_good F)as[Env All].
exact(proj1(cost_sound _ _ 60%nat _ s[]o(known_ok F _ _ Env All) (Ykgx F _ 60%nat _ _(trial_text_ok F)Env All)M(knows_none F s)C r t k E Nt W)).
Qed.
Local Opaque evaluate source_work YbB.
  Definition account_region_price tail:N:=YE YN9+(YE Y9t+(1+(Ye5v account_row_price(YCv 24)Ycz+tail))).
Theorem account_region_at {F} root(start:state 64 F)tail:builder_counts root start ->YCU(YOS root start)YbB tail ->YCU(YOS root start)YN9(account_region_price tail).
Proof.
intros Tables Tail;intros s r t k[R A]M;destruct(account_count_bound _ _ Tables _ R M A)as(tab&pos&Aw&Slot&Count).
unfold account_region_price;rewrite account_scan_shape in R|-*.
eapply(Y0f _ _ _ _ _ _ _ _ _ _ _ R);intros v V AfterCap u res j.
pose proof(YKc _ _ _ _ _ Aw Slot V)as ->.
eapply(Y0f _ _ _ _ _ _ _ _ _ _ _ AfterCap);intros z Z BeforeLoop finish exit_ h.
cbn[eval]in Z;injection Z as<-.
apply(@Ye5w F root start _ Ycz YbB pos account_row_price tail(YCv 24)).
- exact(f_equal fst builder_outer_controls).
- intros s0 r0 t0 k0 _ M0;exact(account_row_work F s0 r0 t0 k0 M0).
- exact Tail.
- exact BeforeLoop.
- exact M.
- exact A.
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
- exact Count.
Qed.
Definition builder_price tail:N:=YE YjD+(YE YTN+account_region_price tail).
Theorem builder_at {F} root(start:state 64 F)tail:builder_counts root start ->YCU(YOS root start)YbB tail ->YCU(YOS root start)YjD(builder_price tail).
Proof.
intros Tables Tail s r t k[R A]M;unfold builder_price;rewrite builder_entry_shape in R|-*.
eapply(Y0f _ _ _ _ _ _ _ _ _ _ _ R);intros v V AfterIdx u res j.
eapply(Y0f _ _ _ _ _ _ _ _ _ _ _ AfterIdx);intros z Z AtAccount finish exit_ h.
exact(account_region_at _ _ tail Tables Tail _ exit_ finish h(conj AtAccount A)M).
Qed.
End QdoP.
Module QdoQ.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qap QT QdY Qfb Qik Qga Qoe QdKg.
Open Scope N_scope.
Import QXC QbZ Qap QT Qva QpJ QTU Qasa QaM QJ Qfy QxN.
Open Scope N_scope.
Import QdoP QyP QwR Q4w.
Definition wd_tail_cost:=YE YbB+YkMv 0.
Lemma widen_empty {F} root(start:state 64 F)p key n:count_at_site root start p key 0 ->count_at_site root start p key n.
Proof.
intros Z s At M A;destruct(Z _ At M A)as(tab&pos&H&S&L);exists tab,pos;split;[exact H|split;[exact S|lia]].
Qed.
Theorem wd_builder {F} root(start:state 64 F):count_at_site root start YN9(strlit "aw") (YCv 24) ->YkMt root start 0 ->YkNT root start 0 ->YCU(YOS root start)YjD(builder_price wd_tail_cost).
Proof.
intros Acc Out Inn;apply builder_at.
- constructor;[exact Acc|apply widen_empty;exact Out|apply widen_empty;exact Inn].
- intros s r t k[R A]M;unfold wd_tail_cost;rewrite storage_tail_shape in R|-*.
eapply(Y0f _ _ _ _ _ _ _ _ _ _ _ R);intros v V Rc u res j.
exact(YkN3 root start 0 Out _ res u j(conj Rc A)M).
Qed.
Definition Ylav:=Eval vm_compute in builder_price wd_tail_cost.
Print Ylav.
Example wd_builder_price:builder_price wd_tail_cost=Ylav.
Proof. vm_compute;reflexivity. Qed.
End QdoQ.
Module QdoR.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qaz QbZ QkR Qbr QfP Qva Qa5g Qa5h Qyw Qf4 QaM Qa5f Qfy QJ QpJ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QyP Q4w QdoQ Qb4 QTU QdL4.
Lemma wd_env {F} (valid:prog 64 ->state 64 F ->Prop)b c:YCU valid(Yh guestFn_update_builder_from_tx)b ->YCU valid merge_program c ->YaN1 valid(Ybqw b c).
Proof.
intros B C f ps p sh n L Q;unfold Ybqw in Q;destruct(decide _)as[->|other].
- injection Q as<-.
assert(D:FLOOKUP Yi(strlit "update_builder_from_tx")=Some([],(Yh guestFn_update_builder_from_tx,One)))by(vm_compute;reflexivity).
rewrite D in L;injection L as _<- _;exact B.
- destruct(decide _)as[->|];[injection Q as<-|discriminate].
assert(D:FLOOKUP Yi(strlit "merge_tx_into_block")=Some([],(Yh guestFn_merge_tx_into_block,One)))by(vm_compute;reflexivity).
rewrite D in L;injection L as _<- _;exact C.
Qed.
Definition wd_inc_price:N:=6+Ylav+QdXa.YlBt.
Example wd_inc_checked:YmK(Ybqw Ylav QdXa.YlBt)0 Yin=Some wd_inc_price.
Proof. vm_compute;reflexivity. Qed.
Theorem wd_inc_work {F} root(start:state 64 F):count_at_site root start YN9(strlit "aw") (YCv 24) ->YkMt root start 0 ->YkNT root start 0 -> (forall st,reached root start merge_program st ->Ybr st merge_program QdXa.YlBt) ->YCU(YOS root start)Yin wd_inc_price.
Proof.
intros Ac Out Inn Price.
pose proof(wd_builder root start Ac Out Inn)as B;rewrite wd_builder_price in B.
assert(C:YCU(YOS root start)merge_program QdXa.YlBt).
{ intros s r t k[At _]_;exact(Price s At r t k). }
refine(@QJ.YaN4 F(YOS root start) (arena_check YVA)_(counted_loop_extra(Ybqw Ylav QdXa.YlBt)0)_(wd_env _ _ _ B C)Yin _ _ wd_inc_checked).
- intros a st b u S Ms[R A]Step;split;[eapply reached_child;eassumption|exact(@YauA F YVA _ _ _ _ YauF S Ms A Step)].
- apply YauC;[|exact(f_equal snd incorporation_arena_checks)].
intros g b Safe extra L st res u j _ Ms Run Ok Work;exact(YaED _ _ _ _ st j L(proj1 Ms)Work).
Qed.
End QdoR.
Module QdoS.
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
Import QdY Qfb Qik Qga Qoe QkI QJ QN QT.
Open Scope N_scope.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Import QdoN QdQi QdoR QbOy Qc4.
Definition wd_rates:=[(strlit "create_ether",wd_credit_price);(strlit "incorporate_tx_into_block",wd_inc_price)].
Definition wd_iter_rate:N:=wd_credit_price+796.
Definition wd_end_rate:N:=wd_inc_price+4.
Example wd_rates_ok:wd_cost wd_rates withdrawal_iteration=Some wd_iter_rate/\ wd_cost wd_rates wtail=Some wd_end_rate/\wd_cost wd_rates Qc4.fresh_tx_call=Some 3706.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque wd_cost.
Theorem wd_parts {F} root(start:state 64 F):YbY root start credit_body wd_credit_price ->YbY root start(Yh guestFn_incorporate_tx_into_block)wd_inc_price ->YbY root start withdrawal_iteration wd_iter_rate/\ YbY root start wtail wd_end_rate/\ YbY root start Qc4.fresh_tx_call 3706.
Proof.
intros Credit Inc.
assert(G:List.Forall(Ya0 root start)wd_rates).
{ constructor.
- intros ps p sh Lookup.
assert(E:FLOOKUP Yi(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
cbn[fst]in Lookup;rewrite E in Lookup;injection Lookup as<- <- <-;exact Credit.
- constructor;[|constructor].
intros ps p sh Lookup;cbn[fst]in Lookup;rewrite Ykzd in Lookup;injection Lookup as<- <- <-;exact Inc. }
destruct wd_rates_ok as(A&B&C).
split;[exact(wd_cost_sound _ _ _ _ _ G A)|split;[exact(wd_cost_sound _ _ _ _ _ G B)|exact(wd_cost_sound _ _ _ _ _ G C)]].
Qed.
End QdoS.
Module QdoT.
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
Import QT QU QQ Qac QJ Qab QN.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QbOj QEK Qaar Qit QDH.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qcmk QbOy Qdx QaM QaIk QdO QdQy QJ.
Import QdQz SiteTracker QrD QeL.
Import QdR0 QZx Qb4 Qbt Qap QQ.
Local Abbreviation body:=withdrawal_iteration.
Local Abbreviation loop:=(While withdrawal_guard body).
Definition wd_loop_cost price:=YE loop+(YE loop+price)*710000.
Lemma wd_loop_price {F} root(start s:state 64 F)price n:mapped start ->YbY root start body price ->reached root start loop s ->Ya s(strlit "nwd")(n2w n) ->Ya s(strlit "i")(n2w 0) ->n<=710000 ->Ybr s loop(wd_loop_cost price).
Proof.
intros M Price At N0 I0 Cap.
set(I:=fun x d=>reached root start loop x/\Ya x(strlit "nwd")(n2w n) /\exists j,Ya x(strlit "i")(n2w j) /\j<=n/\n-j<=d).
assert(Base:I s 710000)by(split;[exact At|split;[exact N0|exists 0;split;[exact I0|change(n<=710000)in Cap;lia]]]).
intros r t k Run Good W.
refine(Yn7 YE withdrawal_guard body I price _ _ _ _ _ Base Run Good k W).
intros x mid res flag0 y Inv G Nz Tick Body Ok.
destruct Inv as(Site&Nw&j&Iw&Bound&Slack).
assert(Guard:n<=2^32)by(change(n<=4294967296);lia).
pose proof(Yc8K x "nwd" j n res Bound Guard Iw Nw G Nz)as Live.
assert(T:clock x<>0)by lia.
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz T))as Here.
split;[intros h;exact(Price _ flag0 y h Here(path_mapped _ _ _ _ M Here)Body Ok)|].
destruct flag0 as[z|].
- pose proof(YfF withdrawal_iteration eq_refl _ _ _ Body)as Ordinary;destruct z;try lia;contradiction.
- pose proof(Yhy(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock x)(n2w j)Iw)as Inc.
pose proof(Yhy(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock x)(n2w n)Nw)as Count.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count.
exists(n-(j+1));split;[lia|unfold I;split;[exact(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz T Body(or_introl eq_refl)))|]].
split;[exact Count|exists(j+1);split;[exact Inc|lia]].
Qed.
End QdoT.
Module QdoU.
Import Qbe Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QU.
Import Parameters.
Import QG QQ QaY.
Import SourceSemantics.
Import Qac Qah.
Import lemmas.
Import Qaw QZ QeB.
Import alignment.
Import extra.
Import option.
Import Qcc Qas Qt8.
Import asm.
Import list.
Import alist.
Import ffi.
Import QLe.
Import QYL QYE QSB QZk QZl.
Import QZB.
Import QPS QZP QZ5 QUG Qvs Qrg QbY Qac QeV QeB QdB Qab QdG QeW QdW QaP QT QU Qcc Qme QQ Qc4 QJ QN QjO QEK Qau Qit QZ Qaa Qas QG Qa8 Qai QaT Qs9 Qq7 Qum.
Import HostMemory.
Import Qt8 QPS QZ2.
Import QVi QdIW.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yrj sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQi SiteTracker QrD QeL QbOy.
Import QdoS QdSR QdoN QdoR Qb4 QxN Qap.
Import QdoT.
Definition withdrawal_cost:=1+(3706+((1+operand_steps(panLang.Load One(panLang.Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 56)]:exp 64)))+ ((1+operand_steps(panLang.Load One(panLang.Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 48)]:exp 64)))+ ((1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+(wd_loop_cost wd_iter_rate+wd_end_rate)))))).
Theorem wd_local_work input ctxt s0 k bo arr pl rows n bs cell s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->reached QG.entry_call start wb s ->Ya s(strlit "pl")pl ->YbT s bo arr pl rows n bs cell ->YbY wb s(Yh guestFn_create_ether)wd_credit_price ->YbY wb s(Yh guestFn_incorporate_tx_into_block)wd_inc_price ->w2n n<=710000 ->Ybr s wb withdrawal_cost.
Proof.
intros D start U P Site Pls CatS Credit Inc Nlim.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yac _ _ _ D).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(wd_parts wb s Credit Inc)as(Iter&EndWork&FreshWork).
destruct CatS as((Bs&Low&Plend&Rlow&Rend&Rslot&Nslot) & (idx&O) &InputIndex&hp&directory&parts&records&zones&keybuf&floor&Dir&Views&HeapFloor&FloorRange&BufName&SkEnd&BRegion&CellRegion&BufRegion&SkRegion).
rewrite wb_shape;unfold withdrawal_cost;apply YxV.
{ intros r t j;apply(FreshWork s r t j);[eapply reached_child;[apply reached_root|rewrite wb_shape;apply seq_left_run]|exact Ms]. }
intros mid New.
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call s)by(eapply reached_child;[exact Site|rewrite wb_shape;apply seq_left_run]).
assert(Cut0':0<=clock s)by lia.
destruct(Yg0M start s mid 0 bo arr idx M Base Fresh U P Cut0' New O)as(w&suffix&stop&W&Passive).
destruct(Ytx start s mid 0 M Base Fresh U P Cut0' New)as(base&H&T&G&Dom&Byte&Older).
pose proof W as(mid_heap&a&d&e&Hm&Al&Hi&SkW&J&Cap&Bb&Ts&_&_&_&_&_&_&Bgap&Btend&Lr&Lw&Ls&End&_);rewrite G,Bs in Bb;injection Bb as Eq;rewrite T in Ts;injection Ts as Ts.
assert(Field:forall off,off<=56 ->Yl mid pl off=Yl s pl off).
assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia).
{ intros off Bound;unfold Yl;apply Older;rewrite Yo by(pose proof(w2n_lt base);lia);lia. }
assert(Plm:Ya mid(strlit "pl")pl)by(unfold Ya;rewrite(Yig _ _ _ _ New);exact Pls).
assert(At:reached wb s wrest mid)by(eapply reached_child;[apply reached_root|rewrite wb_shape;apply seq_right_run;exact New]).
destruct wrest_shape as(e1&e2&Sh& -> & ->);rewrite Sh in At|-*.
intros r t j;eapply(Y0f _ _ _ _ _ _ _ _ _ _ _ At);intros cnt ReadN A1 y res h.
pose proof(withdrawal_field_read mid pl 56 n cnt Plm(eq_trans(Field 56 ltac:(lia))Nslot)ReadN)as ->.
eapply(Y0f _ _ _ _ _ _ _ _ _ _ _ A1);intros ptr ReadP A2 y2 res2 h2.
eapply(Y0f _ _ _ _ _ _ _ _ _ _ _ A2);intros i Zv A3 y3 res3 h3.
cbn[eval]in Zv;injection Zv as<-.
match type of A3 with reached _ _ _ ?st=>set(b:=st)in*end.
assert(Nw:Ya b(strlit "nwd")(n2w(w2n n)))by(rewrite n2w_w2n;unfold b;repeat first[apply YaT|apply Yat;[discriminate|]]).
assert(Lp:reached wb s(While withdrawal_guard withdrawal_iteration)b)by(eapply reached_child;[exact A3|apply seq_left_run]).
refine(YxV _ _ b _ _(wd_loop_price wb s b wd_iter_rate(w2n n)Ms Iter Lp Nw ltac:(unfold b;apply YaT)Nlim)_ res3 y3 h3).
intros last Stop rr tt jj;assert(AtEnd:reached wb s wtail last)by(eapply reached_child;[exact A3|apply seq_right_run;exact Stop]).
exact(EndWork last rr tt jj AtEnd(path_mapped _ _ _ _ Ms AtEnd)).
Qed.
End QdoU.
Module QdoV.
Import QcF Qas.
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
Import QT QU QQ Qac QJ Qab QN.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import Qcmf QbOj QEK Qai QG Qcb Qah Qit QDH.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qcmk QdQv Qh6 QGf Qbs QTy.
Local Abbreviation getter:=(Yh guestFn_get_account).
Import QdhH QdQx.
Theorem wd_cheap_create input ctxt s0 k out s bo arr idx w ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out credit_body s ->withdrawal_complete_tables_layout s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n ca ->w2n ca+27<=w2n(w_bs w) ->Ya s(strlit "addr")ca ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->YlSb credit_body s.
Proof.
intros D start Out Site Input Order Lo HiKey Akey U P.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Out)as Mo;pose proof(path_mapped _ _ _ _ Mo Site)as M.
refine(wd_credit_destroys input ctxt s0 k out s bo arr idx w ca D Out Site Input Order Lo HiKey Akey U P _).
intros Pos x R;exact(Yl06 s x ca M Akey Pos R).
Qed.
End QdoV.
Module QdoW.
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
Import QT QU Qaf QJ Qab QN.
Import alignment.
Open Scope N_scope.
Import QdhH.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import Qcmf QbOj QEK Qai QG Qaf Qcb Qit QSv QDH.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qcmk QbOy QhE QaM QaIk QY QdoV QJ.
Theorem wd_row_create input ctxt s0 k out s bo arr idx w rows j count ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out withdraw_credit_call s -> (withdrawal_complete_tables_layout)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->Ya s(strlit "w")(YgU rows(n2w j)44) ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->QJ.entry_call s(strlit "create_ether")[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]credit_body ls rt ->YlSb credit_body(set_locals ls(dec_clock s)).
Proof.
intros D start Out Site State Order Lo Size Active Row U P(vs&Args&L&Tick).
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=Yi)by(exact(YJ _ _ Code _ _(reached_trans _ _ _ _ _ _ Out Site))).
set(addr:=withdrawal_row_address rows j).
assert(K:eval s(Op asm.Add[Var Local(strlit "w");Const(n2w 16)])=Some(ValWord addr))by(exact(Ybg s _ _ _ Row)).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite K in Args;destruct(eval s(Var Local(strlit "wei")))as[amount|]eqn:Amount;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <-|discriminate L].
lazymatch goal with|- YlSb _ ?e=>set(en:=e)in*end.
assert(Path:reached Yas out credit_body en).
{ eapply reached_child;[exact Site|unfold withdraw_credit_call,YAB;apply called_run with(rt:=One);exists[ValWord addr;amount];split;[cbn[extra.OPT_MMAP];rewrite K,Amount;reflexivity|split;[exact Lookup|exact Tick]]]. }
destruct(withdrawal_row_in_input rows(w_bs w)j count Lo Size Active)as(Begin&End).
exact(wd_cheap_create input ctxt s0 k out en bo arr idx w addr D Out Path(complete_tables_at_frame_layout s en _ _ _ _ eq_refl State)Order Begin End eq_refl U P).
Qed.
End QdoW.
Module QdoX.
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
Import Qbc QT QU QQ Qaf QJ Qab QN.
Import alignment.
Open Scope N_scope.
Import QdhH.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import Qcmf QbOj QEK Qai QG Qaf Qcb Qah Qit QDH.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qcmk QbOy QhE QaM QaIk QY QdoV QJ.
Import QdoW SiteTracker QrD QeL Qbc Qcf.
Definition wd_caller {F}(en:state 64 F):=forall ls rt,QJ.entry_call en(strlit "create_ether")[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]credit_body ls rt ->YlSb credit_body(set_locals ls(dec_clock en)).
Theorem wd_iter_create input ctxt s0 k out s t bo arr idx w rows j n:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out withdrawal_iteration s -> (withdrawal_complete_tables_layout)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->lreach withdrawal_iteration s withdraw_credit_call t ->wd_caller t.
Proof.
intros D start Out Site W Order Lo Span Live Rows Iw U P Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site(Yaa _ _ _ _ Run))as At.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Out Site))as C.
destruct(QrD.lreach_dec _ _ _ _ _ _ _ Run)as[(Bad&_)|(raw&V&B1)];[discriminate Bad|].
change(eval s(indexed_address(strlit "wd")(strlit "i")44)=Some raw)in V;rewrite(YuY s _ _ _ _ 44 Rows Iw)in V;injection V as<-.
destruct(QrD.lreach_dec _ _ _ _ _ _ _ B1)as[(Bad&_)|(amt&_&B2)];[discriminate Bad|].
lazymatch type of B2 with lreach _ ?YQs _ _=>set(b:=YQs)in*end.
destruct(QeL.Yl9 _ _ _ _ _ _ _ _ B2)as[(Bad&_)|(pc&ls&rt&val&mid& (vs&Args&Look&_) &Get&_&Tail)];[discriminate Bad|].
assert(Cb:code b=Yi)by exact C.
rewrite Cb in Look;pose proof(Yb3 8(strlit "u256_mul")ltac:(vm_compute;reflexivity)vs pc ls rt Look(set_locals ls(dec_clock b))mid _ Cb Get)as Data.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Get)as(Dom&_&Byte&_).
destruct(QeL.lreach_seq _ _ _ _ _ Tail)as[(Bad&_)|[Left|(last&_&Right)]];[discriminate Bad| |pose proof(Qcf.lreach_sub _ _ _ _ Right)as Bad;cbn in Bad;intuition discriminate].
destruct(QeL.YFz _ _ _ _ _ _ Left)as(_& ->).
intros ls1 rt1 Enter;refine(wd_row_create input ctxt s0 k out _ bo arr idx w rows j n ls1 rt1 D Out At _ Order Lo Span Live _ U P Enter).
- lazymatch goal with|- withdrawal_complete_tables_layout ?g _ _ _ _=>refine(complete_tables_at_frame_layout mid g bo arr idx w eq_refl _)end.
exact(complete_tables_same_layout bo arr idx w b _ Mem G Dom Byte(complete_tables_at_frame_layout s b _ _ _ _ eq_refl W)).
- unfold Ya,b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QdoX.
Module QdoY.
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
Import QT QU QJ Qab QN.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import Qcmf QbOj QEK Qai QG Qcb Qit QDH.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qcmk QbOy Qdx QaM QaIk QdO QdoV QJ.
Import QdoW SiteTracker QrD QeL.
Import QdoX QZx QdL3.
Theorem wd_loop_create input ctxt s0 k out bo arr idx w rows n:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->n<=2^32 ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->forall s t j,reached Yas out(While withdrawal_guard withdrawal_iteration)s -> (withdrawal_complete_tables_layout)s bo arr idx w ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "nwd")(n2w n) ->j<=n ->lreach(While withdrawal_guard withdrawal_iteration)s withdraw_credit_call t ->wd_caller t.
Proof.
intros D start Out Order Lo Size Cap U P initial t j0 Site0 W0 Rows0 I0 N0 B0 Run.
set(I:=fun x=>reached Yas out(While withdrawal_guard withdrawal_iteration)x/\ withdrawal_complete_tables_layout x bo arr idx w/\Ya x(strlit "wd")rows/\Ya x(strlit "nwd")(n2w n) /\exists j,Ya x(strlit "i")(n2w j) /\j<=n).
assert(Base:I initial)by(exact(conj Site0(conj W0(conj Rows0(conj N0(ex_intro _ j0(conj I0 B0))))))).
assert(Step:forall x y r flag,I x ->eval x withdrawal_guard=Some(ValWord flag) ->flag<>n2w 0 ->clock x<>0 ->evaluate(withdrawal_iteration,dec_clock x)=(r,y) ->(r=None \/r=Some panSem.Continue) ->I y).
{ intros s mid r flag(Site&W&Rows&Nw&j&Iw&Bound)G Nz Tick Body[->| ->].
2:{ pose proof(YfF withdrawal_iteration eq_refl _ _ _ Body)as Ordinary;contradiction. }
pose proof(Yc8K s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
pose proof(withdrawal_iteration_complete_layout input ctxt s0 k out(dec_clock s)mid bo arr idx w rows j n 0 D Out Here((complete_tables_at_frame_layout)s(dec_clock s)bo arr idx w eq_refl W)Order Lo Size Live Rows Iw U P Body ltac:(lia))as Mid.
assert(L:clock mid<clock s)by(pose proof(evaluate_clock _ _ _ _ Body)as Cl;change(clock mid<=clock s-1)in Cl;lia).
pose proof(Yhy(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock s)(n2w j)Iw)as Inc.
pose proof(Yhy(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock s)(n2w n)Nw)as Count.
pose proof(Yhy(strlit "wd")withdrawal_iteration 0 eq_refl(dec_clock s)rows Rows)as Array.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count,Array.
unfold I;split;[exact(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz Tick Body(or_introl eq_refl)))|].
split;[exact Mid|split;[exact Array|split;[exact Count|exists(j+1);split;[exact Inc|lia]]]]. }
destruct(Ykiu _ _ _ I _ _ Base Step Run)as[(Bad&_)|(s&flag& (Site&W&Rows&Nw&j&Iw&Bound) &G&Nz&Tick&Lex)];[discriminate Bad|].
pose proof(Yc8K s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
exact(wd_iter_create input ctxt s0 k out(dec_clock s)t bo arr idx w rows j n D Out Here(complete_tables_at_frame_layout s(dec_clock s)bo arr idx w eq_refl W)Order Lo Size Live Rows Iw U P Lex).
Qed.
End QdoY.
Module QdoZ.
Import Qbe Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Import Parameters.
Import QG QQ QaY QY.
Import SourceSemantics.
Import Qac Qah.
Import lemmas.
Import Qaw QZ QeB.
Import alignment.
Import extra.
Import option.
Import Qcc Qas Qt8.
Import asm.
Import list.
Import alist.
Import ffi.
Import QLe.
Import QSv QYL QYE Qun QSB QZk QZl QvC QYZ.
Import QZB.
Import QPS QZP QZ5 QUG Qvs Qrg QbY Qac QeV QeB QdB Qab QdG QeW QdW QaP QT QU Qcc Qme QQ Qaf Qc4 QJ QN QjO QEK Qau Qit QZ Qaa Qas QG QY Qa8 Qai QaT Qs9 Qq7 Qum.
Import HostMemory.
Import Qt8 QPS QZ2 QXG Qg2.
Import QVi QdIW.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yrj sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQi QdoY QdoX SiteTracker QrD QeL Qcf Qg2 QbOy.
Theorem wd_local_credit input ctxt s0 k u bo arr pl rows n bs cell en s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->reached QG.entry_call start YiM u ->reached YiM u wb s ->Yj s=Yj u ->Ya s(strlit "pl")pl ->YbT u bo arr pl rows n bs cell ->YcO u bs ->lreach wb s withdraw_credit_call en ->wd_caller en.
Proof.
intros D start U P AtCall AtBody Frame Pls CatU LinkU Way.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yac _ _ _ D).
pose proof(path_mapped _ _ _ _ M AtCall)as Mu.
assert(Tu:0<=clock u)by lia.
destruct(YS7 YeYJ YiM start u 0 withdrawal_after_block_record M Base U P AtCall Tu)as(b0&out&_&Out&_&CallSite).
pose proof(reached_trans _ _ _ _ _ _ CallSite AtBody)as Site.
pose proof(Yyf u s bo arr pl rows n bs cell Mu Frame CatU)as CatS.
destruct CatS as((Bs&Low&Plend&Rlow&Rend&Rslot&Nslot) & (idx&O) &InputIndex&hp&directory&parts&records&zones&keybuf&floor&Dir&Views&HeapFloor&FloorRange&BufName&SkEnd&BRegion&CellRegion&BufRegion&SkRegion).
assert(Csx:code s=Yi)by exact(YJ _ _(proj1 Mu)_ _ AtBody).
rewrite wb_shape in Way.
destruct(QeL.lreach_seq _ _ _ _ _ Way)as[(E&_)|[In|(mid&New&Rest)]];[discriminate E|apply QeL.YFz in In as(Bad&_);discriminate Bad|].
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call s)by(eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Out Site)|rewrite wb_shape;apply seq_left_run]).
assert(Cut0':0<=clock s)by lia.
destruct(Yg0M start s mid 0 bo arr idx M Base Fresh U P Cut0' New O)as(w&suffix&stop&W&Passive).
destruct(Ytx start s mid 0 M Base Fresh U P Cut0' New)as(base&H&T&G&Dom&Byte&Older).
pose proof W as(mid_heap&a&d&e&Hm&Al&Hi&SkW&J&Cap&Bb&Ts&_&_&_&_&_&_&Bgap&Btend&Lr&Lw&Ls&End&_);rewrite G,Bs in Bb;injection Bb as Eq;rewrite T in Ts;injection Ts as Ts.
assert(Field:forall off,off<=56 ->Yl mid pl off=Yl s pl off).
assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia).
{ intros off Bound;unfold Yl;apply Older;rewrite Yo by(pose proof(w2n_lt base);lia);lia. }
assert(Plm:Ya mid(strlit "pl")pl)by(unfold Ya;rewrite(Yig _ _ _ _ New);exact Pls).
assert(At:reached wb s wrest mid)by(eapply reached_child;[apply reached_root|rewrite wb_shape;apply seq_right_run;exact New]).
destruct wrest_shape as(e1&e2&Sh& -> & ->);rewrite Sh in At,Rest.
destruct(QrD.lreach_dec _ _ _ _ _ _ _ Rest)as[(E&_)|(cnt&ReadN&Rest1)];[discriminate E|].
pose proof(withdrawal_field_read mid pl 56 n cnt Plm(eq_trans(Field 56 ltac:(lia))Nslot)ReadN)as ->.
destruct(QrD.lreach_dec _ _ _ _ _ _ _ Rest1)as[(E&_)|(ptr&ReadP&Rest2)];[discriminate E|].
lazymatch type of ReadP with eval ?st _=_=>pose proof(withdrawal_field_read st pl 48 rows ptr ltac:(apply Yat;[discriminate|exact Plm]) (eq_trans(Field 48 ltac:(lia))Rslot)ReadP)as ->end.
destruct(QrD.lreach_dec _ _ _ _ _ _ _ Rest2)as[(E&_)|(i&Zv&Rest3)];[discriminate E|].
cbn[eval]in Zv;injection Zv as<-.
match type of Rest3 with lreach _ ?st _ _=>set(b:=st)in*end.
destruct(QeL.lreach_seq _ _ _ _ _ Rest3)as[(E&_)|[In|(last&_&Later)]];[discriminate E| |pose proof(Qcf.lreach_sub _ _ _ _ Later)as Bad;cbn in Bad;intuition discriminate].
assert(BodyLoop:reached wb s(While withdrawal_guard withdrawal_iteration)b).
{ assert(A1:=reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ ReadN eq_refl)).
assert(A2:=reached_child _ _ _ _ _ _ A1(dec_run _ _ _ _ _ _ ReadP eq_refl)).
assert(A3:=reached_child _ _ _ _ _ _ A2(dec_run(strlit "i")One(panLang.Const(n2w 0))_(set_var(strlit "wd")(ValWord rows)(set_var(strlit "nwd")(ValWord n)mid)) (ValWord(n2w 0))eq_refl eq_refl)).
eapply reached_child;[exact A3|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _ Site BodyLoop)as Here.
pose proof(YBR mid b _ _ _ _ eq_refl W)as Wb.
assert(Nlim:w2n n<=2^32)by(change(w2n mid_heap<=2952790016)in Hi;change(w2n n<=4294967296);rewrite Eq in Rend;lia).
assert(Nw:Ya b(strlit "nwd")(n2w(w2n n)))by(rewrite n2w_w2n;unfold b;repeat first[apply YaT|apply Yat;[discriminate|]]).
assert(Rw:Ya b(strlit "wd")rows)by(unfold b;apply Yat;[discriminate|apply YaT]).
assert(Order:w2n(w_bs w)<=w2n bo)by(exact(Ye6a input ctxt s0 k out _ b bo arr idx w D Out Here Wb)).
assert(Src:sourceBase<=w2n bs)by(lia).
assert(LinkM:Yiwv b w).
{ apply(Yoa mid b(w_bs w)eq_refl);rewrite<-Eq.
apply(Yix5 s mid bs base mid_heap ltac:(lia)ltac:(rewrite Eq,Ts;lia)H Hm ltac:(rewrite Ts;lia)Dom Byte(fun a L E=>Older a ltac:(lia)ltac:(lia)));exact(Yoa u s bs Frame LinkU). }
exact(wd_loop_create input ctxt s0 k out bo arr idx w rows(w2n n)D Out Order Rlow ltac:(rewrite Eq in Rend;exact Rend)Nlim U P b en 0 Here(conj Wb LinkM)Rw ltac:(unfold b;apply YaT)Nw ltac:(lia)In).
Qed.
End QdoZ.
Module Qdoa.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qaw QcE Qb7 Qf4 Qe4 QbS QiD Qfy QcK QcL Qgf QuH Qxp QVt Q4w.
Open Scope N_scope.
Import QcO QbS.
Local Opaque inner_limit YgE evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YER Ytn Yin.
Import QdQm QdQn QdQl QdIi QdIW QdQi Qaf.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQp Qab QQ.
Import QdoZ QdR3 QdoN QdR5 QdFv QdFj QdEk QVi Qcc Qg2 Qac SiteTracker Qrg Qaq.
Section Facts.
Hypothesis Ycw:covered_starts YeT.
Hypothesis YeF:covered_starts YxX.
Theorem withdrawal_create_price:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)wb sys ->YbY wb sys(Yh guestFn_create_ether)wd_credit_price).
Proof.
refine(Ybk _ _ _(Yad _ _(Yad _ _ Ygd Ycw)(Yad _ _(Yl6 2 _ Ycw)(Yl6 2 _ YeF)))).
intros input ctxt s0 k((D&Un) &Facts&Meter&Runs&_)sys Root.
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock(k+2)s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
destruct(Ycm _ _ _ U P)as(U1&P1).
assert(Seeds:YbR(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
pose proof(Yi4 2 _ _ _ _ Root)as R.
pose proof(YJ _ _(proj1 M)_ _ R)as C.
destruct(Yl0C input ctxt s0(k+2) (0+1)_ D U1 P1 Seeds Txs R(N.le_add_l _ _))as(bo&arr&pl&rows&n&bs&cell&Pl&Prior&Link).
unfold YeT in Un;cbv zeta in Un;destruct Un as(M0&Sites0&_).
destruct(Yf6(set_clock k s0)M0 B(Yf7 _(proj1 M0)Sites0))as(U0&P0).
destruct withdraw_once as(Once&Lex&Mark&Shape).
destruct(YkBn _ sys _ _ _ Once Lex Mark(proj1 M0)Root)as(bb&caller&args&ls&rt&Rb&At&Site&Enter&Eq).
rewrite Shape in At,Site.
assert(Rs:reached QG.entry_call(set_clock k s0)YiM caller)by exact(reached_trans _ _ _ _ _ _ Rb(Yaa _ _ _ _ At)).
assert(Body:reached YiM caller wb sys).
{ rewrite Eq;unfold YN in Site;cbn in Site;destruct Site as(_& <-);eapply reached_child;[apply reached_root|econstructor;exact Enter]. }
assert(Frame:Yj sys=Yj caller)by(rewrite Eq;reflexivity).
assert(Ms:mapped(YdT 2 sys))by exact(path_mapped _ _ _ _ M R).
assert(Back:Yj caller=Yj(YdT 2 sys))by exact(eq_sym Frame).
intros st r t j Path Mt.
destruct(Yl0B sys st C Path)as(en&locals&ret&L&Ent& ->).
pose proof(wd_local_credit input ctxt s0 k caller bo arr pl rows n bs cell en sys D U0 P0 Rs Body Frame Pl(Yyf _ _ _ _ _ _ _ _ _ Ms Back Prior) (Yoa _ _ _ Back Link)L locals ret Ent)as Cheap.
exact(wd_create _ Mt Cheap r t j).
Qed.
End Facts.
End Qdoa.
Module Qdob.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QJ QY Qaw QcE Qb7 Qf4 Qe4 QbS QiD Qfy QcK QcL Qgf QuH Qxp QVt Q4w.
Open Scope N_scope.
Import QcO QbS.
Local Opaque inner_limit YgE evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YER Ytn Yin.
Import QdQm QdQn QdQl QdIi QdIW QdQi QaW Qbg Qat1 Qaf.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQp QdoM QCN QdL4 Qab QMw Qcq Qb4.
Section Facts.
Hypothesis Ycw:covered_starts YeT.
Hypothesis YeF:covered_starts YxX.
Theorem withdrawal_merge_price:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)wb sys ->forall st,reached wb sys merge_program st ->Ybr st merge_program QdXa.YlBt).
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _(Yl6 2 _ Ycw)(Yl6 2 _ YeF)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys Root.
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock(k+2)s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
destruct(Ycm _ _ _ U P)as(U1&P1).
assert(Seeds:YbR(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
pose proof(Yi4 2 _ _ _ _ Root)as R.
pose proof(YJ _ _(proj1 M)_ _ R)as C.
intros st At;pose proof(Yi4 2 _ _ _ _ At)as Path.
destruct wd_merge_cut as(Closed&Base&Bad&_).
destruct(Yfz _ _ _ Closed _ _ _ _ C Base Bad Path)as(p&inc&Mark&Seen&After).
pose proof(Yc3 _ _ _ _ _ C Seen Mark)as E;destruct wd_prep_cut as(_&_&_&Only);rewrite Only in E.
assert(p=withdrawal_merge)as ->by(destruct E as[<-|[<-|[<-|[<-|[]]]]];reflexivity).
destruct(Ykzp inc _(YJ _ _ C _ _ Seen)After)as(b&t&Build&Frame&Run&Same&Cl).
destruct(YeAZ b t(YJ _ _(YJ _ _ C _ _ Seen)_ _ Build)Run)as(first&z&Visit&Entry&Loop&Tail&Keep&last&ret&T&F&Time).
assert(Tz:0+1+1<=clock z)by(pose proof(evaluate_clock _ _ _ _ T);unfold YdT in Cl;cbn[clock set_clock]in Cl;lia).
destruct(Ykzk input ctxt s0(k+2) (0+1)_ _ _ _ _ D U1 P1 Seeds Txs R Seen Build Frame Visit Entry Loop Tz)as(Empty&bs&pl&rows&n&bo&arr&tx&log&builder&Group).
assert(Sf:Yj st=Yj z)by exact(eq_trans Same(Keep Empty)).
apply(wd_merge_bound(set_clock k s0)st bs pl rows n bo arr tx log builder M(reached_trans _ _ _ _ _ _ Root At)).
- change(Ya3(Yj st)bs pl rows n bo arr tx log builder);rewrite Sf;exact Group.
- change(Yqk(Yj st));rewrite Sf;exact Empty.
Qed.
End Facts.
End Qdob.
Module Qdoc.
Import words.
Import finite_map.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QJ QY Qaw QcE Qb7 Qf4 Qe4 QbS QiD Qfy QcK QcL Qgf QyB QuH Qxp QVt Q4w.
Open Scope N_scope.
Import QcO QbS.
Local Opaque inner_limit YgE evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YER Ytn Yin.
Import QdQm QdQn QdQl QdIi QdIW QdQi Qaf.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQp Qab.
Import QdR2 QdR3 QdR5 QdFv QdFj QdEk QVi Qcc SiteTracker Qa7.
Import QdoU.
Section Facts.
Hypothesis Ycw:covered_starts YeT.
Hypothesis YeF:covered_starts YxX.
Import Qdoa QdSN Qdob QdSM QdoR QdoU QdFv Qcc QdEP Qa7 Qag Qdh QdoK Qb8 QdEk QdQi.
Local Example keeps:keeps_key(strlit "bs")Ydx YaO=true.
Proof. vm_compute;reflexivity. Qed.
Theorem withdrawal_phase:covered_starts(fun _ _ s0 k=>Ylat(set_clock k s0) ->YbY QG.entry_call(set_clock k s0)wb withdrawal_cost).
Proof.
refine(Ybk _ _ _(Yad _ _(Yad _ _(Yad _ _ Ygd Ycw)(Yad _ _(Yl6 2 _ Ycw)(Yl6 2 _ YeF))) (Yad _ _(Yad _ _(Yl2F Ycw YeF)(Yl2G Ycw YeF)) (Yad _ _(withdrawal_create_price Ycw YeF)(withdrawal_merge_price Ycw YeF))))).
intros input ctxt s0 k(((D&Un) &Facts&Meter&Runs&_) & (Counts&Accounts) &Price&Merge)Small sys r t j Root Ms.
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock(k+2)s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
destruct(Ycm _ _ _ U P)as(U1&P1).
assert(Seeds:YbR(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
pose proof(Yi4 2 _ _ _ _ Root)as R.
pose proof(YJ _ _(proj1 M)_ _ R)as C.
destruct(Yl0C input ctxt s0(k+2) (0+1)_ D U1 P1 Seeds Txs R(N.le_add_l _ _))as(bo&arr&pl&rows&n&bs&cell&Pl&Prior&Link).
unfold YeT in Un;cbv zeta in Un;destruct Un as(M0&Sites0&_).
destruct(Yf6(set_clock k s0)M0 B(Yf7 _(proj1 M0)Sites0))as(U0&P0).
destruct(Counts sys Root)as(Out&Inn).
pose proof(wd_inc_work wb sys(Accounts sys Root)Out Inn(Merge sys Root))as Inc.
assert(Budget:YbY wb sys(Yh guestFn_incorporate_tx_into_block)wd_inc_price).
{ intros x rr tt jj At H;exact(Inc x rr tt jj(conj At(YkMp(set_clock k s0)x 0 M0 B U0 P0(reached_trans _ _ _ _ _ _ Root At)(N.le_0_l _)))H). }
assert(Limit:w2n n<=710000).
{ destruct withdraw_once as(Once&Lex&Mark&Shape).
destruct(YkBn _ _ _ _ _ Once Lex Mark(proj1 M0)Root)as(bb&caller&args&ls&rt&Rb&R0&X&Enter&Eq).
pose proof(Yaa _ _ _ _ R0)as Seen.
pose proof(proj2(Yai _ _(proj1 Qdh.block_pointer_after_init)_ _ _ _(YJ _ _(proj1 M0)_ _ Rb)keeps Seen))as Same.
destruct(proj1 Prior)as(Bs&_&_&Low&High&_).
assert(BB:FLOOKUP(globals bb)(strlit "bs")=Some(ValWord bs))by(rewrite<-Same;rewrite Eq in Bs;exact Bs).
pose proof(Small bb bs Rb BB);change(2701131776<=w2n rows)in Low;lia. }
exact(wd_local_work input ctxt s0 k bo arr pl rows n bs cell sys D U0 P0 Root Pl(Yyf(YdT 2 sys)sys bo arr pl rows n bs cell Ms eq_refl Prior) (Price sys Root)Budget Limit r t j).
Qed.
End Facts.
Eval vm_compute in QdoU.withdrawal_cost.
End Qdoc.
Module Qdod.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qaz QbZ Qap QT QN.
Open Scope N_scope.
Import QJ.
Local Opaque evaluate Yi source_work.
Lemma Ylaw {F} root(start:state 64 F)f args ps body ret tail:FLOOKUP Yi f=Some(ps,(body,ret)) -> ~(exists en,reached root start body en) ->YbY root start(Seq(panLang.Call(Some(None,None))f args)tail) (1+YE(panLang.Call(Some(None,None))f args)).
Proof.
intros Fn Absent s r t k At M E Nt W.
set(c:=panLang.Call(Some(None,None))f args)in*.
assert(Site:reached root start c s)by(eapply reached_child;[exact At|apply seq_left_run]).
rewrite YaS in W;cbn[work_layer]in W.
destruct(evaluate(c,s))as[[z|]u]eqn:L.
2:{ exfalso;apply Absent;unfold c in L,Site.
rewrite evaluate_eqn in L;cbn[evaluate_body]in L.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate].
unfold lookup_code in L;rewrite(proj1 M),Fn in L.
destruct(andb _ _)eqn:OK;[|discriminate];destruct(clock s=?0)eqn:Clock;[discriminate|].
eexists;eapply reached_child;[exact Site|];eapply called_run with(rt:=ret).
exists vs;split;[exact Args|split;[unfold lookup_code;rewrite(proj1 M),Fn,OK;reflexivity|apply N.eqb_neq;exact Clock]]. }
rewrite<-?YaS in W.
destruct(YaC YE c s)as[j J];rewrite J in W;injection W as<-.
change(1+j<=1+YE c).
unfold c in J,Site;rewrite YaS in J;cbn[work_layer]in J;unfold YgT in J.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|injection J as<-;rewrite N.add_0_r;reflexivity].
unfold lookup_code in J;rewrite(proj1 M),Fn in J.
destruct(andb _ _)eqn:OK;[|injection J as<-;rewrite N.add_0_r;reflexivity];destruct(clock s=?0)eqn:Clock;[injection J as<-;rewrite N.add_0_r;reflexivity|].
exfalso;apply Absent;eexists;eapply reached_child;[exact Site|];eapply called_run with(rt:=ret).
exists vs;split;[exact Args|split;[unfold lookup_code;rewrite(proj1 M),Fn,OK;reflexivity|apply N.eqb_neq;exact Clock]].
Qed.
End Qdod.
Module Qdoe.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe9 Qaz QbZ Qap QT QN Qbt QdY QhR Qs5 QBG QB4 QDY QES QdJ8 QdJ7 Qpp QdIj QdXr QdYx QdYz QdZ3 Qdlf.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import Qdlg.
  Local Opaque item_cost.
Theorem wide_work F:@Yb9 F YE(Yh guestFn_tx_scalar_u256)field_cost.
Proof.
refine(YqE F scalar_specs 60 _(List.map strlit["arr";"i";"maxb"])_(scalar_specs_ok F)_).
intros vs w L;destruct vs as[|a0[|i0[|c0[|? ?]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=field_cost).
assert(Hx:forall k,k<=field_cost ->kx k)by(intros z H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=field_cost)with(fun(_:env) (_:world)=>kx).
change(fun(_:panSem.v 64) (_:world) (k:N)=>k<=field_cost)with(fun(_:panSem.v 64) (_:world)=>kx).
clearbody kx.
destruct a0 as[[a]|?|? ?];destruct i0 as[[i]|?|? ?];destruct c0 as[[c]|?|? ?].
all:unfold guestFn_tx_scalar_u256,scalar_specs;cbn[Yh body].
all:repeat first[progress iwalk|progress unfold scalar_field,priced].
all:try match goal with H:(if word_cmp Lower(n2w 32) ?n then _ else _)=n2w 0|- _=>apply YzL in H;cbn[word_cmp]in H;rewrite YpC in H;apply N.ltb_ge in H;change(w2n(n2w 32:word 64))with 32 in H end.
all:cbn[YVu]in*;unfold after,field_cost in*;apply Hx;lia.
Qed.
Theorem word_work F:@Yb9 F YE(Yh guestFn_tx_scalar_word)field_cost.
Proof.
refine(YqE F scalar_specs 60 _(List.map strlit["arr";"i";"maxb";"envcode"])_(scalar_specs_ok F)_).
intros vs w L;destruct vs as[|a0[|i0[|c0[|e0[|? ?]]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=field_cost).
assert(Hx:forall k,k<=field_cost ->kx k)by(intros z H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=field_cost)with(fun(_:env) (_:world)=>kx).
change(fun(_:panSem.v 64) (_:world) (k:N)=>k<=field_cost)with(fun(_:panSem.v 64) (_:world)=>kx).
clearbody kx.
destruct a0 as[[a]|?|? ?];destruct i0 as[[i]|?|? ?];destruct c0 as[[c]|?|? ?];destruct e0 as[[e]|?|? ?].
all:unfold guestFn_tx_scalar_word,scalar_specs;cbn[Yh body].
all:repeat first[progress iwalk|progress unfold scalar_field];try solve[unfold after,field_cost in*;apply Hx;lia].
all:match goal with H:(if word_cmp Lower(n2w 8) ?n then _ else _)=n2w 0|- _=>apply YzL in H;cbn[word_cmp]in H;rewrite YpC in H;apply N.ltb_ge in H;change(w2n(n2w 8:word 64))with 8 in H;rewrite<-(n2w_w2n n);set(len8:=w2n n)in*;clearbody len8;rename H into M8 end.
all:match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Ye1(up_with l(strlit "j") (strlit "v")len8 60 4000))end; [exists 0;eexists;split;[lia|split;[reflexivity|unfold after in*;lia]]|].
all:intros l' u b(j&x&Lj& -> &Pay);apply kept_turn;[let z:=fresh in set(z:=pcost _);vm_compute in z;subst z;unfold after,field_cost in*;apply Hx;lia|reduce;split;intro G]; [apply more_up in G;[|unfold wrap;lia|unfold wrap;lia]|];lwalk;try solve[unfold after,field_cost in*;apply Hx;lia].
all:exists(j+1);eexists;split;[lia|split;[rewrite(plus_one j);reflexivity|unfold after in*;lia]].
Qed.
End Qdoe.
Module Qdof.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe9 Qaz QbZ Qap QT QN QdY QhR Qs5 QBG QB4 QDY QES QdJ8 QdJ7 Qpp QdIj QdXr QdYx QdYz QdZ3 Qdlf.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import Qbf QbQ Qdlg QJ QmF QfP Qxf Qpn Qc6 QcM Qxb QdJk Qdlh QdW0 QdIm QdJf Qa4y QdW1 Qdoe QdQf QdQg QfH QdJj.
  Local Open Scope hol_string_scope.
Import QdYz QdZ3 Qdlf Qdlg Qdlh Qdoe.
Definition decode_rate:N:=Eval vm_compute in(YE(While records_test records_round)+record_step)/32+1.
Definition list_prices:=YaN(YkYo|+ (strlit "tx_scalar_u256",field_cost) |+ (strlit "tx_scalar_word",field_cost)).
Definition loop_marks(n:N) (p:prog 64):option N:=match p with While _ _=>Some n|_=>None end.
Definition records_flat:N:=Eval vm_compute in 2*YE(While records_test records_round)+record_step.
Definition grants_flat:N:=Eval vm_compute in 2*YE(While grants_test grants_round)+grant_step.
Definition loop_quote C l n p:=Qxb.paid_quote C(YmK list_prices 0)list_prices(Ybp l) (loop_marks n)400%nat p.
Definition known(o:option N):N:=match o with Some n=>n|None=>0 end.
Definition records_paid:N:=Eval vm_compute in known(loop_quote decode_rate[]records_flat(Yh guestFn_decode_access_list)).
Definition grants_paid:N:=Eval vm_compute in known(loop_quote decode_rate[]grants_flat(Yh guestFn_decode_authorizations)).
Definition rlp_rates:=[(strlit "decode_access_list",records_paid);(strlit "decode_authorizations",grants_paid)].
Definition rlp_paid:N:=Eval vm_compute in known(loop_quote decode_rate rlp_rates 0(Yh guestFn_decode_transaction_rlp)).
Definition wrapper_quote l:=rate_quote(YmK list_prices 0)list_prices(Ybp l)400%nat(Yh guestFn_decode_transaction).
Definition transaction_paid:N:=Eval vm_compute in known(wrapper_quote[(strlit "decode_transaction_rlp",rlp_paid)]).
Definition scan_known:N:=Eval vm_compute in scan_price.
Definition versioned_test:=fst YamX.
Definition versioned_round:=snd YamX.
Definition round_paid:N:=Eval vm_compute in known(loop_quote decode_rate[(strlit "decode_transaction",transaction_paid)]scan_known versioned_round).
Definition round_rate:N:=Eval vm_compute in(YE(While versioned_test versioned_round)+round_paid)/400+1.
Definition rounds_flat:N:=Eval vm_compute in 2*YE(While versioned_test versioned_round)+round_paid.
Definition hashes_rate:N:=Eval vm_compute in decode_rate+round_rate.
Definition hashes_flat:N:=Eval vm_compute in known(loop_quote hashes_rate[]rounds_flat YAy).
Local Opaque list_prices.
Lemma list_prices_sound F:@Yds F list_prices.
Proof.
Local Transparent list_prices.
unfold list_prices.
refine(YlM _ _ _ _ _ _ _ scalar_word_decl(word_work F)).
exact(YlM _ _ _ _ _ _(YkYp F)scalar_wide_decl(wide_work F)).
Qed.
Local Opaque list_prices.
Strategy expand[loop_quote wrapper_quote].
Example round_floors:floor_ok records_round=true/\floor_ok grants_round=true/\floor_ok versioned_round=true/\floor_ok YlAD=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example Y8U:YE(While records_test records_round)+record_step<=decode_rate*32/\YE(While grants_test grants_round)+grant_step<=decode_rate*96/\ YE(While versioned_test versioned_round)+round_paid<=round_rate*400.
Proof. repeat split;vm_compute;discriminate. Qed.
Example quotes_checked:loop_quote decode_rate[]records_flat(Yh guestFn_decode_access_list)=Some records_paid/\ loop_quote decode_rate[]grants_flat(Yh guestFn_decode_authorizations)=Some grants_paid/\ loop_quote decode_rate rlp_rates 0(Yh guestFn_decode_transaction_rlp)=Some rlp_paid/\ wrapper_quote[(strlit "decode_transaction_rlp",rlp_paid)]=Some transaction_paid/\ loop_quote decode_rate[(strlit "decode_transaction",transaction_paid)]scan_known versioned_round=Some round_paid/\ loop_quote hashes_rate[]rounds_flat YAy=Some hashes_flat.
Proof. Local Transparent list_prices. vm_compute;repeat split;reflexivity. Qed.
Local Opaque list_prices.
Section Paid.
Context {F:Type} (root:prog 64) (start:state 64 F).
Lemma list_env:Yh1 root start list_prices.
Proof. intros f ps body sh n D Q;exact(Ydz _ _ _ _(list_prices_sound F _ _ _ _ _ D Q)). Qed.
Lemma loop_quote_ok C l n p k q:Ycq C root start(Ybp l) ->marked_regions(loop_marks n)p=[(q,n)] \/marked_regions(loop_marks n)p=[] ->Yby C root start q n ->loop_quote C l n p=Some k ->Yby C root start p k.
Proof.
intros Rt Rg Q E;refine(Qxb.paid_quote_ok C _ _ _ _ root start(fun p n H=>YUB _ _ _ 0 list_env p n H)list_env Rt 400%nat p k _ E).
intros q0 m In;destruct Rg as[Rg|Rg];rewrite Rg in In;[destruct In as[Eq|[]];injection Eq as<- <-;exact Q|destruct In].
Qed.
Lemma paid_unmarked C l n p k:Ycq C root start(Ybp l) ->marked_regions(loop_marks n)p=[] ->loop_quote C l n p=Some k ->Yby C root start p k.
Proof.
intros Rt Rg E;refine(Qxb.paid_quote_ok C _ _ _ _ root start(fun p n H=>YUB _ _ _ 0 list_env p n H)list_env Rt 400%nat p k _ E).
intros q0 m In;rewrite Rg in In;destruct In.
Qed.
Lemma records_loop_paid:Yby decode_rate root start(While records_test records_round)records_flat.
Proof.
refine(YkZP 0 decode_rate 32 root start records_test records_round record_step(proj1 round_floors)ltac:(lia) (Yr3 0 root start records_round record_step(proj1 round_floors) (Ydz _ _ _ _(record_work F))) (proj1 Y8U)_).
intros s v r u _ M H _ _ E R;exact(YlA4 F(dec_clock s)r u M H E R).
Qed.
Lemma grants_loop_paid:Yby decode_rate root start(While grants_test grants_round)grants_flat.
Proof.
refine(YkZP 0 decode_rate 96 root start grants_test grants_round grant_step(proj1(proj2 round_floors))ltac:(lia) (Yr3 0 root start grants_round grant_step(proj1(proj2 round_floors)) (Ydz _ _ _ _(grant_work F))) (proj1(proj2 Y8U))_).
intros s v r u _ M H _ _ E R;exact(YlA5 F(dec_clock s)r u M H E R).
Qed.
Lemma records_ok:Yby decode_rate root start(Yh guestFn_decode_access_list)records_paid.
Proof. exact(loop_quote_ok decode_rate[]records_flat(Yh guestFn_decode_access_list)records_paid(While records_test records_round) (no_rate _ _ _) (or_introl eq_refl)records_loop_paid(proj1 quotes_checked)). Qed.
Lemma grants_ok:Yby decode_rate root start(Yh guestFn_decode_authorizations)grants_paid.
Proof. exact(loop_quote_ok decode_rate[]grants_flat(Yh guestFn_decode_authorizations)grants_paid(While grants_test grants_round) (no_rate _ _ _) (or_introl eq_refl)grants_loop_paid(proj1(proj2 quotes_checked))). Qed.
Lemma rlp_ok:Yby decode_rate root start(Yh guestFn_decode_transaction_rlp)rlp_paid.
Proof.
assert(Rt:Ycq decode_rate root start(Ybp rlp_rates))by exact(YkZN _ _ _ _ _ _ _ _ _ access_decl(YkZN _ _ _ _ _ _ _ _ _ authorizations_decl(no_rate _ _ _)grants_ok)records_ok).
refine(paid_unmarked decode_rate rlp_rates 0(Yh guestFn_decode_transaction_rlp)rlp_paid Rt eq_refl(proj1(proj2(proj2 quotes_checked)))).
Qed.
Lemma transaction_rlp_decl:Yk4(strlit "decode_transaction_rlp") [(strlit "p",One);(strlit "len",One)] (Yh guestFn_decode_transaction_rlp)One.
Proof. Local Transparent Yi guestAst. look_up. Qed.
Local Opaque Yi guestAst.
Lemma transaction_ok:Yby decode_rate root start(Yh guestFn_decode_transaction)transaction_paid.
Proof.
refine(YkVQ decode_rate _ _ _ root start(fun p n H=>YUB _ _ _ 0 list_env p n H)list_env(YkZN _ _ _ _ _ _ _ _ _ transaction_rlp_decl(no_rate _ _ _)rlp_ok)400%nat _ _(proj1(proj2(proj2(proj2 quotes_checked))))).
Qed.
Lemma round_ok:Yby decode_rate root start versioned_round round_paid.
Proof.
refine(loop_quote_ok decode_rate[(strlit "decode_transaction",transaction_paid)]scan_known versioned_round round_paid YlAD(YkZN _ _ _ _ _ _ _ _ _ transaction_decl(no_rate _ _ _)transaction_ok) (or_introl eq_refl) (Yr3 _ root start YlAD scan_known(proj2(proj2(proj2 round_floors))) (Ydz _ _ _ _ _)) (proj1(proj2(proj2(proj2(proj2 quotes_checked)))))).
pose proof(YlAL F)as H;change scan_price with scan_known in H;exact H.
Qed.
Lemma grows_room(s u:state 64 F):has_heap s ->has_heap u ->YTZ(globals u)+400<=YTZ(globals s) ->room u+400<=room s.
Proof.
intros(a&h&H&_&U)(b&g&G&_&V);unfold YTZ;rewrite H,G;cbn[ValWord].
rewrite(proj2(N.leb_le _ _)U),(proj2(N.leb_le _ _)V),(YvV s h H U),(YvV u g G V);lia.
Qed.
Lemma rounds_ok:Yby hashes_rate root start(While versioned_test versioned_round)rounds_flat.
Proof.
refine(YkZP decode_rate round_rate 400 root start versioned_test versioned_round round_paid(proj1(proj2(proj2 round_floors)))ltac:(lia)round_ok(proj2(proj2 Y8U))_).
intros s v r u _ M H _ _ E R.
destruct(YeB versioned_round(dec_clock s)u r(proj1(proj2(proj2 round_floors)))M H E ltac:(destruct R as[->| ->];reflexivity))as(_&Hu).
exact(grows_room s u H Hu(YkzM(dec_clock s)u r R(proj1 M)E)).
Qed.
Theorem hashes_ok:Yby hashes_rate root start YAy hashes_flat.
Proof. exact(loop_quote_ok hashes_rate[]rounds_flat YAy hashes_flat(While versioned_test versioned_round) (no_rate _ _ _) (or_introl eq_refl)rounds_ok(proj2(proj2(proj2(proj2(proj2 quotes_checked)))))). Qed.
End Paid.
Print hashes_rate. Print hashes_flat.
End Qdof.
Module Qdog.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ.
Import Qav QIS QaW QG Qbg QJk.
Definition hashes_mark(p:prog 64):bool:=match p with Dec v _ _(Dec t _ _(Dec n _ _(Dec h _ _ _)))=>bool_decide(v=strlit "pl")&&bool_decide(t=strlit "txs")&&bool_decide(n=strlit "ntx")&&bool_decide(h=strlit "vh")|_=>false end.
Definition Ylax:=outside_names(List.map strlit["main";"verify_stateless_new_payload";"attempt_l7";"attempt_l6";"attempt_l5";"attempt_l4";"attempt_l3";"attempt_l2";"attempt_l1";"run_attempt";"is_valid_versioned_hashes"]).
Example hashes_unique_check:forallb(YaF hashes_mark Ylax)(functions guestAst)=true/\ YeM(fun p=>negb(separated hashes_mark Ylax p))QG.entry_call=[].
Proof. vm_compute;split;reflexivity. Qed.
Theorem Ylay {F}(start s t:state 64 F):code start=Yi ->reached QG.entry_call start(Yh guestFn_is_valid_versioned_hashes)s ->reached QG.entry_call start(Yh guestFn_is_valid_versioned_hashes)t ->s=t.
Proof.
intros C A B;destruct hashes_unique_check as[Closed Static].
exact(YdZK _ _ Closed QG.entry_call start(Yh guestFn_is_valid_versioned_hashes)s t C Static eq_refl A B).
Qed.
End Qdog.
Module Qdoh.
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
Import QaD Qcx QbY QT QeE QaX QbH QQ Qac QJ Qaj QcZ QN QG Qak Q8E.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa4y.
Lemma Ylaz {F} (start s:state 64 F):mapped start ->reached QG.entry_call start Yny s ->exists entry rv mid,reached QG.entry_call start YAy entry/\ evaluate(YAy,entry)=(Some(panSem.Return rv),mid) /\globals s=globals mid.
Proof.
intros M Root.
destruct count_validation_path as(_&U&Slot&Spine&Pure).
destruct(YeW _ _ _ _ _ _ U(proj1 M)Root)as(b&V&Steps);pose proof(path_mapped _ _ _ _ M V)as Mb.
destruct Steps as(q&c& [= <-] &Bound&Rest).
destruct(Yl0[seq_second;seq_second;seq_second] (YkY "validate_header")_ _ _ _ _ Yny b c U(proj1 Mb)Bound)as(pc&ls&rt&rv&mid& (vs&Args&Look&Nz) &Run& ->).
assert(Fn:FLOOKUP Yi(strlit "is_valid_versioned_hashes")=Some([(strlit "si",One)],(Yh guestFn_is_valid_versioned_hashes,One)))by(vm_compute;reflexivity).
pose proof(Yak b _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
lazymatch type of Rest with follows_route _ _ ?cont _ _=>set(c:=cont)in*end.
assert(Mc:mapped c)by(exact(YI _(set_locals ls(dec_clock b))_ _ Run Mb)).
assert(Tail:unique_route[seq_second;seq_second;seq_second] (YkY "validate_header")YcqP Yny)by(exact(proj2 U)).
destruct(YfM _ _ _ _ _(YtA _ _ _ _ _ _ _ Tail Spine(proj1 Mc)Rest))as(last&Prefix&Mg).
assert(Same:Yx s=Yx mid)by(rewrite<-Mg;exact(Ygp no_reads YhH _ Pure c last _(proj1 Mc)Prefix)).
pose proof(f_equal fst Same)as Mem;pose proof(f_equal snd Same)as Gl;change(memory s=memory mid)in Mem;change(globals s=globals mid)in Gl.
exists entry,rv,mid;split;[|exact(conj Run Gl)].
eapply reached_child;[exact V|].
change(child_run(DecCall(strlit "vvh")One(strlit "is_valid_versioned_hashes") [Var Local(strlit "si")]YcqP)b YAy entry).
eapply bound_run with(rt:=rt);exists vs;auto.
Qed.
End Qdoh.
Module Qdoi.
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
Import QaD Qcx QbY QT Qbo QeE QaX QQ QJ QN Qh9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb8 Qc6 QP0 Qdy QaM QcM.
Definition Ylb0:=spine_route(YkY "execute_block")Yny.
Definition Ylb1:=spine_route YJK Yi8.
Lemma Ylb2:unique_route Ylb0(YkY "execute_block")Yny Yzw/\ spine_check Ylb0(YkY "execute_block")(YkY "execute_block")Yny=true/\ floor_ok(before_mark(YkY "execute_block")Yny)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ylb3:unique_route Ylb1 YJK Yi8 YaO/\ spine_check Ylb1 YJK YJK Yi8=true/\ floor_ok(before_mark YJK Yi8)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma prefix_room {F} mark ds root p(s t:state 64 F):unique_route ds mark root p ->spine_check ds mark mark root=true ->floor_ok(before_mark mark root)=true ->mapped s ->has_heap s ->follows_route ds root s p t ->room t<=room s/\has_heap t.
Proof.
intros U Ch Fl M H Visit.
destruct(YfM _ _ _ _ _(YtA _ _ _ _ _ _ _ U Ch(proj1 M)Visit))as(last&Prefix&Mg).
pose proof(f_equal snd Mg)as Gl;change(globals last=globals t)in Gl.
unfold room,has_heap;rewrite<-Gl.
exact(YeB _ _ _ _ Fl M H Prefix eq_refl).
Qed.
End Qdoi.
Module Qdoj.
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
Import QbY QT Qb1u QaX QQ Qac QJ QN QG Qh9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb8 Qc6 QaM QcM Qdoh Qdoi Qa4y.
Theorem Ylb4 {F} (start b:state 64 F):mapped start ->reached QG.entry_call start YaO b ->exists entry rv mid,reached QG.entry_call start YAy entry/\ evaluate(YAy,entry)=(Some(panSem.Return rv),mid) /\ (has_heap mid ->room b<=room mid).
Proof.
intros M R;destruct Ylb3 as(B&S&T).
destruct(YeW _ _ _ _ start b B(proj1 M)R)as(en&Entry&Path).
destruct(ProofBatch0075.Qb1u.timed_execute_caller start en M Entry)as(c&Call&Time&G&_).
destruct(YeW _ _ _ _ start c(proj1 execute_from_setup) (proj1 M)Call)as(z&Z&q&y& [= <-] &Edge&_& ->).
assert(Eq:z=c)by(inversion Edge;subst;reflexivity);subst z.
destruct Ylb2 as(U&Ch&Fl).
destruct(YeW _ _ _ _ start c U(proj1 M)Z)as(s&Visit&V).
destruct(Ylaz start s M Visit)as(i&rv&mid&Reach&Eval&Gl).
exists i,rv,mid;split;[exact Reach|split;[exact Eval|]].
intros Heap.
assert(H:has_heap s)by(unfold has_heap;rewrite Gl;exact Heap).
destruct(prefix_room _ _ _ _ _ _ U Ch Fl(path_mapped _ _ _ _ M Visit)H V)as(L&Hc).
assert(He:has_heap en)by(unfold has_heap;rewrite G;exact Hc).
pose proof(proj1(prefix_room _ _ _ _ _ _ B S T(path_mapped _ _ _ _ M Entry)He Path))as K.
unfold room in*;rewrite G in K;rewrite Gl in L;exact(N.le_trans _ _ _ K L).
Qed.
End Qdoj.
Module Qdok.
Import Classical_Prop.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import QaP QaT QkC QaEx Qh5 Qab Qfy.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QgV QN QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork.
Import Qva Qa3 Qe4 QdIm.
Import string.
Import QSV QdIs QdIt Qgf QdJ4.
Import QsC Qc6 QcM Qs5 Qpp.
Import ListNotations. Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdW3.
  Import Qdof Qb8.
Definition limited {F}(start:state 64 F)cap:=forall b,reached QG.entry_call start YaO b ->room b<=cap.
Definition before_price cap:=hashes_flat+hashes_rate*(251658241-cap).
End Qdok.
Module Qdol.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe9 Qaz QbZ QT QN QdY Qs5 QBG QB4 QDY QES QdJ8 QdIm QbQ Qa4y Qmj Qa0B QtV QJ Qi2 QrO QaHG Qbf QdJ7 QdJe QdJN.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import Qgf QdQe.
Import QdnM.
Import QdnO.
Definition fast_static f:=if bool_decide(f=strlit "validate_headers")then Some QdnJ.headers_price else if(bool_decide(f=strlit "header_hash") ||bool_decide(f=strlit "validate_header"))%bool then YaN enc_table f else if bool_decide(f=strlit "nodedb_build")then Some returning_price else Ykz5 f.
Definition fast_phase_prices vh si ph eb f:=if bool_decide(f=strlit "is_valid_versioned_hashes")then Some vh else if bool_decide(f=strlit "execute_block")then Some eb else if bool_decide(f=strlit "payload_header")then Some ph else if bool_decide(f=strlit "state_init")then Some si else fast_static f.
Definition fast_phase_open f:=if bool_decide(f=strlit "is_valid_versioned_hashes") || (bool_decide(f=strlit "execute_block") ||bool_decide(f=strlit "payload_header") ||bool_decide(f=strlit "state_init"))then Some(0,[f])else option_map Y2S(fast_static f).
Definition fast_pending vh si ph eb(f:funname):N:=if bool_decide(f=strlit "is_valid_versioned_hashes")then vh else Yan1 si ph eb f.
  Definition fast_attempt_rest:N:=Eval vm_compute in match fine_open_quote fast_phase_open(Yh guestFn_run_attempt)with Some(k,_)=>k|None=>0 end.
Print fast_attempt_rest.
Example fast_attempt_structure:fine_open_quote fast_phase_open(Yh guestFn_run_attempt)=Some(fast_attempt_rest,List.map strlit["state_init";"payload_header";"is_valid_versioned_hashes";"execute_block"]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque fast_static.
Lemma fast_phase_agree vh si ph eb f:YUz(fast_pending vh si ph eb) (fast_phase_open f) (fast_phase_prices vh si ph eb f).
Proof.
unfold fast_phase_open,fast_phase_prices;destruct(bool_decide(f=strlit "is_valid_versioned_hashes"))eqn:V,(bool_decide(f=strlit "execute_block"))eqn:E, (bool_decide(f=strlit "payload_header"))eqn:P,(bool_decide(f=strlit "state_init"))eqn:S;try apply Yamm;intros t[= <-];unfold open_value,fast_pending,Yan1;cbn[fst snd map fold_right];rewrite ?V,?E,?P,!N.add_0_r;reflexivity.
Qed.
Theorem fast_phase_affine vh si ph eb:Ydp(fast_phase_prices vh si ph eb) (Yh guestFn_run_attempt)=Some(fast_attempt_rest+vh+si+ph+eb).
Proof.
pose proof(Yamr _ _ _(fast_phase_agree vh si ph eb)_ _ fast_attempt_structure)as Eq.
rewrite Eq;change(Some(fast_attempt_rest+(si+(ph+(vh+(eb+0)))))=Some(fast_attempt_rest+vh+si+ph+eb));f_equal;lia.
Qed.
Local Transparent fast_static.
Lemma fast_static_sound F root start: @YbY F root start(Yh guestFn_nodedb_build)returning_price -> @Yh1 F root start fast_static.
Proof.
intros Db f args p sh n D;unfold fast_static;destruct(bool_decide(f=strlit "validate_headers"))eqn:C.
{ apply bool_decide_spec in C;subst f;intros[= <-].
apply Ydz;assert(L:FLOOKUP Yi(strlit "validate_headers")=Some([(strlit "arr",One);(strlit "n",One)],(headers_body,Comb[One;One])))by(vm_compute;reflexivity).
rewrite L in D;injection D as _<- _;pose proof(QdnJ.headers_work F)as H;rewrite QdnJ.headers_checked in H;exact H. }
destruct((bool_decide(f=strlit "header_hash") ||bool_decide(f=strlit "validate_header"))%bool).
- intro H;apply Ydz;exact(YlYe F _ _ _ _ _ D H).
- destruct(bool_decide(f=strlit "nodedb_build"))eqn:G.
{ apply bool_decide_spec in G;subst f;intros[= <-];rewrite(proj2(proj2 database_declarations))in D;injection D as _<- _;exact Db. }
intro H;apply Ydz;exact(YkzC F _ _ _ _ _ D H).
Qed.
Local Opaque fast_static fast_attempt_rest.
Theorem fast_reached_attempt {F} root(start:state 64 F)vh si ph eb:YbY root start(Yh guestFn_nodedb_build)returning_price ->YbY root start YAy vh ->YbY root start(Yh guestFn_state_init)si ->YbY root start(Yh guestFn_payload_header)ph ->YbY root start(Yh guestFn_execute_block)eb ->YbY root start(Yh guestFn_run_attempt) (fast_attempt_rest+vh+si+ph+eb).
Proof.
intros Db Vh Si Ph Eb;refine(YMW root start _(fast_phase_prices vh si ph eb)_ _ _(YSz _) (fast_phase_affine vh si ph eb)).
intros f ps p sh n D;unfold fast_phase_prices;destruct attempt_decls as(S&P&E&V).
destruct(bool_decide(f=strlit "is_valid_versioned_hashes"))eqn:B9.
{ apply bool_decide_spec in B9;subst f;intros[= <-];rewrite V in D;injection D as _<- _;exact Vh. }
destruct(bool_decide(f=strlit "execute_block"))eqn:B0.
{ apply bool_decide_spec in B0;subst f;intros[= <-];rewrite E in D;injection D as _<- _;exact Eb. }
destruct(bool_decide(f=strlit "payload_header"))eqn:B1.
{ apply bool_decide_spec in B1;subst f;intros[= <-];rewrite P in D;injection D as _<- _;exact Ph. }
destruct(bool_decide(f=strlit "state_init"))eqn:B2.
{ apply bool_decide_spec in B2;subst f;intros[= <-];rewrite S in D;injection D as _<- _;exact Si. }
exact(fast_static_sound _ _ _ Db _ _ _ _ _ D).
Qed.
End Qdol.
Module Qdom.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import QaP QaT QkC QaEx Qh5 Qab Qaw QcE Qb7 Qfy.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QgV QN QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork.
Import Qva Qa3 Qe4 QcL Qdk QdIm.
Import string.
Import QSV QdIs QdIt Qgf QdJ4.
Import QsC QcM Qs5 Qpp.
Import ListNotations. Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdW3 Qa4y.
  Import Qdof.
Definition hashes_price:N:=Eval vm_compute in hashes_flat+hashes_rate*251658241.
Print hashes_price.
Theorem hashes_covered:Yjy YAy hashes_price.
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd Ycw)).
intros input ctxt s0 k(D&Facts).
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock k s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
intros u r z j At Mu E Nt W.
destruct(Qdli.hashes_heap _ u M B U P At)as[Heap Cap].
pose proof(YkVN _ _ _ _ _(hashes_ok _ _)u r z j At Mu Heap E Nt W)as Le.
pose proof(N.mul_le_mono_l _ _ hashes_rate Cap);unfold hashes_price,hashes_flat,hashes_rate in*;lia.
Qed.
End Qdom.
Module Qdon.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qav QJ QN QT QQ Qar Qbr Qaf Qbp Q7a.
Import Parameters SourceSemantics.
Import Qaw Qa96 Qt1 QlJ Qx6 QG.
Local Opaque Yi evaluate Yh.
Import QcT Qc6 QcM.
Import panProps.
Import Qac QdL QdPW.
Open Scope N_scope.
  Local Transparent Yh.
Definition YMk:=site Ykv1 payload.
Definition Ylb5(p:prog 64):bool:=match p with While _(Seq(panLang.Call _ f _)_)=>bool_decide(f=strlit "htr_pbytes")|_=>false end.
Definition outside_hash f:=negb(existsb(fun k=>bool_decide(f=k))(map strlit["main";"htr_new_payload_request";"htr_payload"])).
Example tx_loop_body_marked:Ylb5 YMk=true.
Proof. vm_compute;reflexivity. Qed.
Local Transparent Yi.
Example hash_exclusions:forallb(YaF Ylb5 outside_hash)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ylb6:FLOOKUP Yi(strlit "htr_new_payload_request")=Some([(strlit "si",One);(strlit "out",One)],(Yh guestFn_htr_new_payload_request,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ylb7:FLOOKUP Yi(strlit "htr_payload")=Some([(strlit "pl",One);(strlit "out",One)],(Yh guestFn_htr_payload,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi YMk.
Definition Ylb8 {F} (p:prog 64) (s:state 64 F):=forall u,reached p s YMk u ->YZ u.
Definition Ylb9 {F} p:=forall s:state 64 F,mapped s ->YZ s ->Ylb8 p s.
Definition no_hash:=excludes_site Ylb5 outside_hash.
Lemma YlbA {F} p(s:state 64 F):code s=Yi ->no_hash p=true ->Ylb8 p s.
Proof.
intros C E u R;pose proof(YaU _ _ hash_exclusions _ _ _ _ C E R)as Off;rewrite tx_loop_body_marked in Off;discriminate Off.
Qed.
Lemma YlbB {F} p(s:state 64 F):Ylb5 p=false -> (forall q u,child_run p s q u ->Ylb8 q u) ->Ylb8 p s.
Proof.
intros Off Step u R;destruct(Ya5 _ _ _ _ R)as[(-> & ->)|(a&b&A&B)].
- rewrite tx_loop_body_marked in Off;discriminate Off.
- exact(Step _ _ A _ B).
Qed.
Lemma YlbC {F} p:no_hash p=true ->@Ylb9 F p.
Proof. intros Q s M _;apply YlbA;[exact(proj1 M)|exact Q]. Qed.
Lemma YlbD {F} k sh e p:@Ylb9 F p ->@Ylb9 F(Dec k sh e p).
Proof.
intros Path s M A;apply YlbB;[reflexivity|].
intros q u Step;inversion Step;subst;apply Path;assumption.
Qed.
Lemma YlbE {F} a b:@Ylb9 F a -> @Ylb9 F b -> (forall s t:state 64 F,mapped s ->YZ s ->evaluate(a,s)=(None,t) ->YZ t) -> @Ylb9 F(Seq a b).
Proof.
intros L R Keep s M A;apply YlbB;[reflexivity|].
intros q u Step;inversion Step;subst;[apply L;assumption|].
apply R;[eapply YI;eassumption|eapply Keep;eassumption].
Qed.
Lemma YlbF {F} a b:@Ylb9 F a ->no_hash b=true ->@Ylb9 F(Seq a b).
Proof.
intros Left Right s M A;apply YlbB;[reflexivity|].
intros q u Step;inversion Step;subst;[exact(Left _ M A)|].
eapply YlbA;[exact(YJ _ _(proj1 M)_ _(reached_child _ _ _ _ _ _(reached_root _ _)Step))|exact Right].
Qed.
Lemma YlbG {F} k sh f args p:Ylb5(DecCall k sh f args p)=false ->outside_hash f=true -> @YaD3 F f -> @Ylb9 F p ->@Ylb9 F(DecCall k sh f args p).
Proof.
intros Mk Off Keep Path s M A;apply YlbB;[exact Mk|].
intros q u Step;inversion Step;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>apply YlbA;[exact(proj1 M)|exact(YeP _ _ hash_exclusions _ _ _ _ _ _(proj1 M)E Off)]end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&Cl);rewrite(proj1 M)in L end.
apply Path.
+match goal with E:evaluate(_,?entry)=_|- _=>exact(YI _ entry _ _ E M)end.
+match goal with E:evaluate(_,?entry)=(Some(panSem.Return ?v),?z) |- _=>exact(Keep _ _ _ _ L(dec_clock s)z v M A E)end.
Qed.
Local Transparent YMk.
Lemma YlbH:exists g b,YMk=While g b/\no_hash b=true/\arena_check YAd b=true.
Proof. do 2 eexists;split;[vm_compute;reflexivity|split;vm_compute;reflexivity]. Qed.
  Lemma YlbI {F}:@Ylb9 F YMk.
Proof.
intros s M A u R;destruct YlbH as(g&b&Eq&Off&Chk);rewrite Eq in R.
assert(I:forall q v,reached(While g b)s q v ->(q=While g b/\YZ v) \/no_hash q=true).
{ intros q v P;induction P as[|p x q v P IH Step];[left;auto|].
pose proof(path_mapped _ _ _ _ M P)as Mx.
destruct IH as[(-> &Ax)|Ex];[|right;exact(YAN _ _ hash_exclusions _ _ _ _(proj1 Mx)Step Ex)].
inversion Step;subst;[right;exact Off|left;split;[reflexivity|]].
match goal with E:evaluate(b,_)=(?r,_),K:?r=None \/_|- _=>refine(Yv0 YAd YJO _ Chk(dec_clock x)v r Mx Ax E _);destruct K as[->| ->];exact Logic.I end. }
destruct(I _ _ R)as[(_&Q)|Q];[exact Q|].
exfalso;rewrite<-Eq in Q;revert Q;vm_compute;discriminate.
Qed.
Local Opaque YMk.
Lemma YlbJ {F} f args ps body rt:FLOOKUP Yi f=Some(ps,(body,rt)) ->@Ylb9 F body ->@Ylb9 F(panLang.Call(Some(None,None))f args).
Proof.
intros Decl Body s M A;apply YlbB;[reflexivity|].
intros q u Step;inversion Step;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),Decl in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
apply Body;assumption.
Qed.
Lemma YlbK {F} f ps body rt:FLOOKUP Yi f=Some(ps,(body,rt)) ->arena_check YAd body=true ->@YaD3 F f.
Proof.
intros D C vs p ls sh L s t v M A E;unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate].
exact(Yv0 YAd YJO _ C(set_locals ls s)t(Some(panSem.Return v))M A E Logic.I).
Qed.
Lemma mark_lookup:FLOOKUP Yi(strlit "heap_mark")=Some([],(Yh guestFn_heap_mark,One)).
Proof. vm_compute;reflexivity. Qed.
Ltac route_step:=first[apply YlbD|eapply YlbG;[reflexivity|vm_compute;reflexivity|first[apply YagC|exact(YlbK _ _ _ _ mark_lookup ltac:(vm_compute;reflexivity))]|] |eapply YlbE;[apply YlbC;vm_compute;reflexivity| |intros st fin M A E;refine(Yv0 YAd YJO _ _ st fin None M A E Logic.I);vm_compute;reflexivity]].
Lemma YlbL {F}:@Ylb9 F(Yh guestFn_htr_payload).
Proof.
unfold Yh;cbn[guestFn_htr_payload body];repeat route_step.
eapply YlbF;[exact(@YlbI F)|vm_compute;reflexivity].
Qed.
Lemma YlbM {F}:@Ylb9 F(Yh guestFn_htr_new_payload_request).
Proof.
unfold Yh at 1;cbn[guestFn_htr_new_payload_request body];do 2 route_step.
eapply YlbF;[eapply YlbJ;[exact Ylb7|exact(@YlbL F)]|vm_compute;reflexivity].
Qed.
Ltac main_step:=first[apply YlbD|eapply YlbF;[eapply YlbJ;[exact Ylb6|exact(@YlbM _)]|vm_compute;reflexivity] |eapply YlbG;[reflexivity|vm_compute;reflexivity|apply YagC|] |eapply YlbE;[apply YlbC;vm_compute;reflexivity| |first[apply YbLK|intros st fin M A E;refine(Yv0 YAd YJO _ _ st fin None M A E Logic.I);vm_compute;reflexivity]]].
Lemma YlbN {F}:@Ylb9 F YoO.
Proof. unfold YoO,Yqc;cbn[guestFn_main body];repeat main_step. Qed.
Lemma YlbO {F} (s:state 64 F):mapped s ->base_addr s=n2w sourceBase ->Ylb8 Yqc s.
Proof.
intros M Base;change Yqc with(Seq YgB YoO);apply YlbB;[reflexivity|].
intros q u St;inversion St;subst.
- apply YlbA;[exact(proj1 M)|vm_compute;reflexivity].
- apply YlbN;[eapply YI;eassumption|eapply Yy4;eassumption].
Qed.
Theorem YlbP {F} (s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->reached QG.entry_call s YMk u ->YZ u.
Proof.
intros M Base;revert u;change(Ylb8 QG.entry_call s);apply YlbB;[reflexivity|].
intros q u Step;inversion Step;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
exact(YlbO(set_locals ls(dec_clock s))M Base).
Qed.
Theorem YlbQ {F} (s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->reached QG.entry_call s YMk u ->has_heap u.
Proof.
intros M Base R;destruct(YlbP s u M Base R)as(h&fp&sp& (Ph&_) & (Low&High&_)).
exists(w2n h);exists h;split;[exact Ph|split;[lia|exact High]].
Qed.
End Qdon.
Module Qdoo.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.
Import Qav QIS QaW QJk QG Qbg Qbp QbH Qdon QaIk QaIn.
Definition stage(p:prog 64):=match p with Seq a _=>Ylb5 a|_=>false end.
Lemma YlbR:forallb(YaF stage outside_hash)(functions guestAst)=true/\ YeM(fun p=>negb(separated stage outside_hash p))QG.entry_call=[] /\ forallb(cut_entry stage Ylb5(fun _=>true))(functions guestAst)=true/\ Yfu stage Ylb5(fun _=>true)QG.entry_call=true/\ YeM stage QG.entry_call=[Yc8X] /\ no_hash Yc8W=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YlbS {F}(start head u:state 64 F):code start=Yi ->reached QG.entry_call start Yc8X head ->reached QG.entry_call start YMk u ->reached YMk head YMk u.
Proof.
intros C Seed At;destruct YlbR as(Closed&Static&Check&Init&Sites&Tail).
destruct(Yfz _ _ _ Check _ _ _ _ C Init(eq_refl:Yfu stage Ylb5(fun _=>true)YMk=false)At)as(q&b&Mark&Seek&Next).
pose proof(Yc3 stage _ _ _ _ C Seek Mark)as Z;rewrite Sites in Z;destruct Z as[<-|[]].
pose proof(YdZK _ _ Closed QG.entry_call start Yc8X head b C Static eq_refl Seed Seek)as ->.
destruct(Ya5 _ _ _ _ Next)as[(Bad&_)|(a&x&Child&Visit)];[discriminate Bad|].
change(child_run(Seq YMk Yc8W)b a x)in Child.
pose proof(YfB _ _ _ _(YJ _ _ C _ _ Seek)Child)as Ca.
inversion Child;subst;[exact Visit|].
pose proof(YaU _ _ hash_exclusions _ _ _ _ Ca Tail Visit)as Off;rewrite tx_loop_body_marked in Off;discriminate.
Qed.
End Qdoo.
Module Qdop.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qe9 QT QN QQ QfC QdL QdKN QdKP QJ QaM QdPV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qbf Qap QQ QN QbQ Qbt QbZ.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QgV Qap QN QT QQ QJ Qdd QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qd9 QbQ Qva Qa3 Qe4.
Import Qgf QeI.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import Qd9 Qdd Qa04 Qmf.
Definition YlbT f:=if bool_decide(f=strlit "ceil_log2")then Some(Yne(Yh guestFn_ceil_log2)64)else YaN(Yu5 Yail(strlit "max"))f.
Definition YlbU(g:exp 64)(b:prog 64):option N:=Some(34000000000000).
Definition tree_price:N:=82068190993137.
Lemma YlbV:normal_quote_using YlbU YlbT merkle=Some tree_price.
Proof. vm_compute;reflexivity. Qed.
Lemma YlbW {F}:@Yds F YlbT.
Proof.
intros f args p sh n L;unfold YlbT;destruct(bool_decide _)eqn:D.
- apply bool_decide_spec in D;subst f;intros[= <-].
assert(Q:option_map(fun x=>fst(snd x))(FLOOKUP Yi(strlit "ceil_log2"))=Some(Yh guestFn_ceil_log2))by(vm_compute;reflexivity).
rewrite L in Q;injection Q as<-.
refine(Yajc _ _ _ _ _ L _ _).
+vm_compute in L;injection L as<- _<-;reflexivity.
+intros vs body ls rt E;apply Ya4R;exact(Ya3K _ _ Ya34 vs _ _ _ E).
- exact(YKD _ _ Yaim _ _ _ _ _ L).
Qed.
Lemma priced_rows {F}:@loop_obligations YlbU F merkle.
Proof.
repeat split;intros extra[= <-].
- intros s r t k M E G W;refine(N.le_trans _ _ _(Yajb Ya3Q Ykdp ltac:(vm_compute;reflexivity) (Ya4R _ _ Ykdq)s r t k M E G W)_);vm_compute;discriminate.
- intros s r t k M E G W;refine(N.le_trans _ _ _(Yajb extend_loop(Yj3 32*2)ltac:(vm_compute;reflexivity) (Ya4R _ _ Ykdz)s r t k M E G W)_);vm_compute;discriminate.
Qed.
Theorem YlbX {F}:@Yb9 F YE merkle tree_price.
Proof. exact(YBK YlbU YlbT YlbW merkle tree_price priced_rows YlbV). Qed.
End Qdop.
Module Qdoq.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qe9 QU QT QN QQ QdL QaZ QdKN QdO QJ QaM QaHr QdPU QdPV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QU QT Qbf Qb4 Qap QQ QN Qbt QbZ Qaz.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QgV Qaz Qap QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import Qgf.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import Qdop.
Definition YlbY(f:mlstring):option N:=if bool_decide(f=strlit "merkleize")then Some Qdop.tree_price else None.
Lemma YlbZ {F}:@Yds F YlbY.
Proof.
intros f ps p sh n D;unfold YlbY;destruct(bool_decide _)eqn:E;[|discriminate].
apply bool_decide_spec in E;subst f;intros[= <-].
rewrite merkle_decl in D;injection D as<- <- <-;exact YlbX.
Qed.
Definition Ylba:=Eval vm_compute in match Ydp YlbY YTM with Some n=>n|None=>0 end.
Print Ylba.
Lemma Ylbb {F}:@Yb9 F YE YTM Ylba.
Proof. refine(Yeg _ YlbZ _ _ _);vm_compute;reflexivity. Qed.
Definition walk_inv {F} w(s:state 64 F)j:=exists m,m+j=16/\mapped s/\tree_state m s/\Ya s nkey w/\(m=16 ->w2n w<=offset 16).
Lemma Ylbc {F} w(s:state 64 F):walk_inv w s 16 ->Qb4.Ybr s YNp(YE YNp+(YE YNp+Ylba)*16).
Proof.
intros Inv r t k E Good W;refine(Yn7 YE outer_guard YTM(walk_inv w)Ylba _ 16 s r t Inv E Good k W).
intros x j v o u(m&Sum&M&St&N&End)G NZ Tick Step NT.
rewrite(guard_word m w x ltac:(lia)St N)in G.
destruct(N.ltb_spec(offset m)(w2n w))as[More|Done];[|injection G as<-;contradiction].
assert(L:m<=15)by(destruct(N.eq_dec m 16);[specialize(End e);rewrite e in More|];lia).
split;[intros i A;exact(Ylbb(dec_clock x)_ _ _ M Step NT A)|].
destruct o as[o|].
- pose proof(YfF YTM ltac:(vm_compute;reflexivity)_ _ _ Step)as Flow;destruct o;try contradiction Flow;lia.
- destruct(tree_step m w(dec_clock x)u M L St N More Step)as(T&H&B).
exists(j-1);split;[lia|exists(m+1);split;[lia|split;[exact(YI _ _ _ _ Step M)|]]].
split;[exact T|split;[exact H|intro;apply B;lia]].
Qed.
End Qdoq.
Module Qdor.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qe9 QU QT QN QQ QdL QaZ QdKN QJ QaM Qa06 QdPU QdPV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QU QT Qb4 Qap QQ QN Qbt QbZ Qaz.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QgV Qaz Qap QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import Qgf.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QAX Qdoq QxN.
Definition Ylbd:=YE YNp+(YE YNp+Ylba)*16.
Definition Ylbe:=segment_base Ya4B+13580*(clear_price+(32+rest_price)).
Definition tail_fee:=declaration_work Ykuf(1+(Ylbd+Ylbe)).
Lemma Ylbf {F}:@Yb9 F YE Ykuf tail_fee.
Proof.
intros s r t k M E G W;refine(YTY Ykuf s(1+(Ylbd+Ylbe))_ r t k E G W).
rewrite(proj2 progressive_shape).
intros a[= <-]b[= <-]c[= <-].
set(u:=set_var szname(ValWord(n2w 1))(set_var off(ValWord(n2w 0))(set_var kname(ValWord(n2w 0))s))).
change(Qb4.Ybr u(Seq YNp Ya4B) (1+(Ylbd+Ylbe))).
assert(Mu:mapped u)by exact M.
assert(St:tree_state 0 u)by(unfold tree_state,Ya,u;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split).
clearbody u.
destruct(FLOOKUP(locals u)nkey)as[[[w]|?|? ?]|]eqn:N.
{ apply YxV.
- apply(Ylbc w);exists 0;split;[reflexivity|split;[exact Mu|split;[exact St|split;[exact N|discriminate]]]].
- intros z Run x y j Ev Nt Work.
destruct(proj2(Ykue w 16%nat 0 u eq_refl Mu St N ltac:(discriminate))z Run)as(i&Le&Ki).
pose proof(YI _ _ _ _ Run Mu)as Mz.
pose proof(finish_known z i Mz Ki Le)as Bound.
pose proof(Yaja Ya4B z j ltac:(vm_compute;reflexivity) (proj1 Mz)Work)as Cost.
unfold Ylbe;lia. }
all:assert(Bad:eval u outer_guard=None)by(unfold outer_guard;cbn[eval];change(FLOOKUP(locals u)(strlit "n"))with(FLOOKUP(locals u)nkey);rewrite N;destruct(FLOOKUP(locals u)off)as[[[?]|?|? ?]|];reflexivity).
all:apply YxV;change YNp with(While outer_guard YTM).
all:try solve[intros z Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Bad in Run;discriminate].
all:intros x y j Ev Nt Work;rewrite YaS in Work;cbn[work_layer]in Work;unfold QaR.Yan in Work;rewrite Bad in Work;injection Work as<-;unfold Ylbd;apply N.le_add_r.
Qed.
End Qdor.
Module Qdos.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qe9 QT QN QdL QaZ QdKN QJ QaM.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qap QN QbQ Qbt QbZ.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QgV Qap QN QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qd9 QbQ Qva Qa3 Qe4.
Import Qgf.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import Qd9 Qdor Qa6o.
Fixpoint YlXS(p:prog 64):N:=match p with|DecCall _ _ f _ q=>YE p+(match YaN Yail f with Some n=>n|None=>0 end+YlXS q) |_=>tail_fee end.
Lemma Ylbg {F} key sh f args q n:YaN Yail f=Some n -> @Yb9 F YE q(YlXS q) -> @Yb9 F YE(DecCall key sh f args q) (YlXS(DecCall key sh f args q)).
Proof.
intros P Tail s r t k M E G W;cbn[YlXS];rewrite P.
refine(Yb5c _ _ _ _ _ _ _ _ M _ Tail r t k E G W).
intros body ls rt(vs&A&L&Tick).
unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP Yi f)as[[ps[p sr]]|]eqn:D;[|discriminate].
destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
intros x y j;apply(Yaim _ _ _ _ _ D P);exact M.
Qed.
Definition Ylbh:=Eval vm_compute in YlXS progressive.
Print Ylbh.
Lemma Ylbi {F}:@Yb9 F YE progressive Ylbh.
Proof.
assert(Q:YlXS progressive=Ylbh)by(vm_compute;reflexivity);rewrite<- Q.
do 3(eapply Ylbg;[vm_compute;reflexivity|]).
exact Ylbf.
Qed.
End Qdos.
Module Qdot.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qe9 QT QN QdL QaZ QdKN QJ QaM Qa06 QdPV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qbf QN QbQ QbZ.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QgV QN QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qd9 QbQ Qva Qa3 Qe4.
Import Qgf.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import Qd9 Qmf Qdop QAH Qdos Qpn.
Definition roots:=Yail|+ (strlit "merkleize",Qdop.tree_price) |+ (strlit "merkleize_progressive",Ylbh).
Lemma YlKW {F}:@Yds F(YaN roots).
Proof.
exact(YlM _ _ _ _ _ _(YlM _ _ _ _ _ _ Yaim merkle_decl YlbX)progressive_decl Ylbi).
Qed.
Definition Ylbj:=map strlit["sha256_pair";"pack_bytes";"max";"htr_bytes_vector";"htr_u64_at";"st_le32";"st_le64";"mix_in_length";"htr_bytes_list";"htr_plist_chunks";"htr_pbytes";"htr_withdrawal";"htr_pcontainer";"htr_deposit";"htr_wdreq";"htr_cons";"htr_bdep";"htr_bexit"].
Definition leaves:=fold_left Yu5 Ylbj roots.
Definition Yd3y {F}:@Yds F(YaN leaves):=YaiR Yu5(fun m=>@Yds F(YaN m))Ylbj(fun a b H _=>YKD a b H)Ylbj roots(fun b H=>H)YlKW.
Eval vm_compute in List.map(YaN leaves)Ylbj.
End Qdot.
Module Qdou.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qe9 QT QN QQ QfC QdL QaZ QdKN QdKO QJ QaM QdPW.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qb4 Qap QQ QN Qbt QbZ Qaz.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QgV Qaz Qap QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import Qgf.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Definition scan_address:=slot(Var Local Ykuz)i_key 32.
Definition Ylbk g b n:=YE(While g b)+(YE(While g b)+n)*Yj3 32.
Lemma Ylbl {F} g b n(K:state 64 F->Prop): (forall s,K s->K(dec_clock s)) ->no_loop_control b=true -> (forall s,mapped s->K s->Qb4.Ybr s b n) ->moves scan_address 32 K b ->forall s,mapped s->K s->Qb4.Ybr s(While g b) (Ylbk g b n).
Proof.
intros Tick Plain Cost Move s M Inv r t k E Good W.
unfold Ylbk;refine(N.le_trans _ _ _(Yn7 YE g b(fun x j=>mapped x/\K x/\ j=1+YkdV scan_address 32 x)n _ _ s r t(conj M(conj Inv eq_refl))E Good k W)_).
- intros x j w z y(Mx&J& ->)G V L Step NT;split.
+intros i A;exact(Cost(dec_clock x)Mx(Tick _ J)z y i Step NT A).
+destruct z as[z|].
*destruct z;try lia;exfalso;exact(Ya3z b Plain _ _ Step).
*destruct(Move(dec_clock x)y Mx(Tick _ J)Step)as(Jy&a&A&In&A').
change(YkdU scan_address x=Some a)in A.
exists(1+YkdV scan_address 32 y);split.
-- unfold YkdV;rewrite A,A';apply N.add_lt_mono_l;apply YkdT;[lia|exact In].
-- exact(conj(YI _ _ _ _ Step Mx)(conj Jy eq_refl)).
- apply N.add_le_mono_l,N.mul_le_mono_l,YkdW;lia.
Qed.
End Qdou.
Module Qdov.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe9 Qaz QbZ QT QN QdY QhR Qs5 QBG QB4 QDY QES QdJ8 QdQV QdTh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZs.
Import QdZt.
Import QdZu QdZx QdZy.
Import QdZz Qda3 Qpp.
Local Transparent Yi guestAst.
Lemma Ylbm:Yk4(strlit "pack_bytes") [(strlit "p",One);(strlit "n",One)] (Yh guestFn_pack_bytes) (Comb[One;One]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition packed(vs:list(panSem.v 64)) (_:world) (kx:N->Prop) (kr:panSem.v 64->world->N->Prop):Prop:=YkQi vs<=96/\ (forall k,k<=103000 ->kx k) /\forall p c w k,k<=103000 ->w2n c<=3 ->kr(panSem.RStruct[ValWord p;ValWord c])w k.
Definition pack_table:specs:=[(strlit "alloc",Yfl 100);(strlit "memcpy",YlHs);(strlit "memzero",YlHs)].
Lemma Ylbn F:@specs_ok F pack_table.
Proof.
unfold pack_table;repeat apply specs_cons.
- exact(YQf F).
- exact(YlHt F _ 38 96 _(N.le_refl _) (N.le_refl _) (YkQm F)).
- exact(YlHt F _ 36 65 _ ltac:(discriminate)ltac:(discriminate) (YkQn F)).
- apply specs_nil.
Qed.
Lemma Ylbo(n:word 64) (c:word 64):w2n n<=96 ->wordLang.word_sh ast.Lsr(n+n2w 31)%w(w2n(n2w 5:word 64))=Some c ->w2n c<=3/\ w2n(c*n2w 32-n)%w<=4096.
Proof.
intros N E;change(Some(word_lsr(n+n2w 31)%w 5)=Some c)in E;injection E as<-;rewrite word_lsr_n2w_div.
change(2^5)with 32.
assert(A:w2n(n+n2w 31)%w=w2n n+31)by(unfold word_add;rewrite w2n_n2w;change(w2n(n2w 31:word 64))with 31;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;reflexivity).
rewrite A,word_mul_n2w,!small_word by(unfold wrap;lia).
split;[lia|rewrite sub_value,small_word by(rewrite ?small_word by(unfold wrap;lia);unfold wrap;lia);lia].
Qed.
Lemma Ylbp F:@spec_ok F(strlit "pack_bytes")packed.
Proof.
apply(body_ok F pack_table 20 _ _ _ _ _(Ylbn F)Ylbm eq_refl).
intros vs w kx kr Sh(Few&X&R).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh;change(w2n n<=96)in Few.
unfold guestFn_pack_bytes,pack_table,YlHs;cbn[Yh body].
lwalk;try solve[apply X;unfold after in*;lia].
- change(w2n n<=4096);lia.
- exact(proj2(Ylbo n w0 Few Sh)).
- apply R;[unfold after in*;lia|exact(proj1(Ylbo n w0 Few Sh))].
Qed.
End Qdov.
Module Qdow.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe9 Qaz QbZ QT QN QdY QhR Qs5 QBG QB4 QDY QES QdJ8 QdQV QdTh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZs QdZy.
Import QdTi Qfb QdJa QdPU.
Definition log_row:row:=(strlit "ceil_log2",([(0,8)],(200,(0,3)))).
Lemma Ylbq F:row_fine F log_row.
Proof.
refine(YkXZ F(strlit "ceil_log2") [(0,8)]200(0,3)_).
apply(body_ok F[]12 _ _ _ _ _ specs_nil log_decl eq_refl).
intros vs w kx kr Sh(Few&X&R).
destruct vs as[|[[n]|?|? ?] [|? ?]];try discriminate Sh.
inversion Few as[|? ? ? ? B _];clear Few;change(inside(0,8)(w2n n))in B;apply YkXe in B;[|lia].
unfold guestFn_ceil_log2;cbn[Yh body].
Ltac spend X:=try solve[apply X;unfold after in*;lia].
lwalk;spend X.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Ye1(up_state l(strlit "d")3 30 180))end.
{ exists 0;split;[lia|split;[reflexivity|unfold after;lia]]. }
intros env1 u k(i&Le& -> &Pay).
apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;spend X|reduce].
match goal with|- match ?x with Some _=>_|None=>_ end=>destruct x as[z|]eqn:Shf;[|exact I]end.
split;intro G.
- assert(L:i<3).
{ destruct(N.eq_dec i 3)as[->|];[|lia].
apply YsW in G;cbn[word_cmp]in G;rewrite YpC in G;apply N.ltb_lt in G.
vm_compute in Shf;injection Shf as<-;change(8<w2n n)in G;lia. }
lwalk;spend X.
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]].
- lwalk;spend X;apply R;[unfold after in*;lia|apply inside_of;cbn[fst snd];rewrite small_word by(unfold wrap;lia);lia].
Qed.
End Qdow.
Module Qdox.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe9 Qaz QbZ QT QN QdY QhR Qs5 QBG QB4 QDY QbQ Qa5U Qfb QdJH Qik QdJZ QdJa.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work YK1 YaN length_state.
Import Qdot Qdow.
Definition compact_tree:list step:=[Row 8 "max" [(0,3);(0,3)];Row 300 "memcpy" [top;top;(0,256)];Row 300 "memzero" [top;(0,256)];Row 10 "alloc" [(0,256)];Row 12 "merkleize" [top;(0,8);(0,8);top]].
Definition tree_state:state2:=List.fold_left(take[])compact_tree(leaves,[log_row]).
Lemma compact_good F:good F tree_state.
Proof.
unfold tree_state;apply(plan_good F[] (List.Forall_nil _)).
split;[apply Yd3y|constructor;[apply Ylbq|constructor]].
Qed.
Definition small_args:list rng:=[top;(0,8);(0,8);top].
Definition small_price:N:=2590459939903.
Lemma small_good F:@spec_ok F(strlit "merkleize") (row_spec small_args small_price(0,0)).
Proof.
apply YkXY.
pose proof(compact_good F)as[G T].
exact(known_ok F _ _ G T(strlit "merkleize")small_args(small_price,(0,0))ltac:(vm_compute;reflexivity)).
Qed.
End Qdox.
Module Qdoy.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe9 Qaz QbZ QT QN QdY QhR Qs5 QBG QB4 QDY QES QdJ8 QdQV QdTh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZs.
Import QdZt.
Import QdZu QdZx QdZy.
Import QdZz Qda3 Qpp.
Import QdJa Qfb Qdov Qdox.
Local Transparent Yi guestAst.
Lemma vector_decl:Yk4(strlit "htr_bytes_vector") [(strlit "p",One);(strlit "n",One);(strlit "out",One)] (Yh guestFn_htr_bytes_vector)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition tiny_table:specs:=[(strlit "heap_mark",Yfl 100);(strlit "heap_release",Yfl 100);(strlit "pack_bytes",packed);(strlit "merkleize",row_spec small_args small_price(0,0));(strlit "memcpy",YlHs);(strlit "memzero",YlHs)].
Lemma tiny_good F:@specs_ok F tiny_table.
Proof.
unfold tiny_table;repeat apply specs_cons.
- exact(Yhwz F).
- exact(Yhx0 F).
- exact(Ylbp F).
- exact(small_good F).
- exact(YlHt F _ 38 96 _(N.le_refl _) (N.le_refl _) (YkQm F)).
- exact(YlHt F _ 36 65 _ ltac:(discriminate)ltac:(discriminate) (YkQn F)).
- apply specs_nil.
Qed.
Definition vector_row:row:=(strlit "htr_bytes_vector",([top;(0,96);top],(2590460100000,top))).
Lemma vector_good F:row_fine F vector_row.
Proof.
refine(YkXZ F(strlit "htr_bytes_vector") [top;(0,96);top]2590460100000 top _).
apply(body_ok F tiny_table 30 _ _ _ _ _(tiny_good F)vector_decl eq_refl).
intros vs w kx kr Sh(Few&X&R).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[out]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
inversion Few as[|? ? ? ? _ A];inversion A as[|? ? ? ? B _];clear Few A;change(inside(0,96)(w2n n))in B;apply YkXe in B;[|lia].
unfold guestFn_htr_bytes_vector,tiny_table,YlHs;cbn[Yh body].
Ltac finish X R:=try solve[apply X;unfold small_price,after in*;lia|apply R;[unfold small_price,after in*;lia|apply top_all]].
repeat first[progress unfold packed|progress unfold row_spec|progress lwalk];finish X R.
- change(32<=4096);lia.
- change(w2n n<=4096);lia.
- change(w2n n<=96);lia.
- unfold small_args;repeat apply List.Forall2_cons;try apply List.Forall2_nil;try apply top_all;apply inside_of;cbn[fst snd];lia.
Qed.
Import Qbf QbQ Qdot Qik Qdow.
Definition cuts:list step:=[Sink 10 "htr_u64_at";Sink 10 "htr_withdrawal";Sink 10 "htr_deposit";Sink 10 "htr_wdreq";Sink 10 "htr_cons";Sink 10 "htr_bdep";Sink 10 "htr_bexit"].
Definition fast_leaves:=fst(List.fold_left(take[])cuts(leaves,vector_row::snd tree_state)).
Lemma fast_sound {F}:@Yds F(YaN fast_leaves).
Proof.
unfold fast_leaves;refine(proj1(plan_good F[] (List.Forall_nil _)cuts(leaves,vector_row::snd tree_state)_)).
split;[apply Yd3y|constructor;[apply vector_good|exact(proj2(compact_good F))]].
Qed.
Eval vm_compute in List.map(YaN fast_leaves)Ylbj.
End Qdoy.
Module Qdoz.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qe9 QT QN QdL QdKN QdKO QJ QaM QdPW.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qbf Qap QN QbQ Qbt QbZ.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QgV Qap QN QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork QbQ Qva Qa3 Qe4.
Import Qgf.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import Qdou Qdoy.
Definition leaf_loop_fee(g:exp 64)(b:prog 64):option N:=option_map(Ylbk g b)(Ydp(YaN fast_leaves)b).
Lemma root_loop {F} g f args j price:List.In(f,j)YUd ->List.nth_error args j=Some scan_address ->leaf_loop_fee g(counted_call f args i_key)=Some price -> @Yb9 F YE(While g(counted_call f args i_key)) (YE(While g(counted_call f args i_key))+price).
Proof.
intros In Arg;unfold leaf_loop_fee;destruct(Ydp _ _)as[n|]eqn:Q;[|discriminate].
intros[= <-]s r t k M E G W;refine(N.le_trans _ _ _(Ylbl g(counted_call f args i_key)n(fun _:state 64 F=>True) (fun _ _=>Logic.I)eq_refl _ _ s M Logic.I r t k E G W) (N.le_add_l _ _)).
- intros a Ma _ x y i;exact(Yeg _ fast_sound _ _ Q a x y i Ma).
- apply(YkdZ YUd f args i_key(Var Local Ykuz)32 j);[exact YkdS|exact In|exact Arg|reflexivity|].
intros a z _ _ Run;split;[exact Logic.I|refine(Ykda _ _ _ _ _ _ _ Run);vm_compute;reflexivity].
Qed.
Definition payload_fee:N:=Eval vm_compute in match normal_quote_using leaf_loop_fee(YaN fast_leaves)payload with Some n=>n|None=>0 end.
Print payload_fee.
End Qdoz.
Module Qdp0.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qe9 QU QcW QT QN QQ QdL QdKN QJ QaM QdPW.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QU QT Qb4 Qap QQ QN Qbt QcW QbZ Qaz.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QgV Qaz Qap QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import Qgf.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QAX.
Definition rb:=dispatch YUE YXn.
Definition rg:=Ykv3 request_loop.
Definition unlisted {F}(s:state 64 F):=forall w,Ya s YFx w->List.forallb(differs w)YXn=true.
Lemma skipped {F}(s:state 64 F)i:unlisted s ->Ya s i_key i ->evaluate(rb,s)=(None,set_var i_key(ValWord(i+n2w 1)%w)s) \/ (exists r t,evaluate(rb,s)=(Some r,t) /\r<>panSem.Continue/\clock t=clock s).
Proof.
intros U I;unfold rb;destruct(FLOOKUP(locals s)YFx)as[[[w]|?|? ?]|]eqn:H.
{ rewrite(Ykv9 YUE w _ s H(U w H));unfold step_i;rewrite evaluate_eqn;cbn[evaluate_body];rewrite(Ybg _ _ _(n2w 1)I);destruct(is_valid_value _ _ _ _);[left;reflexivity|right;do 2 eexists;repeat split;discriminate]. }
all:right;cbn[YXn dispatch];rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body eval];rewrite H;cbn;do 2 eexists;repeat split;discriminate.
Qed.
Definition no_kind_inv {F}(s:state 64 F)j:=mapped s/\unlisted s/\j<=dimword 64/\ (forall i,Ya s i_key i ->dimword 64-YeQ i<=j).
Lemma no_kind_work {F}(s:state 64 F):mapped s->unlisted s->Qb4.Ybr s request_loop(YE request_loop+(YE request_loop+1000)*dimword 64).
Proof.
intros M U r t k E Good W;refine(Yn7 YE rg rb no_kind_inv 1000 _(dimword 64)s r t _ E Good k W).
- intros a j v z y(Ma&A&Cap&Rank)G Nz Tick Step NT.
destruct(Ya0S a i_key(Var Local(strlit "n"))v G Nz)as(i&I&Low).
change(YeQ i<dimword 64-1)in Low;specialize(Rank i I).
destruct(skipped(dec_clock a)i A I)as[Yes|(x&u&No&NC&Same)].
+rewrite Yes in Step;injection Step as<- <-;split.
*intros h P;pose proof(Yaja rb(dec_clock a)h ltac:(vm_compute;reflexivity) (proj1 Ma)P)as B;rewrite Yes in B;cbn[snd clock set_var set_locals]in B;assert(D:segment_base rb<=1000)by(vm_compute;discriminate);lia.
*exists(j-1);split;[lia|split;[exact Ma|split]].
-- intros w Hw;unfold Ya in Hw;cbn[set_var set_locals locals]in Hw;rewrite FLOOKUP_UPDATE in Hw;exact(A w Hw).
-- split;[lia|intros w Hw];unfold Ya in Hw;cbn[set_var set_locals locals]in Hw;rewrite FLOOKUP_UPDATE in Hw;injection Hw as<-.
rewrite(YOY i 1(dimword 64-1)Low ltac:(change(dimword 64)with 18446744073709551616;lia));lia.
+rewrite No in Step;injection Step as<- <-;split.
*intros h P;pose proof(Yaja rb(dec_clock a)h ltac:(vm_compute;reflexivity) (proj1 Ma)P)as B;rewrite No in B;cbn[snd]in B;rewrite Same in B;assert(D:segment_base rb<=1000)by(vm_compute;discriminate);lia.
*destruct x;try contradiction;lia.
- split;[exact M|split;[exact U|split;[lia|intros;lia]]].
Qed.
End Qdp0.
Module Qdp1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qe9 QT QN QdL QdKN QJ QaM QdPW.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qbf QN QbQ QbZ.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QgV QN QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork QbQ Qva Qa3 Qe4.
Import Qgf.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import Qdot.
Definition rb:=dispatch YUE YXn.
Definition rg:=Ykv3 request_loop.
Definition Ylbr:N:=Eval vm_compute in match Ydp(YaN leaves)rb with Some n=>n|None=>0 end.
Print Ylbr.
End Qdp1.
Module Qdp2.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qe9 QT QN QdL QdKN QdKO QJ QaM QdPW.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qbf Qap QN QbQ Qbt QbZ.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QgV Qap QN QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork QbQ Qva Qa3 Qe4.
Import Qgf.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import Qdot Qdou.
Definition leaf_loop_fee(g:exp 64)(b:prog 64):option N:=option_map(Ylbk g b)(Ydp(YaN leaves)b).
Lemma root_loop {F} g f args j price:List.In(f,j)YUd ->List.nth_error args j=Some scan_address ->leaf_loop_fee g(counted_call f args i_key)=Some price -> @Yb9 F YE(While g(counted_call f args i_key)) (YE(While g(counted_call f args i_key))+price).
Proof.
intros In Arg;unfold leaf_loop_fee;destruct(Ydp _ _)as[n|]eqn:Q;[|discriminate].
intros[= <-]s r t k M E G W;refine(N.le_trans _ _ _(Ylbl g(counted_call f args i_key)n(fun _:state 64 F=>True) (fun _ _=>Logic.I)eq_refl _ _ s M Logic.I r t k E G W) (N.le_add_l _ _)).
- intros a Ma _ x y i;exact(Yeg _ Yd3y _ _ Q a x y i Ma).
- apply(YkdZ YUd f args i_key(Var Local Ykuz)32 j);[exact YkdS|exact In|exact Arg|reflexivity|].
intros a z _ _ Run;split;[exact Logic.I|refine(Ykda _ _ _ _ _ _ _ Run);vm_compute;reflexivity].
Qed.
Definition payload_fee:N:=Eval vm_compute in match normal_quote_using leaf_loop_fee(YaN leaves)payload with Some n=>n|None=>0 end.
Print payload_fee.
End Qdp2.
Module Qdp3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qe9 QT QN QdL QdKN QJ QaM.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qbf QN QbQ QbZ.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QgV QN QT QJ Qdd QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork QbQ Qva Qa3 Qe4.
Import Qgf QdPX.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import Qdd Qdot Qdp2.
Definition outer_prices r:=leaves|+ (strlit "htr_payload",payload_fee) |+ (strlit "htr_requests",r).
Definition merkle_cost r:=match Ydp(YaN(outer_prices r)) (Yh guestFn_htr_new_payload_request)with Some n=>n|None=>0 end.
Definition request_fee:=Yne requests requests_price.
Definition hash_fee:N:=Eval vm_compute in merkle_cost request_fee.
Print hash_fee.
End Qdp3.
Module Qdp4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qe9 QU QT QN QQ QaO QdL QdKN QdKO QJ QaM QdPW.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QU QT Qbf Qap QQ QN QbQ QbZ Qaz.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QgV Qaz Qap QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork QbQ Qva Qa3 Qe4.
Import Qgf.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import Qdot QbZ Qdp1.
Definition Ylbs(fs:list(N*mlstring)):=10*N.of_nat(List.length fs).
Lemma Ylbt {F} args w c g fs(s:state 64 F)j:Ya s YFx w ->bool_decide(w=n2w c)=false ->source_work YE(dispatch args fs)s=Some j ->exists k,source_work YE(dispatch args((c,g)::fs))s=Some k/\ k<=10+j.
Proof.
intros K D W;cbn[dispatch];rewrite YaS;cbn[work_layer].
rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite(kind_guard s w c K),D;cbn[ValWord].
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false;cbv iota;rewrite(evaluate_eqn panLang.Skip);cbn[evaluate_body].
rewrite<-YaS,W.
eexists;split;[reflexivity|]. change(1+(5+j)<=10+j);lia.
Qed.
Lemma Ylbu {F} args w fs(s:state 64 F):Ya s YFx w ->List.forallb(differs w)fs=true ->exists k,source_work YE(dispatch args fs)s=Some k/\ k<=Ylbs fs+10.
Proof.
intros K;induction fs as[|[c g]fs IH];intro D.
- exists 4;split;[rewrite YaS;reflexivity|vm_compute;discriminate].
- apply andb_true_iff in D as[A B];apply negb_true_iff in A.
destruct(IH B)as(j&W&L).
destruct(Ylbt args w c g fs s j K A W)as(k&T&H).
exists k;split;[exact T|unfold Ylbs in*;cbn[List.length];lia].
Qed.
Lemma Ylbv {F} args w f fs(s:state 64 F)j:Ya s YFx w ->pick w fs=Some f ->source_work YE(Call(Some(None,None))f args)s=Some j ->exists k,source_work YE(dispatch args fs)s=Some k/\ k<=Ylbs fs+10+j.
Proof.
intros K;induction fs as[|[c g]fs IH];intros P W;[discriminate P|].
cbn[pick]in P;destruct(bool_decide(w=n2w c))eqn:D.
2:{destruct(IH P W)as(k&T&H);destruct(Ylbt args w c g fs s k K D T)as(l&L&B).
exists l;split;[exact L|unfold Ylbs in*;cbn[List.length];lia]. }
destruct(List.forallb(differs w)fs)eqn:R;[|discriminate P];injection P as ->.
cbn[dispatch];rewrite YaS;cbn[work_layer].
rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite(kind_guard s w c K),D;cbn[ValWord].
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true;cbv iota.
rewrite YaS in W;cbn[work_layer]in W;rewrite W.
destruct(evaluate(Call _ f args,s))as[[o|]t]eqn:E.
- eexists;split;[reflexivity|change(1+(4+j)<=Ylbs((c,f)::fs)+10+j);lia].
- assert(Kt:Ya t YFx w)by(unfold Ya;rewrite(Ybf YFx(Call(Some(None,None))f args)eq_refl _ _ _ E Logic.I);exact K).
destruct(Ylbu args w fs t Kt R)as(k&T&L);rewrite<-YaS,T.
eexists;split;[reflexivity|change(1+(4+j+k)<=Ylbs((c,f)::fs)+10+j);unfold Ylbs in*;cbn[List.length];lia].
Qed.
Definition single_fee:N:=367000000000000.
Definition selected_call f:prog 64:=Call(Some(None,None))f YUE.
Definition selected_price f:=Ydp(YaN leaves)(selected_call f).
Lemma picked_fine {F} w f(s:state 64 F)r t k:pick w YXn=Some f -> (match selected_price f with Some n=>n+60<=single_fee|None=>False end) ->mapped s ->Ya s YFx w ->evaluate(rb,s)=(r,t)->r<>Some TimeOut->source_work YE rb s=Some k->k<=single_fee.
Proof.
intros P;unfold selected_price;destruct(Ydp _ _)as[n|]eqn:Q;[|contradiction].
intros L M K E G W.
destruct(YaC YE(selected_call f)s)as(j&J).
destruct(Ylbv YUE w f YXn s j K P J)as(l&T&H).
unfold rb in*;rewrite W in T;injection T as<-.
destruct(evaluate(selected_call f,s))as[x u]eqn:X.
assert(B:x<>Some TimeOut).
{intro Bad;subst x;unfold selected_call in X.
rewrite(YkvA YUE w f _ s K P)in E;unfold counted_call in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,X in E;inversion E;congruence. }
pose proof(Yeg _ Yd3y _ _ Q s x u j M X B J)as C.
change(k<=50+10+j)in H;lia.
Qed.
End Qdp4.
Module Qdp5.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qe9 QU QT QN QQ QaO QdL QdKN QdKO QJ QaM QdPW.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QU QT Qbf Qb4 Qap QQ QN QbQ Qbt QbZ Qaz.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QgV Qaz Qap QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork QbQ Qva Qa3 Qe4.
Import Qgf QdPX.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import Qpn Qdot Qdou Qdp0 Qdp1 Qdp3 Qdp4 Qdoy.
Definition single_fee:N:=20000000000000.
Definition selected_call f:prog 64:=Call(Some(None,None))f YUE.
Definition selected_price f:=Ydp(YaN fast_leaves)(selected_call f).
Lemma picked_fine {F} w f(s:state 64 F)r t k:pick w YXn=Some f -> (match selected_price f with Some n=>n+60<=single_fee|None=>False end) ->mapped s ->Ya s YFx w ->evaluate(rb,s)=(r,t)->r<>Some TimeOut->source_work YE rb s=Some k->k<=single_fee.
Proof.
intros P;unfold selected_price;destruct(Ydp _ _)as[n|]eqn:Q;[|contradiction].
intros L M K E G W.
destruct(YaC YE(selected_call f)s)as(j&J).
destruct(Ylbv YUE w f YXn s j K P J)as(l&T&H).
unfold rb in*;rewrite W in T;injection T as<-.
destruct(evaluate(selected_call f,s))as[x u]eqn:X.
assert(B:x<>Some TimeOut).
{intro Bad;subst x;unfold selected_call in X.
rewrite(YkvA YUE w f _ s K P)in E;unfold counted_call in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,X in E;inversion E;congruence. }
pose proof(Yeg _ fast_sound _ _ Q s x u j M X B J)as C.
change(k<=50+10+j)in H;lia.
Qed.
Lemma one_kind {F} w f:pick w YXn=Some f ->List.In(f,1%nat)YUd -> (match selected_price f with Some n=>n+60<=single_fee|None=>False end) ->forall s:state 64 F,mapped s->Ya s YFx w->Qb4.Ybr s request_loop(Ylbk rg rb single_fee).
Proof.
intros P In Bound;refine(Ylbl rg rb single_fee(fun u:state 64 F=>Ya u YFx w) (fun _ H=>H)eq_refl _ _).
- intros a Ma Ka x t k;exact(picked_fine w f a x t k P Bound Ma Ka).
- intros a t Ma Ka E;unfold rb in E;rewrite(YkvA YUE w f _ a Ka P)in E.
refine(YkdZ YUd f YUE i_key(Var Local Ykuz)32 1(fun u=>Ya u YFx w)YkdS In(proj2 QdPW.request_shape)eq_refl _ a t Ma Ka E).
intros b u _ Kb G;split;[unfold Ya;rewrite(Ybf YFx(counted_call f YUE i_key)ltac:(vm_compute;reflexivity)_ _ _ G Logic.I);exact Kb|].
refine(Ykda _ _ _ _ _ _ _ G);vm_compute;reflexivity.
Qed.
Definition dispatch_loop_cost:=Ylbk rg rb single_fee.
Lemma request_loop_work {F}:@Yb9 F YE request_loop dispatch_loop_cost.
Proof.
intros s r t k M E G W.
destruct(classic(unlisted s))as[U|U].
- refine(N.le_trans _ _ _(no_kind_work s M U r t k E G W)_);vm_compute;discriminate.
- apply not_all_ex_not in U as(w&Not).
assert(K:Ya s YFx w)by(apply NNPP;intro No;apply Not;contradiction).
unfold YXn in Not;cbn[List.forallb differs fst]in Not.
destruct(bool_decide(w=n2w 0))eqn:C0;[apply bool_decide_spec in C0;subst w;refine(one_kind(n2w 0) (strlit "htr_deposit")eq_refl Ykus _ s M K r t k E G W);vm_compute;discriminate|].
destruct(bool_decide(w=n2w 1))eqn:C1;[apply bool_decide_spec in C1;subst w;refine(one_kind(n2w 1) (strlit "htr_wdreq")eq_refl Ykut _ s M K r t k E G W);vm_compute;discriminate|].
destruct(bool_decide(w=n2w 2))eqn:C2;[apply bool_decide_spec in C2;subst w;refine(one_kind(n2w 2) (strlit "htr_cons")eq_refl Ykuu _ s M K r t k E G W);vm_compute;discriminate|].
destruct(bool_decide(w=n2w 3))eqn:C3;[apply bool_decide_spec in C3;subst w;refine(one_kind(n2w 3) (strlit "htr_bdep")eq_refl Ykuv _ s M K r t k E G W);vm_compute;discriminate|].
destruct(bool_decide(w=n2w 4))eqn:C4;[apply bool_decide_spec in C4;subst w;refine(one_kind(n2w 4) (strlit "htr_bexit")eq_refl Ykuw _ s M K r t k E G W);vm_compute;discriminate|].
apply False_ind;apply Not;intro;unfold differs;cbn[fst];rewrite C0,C1,C2,C3,C4;reflexivity.
Qed.
Definition list_fee:N:=Eval vm_compute in match normal_quote_using(fun _ _=>Some dispatch_loop_cost) (YaN leaves)YkvB with Some n=>n|None=>0 end.
Lemma list_work {F}:@Yb9 F YE YkvB list_fee.
Proof.
refine(YBK(fun _ _=>Some dispatch_loop_cost)_ Yd3y _ _ _ _).
- repeat split;intros price[= <-]s r t k M E G W;exact(N.le_trans _ _ _(request_loop_work s r t k M E G W)(N.le_add_l _ _)).
- vm_compute;reflexivity.
Qed.
Definition request_prices:=leaves|+ (strlit "htr_request_list",list_fee).
Definition total_requests:N:=Eval vm_compute in match Ydp(YaN request_prices)requests with Some n=>n|None=>0 end.
Lemma requests_work {F}:@Yb9 F YE requests total_requests.
Proof. refine(Yeg _(YlM _ _ _ _ _ _ Yd3y YkvH list_work)_ _ _);vm_compute;reflexivity. Qed.
Definition merkle_fee:N:=Eval vm_compute in merkle_cost total_requests.
Print merkle_fee.
End Qdp5.
Module Qdp6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qe9 QT QN QdL QdKN QJ QaM.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qbf QN QbQ QbZ.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QgV QN QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork QbQ Qva Qa3 Qe4.
Import Qgf.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import Qdot Qdoz Qdp5.
Definition outer_prices r:=leaves|+ (strlit "htr_payload",Qdoz.payload_fee) |+ (strlit "htr_requests",r).
Definition merkle_cost r:=match Ydp(YaN(outer_prices r)) (Yh guestFn_htr_new_payload_request)with Some n=>n|None=>0 end.
Definition Ylbw:=Eval vm_compute in merkle_cost total_requests.
Print Ylbw.
End Qdp6.
Module Qdp7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qe9 QT QN QaA QdL QdKN QJ QaM.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QN QbZ.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QgV QN QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import Qgf.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QaR Qe9 QbZ QT QN QdY QhR Qs5 QBG QB4 QDY QES QdJ8 QdJ7.
Import Qpp QdIj IRBackCapDecoderItems QdIl QdJM.
Import QdJN QJ Qad QcM QdJk.
Import Qfb.
  Definition heaped(G:list(panSem.v 64) ->Prop) (n:N) (P:list(panSem.v 64) ->panSem.v 64 ->Prop):spec:=fun vs w kx kr=>G vs/\YkZQ w/\(forall k,k<=n ->kx k) /\forall v w' k,k<=n ->P vs v ->kr v w' k.
Definition held(G:list(panSem.v 64) ->Prop) (n:N) (P:list(panSem.v 64) ->panSem.v 64 ->Prop):spec:=fun vs w kx kr=>G vs/\YkZQ w/\(forall k,k<=n ->kx k) /\forall v w' k,k<=n ->P vs v ->YkZQ w' ->space w'<=space w ->kr v w' k.
Lemma Ylbx F f ps body sh G n P:FLOOKUP Yi f=Some(ps,(body,sh)) ->floor_ok body=true ->@spec_ok F f(heaped G n P) ->@spec_ok F f(held G n P).
Proof.
intros D Fl H ps' body' sh' D' s w vs kx kr M W L Sh(Gv&Hw&Hx&Hr)r t k E Nt K.
pose proof(H ps' body' sh' D' s w vs(fun k=>k<=n) (fun v _ k=>k<=n/\P vs v)M W L Sh(conj Gv(conj Hw(conj(fun _ h=>h) (fun v _ k a b=>conj a b))))r t k E Nt K)as Q.
destruct r as[[]|];try exact(Hx k Q);destruct Q as(w' &W' &Le&Pv);exists w';split;[exact W'|].
rewrite D in D';injection D' as<- <- <-.
destruct(YeB body s t _ Fl M(proj2(YkZS s w W)Hw)E eq_refl)as(Rm&Ht).
apply Hr;[exact Le|exact Pv|exact(proj1(YkZS t _ W')Ht)|rewrite<-(YkZR t _ W'),<-(YkZR s w W);exact Rm].
Qed.
  Definition Ylby:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word n)]=> (forall k,k<=100 ->kx k) /\YkZQ w/\forall v w' k,k<=100 ->YkZQ w' ->space w'+w2n n<=space w ->kr v w' k|_=>False end.
Lemma Ylbz F:@spec_ok F(strlit "alloc")Ylby.
Proof.
intros ps body sh D s w vs kx kr M W L Sh H r t k E Nt K.
destruct vs as[|[[n]|?|? ?][|? ?]];cbn[Ylby]in H;try contradiction;destruct H as(Hx&Hw&Hr).
pose proof(YQf F ps body sh D s w _(fun k=>k<=100)(fun _ _ k=>k<=100)M W L Sh(conj(fun _ h=>h)(fun _ _ _ h _=>h))r t k E Nt K)as C.
pose proof(YkZX F ps body sh D s w[ValWord n] (fun _=>True)(fun _ w' _=>YkZQ w' /\space w'+w2n n<=space w)M W L Sh(conj(fun _=>Logic.I)(conj Hw(fun _ _ _ a b=>conj a b)))r t k E Nt K)as T.
destruct r as[[]|];try exact(Hx k C);destruct C as(w1&_&C),T as(w' &W' &T1&T2);exists w';split;[exact W'|exact(Hr _ _ _ C T1 T2)].
Qed.
Lemma Ylc0 w:space w<=2952790018.
Proof.
assert(Lim:w2n Yy=2952790016)by(vm_compute;reflexivity).
unfold space;rewrite Lim;destruct(wg w _)as[[[p]| |]|];try lia;destruct(w2n p<=?2952790016);lia.
Qed.
  Lemma Ylc1:FLOOKUP Yi(strlit "ceil_log2")=Some([(strlit "n",One)],(Yh guestFn_ceil_log2,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ylc2:FLOOKUP Yi(strlit "max")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_max,One)).
Proof. vm_compute;reflexivity. Qed.
Definition Ylc3:N:=28.
Definition modest(vs:list(panSem.v 64)):Prop:=match vs with[panSem.Val(Word n)]=>w2n n<=2^Ylc3|_=>False end.
Definition log_of(vs:list(panSem.v 64)) (v:panSem.v 64):Prop:=match vs,v with[panSem.Val(Word n)],panSem.Val(Word d)=>w2n d<=Ylc3/\w2n n<=2^w2n d|_,_=>False end.
Lemma Ylc4(d:N) (r:word 64):d<64 ->wordLang.word_sh ast.Lsl(n2w 1)d=Some r ->w2n r=2^d.
Proof.
intros Ld H;unfold wordLang.word_sh in H;destruct(andb(negb _)_);[discriminate H|];injection H as<-.
rewrite lsl_value by exact Ld;change(w2n(n2w 1:word 64))with 1;rewrite N.mul_1_l;apply N.mod_small.
change wrap with(2^64);apply N.pow_lt_mono_r;lia.
Qed.
Theorem Ylc5 F:@spec_ok F(strlit "ceil_log2") (heaped modest 1000 log_of).
Proof.
apply(body_ok F[]10 _ _ _ _ _(specs_nil)Ylc1 eq_refl);intros vs w kx kr Sh(G&Hw&Hx&Hr).
destruct vs as[|[[n]|?|? ?] [|? ?]];try contradiction;unfold modest,Ylc3 in G;change(2^28)with 268435456 in G.
unfold guestFn_ceil_log2;open_step;walk;try solve[apply Hx;unfold after;lia].
apply(Ye1(fun l _ a=>exists d:word 64,l=[(strlit "d",ValWord d);(strlit "n",ValWord n)] /\w2n d<=28/\a<=60+30*w2n d)).
- eexists;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;unfold after;lia].
- intros l w1 a(d& -> &Ld&La);reduce;split;[apply Hx;unfold after;lia|].
destruct(wordLang.word_sh _ _ _)as[r|]eqn:R;[|exact Logic.I];pose proof(Ylc4(w2n d)r ltac:(lia)R)as V1;split;intro G1.
+apply YsW in G1;cbn[word_cmp]in G1;rewrite YpC in G1;apply N.ltb_lt in G1;rewrite V1 in G1.
assert(w2n d<28)by(destruct(N.eq_dec(w2n d)28)as[e|];[rewrite e in G1;change(2^28)with 268435456 in G1;lia|lia]).
walk;try solve[apply Hx;unfold after;lia].
eexists;split;[reflexivity|rewrite YSm by(unfold wrap;lia);unfold after;lia].
+apply YzL in G1;cbn[word_cmp]in G1;rewrite YpC in G1;apply N.ltb_ge in G1;rewrite V1 in G1.
walk;try solve[apply Hx;unfold after;lia].
apply Hr;[unfold after;lia|unfold log_of,Ylc3;split;assumption].
Qed.
Definition one_of(vs:list(panSem.v 64)) (v:panSem.v 64):Prop:=match vs with[a;b]=>v=a \/v=b|_=>False end.
Theorem Ylc6 F:@spec_ok F(strlit "max") (heaped(fun _=>True)100 one_of).
Proof.
apply(body_ok F[]10 _ _ _ _ _(specs_nil)Ylc2 eq_refl);intros vs w kx kr Sh(_&Hw&Hx&Hr).
destruct vs as[|[[a]|?|? ?] [|[[b]|?|? ?] [|? ?]]];try discriminate Sh.
unfold guestFn_max;open_step;walk;try solve[apply Hx;unfold after;lia].
all:apply Hr;[unfold after;lia|unfold one_of;auto].
Qed.
Lemma Ylc7 F:@spec_ok F(strlit "heap_mark") (heaped(fun _=>True)100(fun _ _=>True)).
Proof.
intros ps body sh D s w vs kx kr M W L Sh(_&_&Hx&Hr);exact(Yhwz F ps body sh D s w vs kx kr M W L Sh(conj Hx(fun v w' k a _=>Hr v w' k a Logic.I))).
Qed.
Lemma mark_lookup:exists ps sh,FLOOKUP Yi(strlit "heap_mark")=Some(ps,(Yh guestFn_heap_mark,sh)).
Proof. do 2 eexists;vm_compute;reflexivity. Qed.
Theorem Ylc8 F:@spec_ok F(strlit "ceil_log2") (held modest 1000 log_of).
Proof. exact(Ylbx F _ _ _ _ _ _ _ Ylc1 ltac:(vm_compute;reflexivity) (Ylc5 F)). Qed.
Theorem Ylc9 F:@spec_ok F(strlit "max") (held(fun _=>True)100 one_of).
Proof. exact(Ylbx F _ _ _ _ _ _ _ Ylc2 ltac:(vm_compute;reflexivity) (Ylc6 F)). Qed.
Theorem YlcA F:@spec_ok F(strlit "heap_mark") (held(fun _=>True)100(fun _ _=>True)).
Proof. destruct mark_lookup as(ps&sh&D);exact(Ylbx F _ _ _ _ _ _ _ D ltac:(vm_compute;reflexivity) (Ylc7 F)). Qed.
End Qdp7.
Module Qdp8.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qe9 QT QN QdL QdKN QdKP QJ QaM.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QN QbQ QbZ Qaz.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QgV Qaz QN QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork QbQ Qva Qa3 Qe4.
Import Qgf.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QaR Qe9 Qaz QbZ QT QN Qk5 QdY QhR Qs5 QBG QB4 QDY QES QdJ8 QdJ7.
Import Qpp QdIj IRBackCapDecoderItems QdIl QdJM.
Import QdJN QJ Qc6 QcM QdJk Qfb Qdp7.
  Definition YlcB:N:=13580.
Lemma flat_ok F f n ps body sh:FLOOKUP Yi f=Some(ps,(body,sh)) ->YaN Qdoy.fast_leaves f=Some n ->@spec_ok F f(Yfl n).
Proof. intros D Q;exact(Yu8 F _ _ _ _ _ D(Qdoy.fast_sound _ _ _ _ _ D Q)). Qed.
Ltac flat:=eapply flat_ok;vm_compute;reflexivity.
Definition YlcC:specs:=[(strlit "ceil_log2",held modest 1000 log_of);(strlit "max",held(fun _=>True)100 one_of);(strlit "heap_mark",held(fun _=>True)100(fun _ _=>True)); (strlit "alloc",Ylby);(strlit "memcpy",guarded QBG.fits copy_price YkQj);(strlit "memzero",guarded QBG.fits YZt(fun _ _=>True));(strlit "sha256_pair",Yfl YlcB);(strlit "heap_release",Yfl 5)].
Lemma pair_flat F:@spec_ok F(strlit "sha256_pair") (Yfl YlcB).
Proof. flat. Qed.
Lemma YlcD F:@spec_ok F(strlit "heap_release") (Yfl 5).
Proof. flat. Qed.
Lemma YlcE F:@specs_ok F YlcC.
Proof.
unfold YlcC;repeat(apply specs_cons;[|]);[exact(Ylc8 F)|exact(Ylc9 F)|exact(YlcA F)|exact(Ylbz F)|exact(YkQm F)|exact(YkQn F)|exact(pair_flat F)|exact(YlcD F)|exact specs_nil].
Qed.
Lemma YlcF:FLOOKUP Yi(strlit "merkleize")=Some([(strlit "p",One);(strlit "n",One);(strlit "limit",One);(strlit "out",One)],(Yh guestFn_merkleize,One)).
Proof. vm_compute;reflexivity. Qed.
Definition YlcG(vs:list(panSem.v 64)):Prop:=match vs with[_;panSem.Val(Word n);panSem.Val(Word l);_]=>w2n n<=2^28/\w2n l<=2^28|_=>False end.
Definition YlcH:N:=1360000000000.
  Lemma YlcI(a:word 64):w2n a<=2^28 ->w2n(a*n2w 32)%w=32*w2n a.
Proof.
intro H;change(2^28)with 268435456 in H;unfold word_mul;rewrite w2n_n2w;change(w2n(n2w 32:word 64))with 32;change(dimword 64)with 18446744073709551616.
rewrite N.mod_small by lia;lia.
Qed.
Lemma YlcJ(c:word 64)r:wordLang.word_sh ast.Lsr c 1=Some r ->w2n r=w2n c/2.
Proof.
intro H;unfold wordLang.word_sh in H;change(andb(negb(bool_decide(1=0)))false)with false in H;injection H as<-.
rewrite w2n_lsr;reflexivity.
Qed.
Lemma less_small(a b:word 64):w2n a<=2^28 ->w2n b<=2^28 ->word_cmp Less a b=(w2n a<?w2n b).
Proof.
intros A B;change(2^28)with 268435456 in*;rewrite<-(n2w_w2n a),<-(n2w_w2n b)at 1.
apply small_less;change(2^63)with 9223372036854775808;lia.
Qed.
Lemma YlcK b r x y:x<=y ->scan_steps b r x<=b+r*(y/8+7).
Proof.
intro H;unfold scan_steps;apply N.add_le_mono_l,N.mul_le_mono_l,N.add_le_mono;[apply N.Div0.div_le_mono;exact H|pose proof(N.mod_lt x 8 ltac:(discriminate));lia].
Qed.
Ltac show:=match goal with|- ?g=>idtac "GOAL:" g end.
Ltac shown:=idtac "=====";repeat match goal with H:?t|- _=>match type of t with Prop=>idtac H ":" t;clear H end end;show.
Definition YlcL:N:=Eval vm_compute in scan_steps 38 96 32.
Lemma short_price a b:copy_price[a;b;panSem.Val(Word(n2w 32))]=YlcL.
Proof. vm_compute;reflexivity. Qed.
Ltac short:=try match goal with|- QBG.fits[_;_;panSem.Val(Word(n2w 32))]=>vm_compute;reflexivity end;rewrite ?short_price in*;unfold YlcL in*.
  Lemma YlcM(n d s:word 64)a b:log_of[panSem.Val(Word n)] (panSem.Val(Word d)) ->wordLang.word_sh ast.Lsl(n2w 1) (w2n d)=Some s ->space a+w2n(s*n2w 32)%w<=space b ->w2n d<=28/\w2n n<=w2n s/\1<=w2n s<=92274688/\w2n(n*n2w 32)%w=32*w2n n/\w2n((s-n)*n2w 32)%w=32*(w2n s-w2n n).
Proof.
intros(Ld&Ln)Sh Sp;unfold Ylc3 in Ld;pose proof(Ylc4(w2n d)s ltac:(lia)Sh)as V.
assert(Up:w2n s<=2^28)by(rewrite V;apply N.pow_le_mono_r;lia).
rewrite YlcI in Sp by exact Up;pose proof(Ylc0 b);pose proof(Ylc0 a).
assert(Pos:1<=w2n s)by(rewrite V;pose proof(N.pow_nonzero 2(w2n d)ltac:(discriminate));lia).
assert(S0:w2n s<=92274688)by lia;rewrite<-V in Ln;change(2^28)with 268435456 in*.
split;[exact Ld|split;[exact Ln|split;[lia|split]]].
- apply YlcI;change(2^28)with 268435456;lia.
- rewrite YlcI;rewrite sub_value by exact Ln;[reflexivity|change(2^28)with 268435456;lia].
Qed.
Ltac sizes:=match goal with L:log_of[panSem.Val(Word ?n)] (panSem.Val(Word ?d)),S:wordLang.word_sh ast.Lsl(n2w 1) (w2n ?d)=Some ?s,T:space ?a+w2n(?s*n2w 32)%w<=space ?b|- _=>destruct(YlcM n d s a b L S T)as(?Ld& ?Ln& (?Sl& ?Sh) & ?Vn& ?Vr)end.
Lemma copy_most a b(x:word 64):w2n x<=2952790016 ->copy_price[a;b;panSem.Val(Word x)]<=35433480902.
Proof. intro H;exact(YlcK 38 96(w2n x)2952790016 H). Qed.
Lemma YlcN a(x:word 64):w2n x<=2952790016 ->YZt[a;panSem.Val(Word x)]<=23991419371.
Proof. intro H;exact(YlcK 36 65(w2n x)2952790016 H). Qed.
Ltac bulk:=repeat match goal with|H:?k<=copy_price[?a;?b;panSem.Val(Word ?x)] |- _=>pose proof(N.le_trans _ _ _ H(copy_most a b x ltac:(lia)));clear H|H:?k<=YZt[?a;panSem.Val(Word ?x)] |- _=>pose proof(N.le_trans _ _ _ H(YlcN a x ltac:(lia)));clear H end.
Ltac open_specs:=unfold held,Ylby,guarded,priced,Yfl.
Ltac twalk:=repeat first[progress walk|progress open_specs].
Theorem YlcO F:@spec_ok F(strlit "merkleize") (heaped YlcG YlcH(fun _ _=>True)).
Proof.
apply(body_ok F YlcC 40 _ _ _ _ _(YlcE F)YlcF eq_refl);intros vs w kx kr Sh(G&Hw&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[l]|?|? ?] [|[[o]|?|? ?] [|? ?]]]]];try discriminate Sh;try contradiction;destruct G as(Gn&Gl).
unfold guestFn_merkleize;open_step;unfold YlcC;twalk;try solve[apply Hx;unfold after,YlcH in*;lia].
all:try assumption.
all:short.
all:try solve[apply Hx;unfold after,YlcH in*;lia].
all:try solve[apply Hr;[unfold after,YlcH in*;lia|exact Logic.I]].
all:sizes.
all:try solve[unfold QBG.fits,YkQi;cbn[List.rev List.app];unfold wrap;lia].
all:bulk.
all:try solve[apply Hx;unfold after,YlcH in*;lia].
assert(Tg:w2n w2<=28)by(destruct H8 as[E|E];injection E as ->;[exact(proj1 H0)|exact Ld]).
match goal with|- goes _ _ _(_::?base)_ _ _ _ _ _=>apply(Ye1(fun l' _ a=>exists cur:word 64,l'=(strlit "cur",ValWord cur)::base/\1<=w2n cur<=w2n w4/\a+14000*w2n cur<=59426000000+14000*w2n w4))end.
{ eexists;split;[reflexivity|unfold after;lia]. }
intros l' u a(cur& -> &Cu&Ac);reduce;split;[apply Hx;unfold after,YlcH;lia|split;intro Gc].
- apply YsW in Gc;rewrite less_small in Gc by(change(2^28)with 268435456;first[lia|change(w2n(n2w 1:word 64))with 1;lia]);change(w2n(n2w 1:word 64))with 1 in Gc;apply N.ltb_lt in Gc.
twalk;try solve[apply Hx;unfold after,YlcH in*;lia].
all:match goal with R:wordLang.word_sh ast.Lsr _ _=Some ?h|- _=>pose proof(YlcJ _ _ R)as Hf;rename h into hf end.
all:assert(Hb:1<=w2n hf/\2*w2n hf<=w2n cur)by(rewrite Hf;pose proof(N.div_mod(w2n cur)2 ltac:(discriminate));pose proof(N.mod_lt(w2n cur)2 ltac:(discriminate));lia).
match goal with|- goes _ _ _(_::?base)_ ?a0 _ _ _ _=>set(st:=a0);apply(Ye1(fun l' _ a=>exists j:word 64,l'=(strlit "j",ValWord j)::base/\w2n j<=w2n hf/\a<=st+13700*w2n j))end.
{ eexists;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;lia]. }
assert(Bs:st<=a+100)by(unfold st,after;lia);clearbody st.
intros l2 u2 a2(j& -> &Lj&Aj);reduce;split;[apply Hx;unfold after,YlcH;lia|split;intro Gj].
+apply YsW in Gj;rewrite less_small in Gj by(change(2^28)with 268435456;lia);apply N.ltb_lt in Gj.
twalk;unfold YlcB in*;try solve[apply Hx;unfold after,YlcH in*;lia].
eexists;split;[reflexivity|rewrite YSm by(unfold wrap;lia);unfold after;lia].
+apply YzL in Gj;rewrite less_small in Gj by(change(2^28)with 268435456;lia);apply N.ltb_ge in Gj.
twalk;try solve[apply Hx;unfold after,YlcH in*;lia].
eexists;split;[reflexivity|unfold after;lia].
- clear Gc;assert(Ac':a<=1351272000000)by lia;clear Ac.
twalk;try solve[apply Hx;unfold after,YlcH in*;lia].
match goal with|- goes _ _ _(_::?base)_ _ _ _ _ _=>apply(Ye1(fun l' _ a=>exists d:word 64,l'=(strlit "d",ValWord d)::base/\w2n d<=28/\a<=1351272000100+13800*w2n d))end.
{ eexists;split;[reflexivity|unfold after;lia]. }
intros l2 u2 a2(d& -> &Lj&Aj);reduce;split;[apply Hx;unfold after,YlcH;lia|split;intro Gj].
+apply YsW in Gj;rewrite less_small in Gj by(change(2^28)with 268435456;lia);apply N.ltb_lt in Gj.
twalk;unfold YlcB in*;try solve[apply Hx;unfold after,YlcH in*;lia].
eexists;split;[reflexivity|rewrite YSm by(unfold wrap;lia);unfold after;lia].
+twalk;short;try solve[apply Hx;unfold after,YlcH in*;lia].
all:apply Hr;[unfold after,YlcH in*;lia|exact Logic.I].
Qed.
Theorem YlcP F:@spec_ok F(strlit "merkleize") (held YlcG YlcH(fun _ _=>True)).
Proof. exact(Ylbx F _ _ _ _ _ _ _ YlcF ltac:(vm_compute;reflexivity) (YlcO F)). Qed.
End Qdp8.
Module Qdp9.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qe9 QT QN QdL QaZ QdKN QJ QaM.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QN QbZ.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QgV QN QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import Qgf.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qdp5 QaR Qe9 QbZ QT QN QdY QhR Qs5 QBG QB4 QDY QES QdJ8 QdJ7.
Import Qpp QdIj IRBackCapDecoderItems QdIl QdJM.
Import QdJN QJ Qc6 QcM QdJk Qfb Qdp7 Qdp8.
  Definition few:N:=92274688.
Definition YlcQ(vs:list(panSem.v 64)):Prop:=match vs with panSem.Val(Word _)::panSem.Val(Word n)::_=>w2n n<=few|_=>False end.
Definition progress_table:specs:=[(strlit "heap_mark",held(fun _=>True)100(fun _ _=>True));(strlit "alloc",Ylby);(strlit "merkleize",held YlcG YlcH(fun _ _=>True)); (strlit "memcpy",guarded QBG.fits copy_price YkQj);(strlit "memzero",guarded QBG.fits YZt(fun _ _=>True));(strlit "sha256_pair",Yfl YlcB);(strlit "heap_release",Yfl 5)].
Lemma progress_table_ok F:@specs_ok F progress_table.
Proof.
unfold progress_table;repeat(apply specs_cons;[|]);[exact(YlcA F)|exact(Ylbz F)|exact(YlcP F)|exact(YkQm F)|exact(YkQn F)|exact(pair_flat F)|exact(YlcD F)|exact specs_nil].
Qed.
Lemma YlcR:FLOOKUP Yi(strlit "merkleize_progressive")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_merkleize_progressive,One)).
Proof. vm_compute;reflexivity. Qed.
Definition progress_fee:N:=20410000000000.
Lemma YlcS(c:word 64)r:w2n c<=2^28 ->wordLang.word_sh ast.Lsl c 2=Some r ->w2n r=4*w2n c.
Proof.
intros L H;change(2^28)with 268435456 in L;unfold wordLang.word_sh in H;destruct(andb(negb _)_);[discriminate H|];injection H as<-.
rewrite lsl_value by lia;change(2^2)with 4;rewrite N.mod_small by(unfold wrap;lia);lia.
Qed.
Lemma YlcT a:YZt[a;panSem.Val(Word(n2w 32))]=296.
Proof. vm_compute;reflexivity. Qed.
Ltac brief:=short;rewrite ?YlcT in*;try match goal with|- QBG.fits[_;panSem.Val(Word(n2w 32))]=>vm_compute;reflexivity end.
  Definition rounds_at(base:env) (h:N) (l:env) (w:world) (a:N):Prop:=exists(k:N) (off size kw:word 64),l=(strlit "size",ValWord size)::(strlit "off",ValWord off)::(strlit "k",ValWord kw)::base/\k<=15/\w2n kw=k/\w2n size=4^k/\3*w2n off+1=4^k/\YkZQ w/\a<=h+(YlcH+300)*k.
Theorem progress_heaped F:@spec_ok F(strlit "merkleize_progressive") (heaped YlcQ progress_fee(fun _ _=>True)).
Proof.
apply(body_ok F progress_table 40 _ _ _ _ _(progress_table_ok F)YlcR eq_refl);intros vs w kx kr Sh(G&Hw&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[o]|?|? ?] [|? ?]]]];try discriminate Sh;try contradiction;unfold YlcQ,few in G.
unfold guestFn_merkleize_progressive;open_step;unfold progress_table;twalk;try assumption;try solve[apply Hx;unfold after,progress_fee in*;lia].
match goal with|- goes _ _ _(_::_::_::?base)_ _ _ _ _ _=>apply(Ye1(rounds_at base 1000))end.
{ exists 0,(n2w 0),(n2w 1),(n2w 0);split;[reflexivity|change(w2n(n2w 0:word 64))with 0;change(w2n(n2w 1:word 64))with 1;change(4^0)with 1;repeat split;try assumption;try lia;unfold after,YlcH;lia]. }
intros l' u a(r0&off&size&kw& -> &Lk&Vk&Vs&Vo&Hu&Ak);reduce;split;[apply Hx;unfold after,YlcH,progress_fee in*;lia|split;intro Gc].
- apply YsW in Gc;cbn[word_cmp]in Gc;rewrite YpC in Gc;apply N.ltb_lt in Gc.
assert(K14:r0<=14)by(destruct(N.eq_dec r0 15)as[->|];[change(4^15)with 1073741824 in Vo;lia|lia]).
assert(Z28:w2n size<=2^28)by(rewrite Vs;change(2^28)with(4^14);apply N.pow_le_mono_r;lia).
assert(Vc:w2n(n-off)%w=w2n n-w2n off)by(apply sub_value;lia).
assert(Next:4^(r0+1)=4*4^r0)by(rewrite N.pow_add_r;change(4^1)with 4;lia).
pose proof Z28 as Z28';change(2^28)with 268435456 in Z28'.
twalk;try assumption;unfold YlcG,YlcH in*;try solve[apply Hx;unfold after,progress_fee in*;lia];try solve[split;change(2^28)with 268435456;lia].
all:match goal with R:wordLang.word_sh ast.Lsl _ _=Some ?r|- _=>pose proof(YlcS _ r Z28 R)as Vr;eexists(r0+1),_,r,_ end.
all:split;[reflexivity|].
all:rewrite YSm by(unfold wrap;lia);rewrite sum_value by(change wrap with 18446744073709551616;lia).
all:repeat split;first[assumption|unfold after,YlcH;lia|shown;fail].
- clear Gc;assert(Ak':a<=20400000006000)by(unfold YlcH in Ak;lia);clear Ak;twalk;brief;try solve[apply Hx;unfold after,progress_fee in*;lia].
match goal with|- goes _ _ _((_,_)::(_,_)::(_,_)::?base)_ _ _ _ _ _=>apply(Ye1(fun l2 _ a2=>exists c:word 64,l2=(strlit "size",ValWord size)::(strlit "off",ValWord off)::(strlit "k",ValWord c)::base/\w2n c<=15/\a2+13700*w2n c<=20400000007000+13700*15))end.
{ eexists;split;[reflexivity|unfold after;lia]. }
intros l2 u2 a2(c& -> &Lc&Ac);reduce;split;[apply Hx;unfold after,progress_fee;lia|split;intro Gj].
+apply YsW in Gj;cbn[word_cmp]in Gj;assert(Pc:1<=w2n c)by(destruct(N.eq_dec(w2n c)0)as[e|];[exfalso;assert(c=n2w 0)by(rewrite<-(n2w_w2n c),e;reflexivity);subst c;vm_compute in Gj;discriminate Gj|lia]).
twalk;unfold YlcB in*;try solve[apply Hx;unfold after,progress_fee in*;lia].
eexists;split;[reflexivity|rewrite sub_value by(change(w2n(n2w 1:word 64))with 1;lia);change(w2n(n2w 1:word 64))with 1;unfold after;lia].
+twalk;brief;try solve[apply Hx;unfold after,progress_fee in*;lia].
all:apply Hr;[unfold after,progress_fee in*;lia|exact Logic.I].
Qed.
  Lemma YlcU F:@spec_ok F(strlit "mix_in_length") (Yfl 2590459791455).
Proof. flat. Qed.
Definition list_table:specs:=[(strlit "merkleize_progressive",heaped YlcQ progress_fee(fun _ _=>True));(strlit "mix_in_length",Yfl 2590459791455)].
Lemma list_table_ok F:@specs_ok F list_table.
Proof. unfold list_table;repeat(apply specs_cons;[|]);[exact(progress_heaped F)|exact(YlcU F)|exact specs_nil]. Qed.
Lemma list_lookup:FLOOKUP Yi(strlit "htr_plist_chunks")=Some([(strlit "roots",One);(strlit "n",One);(strlit "len",One);(strlit "out",One)],(Yh guestFn_htr_plist_chunks,One)).
Proof. vm_compute;reflexivity. Qed.
Definition list_fee:N:=23000459792000.
Ltac hwalk:=repeat first[progress twalk|progress unfold heaped].
Theorem list_heaped F:@spec_ok F(strlit "htr_plist_chunks") (heaped YlcQ list_fee(fun _ _=>True)).
Proof.
apply(body_ok F list_table 20 _ _ _ _ _(list_table_ok F)list_lookup eq_refl);intros vs w kx kr Sh(G&Hw&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[l]|?|? ?] [|[[o]|?|? ?] [|? ?]]]]];try discriminate Sh;try contradiction;unfold YlcQ in G.
unfold guestFn_htr_plist_chunks;open_step;unfold list_table;hwalk;try assumption;unfold progress_fee in*;try solve[apply Hx;unfold after,list_fee in*;lia].
all:apply Hr;[unfold after,list_fee in*;lia|exact Logic.I].
Qed.
  Definition YlcV(_:list(panSem.v 64)) (v:panSem.v 64):Prop:=match v with panSem.RStruct[panSem.Val(Word _);panSem.Val(Word c)]=>w2n c<=few|_=>False end.
Lemma copy_flat F:@spec_ok F(strlit "memcpy") (Yfl 3825909825638).
Proof. flat. Qed.
Lemma clear_flat F:@spec_ok F(strlit "memzero") (Yfl 2590459777786).
Proof. flat. Qed.
Definition pack_table:specs:=[(strlit "alloc",Ylby);(strlit "memcpy",Yfl 3825909825638);(strlit "memzero",Yfl 2590459777786)].
Lemma pack_table_ok F:@specs_ok F pack_table.
Proof. unfold pack_table;repeat(apply specs_cons;[|]);[exact(Ylbz F)|exact(copy_flat F)|exact(clear_flat F)|exact specs_nil]. Qed.
Lemma YlcW:FLOOKUP Yi(strlit "pack_bytes")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_pack_bytes,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Definition pack_fee:N:=6416369604000.
Lemma chunk_count(c:word 64)r a b:wordLang.word_sh ast.Lsr c 5=Some r ->space a+w2n(r*n2w 32)%w<=space b ->w2n r<=few.
Proof.
intros H Sp;unfold wordLang.word_sh in H;destruct(andb(negb _)_);[discriminate H|];injection H as<-.
pose proof(Ylc0 b);pose proof(Ylc0 a);unfold few.
set(r:=word_lsr c 5)in*;assert(V:w2n r=w2n c/32)by(unfold r;rewrite w2n_lsr;reflexivity).
pose proof(Ykh c)as Bc;change wrap with 18446744073709551616 in Bc.
pose proof(N.div_mod(w2n c)32 ltac:(discriminate))as Dm.
assert(E:w2n(r*n2w 32)%w=32*w2n r).
{ unfold word_mul;rewrite w2n_n2w;change(w2n(n2w 32:word 64))with 32;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;lia. }
lia.
Qed.
Theorem pack_heaped F:@spec_ok F(strlit "pack_bytes") (heaped(fun _=>True)pack_fee YlcV).
Proof.
apply(body_ok F pack_table 20 _ _ _ _ _(pack_table_ok F)YlcW eq_refl);intros vs w kx kr Sh(G&Hw&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|? ?]]];try discriminate Sh.
unfold guestFn_pack_bytes;open_step;unfold pack_table;twalk;try assumption;try solve[apply Hx;unfold after,pack_fee in*;lia].
all:apply Hr;[unfold after,pack_fee in*;lia|unfold YlcV,ValWord;eapply chunk_count;eassumption].
Qed.
Theorem pack_held F:@spec_ok F(strlit "pack_bytes") (held(fun _=>True)pack_fee YlcV).
Proof. exact(Ylbx F _ _ _ _ _ _ _ YlcW ltac:(vm_compute;reflexivity) (pack_heaped F)). Qed.
  Definition bytes_table:specs:=[(strlit "heap_mark",held(fun _=>True)100(fun _ _=>True));(strlit "pack_bytes",held(fun _=>True)pack_fee YlcV); (strlit "htr_plist_chunks",heaped YlcQ list_fee(fun _ _=>True));(strlit "heap_release",Yfl 5)].
Lemma bytes_table_ok F:@specs_ok F bytes_table.
Proof. unfold bytes_table;repeat(apply specs_cons;[|]);[exact(YlcA F)|exact(pack_held F)|exact(list_heaped F)|exact(YlcD F)|exact specs_nil]. Qed.
Lemma bytes_lookup:FLOOKUP Yi(strlit "htr_pbytes")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_htr_pbytes,One)).
Proof. vm_compute;reflexivity. Qed.
Definition bytes_fee:N:=29416829397000.
Theorem bytes_heaped F:@spec_ok F(strlit "htr_pbytes") (heaped(fun _=>True)bytes_fee(fun _ _=>True)).
Proof.
apply(body_ok F bytes_table 20 _ _ _ _ _(bytes_table_ok F)bytes_lookup eq_refl);intros vs w kx kr Sh(G&Hw&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[o]|?|? ?] [|? ?]]]];try discriminate Sh.
unfold guestFn_htr_pbytes;open_step;unfold bytes_table;hwalk;try assumption;unfold pack_fee,list_fee in*;try solve[apply Hx;unfold after,bytes_fee in*;lia].
all:first[apply Hr;[unfold after,bytes_fee in*;lia|exact Logic.I]|idtac].
all:match goal with H:YlcV _(panSem.RStruct ?l) |- _=>destruct l as[|[[b]|?|? ?][|[[c]|?|? ?][|? ?]]];try contradiction;exact H end.
Qed.
End Qdp9.
Module QdpA.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qe9 QT QN QQ QdL QdKN QdKO QJ QaM QdPW.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qb4 Qap QQ QN QbZ Qaz.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QgV Qaz Qap QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import Qgf.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qdou.
Import Qb4 QaR Qe9 Qaz QbZ Qap QT QN QQ QdY QhR Qs5 QBG QB4 QDY QES QdJ8 QdJ7.
Import Qpp QdIj IRBackCapDecoderItems QdIl QdJM.
Import QdJN QJ QcM QdJk Qdoz Qfb Qdp7 Qdp8 Qdp9.
    Definition soft(n:N):spec:=fun vs w kx kr=>(forall k,k<=n ->kx k) /\forall v w' k,k<=n ->(YkZQ w ->YkZQ w') ->kr v w' k.
Lemma YlcX F f ps body sh n:FLOOKUP Yi f=Some(ps,(body,sh)) ->floor_ok body=true ->@spec_ok F f(Yfl n) ->@spec_ok F f(soft n).
Proof.
intros D Fl C ps' body' sh' D' s w vs kx kr M W L Sh(Hx&Hr)r t k E Nt K.
pose proof(C ps' body' sh' D' s w vs(fun k=>k<=n)(fun _ _ k=>k<=n)M W L Sh(conj(fun _ h=>h)(fun _ _ _ h _=>h))r t k E Nt K)as Q.
destruct r as[[]|];try exact(Hx k Q);destruct Q as(w' &W' &Le);exists w';split;[exact W'|apply Hr;[exact Le|]].
rewrite D in D';injection D' as<- <- <-;intro Hw.
exact(proj1(YkZS t _ W')(proj2(YeB body s t _ Fl M(proj2(YkZS s w W)Hw)E eq_refl))).
Qed.
Ltac soften:=eapply YlcX;[vm_compute;reflexivity|vm_compute;reflexivity|flat].
  Definition Y9i:prog 64:=site Ykv1 payload.
Definition YlcY:prog 64:=site Ykv2 payload.
Definition loop_part(p:prog 64):prog 64:=match p with While _ b=>b|_=>panLang.Skip end.
Definition round_fee:N:=29416829397100.
Definition round_table:specs:=[(strlit "htr_pbytes",heaped(fun _=>True)bytes_fee(fun _ _=>True))].
Lemma round_table_ok F:@specs_ok F round_table.
Proof. apply specs_cons;[exact(bytes_heaped F)|exact specs_nil]. Qed.
Lemma round_priced F(s:state 64 F):mapped s ->has_heap s ->Qb4.Ybr s(loop_part Y9i)round_fee.
Proof.
intros M H;refine(goes_work F round_table 20 _ s[]_(round_table_ok F)M(YhsE s)_).
intros w W;pose proof(proj1(YkZS s w W)H)as Hw.
let v:=eval vm_compute in(loop_part Y9i)in change(loop_part Y9i)with v.
unfold round_table,round_fee;hwalk;try assumption;unfold bytes_fee in*;unfold after in*;try lia.
Qed.
Definition tx_fee:N:=Eval vm_compute in Ylbk(Ykv3 Y9i) (loop_part Y9i)round_fee.
Lemma YlcZ F(s:state 64 F):mapped s ->has_heap s ->Qb4.Ybr s Y9i tx_fee.
Proof.
intros M H;destruct Ykv5 as(L1&A1&_).
assert(Sh:Y9i=While(Ykv3 Y9i) (loop_part Y9i))by(vm_compute;reflexivity).
assert(Bd:loop_part Y9i=counted_call(strlit "htr_pbytes") (Ykv4 Y9i)i_key)by(vm_compute;reflexivity).
change tx_fee with(Ylbk(Ykv3 Y9i) (loop_part Y9i)round_fee).
rewrite Sh at 1;refine(Ylbl _ _ round_fee has_heap(fun _ h=>h)_(fun u Mu Hu=>round_priced F u Mu Hu)_ s M H).
- vm_compute;reflexivity.
- rewrite Bd;apply(YkdZ YUd(strlit "htr_pbytes")_ i_key(Var Local Ykuz)32 2);[exact YkdS|exact Ykuq|exact A1|reflexivity|].
intros a z Ma Ha Run;split.
+rewrite<-Bd in Run;exact(proj2(YeB(loop_part Y9i)a z None ltac:(vm_compute;reflexivity)Ma Ha Run eq_refl)).
+refine(Ykda _ _ _ _ _ _ _ Run);vm_compute;reflexivity.
Qed.
Definition wd_extra:N:=Eval vm_compute in match leaf_loop_fee(Ykv3 YlcY) (loop_part YlcY)with Some n=>n|None=>0 end.
Definition wd_fee:N:=Eval vm_compute in YE YlcY+wd_extra.
Print tx_fee. Print wd_fee.
End QdpA.
Module QdpB.
Import Base Classical.
Import lemmas.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qav QJ QN QT QQ.
Import Parameters SourceSemantics.
Import Qa96 QG.
Local Opaque Yi evaluate Yh.
Import Qc6 QcM.
Import panProps.
Import Qac QdL.
Open Scope N_scope.
Import Qdoo Qdon QdpA QaIk QaIn QU Qdx Qbt Qap QaR.
Definition count {F} n(s:state 64 F):=Ya s(strlit "ntx")(n2w n) /\exists j,j<=n/\Ya s(strlit "i")(n2w j).
Lemma next_count {F} (s t:state 64 F)n j w r:n<=2^32 ->j<=n ->Ya s(strlit "ntx")(n2w n)->Ya s(strlit "i")(n2w j)->eval s(Yc8E "ntx")=Some(ValWord w)->w<>n2w 0 ->evaluate(Yc8I Transactions,dec_clock s)=(r,t)->(r=None \/r=Some panSem.Continue)->j<n/\Ya t(strlit "ntx")(n2w n) /\Ya t(strlit "i")(n2w(j+1)).
Proof.
intros Cap Le Ns Is G V E Active.
split;[exact(Yc8K s _ j n w Le Cap Is Ns G V)|].
pose proof(Yhy(strlit "i")(Yc8I Transactions)1 eq_refl(dec_clock s)(n2w j)Is)as Inc.
pose proof(Yhy(strlit "ntx")(Yc8I Transactions)0 eq_refl(dec_clock s)(n2w n)Ns)as Save.
rewrite E in Inc,Save;destruct Active as[->| ->];try contradiction;rewrite(proj1 WORD_ADD_0)in Save;rewrite word_add_n2w in Inc;split;assumption.
Qed.
Lemma Ycji {F} (head s:state 64 F)n:mapped head ->n<=2^32 ->count n head ->reached YMk head YMk s ->count n s.
Proof.
intros M Cap Seed R.
set(g:=Yc8E "ntx"). set(b:=Yc8I Transactions).
change(reached(While g b)head YMk s)in R.
assert(I:forall q v,reached(While g b)head q v ->(q=While g b/\count n v) \/no_hash q=true).
{ intros q v P;induction P as[|p x q v P IH Step];[left;auto|].
pose proof(path_mapped _ _ _ _ M P)as Mx.
destruct IH as[(-> &Ns&j&Le&Is)|Ex];[|right;exact(YAN _ _ hash_exclusions _ _ _ _(proj1 Mx)Step Ex)].
inversion Step;subst;[right;vm_compute;reflexivity|left;split;[reflexivity|]].
match goal with E:evaluate(b,_)=(?r,_),K:?r=None \/_,G:eval _ g=Some(ValWord ?w),V:?w<>_|- _=>destruct(next_count _ _ _ _ _ _ Cap Le Ns Is G V E K)as(L&H&J);split;[exact H|exists(j+1);split;[lia|exact J]]end. }
destruct(I _ _ R)as[(_&Q)|Q];[exact Q|unfold no_hash in Q;vm_compute in Q;discriminate].
Qed.
Definition funded {F} (start:state 64 F):=exists head n,reached QG.entry_call start Yc8X head/\count n head/\ n<=7864320.
Definition fee:=YE YMk+(YE YMk+round_fee)*7864320.
Theorem tx_priced {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->funded start ->YbY QG.entry_call start YMk fee.
Proof.
intros M Base(head&n&Site&Init&Bound)s r t k At Map Run Good W.
assert(Cap:n<=2^32)by(change(2^32)with 4294967296;lia).
destruct(Ycji head s n(path_mapped _ _ _ _ M Site)Cap Init(YlbS _ _ _(proj1 M)Site At))as(Ns&j&Le&I).
set(g:=Yc8E "ntx"). set(b:=Yc8I Transactions).
unfold fee;eapply N.le_trans.
- refine(Yn7 YE g b(fun x l=>reached QG.entry_call start YMk x/\ Ya x(strlit "ntx")(n2w n) /\exists i,i<=n/\l=n-i/\Ya x(strlit "i")(n2w i))round_fee _(n-j)s r t(conj At(conj Ns(ex_intro _ j(conj Le(conj eq_refl I)))))Run Good k W).
intros x l w z y(Here&Nw&i&Lt& -> &Ix)G V L Step NT;split.
+intros h H;exact(round_priced F(dec_clock x) (path_mapped _ _ _ _ M Here) (YlbQ start x M Base Here)z y h Step NT H).
+assert(Again:z=None \/z=Some panSem.Continue ->exists m,m<n-i/\reached QG.entry_call start YMk y/\ Ya y(strlit "ntx")(n2w n) /\exists j,j<=n/\m=n-j/\Ya y(strlit "i")(n2w j)).
{ intro Active;destruct(next_count x y n i w z Cap Lt Nw Ix G V Step Active)as(D&N1&I1).
exists(n-(i+1));split;[lia|split].
- change YMk with(While g b)in*;eapply reached_child;[exact Here|eapply while_next_run with(w:=w)(r:=z);eauto;lia].
- split;[exact N1|exists(i+1);split;[lia|auto]]. }
destruct z as[o|];[destruct o|];try solve[apply Again;auto].
all:pose proof(Yc8K x _ i n w Lt Cap Ix Nw G V);lia.
- apply N.add_le_mono_l,N.mul_le_mono_l;lia.
Qed.
End QdpB.
Module QdpC.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qe9 QU QcW QT QN QQ QdL QdKN QJ QaM QdPW.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QU QT Qb4 Qap QQ QN Qbt QcW QbZ Qaz.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QgV Qaz Qap QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import Qgf.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QAX.
Definition rb:=dispatch YUE YXn.
Definition rg:=Ykv3 request_loop.
Definition unlisted {F}(s:state 64 F):=forall w,Ya s YFx w->List.forallb(differs w)YXn=true.
Lemma skipped {F}(s:state 64 F)i:unlisted s ->Ya s i_key i ->evaluate(rb,s)=(None,set_var i_key(ValWord(i+n2w 1)%w)s) \/ (exists r t,evaluate(rb,s)=(Some r,t) /\r<>panSem.Continue/\clock t=clock s).
Proof.
intros U I;unfold rb;destruct(FLOOKUP(locals s)YFx)as[[[w]|?|? ?]|]eqn:H.
{ rewrite(Ykv9 YUE w _ s H(U w H));unfold step_i;rewrite evaluate_eqn;cbn[evaluate_body];rewrite(Ybg _ _ _(n2w 1)I);destruct(is_valid_value _ _ _ _);[left;reflexivity|right;do 2 eexists;repeat split;discriminate]. }
all:right;cbn[YXn dispatch];rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body eval];rewrite H;cbn;do 2 eexists;repeat split;discriminate.
Qed.
Definition no_kind_inv {F}(s:state 64 F)j:=mapped s/\unlisted s/\j<=dimword 64/\ (forall i,Ya s i_key i ->dimword 64-YeQ i<=j).
Eval vm_compute in segment_base rb.
Lemma no_kind_work {F}(s:state 64 F):mapped s->unlisted s->Qb4.Ybr s request_loop(YE request_loop+(YE request_loop+118)*dimword 64).
Proof.
intros M U r t k E Good W;refine(Yn7 YE rg rb no_kind_inv 118 _(dimword 64)s r t _ E Good k W).
- intros a j v z y(Ma&A&Cap&Rank)G Nz Tick Step NT.
destruct(Ya0S a i_key(Var Local(strlit "n"))v G Nz)as(i&I&Low).
change(YeQ i<dimword 64-1)in Low;specialize(Rank i I).
destruct(skipped(dec_clock a)i A I)as[Yes|(x&u&No&NC&Same)].
+rewrite Yes in Step;injection Step as<- <-;split.
*intros h P;pose proof(Yaja rb(dec_clock a)h ltac:(vm_compute;reflexivity) (proj1 Ma)P)as B;rewrite Yes in B;cbn[snd clock set_var set_locals]in B;assert(D:segment_base rb<=118)by(vm_compute;discriminate);lia.
*exists(j-1);split;[lia|split;[exact Ma|split]].
-- intros w Hw;unfold Ya in Hw;cbn[set_var set_locals locals]in Hw;rewrite FLOOKUP_UPDATE in Hw;exact(A w Hw).
-- split;[lia|intros w Hw];unfold Ya in Hw;cbn[set_var set_locals locals]in Hw;rewrite FLOOKUP_UPDATE in Hw;injection Hw as<-.
rewrite(YOY i 1(dimword 64-1)Low ltac:(change(dimword 64)with 18446744073709551616;lia));lia.
+rewrite No in Step;injection Step as<- <-;split.
*intros h P;pose proof(Yaja rb(dec_clock a)h ltac:(vm_compute;reflexivity) (proj1 Ma)P)as B;rewrite No in B;cbn[snd]in B;rewrite Same in B;assert(D:segment_base rb<=118)by(vm_compute;discriminate);lia.
*destruct x;try contradiction;lia.
- split;[exact M|split;[exact U|split;[lia|intros;lia]]].
Qed.
End QdpC.
Module QdpD.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe9 Qaz QbZ QT QN QdY QhR Qs5 QBG QB4 QDY QES QdJ8 QdQV QdTh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZs QdZy.
Import QdTi Qfb QdJa QdPU.
Definition Ylca lo k:row:=(strlit "ceil_log2",([(lo,8)],(200,(k,3)))).
Lemma Ylcb F lo d:lo<=8 ->d<=3 ->(d=0 \/ (d=1/\2<=lo) \/ (d=2/\3<=lo) \/ (d=3/\5<=lo)) ->row_fine F(Ylca lo d).
Proof.
intros Low High D.
refine(YkXZ F(strlit "ceil_log2") [(lo,8)]200(d,3)_).
apply(body_ok F[]12 _ _ _ _ _ specs_nil log_decl eq_refl).
intros vs w kx kr Sh(Few&X&R).
destruct vs as[|[[n]|?|? ?] [|? ?]];try discriminate Sh.
inversion Few as[|? ? ? ? B _];clear Few;change(inside(lo,8)(w2n n))in B;apply YkXe in B;[|lia].
unfold guestFn_ceil_log2;cbn[Yh body].
Ltac spend X:=try solve[apply X;unfold after in*;lia].
lwalk;spend X.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Ye1(up_state l(strlit "d")3 30 180))end.
{ exists 0;split;[lia|split;[reflexivity|unfold after;lia]]. }
intros env1 u k(i&Le& -> &Pay).
apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;spend X|reduce].
match goal with|- match ?x with Some _=>_|None=>_ end=>destruct x as[z|]eqn:Shf;[|exact I]end.
split;intro G.
- assert(L:i<3).
{ destruct(N.eq_dec i 3)as[->|];[|lia].
apply YsW in G;cbn[word_cmp]in G;rewrite YpC in G;apply N.ltb_lt in G.
vm_compute in Shf;injection Shf as<-;change(8<w2n n)in G;lia. }
lwalk;spend X.
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]].
- assert(Gd:d<=i).
{ apply YzL in G;cbn[word_cmp]in G;rewrite YpC in G;apply N.ltb_ge in G.
assert(C:i=0 \/i=1 \/i=2 \/i=3)by lia.
destruct C as[->|[->|[->| ->]]];vm_compute in Shf;injection Shf as<-; [change(w2n n<=1)in G|change(w2n n<=2)in G|change(w2n n<=4)in G|change(w2n n<=8)in G];lia. }
lwalk;spend X;apply R;[unfold after in*;lia|apply inside_of;cbn[fst snd];rewrite small_word by(unfold wrap;lia);lia].
Qed.
End QdpD.
Module QdpE.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe9 Qaz QbZ Qap QbR QT QN QQ Qbt QdY QhR Qs5.
Import QdJG Qs5 QdIj QaO QbQ Qbf Qpn.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Definition rng:=(N*N)%type.
Definition top:rng:=(0,18446744073709551615).
  Definition inside(a:rng) (n:N):Prop:=if fst a<=?snd a then fst a<=n/\n<=snd a else fst a<=n \/n<=snd a.
Definition ranged(a:rng) (v:panSem.v 64):Prop:=match v with panSem.Val(Word w)=>inside a(w2n w)|_=>True end.
Definition flat(a:rng):rng:=if fst a<=?snd a then a else top.
Definition renv:=list(mlstring*rng).
Fixpoint rassoc(x:mlstring) (l:renv):option rng:=match l with[]=>None|(y,a)::r=>if Yd0 x y then Some a else rassoc x r end.
Fixpoint rdrop(x:mlstring) (l:renv):renv:=match l with[]=>[]|(y,a)::r=>if Yd0 x y then rdrop x r else(y,a)::rdrop x r end.
Definition setr x a(l:renv):renv:=(x,a)::rdrop x l.
Definition half:N:=9223372036854775808.
Definition join_rng(a b:rng):rng:=let x:=(N.min(fst a) (fst b),N.max(snd a) (snd b))in if andb(fst a<=?snd a) (fst b<=?snd b)then if andb(snd a<?half) (half<=?fst b)then(fst b,snd a)else if andb(snd b<?half) (half<=?fst a)then(fst a,snd b)else x else if fst a<=?snd a then if snd a<?half then if N.max(snd a) (snd b)<?fst b then(fst b,N.max(snd a) (snd b))else top else if half<=?fst a then if snd b<?N.min(fst a) (fst b)then(N.min(fst a) (fst b),snd b)else top else top else if fst b<=?snd b then if snd b<?half then if N.max(snd a) (snd b)<?fst a then(fst a,N.max(snd a) (snd b))else top else if half<=?fst b then if snd a<?N.min(fst a) (fst b)then(N.min(fst a) (fst b),snd a)else top else top else if N.max(snd a) (snd b)<?N.min(fst a) (fst b)then x else top.
Fixpoint hull(l m:renv):renv:=match l with[]=>[]|(x,a)::r=>match rassoc x m with Some b=>(x,join_rng a b)::hull r m|None=>hull r m end end.
Definition join(o p:option renv):option renv:=match o,p with None,x|x,None=>x|Some l,Some m=>Some(hull l m)end.
Definition join_ret(o p:option rng):option rng:=match o,p with None,x|x,None=>x|Some a,Some b=>Some(join_rng a b)end.
Definition lower_of(a b:rng):option bool:=if snd a<?fst b then Some true else if snd b<=?fst a then Some false else None.
Definition equal_of(a b:rng):option bool:=if andb(fst a=?snd a) (andb(fst b=?snd b) (fst a=?fst b))then Some true else if orb(snd a<?fst b) (snd b<?fst a)then Some false else None.
Definition decide_cmp(c:asm.cmp) (a b:rng):option bool:=match c with|asm.Equal=>equal_of a b|asm.NotEqual=>option_map negb(equal_of a b) |asm.Lower=>lower_of a b|asm.NotLower=>option_map negb(lower_of a b) |asm.Less=>if andb(snd a<?half) (snd b<?half)then lower_of a b else None|asm.NotLess=>if andb(snd a<?half) (snd b<?half)then option_map negb(lower_of a b)else None|_=>None end.
Fixpoint range(l:renv) (e:exp 64):rng:=match e with|panLang.Const c=>(w2n c,w2n c) |Var Local x=>match rassoc x l with Some a=>a|None=>top end|LoadByte _=>(0,255) |Op asm.Add[a;b]=>let x:=flat(range l a)in let y:=flat(range l b)in if snd x+snd y<?wrap then(fst x+fst y,snd x+snd y)else top|Op asm.Sub[a;b]=>let x:=flat(range l a)in let y:=flat(range l b)in if snd y<=?fst x then(fst x-snd y,snd x-fst y)else if andb(snd x<?fst y) (snd y<?wrap)then(fst x+wrap-snd y,snd x+wrap-fst y)else top|Op asm.And[a;b]=>let x:=flat(range l a)in let y:=flat(range l b)in(0,N.min(snd x) (snd y)) |Op asm.Or[a;b]=>let x:=flat(range l a)in let y:=flat(range l b)in if snd x+snd y<?wrap then(0,2^N.max(N.size(snd x)) (N.size(snd y))-1)else top|Panop Mul[a;b]=>let x:=flat(range l a)in let y:=flat(range l b)in if snd x*snd y<?wrap then(fst x*fst y,snd x*snd y)else top|Cmp c a b=>match decide_cmp c(flat(range l a)) (flat(range l b))with Some true=>(1,1)|Some false=>(0,0)|None=>(0,1)end|panLang.Shift ast.Lsr a b=>let x:=flat(range l a)in let y:=flat(range l b)in if fst y=?snd y then(fst x/2^fst y,snd x/2^fst y)else(0,snd x) |panLang.Shift ast.Lsl a b=>let x:=flat(range l a)in let y:=flat(range l b)in if andb(snd y<?64) (snd x*2^snd y<?wrap)then(fst x*2^fst y,snd x*2^snd y)else top|_=>top end.
  Definition cut_lower(t:bool) (a b:rng):rng*rng:=if t then((fst a,N.min(snd a) (snd b-1)),(N.max(fst b) (fst a+1),snd b))else((N.max(fst a) (fst b),snd a),(fst b,N.min(snd b) (snd a))).
Definition cut_equal(t:bool) (a b:rng):rng*rng:=if t then let c:=(N.max(fst a) (fst b),N.min(snd a) (snd b))in(c,c)else if fst b=?snd b then((if fst a=?fst b then fst a+1 else fst a,if snd a=?fst b then snd a-1 else snd a),b)else(a,b).
Definition cut(c:asm.cmp) (t:bool) (a b:rng):rng*rng:=match c with|asm.Equal=>cut_equal t a b|asm.NotEqual=>cut_equal(negb t)a b|asm.Lower=>cut_lower t a b|asm.NotLower=>cut_lower(negb t)a b|asm.Less=>if andb(snd a<?half) (snd b<?half)then cut_lower t a b else(a,b) |asm.NotLess=>if andb(snd a<?half) (snd b<?half)then cut_lower(negb t)a b else(a,b) |_=>(a,b)end.
Definition learn(e:exp 64) (a:rng) (l:renv):renv:=match e with Var Local x=>setr x a l|panLang.Shift ast.Lsr(Var Local x) (panLang.Const k)=>let o:=flat(range l(Var Local x))in let b:=flat a in setr x(N.max(fst o) (fst b*2^w2n k),N.min(snd o) (snd b*2^w2n k+2^w2n k-1))l|_=>l end.
  Definition below_half(a:rng):rng:=if fst a<=?snd a then(fst a,N.min(snd a) (half-1))else if half<=?fst a then(0,N.min(snd a) (half-1))else(0,half-1).
Definition refine(e:exp 64) (t:bool) (l:renv):renv:=match e with|Cmp c a b=>let '(x,y):=cut c t(flat(range l a)) (flat(range l b))in if andb(match c with asm.Less=>true|_=>false end) (andb(negb t) (match b with panLang.Const w=>w2n w=?0|_=>false end))then learn a(below_half(range l a))l else learn a x(learn b y l) |_=>l end.
  Lemma inside_of a n:fst a<=n<=snd a ->inside a n.
Proof. intro H;unfold inside;destruct(N.leb_spec(fst a) (snd a));lia. Qed.
Lemma top_all v:ranged top v.
Proof. destruct v as[[w]|?|? ?];cbn;try exact I;pose proof(Ykh w)as B;unfold wrap in B;unfold inside,top;cbn;split;[apply N.le_0_l|lia]. Qed.
Lemma flat_inside a(w:word 64):inside a(w2n w) ->fst(flat a)<=w2n w<=snd(flat a).
Proof.
pose proof(Ykh w)as B;unfold wrap in B;unfold inside,flat;destruct(N.leb_spec(fst a) (snd a));[exact(fun H=>H)|intros _;unfold top;cbn[fst snd];lia].
Qed.
Ltac cases_of:=repeat match goal with|- context[N.leb ?a ?b]=>destruct(N.leb_spec a b)|H:context[N.leb ?a ?b] |- _=>destruct(N.leb_spec a b) | |- context[N.ltb ?a ?b]=>destruct(N.ltb_spec a b);cbn[andb fst snd]end.
Lemma join_left a b v:ranged a v ->ranged(join_rng a b)v.
Proof.
destruct v as[[w]|?|? ?];try exact(fun _=>I);pose proof(Ykh w)as B;unfold wrap in B;unfold ranged,inside,join_rng,top;destruct a as[a0 a1],b as[b0 b1];cbn[fst snd].
intro H;cases_of;cbn[andb fst snd]in*;try lia;cases_of;lia.
Qed.
Lemma join_right a b v:ranged b v ->ranged(join_rng a b)v.
Proof.
destruct v as[[w]|?|? ?];try exact(fun _=>I);pose proof(Ykh w)as B;unfold wrap in B;unfold ranged,inside,join_rng,top;destruct a as[a0 a1],b as[b0 b1];cbn[fst snd].
intro H;cases_of;cbn[andb fst snd]in*;try lia;cases_of;lia.
Qed.
Lemma rassoc_drop x l y:rassoc y(rdrop x l)=if Yd0 x y then None else rassoc y l.
Proof.
induction l as[|[z a]r IH];cbn[rassoc rdrop];[destruct(Yd0 x y);reflexivity|].
destruct(Ydr x z)as[->|D];cbn[rassoc].
- rewrite IH;destruct(Ydr z y)as[->|E];[reflexivity|destruct(Ydr y z);congruence].
- rewrite IH;destruct(Ydr y z)as[->|E];[destruct(Ydr x z);congruence|reflexivity].
Qed.
Lemma lower_of_sound a b x y t:lower_of a b=Some t ->fst a<=x<=snd a ->fst b<=y<=snd b ->(x<?y)=t.
Proof.
unfold lower_of;intros H A B;destruct(N.ltb_spec(snd a) (fst b));[injection H as<-;apply N.ltb_lt;lia|].
destruct(N.leb_spec(snd b) (fst a));[injection H as<-;apply N.ltb_ge;lia|discriminate H].
Qed.
Lemma equal_of_sound a b(x y:word 64)t:equal_of a b=Some t ->fst a<=w2n x<=snd a ->fst b<=w2n y<=snd b ->bool_decide(x=y)=t.
Proof.
unfold equal_of;intros H A B;destruct(andb _ _)eqn:E.
- injection H as<-;apply andb_true_iff in E as[E1 E];apply andb_true_iff in E as[E2 E3];apply N.eqb_eq in E1,E2,E3.
apply bool_decide_spec;rewrite<-(n2w_w2n x),<-(n2w_w2n y);f_equal;lia.
- destruct(orb _ _)eqn:O;[injection H as<-|discriminate H];destruct(bool_decide(x=y))eqn:Q;[|reflexivity].
apply bool_decide_spec in Q;subst y;apply orb_true_iff in O as[O|O];apply N.ltb_lt in O;lia.
Qed.
Lemma less_small(x y:word 64):w2n x<half ->w2n y<half ->word_lt x y=(w2n x<?w2n y).
Proof.
intros A B;rewrite word_lt_Zs;unfold Zs;change(INT_MIN 64)with half.
destruct(N.leb_spec half(w2n x));[lia|];destruct(N.leb_spec half(w2n y));[lia|].
destruct(N.ltb_spec(w2n x) (w2n y));[apply Z.ltb_lt|apply Z.ltb_ge];lia.
Qed.
Lemma decide_sound c a b(x y:word 64)t:decide_cmp c a b=Some t ->fst a<=w2n x<=snd a ->fst b<=w2n y<=snd b ->word_cmp c x y=t.
Proof.
intros H A B;destruct c;cbn[decide_cmp]in H;cbn[word_cmp];try discriminate H.
- exact(equal_of_sound a b x y t H A B).
- rewrite YpC;exact(lower_of_sound a b _ _ t H A B).
- destruct(andb _ _)eqn:S0;[|discriminate H];apply andb_true_iff in S0 as[S1 S2];apply N.ltb_lt in S1,S2.
rewrite less_small by lia;exact(lower_of_sound a b _ _ t H A B).
- destruct(equal_of a b)as[u|]eqn:Q;[|discriminate H];injection H as<-;f_equal;exact(equal_of_sound a b x y u Q A B).
- destruct(lower_of a b)as[u|]eqn:Q;[|discriminate H];injection H as<-;f_equal;rewrite YpC;exact(lower_of_sound a b _ _ u Q A B).
- destruct(andb _ _)eqn:S0;[|discriminate H];apply andb_true_iff in S0 as[S1 S2];apply N.ltb_lt in S1,S2.
destruct(lower_of a b)as[u|]eqn:Q;[|discriminate H];injection H as<-;f_equal;rewrite less_small by lia;exact(lower_of_sound a b _ _ u Q A B).
Qed.
Lemma cut_lower_sound t a b x y:(x<?y)=t ->fst a<=x<=snd a ->fst b<=y<=snd b ->let '(p,q):=cut_lower t a b in(fst p<=x<=snd p) /\(fst q<=y<=snd q).
Proof. intros H A B;destruct t;cbn;[apply N.ltb_lt in H|apply N.ltb_ge in H];split;split;lia. Qed.
Lemma cut_equal_sound t a b(x y:word 64):bool_decide(x=y)=t ->fst a<=w2n x<=snd a ->fst b<=w2n y<=snd b ->let '(p,q):=cut_equal t a b in(fst p<=w2n x<=snd p) /\(fst q<=w2n y<=snd q).
Proof.
intros H A B;destruct t;cbn.
- apply bool_decide_spec in H;subst y;split;split;lia.
- assert(D:w2n x<>w2n y).
{ intro E;assert(x=y)as ->by(rewrite<-(n2w_w2n x),<-(n2w_w2n y),E;reflexivity).
rewrite(proj2(bool_decide_spec _)eq_refl)in H;discriminate H. }
destruct(N.eqb_spec(fst b) (snd b))as[E|E];cbn;[|split;assumption].
destruct(N.eqb_spec(fst a) (fst b)),(N.eqb_spec(snd a) (fst b));split;split;lia.
Qed.
Lemma cut_sound c a b(x y:word 64):fst a<=w2n x<=snd a ->fst b<=w2n y<=snd b ->let '(p,q):=cut c(word_cmp c x y)a b in(fst p<=w2n x<=snd p) /\(fst q<=w2n y<=snd q).
Proof.
intros A B;destruct c;cbn[cut word_cmp];rewrite ?Bool.negb_involutive;try(split;assumption).
- exact(cut_equal_sound _ a b x y eq_refl A B).
- rewrite YpC;exact(cut_lower_sound _ a b _ _ eq_refl A B).
- destruct(andb _ _)eqn:S0;[|split;assumption];apply andb_true_iff in S0 as[S1 S2];apply N.ltb_lt in S1,S2.
rewrite less_small by lia;exact(cut_lower_sound _ a b _ _ eq_refl A B).
- exact(cut_equal_sound _ a b x y eq_refl A B).
- rewrite YpC;exact(cut_lower_sound _ a b _ _ eq_refl A B).
- destruct(andb _ _)eqn:S0;[|split;assumption];apply andb_true_iff in S0 as[S1 S2];apply N.ltb_lt in S1,S2.
rewrite less_small by lia;exact(cut_lower_sound _ a b _ _ eq_refl A B).
Qed.
Lemma and_below(x y:word 64):w2n(word_and x(word_and y(word_1comp(n2w 0))))<=N.min(w2n x) (w2n y).
Proof.
assert(L:forall a b:word 64,w2n(word_and a b)<=w2n a).
{ intros a b;rewrite YkTO;apply N.ldiff_le,N.bits_inj;intro n;rewrite N.ldiff_spec,N.land_spec,N.bits_0;destruct(N.testbit _ n),(N.testbit _ n);reflexivity. }
assert(R:forall a b:word 64,w2n(word_and a b)<=w2n b).
{ intros a b;rewrite YkTO;apply N.ldiff_le,N.bits_inj;intro n;rewrite N.ldiff_spec,N.land_spec,N.bits_0;destruct(N.testbit _ n),(N.testbit _ n);reflexivity. }
apply N.min_glb;[apply L|];eapply N.le_trans;[apply R|apply L].
Qed.
Section States.
Context {F:Type}.
Definition knows(s:state 64 F) (l:renv):=forall x a u,rassoc x l=Some a ->FLOOKUP(locals s)x=Some u ->ranged a u.
Lemma lor_below x y k:x<2^k ->y<2^k ->N.lor x y<2^k.
Proof.
intros X Y;assert(H:N.lor x y=N.lor x y mod 2^k).
{ apply N.bits_inj;intro n;destruct(N.ltb_spec n k)as[L|L];[rewrite N.mod_pow2_bits_low by exact L;reflexivity|rewrite N.mod_pow2_bits_high by exact L].
rewrite N.lor_spec,<-(N.mod_small x(2^k)X),<-(N.mod_small y(2^k)Y),!N.mod_pow2_bits_high by exact L;reflexivity. }
rewrite H;apply N.mod_lt,N.pow_nonzero;lia.
Qed.
Lemma lsl_value(x:word 64)k:k<64 ->w2n(word_lsl x k)=(w2n x*2^k)mod wrap.
Proof.
intros L;unfold word_lsl;destruct(N.ltb_spec(dimindex 64-1)k)as[G|_];[change(63<k)in G;lia|].
rewrite w2n_n2w;reflexivity.
Qed.
Lemma or_below(x y:word 64)a b:w2n x<=a ->w2n y<=b ->w2n(word_or x(word_or y(n2w 0)))<=2^N.max(N.size a) (N.size b)-1.
Proof.
intros A B;assert(Z:w2n(word_or y(n2w 0:word 64))=w2n y).
{ unfold word_or;change(w2n(n2w 0:word 64))with 0;rewrite N.lor_0_r,n2w_w2n;reflexivity. }
unfold word_or at 1;rewrite Z,w2n_n2w.
eapply N.le_trans;[apply N.Div0.mod_le|].
assert(H:N.lor(w2n x) (w2n y)<2^N.max(N.size a) (N.size b)).
{ apply lor_below;eapply N.le_lt_trans.
1:exact A. 2:exact B. all:eapply N.lt_le_trans;[apply N.size_gt|apply N.pow_le_mono_r;lia]. }
lia.
Qed.
Lemma range_sound(s:state 64 F)l:knows s l ->forall e v,eval s e=Some v ->ranged(range l e)v.
Proof.
intro K;fix IH 1;intros e v E;destruct e as[c|k x|es|i e|n fs|n e|sh e|e|e|op es|op es|c a b|c a b| | |];cbn[range];cbv zeta;try exact(top_all v).
- cbn[eval]in E;injection E as<-;unfold ranged,ValWord;apply inside_of;cbn[fst snd];lia.
- destruct k;[|exact(top_all v)];cbn[eval]in E;destruct(rassoc x l)as[a|]eqn:A;[exact(K x a v A E)|exact(top_all v)].
- cbn[eval]in E;destruct(eval s e)as[[[c]|?|? ?]|];try discriminate E;destruct(mem_load_byte _ _ _ c)as[b|];[|discriminate E];injection E as<-.
pose proof(YkO7 b);unfold ranged,ValWord;apply inside_of;cbn[fst snd];lia.
- destruct op;try exact(top_all v);destruct es as[|a[|b[|? ?]]];try exact(top_all v);cbn[eval extra.OPT_MMAP]in E; (destruct(eval s a)as[x|]eqn:A;[|discriminate E]);(destruct(eval s b)as[y|]eqn:B;[|discriminate E]);pose proof(IH a x A)as IA;pose proof(IH b y B)as IB;destruct x as[[x]|?|? ?];try discriminate E;destruct y as[[y]|?|? ?];try discriminate E;cbn in E;injection E as<-;unfold ranged in IA,IB;apply flat_inside in IA,IB;set(p:=flat(range l a))in*;set(q:=flat(range l b))in*.
+destruct(N.ltb_spec(snd p+snd q)wrap);[|exact(top_all _)];rewrite(proj1 WORD_ADD_0);unfold ranged,ValWord;apply inside_of;cbn[fst snd];rewrite sum_value by lia;lia.
+destruct(N.leb_spec(snd q) (fst p));[unfold ranged,ValWord;apply inside_of;cbn[fst snd];rewrite sub_value by lia;lia|].
destruct(N.ltb_spec(snd p) (fst q));cbn[andb];[|exact(top_all _)];destruct(N.ltb_spec(snd q)wrap);[|exact(top_all _)].
unfold ranged,ValWord;apply inside_of;cbn[fst snd];rewrite alignment.w2n_sub;change(dimword 64)with wrap;rewrite N.mod_small by lia;lia.
+unfold ranged,ValWord;apply inside_of;cbn[fst snd];pose proof(and_below x y);lia.
+destruct(N.ltb_spec(snd p+snd q)wrap);[|exact(top_all _)];unfold ranged,ValWord;apply inside_of;cbn[fst snd];split;[apply N.le_0_l|].
apply or_below;lia.
- destruct op;destruct es as[|a[|b[|? ?]]];try exact(top_all v);cbn[eval extra.OPT_MMAP]in E.
destruct(eval s a)as[x|]eqn:A;[|discriminate E];destruct(eval s b)as[y|]eqn:B;[|discriminate E].
pose proof(IH a x A)as IA;pose proof(IH b y B)as IB;destruct x as[[x]|?|? ?];try discriminate E;destruct y as[[y]|?|? ?];try discriminate E.
cbn in E;injection E as<-;unfold ranged in IA,IB;apply flat_inside in IA,IB;set(p:=flat(range l a))in*;set(q:=flat(range l b))in*.
destruct(N.ltb_spec(snd p*snd q)wrap);[|exact(top_all _)];unfold ranged,ValWord;apply inside_of;cbn[fst snd];unfold word_mul;rewrite w2n_n2w.
assert(w2n x*w2n y<=snd p*snd q)by(apply N.mul_le_mono;lia);assert(fst p*fst q<=w2n x*w2n y)by(apply N.mul_le_mono;lia).
change(dimword 64)with wrap;rewrite N.mod_small by lia;lia.
- cbn[eval]in E;destruct(eval s a)as[x|]eqn:A;[|discriminate E];destruct x as[[x]|?|? ?];try discriminate E;destruct(eval s b)as[y|]eqn:B;[|discriminate E].
pose proof(IH a _ A)as IA;pose proof(IH b _ B)as IB;destruct y as[[y]|?|? ?];try discriminate E;injection E as<-;unfold ranged in IA,IB;apply flat_inside in IA,IB.
destruct(decide_cmp c _ _)as[t|]eqn:D;[rewrite(decide_sound c _ _ x y t D IA IB);destruct t|destruct(word_cmp c x y)];vm_compute;(split||left);intro;discriminate.
- destruct c;cbn[range];cbv zeta;try apply top_all;cbn[eval]in E;(destruct(eval s a)as[x|]eqn:A;[|discriminate E]);destruct x as[[x]|?|? ?];try discriminate E;(destruct(eval s b)as[y|]eqn:B;[|discriminate E]);pose proof(IH a _ A)as IA;pose proof(IH b _ B)as IB;destruct y as[[y]|?|? ?];try discriminate E;unfold ranged in IA,IB;apply flat_inside in IA,IB;set(p:=flat(range l a))in*;set(q:=flat(range l b))in*;unfold wordLang.word_sh in E;(destruct(andb(negb _)_);[discriminate E|]);injection E as<-.
+destruct(N.ltb_spec(snd q)64);cbn[andb];[|exact(top_all _)];destruct(N.ltb_spec(snd p*2^snd q)wrap);[|exact(top_all _)].
unfold ranged,ValWord;apply inside_of;cbn[fst snd];rewrite lsl_value by lia.
assert(2^fst q<=2^w2n y)by(apply N.pow_le_mono_r;lia).
assert(fst p*2^fst q<=w2n x*2^w2n y)by(apply N.mul_le_mono;lia).
assert(2^w2n y<=2^snd q)by(apply N.pow_le_mono_r;lia);pose proof(N.pow_nonzero 2(w2n y)ltac:(lia)).
assert(w2n x*2^w2n y<=snd p*2^snd q)by(apply N.mul_le_mono;lia);rewrite N.mod_small by lia;nia.
+destruct(N.eqb_spec(fst q) (snd q))as[Q|Q];unfold ranged,ValWord;apply inside_of;cbn[fst snd];rewrite w2n_lsr.
*replace(w2n y)with(fst q)by lia;split;apply N.Div0.div_le_mono;lia.
*split;[apply N.le_0_l|eapply N.le_trans;[apply N.Div0.div_le_upper_bound with(q:=w2n x)|exact(proj2 IA)];pose proof(N.pow_nonzero 2(w2n y)ltac:(lia));nia].
Qed.
Lemma knows_set(s:state 64 F)l x a v:knows s l ->ranged a v ->knows(set_var x v s) (setr x a l).
Proof.
intros K A y b u;unfold setr;cbn[rassoc set_var set_locals locals];rewrite FLOOKUP_UPDATE,rassoc_drop.
destruct(Ydr y x)as[->|D].
- intros[= <-]E;destruct(decide(x=x));congruence.
- destruct(Ydr x y)as[Q|_];[congruence|];intros B E;destruct(decide(x=y));[congruence|exact(K y b u B E)].
Qed.
Lemma knows_put(s:state 64 F)l x a w:knows s l ->FLOOKUP(locals s)x=Some(ValWord w) ->inside a(w2n w) ->knows s(setr x a l).
Proof.
intros K E A y b u;unfold setr;cbn[rassoc];rewrite rassoc_drop.
destruct(Ydr y x)as[->|D];[intros[= <-]Q;rewrite E in Q;injection Q as<-;exact A|].
destruct(Ydr x y);[congruence|exact(K y b u)].
Qed.
Lemma knows_learn(s:state 64 F)l e a w:knows s l ->eval s e=Some(ValWord w) ->inside a(w2n w) ->knows s(learn e a l).
Proof.
intros K E A;destruct e as[|[]x| | | | | | | | | | |c e k| | |];try exact K.
- exact(knows_put s l x a w K E A).
- destruct c;try exact K;destruct e as[|[]x| | | | | | | | | | | | | |];try exact K;destruct k as[k| | | | | | | | | | | | | | |];try exact K.
cbn[learn];cbv zeta;pose proof(range_sound s l K(Var Local x))as R;cbn[eval]in E,R.
destruct(FLOOKUP(locals s)x)as[v|]eqn:X;[|discriminate E];specialize(R v eq_refl);destruct v as[[y]|?|? ?];try discriminate E.
unfold ranged in R;apply flat_inside in R,A;unfold wordLang.word_sh in E;cbv beta iota delta[ValWord]in E;destruct(andb(negb _)_);[discriminate E|];injection E as<-.
refine(knows_put s l x _ y K X(inside_of _ _ _));cbn[fst snd];rewrite w2n_lsr in A;set(o:=flat(range l(Var Local x)))in*.
pose proof(N.pow_nonzero 2(w2n k)ltac:(lia))as P;pose proof(N.div_mod(w2n y) (2^w2n k)P)as D;pose proof(N.mod_lt(w2n y) (2^w2n k)P).
set(z:=2^w2n k)in*;set(d:=w2n y/z)in*.
assert(fst(flat a)*z<=d*z)by(apply N.mul_le_mono_r;lia);assert(d*z<=snd(flat a)*z)by(apply N.mul_le_mono_r;lia);rewrite(N.mul_comm z d)in D;lia.
Qed.
Lemma below_half_sound a(x:word 64):inside a(w2n x) ->w2n x<half ->inside(below_half a) (w2n x).
Proof.
unfold below_half;intros A B;unfold inside in A;destruct a as[a0 a1];cbn[fst snd]in*;cases_of;cbn[fst snd];apply inside_of;cbn[fst snd];lia.
Qed.
Lemma refine_sound(s:state 64 F)l e w:knows s l ->eval s e=Some(ValWord w) ->knows s(refine e(negb(bool_decide(w=n2w 0)))l).
Proof.
intros K E;destruct e as[| | | | | | | | | | |c a b| | | |];try exact K;cbn[refine];cbn[eval]in E.
destruct(eval s a)as[x|]eqn:A;[|discriminate E];destruct x as[[x]|?|? ?];try discriminate E;destruct(eval s b)as[y|]eqn:B;[|discriminate E].
pose proof(range_sound s l K a _ A)as IA;pose proof(range_sound s l K b _ B)as IB;destruct y as[[y]|?|? ?];try discriminate E;injection E as<-;unfold ranged in IA,IB.
pose proof IA as IA0;apply flat_inside in IA,IB.
replace(negb(bool_decide _))with(word_cmp c x y).
- pose proof(cut_sound c _ _ x y IA IB)as C;destruct(cut c _ _ _)as[p q];destruct C as[C1 C2].
destruct(andb _(andb _ _))eqn:Neg;[|exact(knows_learn s _ a p x(knows_learn s l b q y K B(inside_of q _ C2))A(inside_of p _ C1))].
apply andb_true_iff in Neg as[N1 Neg];apply andb_true_iff in Neg as[N2 N3];destruct c;try discriminate N1;destruct b as[z| | | | | | | | | | | | | | |];try discriminate N3.
cbn[eval]in B;injection B as<-;apply N.eqb_eq in N3;apply negb_true_iff in N2;cbn[word_cmp]in N2.
refine(knows_learn s l a _ x K A(below_half_sound _ x IA0 _)).
rewrite word_lt_Zs in N2;unfold Zs in N2;rewrite N3 in N2;change(INT_MIN 64)with half in N2;destruct(N.leb_spec half(w2n x))as[G|G];[|exact G].
exfalso;revert N2;change(half<=?0)with false;cbv iota;intro N2;apply Z.ltb_ge in N2;pose proof(Ykh x)as Bx;unfold wrap,half in*;change(dimword 64)with 18446744073709551616 in*;lia.
- destruct(word_cmp c x y);symmetry;[destruct(bool_decide _)eqn:Q;[apply bool_decide_spec in Q;apply(f_equal w2n)in Q;vm_compute in Q;discriminate Q|reflexivity]|rewrite(proj2(bool_decide_spec _)eq_refl);reflexivity].
Qed.
Lemma hull_get l m x c:rassoc x(hull l m)=Some c ->exists a b,rassoc x l=Some a/\rassoc x m=Some b/\c=join_rng a b.
Proof.
induction l as[|[y a]r IH];cbn[hull rassoc];[discriminate|];destruct(rassoc y m)as[b|]eqn:M;cbn[rassoc];destruct(Ydr x y)as[->|D].
- intros[= <-];exists a,b;auto.
- exact IH.
- intro H;destruct(IH H)as(? & ? &_&Q&_);congruence.
- exact IH.
Qed.
Lemma knows_left s l m:knows s l ->knows s(hull l m).
Proof. intros K x c u H E;destruct(hull_get _ _ _ _ H)as(a&b&A&_& ->);apply join_left;exact(K x a u A E). Qed.
Lemma knows_right s l m:knows s m ->knows s(hull l m).
Proof. intros K x c u H E;destruct(hull_get _ _ _ _ H)as(a&b&_&B& ->);apply join_right;exact(K x b u B E). Qed.
Lemma knows_leave(t:state 64 F)l x old:knows t l ->knows(set_locals(res_var(locals t) (x,old))t) (rdrop x l).
Proof.
intros K y a u;rewrite rassoc_drop;cbn[set_locals locals];destruct(Ydr x y)as[->|D];[discriminate|intros A E].
refine(K y a u A _);revert E;unfold res_var;destruct old;rewrite ?FLOOKUP_UPDATE,?DOMSUB_FLOOKUP_THM;destruct(decide _);try congruence.
Qed.
End States.
  Local Arguments N.add:simpl never.
Local Arguments N.max:simpl never.
Record result2:={rc:N;rn:option renv;rb:option renv;rr:option rng}.
Ltac open_rc:=try match goal with|- ?a<=rc {|rc:=?x;rn:=_;rb:=_;rr:=_|}=>change(a<=x)end.
Definition row:=(mlstring*(list rng*(N*rng)))%type.
Definition fit(a p:rng):bool:=orb(andb(fst p<=?fst(flat a)) (snd(flat a)<=?snd p)) (andb(snd p<?fst p) (andb(snd a<?fst a) (andb(fst p<=?fst a) (snd a<=?snd p)))).
Fixpoint fits(args pats:list rng):bool:=match args,pats with[] ,[]=>true|a::r,p::q=>andb(fit a p) (fits r q) |_,_=>false end.
Fixpoint row_of(T:list row)f args:option(N*rng):=match T with[]=>None| (g,(pats,out))::r=>if andb(Yd0 f g) (fits args pats)then Some out else row_of r f args end.
Fixpoint turns(c:N) (e:exp 64) (step:renv ->option result2) (fuel:nat) (l:renv):option result2:=let g:=flat(range l e)in if snd g=?0 then Some {|rc:=c;rn:=Some l;rb:=None;rr:=None|} else match step(refine e true l)with None=>None|Some b=>let out:=if 1<=?fst g then None else Some(refine e false l)in match rn b with|None=>Some {|rc:=c+rc b;rn:=join out(rb b);rb:=None;rr:=rr b|}
|Some l'=>match fuel with O=>None|Datatypes.S n=>match turns c e step n l' with None=>None|Some r=>Some {|rc:=c+rc b+rc r;rn:=join(join out(rb b)) (rn r);rb:=None;rr:=join_ret(rr b) (rr r)|} end end end end.
Definition scoped x(c:N) (o:option result2):option result2:=match o with None=>None|Some r=>Some {|rc:=c+rc r;rn:=option_map(rdrop x) (rn r);rb:=option_map(rdrop x) (rb r);rr:=rr r|} end.
Definition charged(c:N) (o:option result2):option result2:=match o with None=>None|Some r=>Some {|rc:=c+rc r;rn:=rn r;rb:=rb r;rr:=rr r|} end.
Definition kept e q(l:renv):renv:=List.filter(fun a=>framed(fst a) (While e q))l.
  Section Price.
Variable T:mlstring ->list rng ->option(N*rng).
Variable X:exp 64 ->prog 64 ->option N.
Variable fuel:nat.
Fixpoint price(p:prog 64) (l:renv) {struct p}:option result2:=let c:=YE p in match p with|panLang.Skip|Annot _ _|panLang.Store _ _|StoreByte _ _|Assign Global _ _=>Some {|rc:=c;rn:=Some l;rb:=None;rr:=None|}
|Assign Local x e=>Some {|rc:=c;rn:=Some(setr x(range l e)l);rb:=None;rr:=None|}
|Primitive x _ _=>Some {|rc:=c;rn:=Some(setr x top l);rb:=None;rr:=None|}
|Dec x _ e q=>scoped x c(price q(setr x(range l e)l)) |Seq a b=>match price a l with None=>None|Some r=>match rn r with|None=>Some {|rc:=c+rc r;rn:=None;rb:=rb r;rr:=rr r|}
|Some l'=>match price b l' with None=>None|Some q=>Some {|rc:=c+rc r+rc q;rn:=rn q;rb:=join(rb r) (rb q);rr:=join_ret(rr r) (rr q)|} end end end|If e a b=>let g:=flat(range l e)in if snd g=?0 then charged c(price b(refine e false l))else if 1<=?fst g then charged c(price a(refine e true l))else match price a(refine e true l),price b(refine e false l)with|Some r,Some q=>Some {|rc:=c+N.max(rc r) (rc q);rn:=join(rn r) (rn q);rb:=join(rb r) (rb q);rr:=join_ret(rr r) (rr q)|} |_,_=>None end|While e q=>match turns c e(price q)fuel l with Some r=>Some r|None=>match X e q with Some n=>Some {|rc:=n;rn:=Some(kept e q l);rb:=None;rr:=Some top|}|None=>None end end|panLang.Break=>Some {|rc:=c;rn:=None;rb:=Some l;rr:=None|}
|panLang.Return e=>Some {|rc:=c;rn:=None;rb:=None;rr:=Some(range l e)|}
|Raise _ _=>Some {|rc:=c;rn:=None;rb:=None;rr:=None|}
|panLang.Call kind f args=>match T f(List.map(range l)args)with None=>None|Some(n,ret)=>match kind with|None=>Some {|rc:=c+n;rn:=None;rb:=None;rr:=Some ret|}
|Some(Some(Local,x),None)=>Some {|rc:=c+n;rn:=Some(setr x ret l);rb:=None;rr:=None|}
|Some(_,None)=>Some {|rc:=c+n;rn:=Some l;rb:=None;rr:=None|}
|_=>None end end|DecCall x _ f args q=>match T f(List.map(range l)args)with None=>None|Some(n,ret)=>scoped x(c+n) (price q(setr x ret l))end|_=>None end.
  Section Sound.
Variable F:Type.
Definition row_ok f args(out:N*rng):Prop:=forall ps body sh,FLOOKUP Yi f=Some(ps,(body,sh)) ->forall(s:state 64 F)vs,mapped s ->locals s=FEMPTY|++ZIP(map fst ps,vs) ->List.map snd ps=List.map(shape_of(a:=64))vs ->List.Forall2 ranged args vs ->forall r t k,evaluate(body,s)=(r,t) ->r<>Some TimeOut ->source_work YE body s=Some k ->k<=fst out/\forall v,r=Some(panSem.Return v) ->ranged(snd out)v.
Definition rows_ok:=forall f args out,T f args=Some out ->row_ok f args out.
Definition loops_ok:=forall e q n,X e q=Some n ->@Yb9 F YE(While e q)n.
Definition meets(o:result2) (r:option(panSem.result 64)) (t:state 64 F) (k:N):Prop:=k<=rc o/\match r with|None=>exists l,rn o=Some l/\knows t l|Some panSem.Break=>exists l,rb o=Some l/\knows t l|Some(panSem.Return v)=>exists a,rr o=Some a/\ranged a v|Some panSem.Continue=>False|_=>True end.
Hypothesis Ts:rows_ok.
Hypothesis Xs:loops_ok.
Lemma join_l(s:state 64 F)o p l:o=Some l ->knows s l ->exists m,join o p=Some m/\knows s m.
Proof. intros ->K;destruct p as[m|];cbn;eexists;split;[reflexivity|apply knows_left;exact K|reflexivity|exact K]. Qed.
Lemma join_r(s:state 64 F)o p l:p=Some l ->knows s l ->exists m,join o p=Some m/\knows s m.
Proof. intros ->K;destruct o as[m|];cbn;eexists;split;[reflexivity|apply knows_right;exact K|reflexivity|exact K]. Qed.
Lemma ret_l o p a v:o=Some a ->ranged a v ->exists b,join_ret o p=Some b/\ranged b v.
Proof. intros ->K;destruct p as[m|];cbn;eexists;split;[reflexivity|apply join_left;exact K|reflexivity|exact K]. Qed.
Lemma ret_r o p a v:p=Some a ->ranged a v ->exists b,join_ret o p=Some b/\ranged b v.
Proof. intros ->K;destruct o as[m|];cbn;eexists;split;[reflexivity|apply join_right;exact K|reflexivity|exact K]. Qed.
Lemma filter_get(P:mlstring ->bool)l x:rassoc x(List.filter(fun a=>P(fst a))l)=if P x then rassoc x l else None.
Proof.
induction l as[|[y b]r IH];cbn[List.filter rassoc fst];[destruct(P x);reflexivity|].
destruct(P y)eqn:Q;cbn[rassoc];destruct(Ydr x y)as[->|D];rewrite ?Q;try reflexivity;try exact IH.
rewrite IH,Q;reflexivity.
Qed.
Lemma paid_eq n j k:YiK n(Some j)=Some k ->k=n+j.
Proof. intro H;change(Some(n+j)=Some k)in H;congruence. Qed.
Ltac pay W:=match type of W with _=Some ?k=>apply paid_eq in W;subst k end.
Lemma while_not_break e q:forall(s t:state 64 F),evaluate(While e q,s)<>(Some panSem.Break,t).
Proof.
intro s;remember(clock s)as n eqn:C;revert s C;induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros s C t E;subst n.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(eval s e)as[[[w]|?|? ?]|];try discriminate E;destruct(negb _);[|discriminate E].
destruct(clock s=?0)eqn:Z;[discriminate E|apply N.eqb_neq in Z].
destruct(evaluate(q,dec_clock s))as[[o|]u]eqn:B;[destruct o|];try discriminate E;pose proof(evaluate_clock _ _ _ _ B)as Le;cbn[clock dec_clock set_clock]in Le;exact(IH(clock u)ltac:(lia)u eq_refl t E).
Qed.
Lemma knows_kept(s t:state 64 F)e q l:knows s l ->(forall x,framed x(While e q)=true ->FLOOKUP(locals t)x=FLOOKUP(locals s)x) ->knows t(kept e q l).
Proof.
intros K Same x a u A E;unfold kept in A;rewrite(filter_get(fun x=>framed x(While e q)))in A.
destruct(framed x(While e q))eqn:Fr;[rewrite(Same x Fr)in E;exact(K x a u A E)|discriminate A].
Qed.
Lemma meets_scope x c o r(t:state 64 F)old j k p:meets o r t j ->k<=c+j ->scoped x c(Some o)=Some p ->meets p r(set_locals(res_var(locals t) (x,old))t)k.
Proof.
intros[Le Out]Lk Sc;cbn[scoped]in Sc;injection Sc as<-;split;cbn[rc rn rb rr];[lia|].
destruct r as[[]|];try exact Out;destruct Out as(l&E&K);rewrite E;eexists;split;[reflexivity|apply knows_leave;exact K|reflexivity|apply knows_leave;exact K].
Qed.
Lemma ranges_args(s:state 64 F)l es:knows s l ->forall vs,extra.OPT_MMAP(eval s)es=Some vs ->List.Forall2 ranged(List.map(range l)es)vs.
Proof.
intro K;induction es as[|e r IH];intros vs E;cbn[extra.OPT_MMAP]in E.
- injection E as<-;constructor.
- destruct(eval s e)as[v|]eqn:V;[|discriminate E];destruct(extra.OPT_MMAP(eval s)r)as[w|];[|discriminate E];injection E as<-.
constructor;[exact(range_sound s l K e v V)|exact(IH w eq_refl)].
Qed.
Lemma row_paid f args n ret es vs body ls sh(s:state 64 F)l r t k:T f(List.map(range l)es)=Some(n,ret) ->mapped s ->knows s l ->args=es ->extra.OPT_MMAP(eval s)es=Some vs ->lookup_code Yi f vs=Some(body,(ls,sh)) ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->r<>Some TimeOut ->source_work YE body(set_locals ls(dec_clock s))=Some k ->k<=n/\forall v,r=Some(panSem.Return v) ->ranged ret v.
Proof.
intros R M K _ V L Run Nt W;pose proof(ranges_args s l es K vs V)as A.
unfold lookup_code in L;destruct(FLOOKUP Yi f)as[[ps[b sh']]|]eqn:D;[|discriminate L].
destruct(andb _ _)eqn:C;[|discriminate L];injection L as<- <- <-;apply andb_true_iff in C as[_ Sh];apply bool_decide_spec in Sh.
refine(Ts f _(n,ret)R ps b sh' D(set_locals _(dec_clock s))vs M eq_refl _ A r t k Run Nt W).
clear -Sh;revert vs Sh;induction ps as[|p ps IH];intros vs Sh;inversion Sh;subst;[reflexivity|cbn[map];f_equal;[assumption|apply IH;assumption]].
Qed.
Definition turn_once c e(step next:renv ->option result2) (l:renv):option result2:=let g:=flat(range l e)in if snd g=?0 then Some {|rc:=c;rn:=Some l;rb:=None;rr:=None|} else match step(refine e true l)with None=>None|Some b=>let out:=if 1<=?fst g then None else Some(refine e false l)in match rn b with|None=>Some {|rc:=c+rc b;rn:=join out(rb b);rb:=None;rr:=rr b|}
|Some l'=>match next l' with None=>None|Some r=>Some {|rc:=c+rc b+rc r;rn:=join(join out(rb b)) (rn r);rb:=None;rr:=join_ret(rr b) (rr r)|} end end end.
Lemma turns_once c e step n l:turns c e step n l=turn_once c e step(match n with O=>fun _=>None|Datatypes.S m=>turns c e step m end)l.
Proof. destruct n;reflexivity. Qed.
Definition sound_for p(g:renv ->option result2):=forall(s:state 64 F)l o,mapped s ->knows s l ->g l=Some o ->forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YE p s=Some k ->meets o r t k.
Lemma once_sound e q step next:sound_for q step ->sound_for(While e q)next ->sound_for(While e q) (turn_once(YE(While e q))e step next).
Proof.
intros Step Next s l o M K Q r t k E Nt W;unfold turn_once in Q;set(c:=YE(While e q))in*.
rewrite YaS in W;cbn[work_layer]in W;unfold Yan in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E;fold c in W.
pose proof(range_sound s l K e)as Rg.
assert(Stop:c<=rc o).
{ destruct(snd(flat(range l e))=?0);[injection Q as<-;cbn;lia|];destruct(step _)as[b|];[|discriminate Q];destruct(rn b);[|injection Q as<-;cbn;lia].
destruct(next _);[injection Q as<-;cbn;lia|discriminate Q]. }
destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Stop|exact I]];specialize(Rg v eq_refl).
destruct v as[[w]|vs|nm fs];try(injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Stop|exact I]);unfold ranged in Rg;apply flat_inside in Rg.
pose proof(refine_sound s l e w K V)as Kr;destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb andb]in E,W,Kr.
{ apply bool_decide_spec in Z;subst w;change(w2n(n2w 0:word 64))with 0 in Rg;injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Stop|].
destruct(N.eqb_spec(snd(flat(range l e)))0);[injection Q as<-;exists l;auto|];destruct(step _)as[b|];[|discriminate Q].
destruct(N.leb_spec 1(fst(flat(range l e))));[lia|];destruct(join_l s _(rb b)_ eq_refl Kr)as(m&E1&K1).
destruct(rn b);[destruct(next _)as[p|];[|discriminate Q]|];injection Q as<-;cbn[rn];[destruct(join_l s _(rn p)_ E1 K1)as(m2&E2&K2);exact(ex_intro _ m2(conj E2 K2))|exact(ex_intro _ m(conj E1 K1))]. }
assert(W1:1<=w2n w)by(destruct(N.eq_dec(w2n w)0)as[Q0|];[apply w2n_eq_0 in Q0;rewrite Q0,(proj2(bool_decide_spec _)eq_refl)in Z;discriminate Z|lia]).
destruct(clock s=?0)eqn:C;[injection E as<- <-;contradiction|];cbn[negb andb]in W.
destruct(N.eqb_spec(snd(flat(range l e)))0)as[Z0|_];[lia|];destruct(step _)as[b|]eqn:Sb;[|discriminate Q].
destruct(evaluate(q,dec_clock s))as[ob u]eqn:B;rewrite<-YaS in W;destruct(YaC YE q(dec_clock s))as[j J];rewrite J in W.
assert(No:ob<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
pose proof(Step(dec_clock s)_ b M Kr Sb ob u j B No J)as[Lb Out];pose proof(YI _ _ _ _ B(M:mapped(dec_clock s)))as Mu.
destruct(YaC YE(While e q)u)as[h Hh].
set(out:=if 1<=?fst(flat(range l e))then None else Some(refine e false l))in*.
assert(Bd:c+j<=rc o)by(destruct(rn b);[destruct(next _);[|discriminate Q]|];injection Q as<-;cbn;lia).
destruct ob as[ob|];[destruct ob|];cbn[Yku]in W;cbn beta iota in Out;try contradiction;try solve[injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Bd|exact I]].
- injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Bd|].
destruct Out as(m&Em&Km);destruct(join_r u out _ m Em Km)as(m1&E1&K1).
destruct(rn b);[destruct(next _)as[p|];[|discriminate Q]|];injection Q as<-;cbn[rn];[destruct(join_l u _(rn p)_ E1 K1)as(m2&E2&K2);exact(ex_intro _ m2(conj E2 K2))|exact(ex_intro _ m1(conj E1 K1))].
- injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Bd|].
destruct Out as(a&Ea&Ra);destruct(rn b);[destruct(next _)as[p|];[|discriminate Q]|];injection Q as<-;cbn[rr];[exact(ret_l _(rr p)a _ Ea Ra)|exact(ex_intro _ a(conj Ea Ra))].
- rewrite Hh in W;pay W;destruct Out as(l' &E' &K');rewrite E' in Q;destruct(next l')as[p|]eqn:Np;[|discriminate Q].
pose proof(Next u l' p Mu K' Np r t h E Nt Hh)as[Lh Oh];injection Q as<-;split;[open_rc;lia|cbn[rn rb rr]].
destruct r as[[]|];try exact Oh.
+destruct Oh as(m&Em&Km).
exfalso;exact(while_not_break _ _ _ _ E).
+destruct Oh as(a&Ea&Ra);exact(ret_r(rr b)_ a _ Ea Ra).
+destruct Oh as(m&Em&Km);exact(join_r t _ _ m Em Km).
Qed.
Lemma turns_sound e q step n:sound_for q step ->sound_for(While e q) (turns(YE(While e q))e step n).
Proof.
intro Step;induction n as[|n IH];intros s l o M K Q;rewrite turns_once in Q;[refine(once_sound e q step(fun _=>None)Step _ s l o M K Q);intros ? ? ? ? ? H;discriminate H|exact(once_sound e q step _ Step IH s l o M K Q)].
Qed.
Ltac done_with t:=split;[open_rc;lia|t].
Theorem price_sound:forall p,sound_for p(price p).
Proof.
fix IH 1;intros p s l o M K Q r t k E Nt W;destruct p as[|x sh e p|vk x e|x op es|d e|d e|d e|p q|e p q|e p| | |kind f args|x sh f args p|f e1 e2 e3 e4|x e|e|op vk x e|op d e| |n1 n2];cbn[price]in Q;cbv zeta in Q;try discriminate Q.
9:{ destruct(turns _ _ _ _ _)as[o'|]eqn:Tq;[injection Q as ->;exact(turns_sound e p(price p)fuel(IH p)s l o M K Tq r t k E Nt W)|].
destruct(X e p)as[n|]eqn:Xq;[|discriminate Q].
injection Q as<-;split;[exact(Xs e p n Xq s r t k M E Nt W)|].
destruct r as[[]|];try exact I;[destruct(while_not_break _ _ _ _ E)|destruct(QO8.YaIR _ _ _ _ E)|exists top;split;[reflexivity|apply top_all]|].
eexists;split;[reflexivity|];refine(knows_kept s t e p l K _);intros x Fr;exact(Ybf x(While e p)Fr s t None E Logic.I). }
all:rewrite YaS in W;rewrite evaluate_eqn in E;cbn[work_layer]in W;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection Q as<-;injection E as<- <-;pay W;done_with ltac:(exists l;auto).
- destruct(price p _)as[p0|]eqn:P;[|discriminate Q];assert(Lo:rc o=YE(Dec x sh e p)+rc p0)by(injection Q as<-;reflexivity).
destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;pay W;done_with ltac:(exact I)].
destruct(bool_decide _)eqn:Sh;[|injection E as<- <-;pay W;done_with ltac:(exact I)].
rewrite<-YaS in W;change(set_locals(locals s|+ (x,v))s)with(set_var x v s)in W,E.
destruct(YaC YE p(set_var x v s))as[j J];rewrite J in W;pay W.
destruct(evaluate(p,set_var x v s))as[ob u]eqn:B;injection E as<- <-.
refine(meets_scope x _ p0 ob u _ j _ o _ _ Q);[|apply N.le_refl].
exact(IH p(set_var x v s)_ p0 M(knows_set s l x _ v K(range_sound s l K e v V))P ob u j B Nt J).
- destruct vk;injection Q as<-;(destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;pay W;done_with ltac:(exact I)]); (destruct(is_valid_value _ _ _ _);[|injection E as<- <-;pay W;done_with ltac:(exact I)]);injection E as<- <-;pay W;cbn[set_kvar].
+done_with ltac:(idtac);eexists;split;[reflexivity|exact(knows_set s l x _ v K(range_sound s l K e v V))].
+done_with ltac:(exists l;split;[reflexivity|exact K]).
- injection Q as<-;destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as<- <-;pay W;done_with ltac:(exact I)].
destruct(pan_primop op vs)as[v|];[|injection E as<- <-;pay W;done_with ltac:(exact I)].
destruct(is_valid_value _ _ _ _);injection E as<- <-;pay W;[|done_with ltac:(exact I)].
done_with ltac:(idtac);eexists;split;[reflexivity|exact(knows_set s l x top v K(top_all v))].
- injection Q as<-;assert(k=YE(panLang.Store d e))as ->by(pay W;lia).
destruct(eval s d)as[[[c]|?|? ?]|];try(injection E as<- <-;done_with ltac:(exact I)).
destruct(eval s e)as[v|];[|injection E as<- <-;done_with ltac:(exact I)].
destruct(mem_stores _ _ _ _);injection E as<- <-;done_with ltac:(first[exact I|exists l;split;[reflexivity|exact K]]).
- injection Q as<-;assert(k=YE(StoreByte d e))as ->by(pay W;lia).
destruct(eval s d)as[[[c]|?|? ?]|];try(injection E as<- <-;done_with ltac:(exact I)).
destruct(eval s e)as[[[v]|?|? ?]|];try(injection E as<- <-;done_with ltac:(exact I)).
destruct(mem_store_byte _ _ _ _ _);injection E as<- <-;done_with ltac:(first[exact I|exists l;split;[reflexivity|exact K]]).
- destruct(price p l)as[a|]eqn:Pa;[|discriminate Q].
destruct(evaluate(p,s))as[ob u]eqn:A;destruct(YaC YE p s)as[j J].
assert(No:ob<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
pose proof(IH p s l a M K Pa ob u j A No J)as[La Out].
assert(Lo:YE(Seq p q)+rc a<=rc o)by(destruct(rn a);[destruct(price q _);[|discriminate Q]|];injection Q as<-;open_rc;lia).
destruct ob as[ob|].
+cbn beta iota in W;rewrite<-?YaS,J in W;injection E as<- <-;pay W;split;[lia|].
destruct ob;try exact Out;destruct Out as(m&Em&Km); (destruct(rn a);[destruct(price q _)as[b|];[|discriminate Q]|];injection Q as<-;cbn[rb rr]; [first[exact(join_l u _(rb b)m Em Km)|exact(ret_l _(rr b)m _ Em Km)]|exact(ex_intro _ m(conj Em Km))]).
+cbn beta iota in W;rewrite<-?YaS,J in W;destruct(YaC YE q u)as[h Hh];rewrite Hh in W;pay W.
destruct Out as(l' &El&Kl);rewrite El in Q;destruct(price q l')as[b|]eqn:Pb;[|discriminate Q].
pose proof(IH q u l' b(YI _ _ _ _ A M)Kl Pb r t h E Nt Hh)as[Lb Out];injection Q as<-;split;[open_rc;lia|cbn[rn rb rr]].
destruct r as[[]|];try exact Out;destruct Out as(m&Em&Km);[exact(join_r t(rb a)_ m Em Km)|exact(ret_r(rr a)_ m _ Em Km)].
- assert(Stop:YE(If e p q)<=rc o).
{ destruct(snd(flat(range l e))=?0);[destruct(price q _);[injection Q as<-;cbn;lia|discriminate Q]|].
destruct(1<=?fst(flat(range l e)));[destruct(price p _);[injection Q as<-;cbn;lia|discriminate Q]|].
destruct(price p _);[|discriminate Q];destruct(price q _);[injection Q as<-;cbn;lia|discriminate Q]. }
pose proof(range_sound s l K e)as Rg.
destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Stop|exact I]];specialize(Rg v eq_refl).
destruct v as[[w]|vs|nm fs];try(injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Stop|exact I]);unfold ranged in Rg;apply flat_inside in Rg.
pose proof(refine_sound s l e w K V)as Kr;destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E,W,Kr;rewrite<-YaS in W.
+apply bool_decide_spec in Z;subst w;change(w2n(n2w 0:word 64))with 0 in Rg.
destruct(YaC YE q s)as[j J];rewrite J in W;pay W;pose proof(IH q s(refine e false l))as G.
destruct(N.eqb_spec(snd(flat(range l e)))0).
{ destruct(price q _)as[b|]eqn:Pb;[|discriminate Q];destruct(G b M Kr eq_refl r t j E Nt J)as[Lb Out];injection Q as<-;split;[open_rc;lia|exact Out]. }
destruct(N.leb_spec 1(fst(flat(range l e))));[lia|].
destruct(price p _)as[a|];[|discriminate Q];destruct(price q _)as[b|]eqn:Pb;[|discriminate Q].
destruct(G b M Kr eq_refl r t j E Nt J)as[Lb Out];injection Q as<-;split;[open_rc;lia|cbn[rn rb rr]].
destruct r as[[]|];try exact Out;destruct Out as(m&Em&Km);[exact(join_r t(rb a)_ m Em Km)|exact(ret_r(rr a)_ m _ Em Km)|exact(join_r t(rn a)_ m Em Km)].
+assert(W1:1<=w2n w)by(destruct(N.eq_dec(w2n w)0)as[Q0|];[apply w2n_eq_0 in Q0;rewrite Q0,(proj2(bool_decide_spec _)eq_refl)in Z;discriminate Z|lia]).
destruct(YaC YE p s)as[j J];rewrite J in W;pay W;pose proof(IH p s(refine e true l))as G.
destruct(N.eqb_spec(snd(flat(range l e)))0);[lia|].
destruct(1<=?fst(flat(range l e))).
{ destruct(price p _)as[b|]eqn:Pb;[|discriminate Q];destruct(G b M Kr eq_refl r t j E Nt J)as[Lb Out];injection Q as<-;split;[open_rc;lia|exact Out]. }
destruct(price p _)as[a|]eqn:Pa;[|discriminate Q];destruct(price q _)as[b|];[|discriminate Q].
destruct(G a M Kr eq_refl r t j E Nt J)as[Lb Out];injection Q as<-;split;[open_rc;lia|cbn[rn rb rr]].
destruct r as[[]|];try exact Out;destruct Out as(m&Em&Km);[exact(join_l t _(rb b)m Em Km)|exact(ret_l _(rr b)m _ Em Km)|exact(join_l t _(rn b)m Em Km)].
- injection Q as<-;injection E as<- <-;pay W;done_with ltac:(exists l;auto).
- unfold YgT in W;destruct(T f _)as[[n ret]|]eqn:Rw;[|discriminate Q].
assert(Hx:YE(panLang.Call kind f args)+n<=rc o)by(destruct kind as[[[[[]x]|] [h|]]|];try discriminate Q;injection Q as<-;open_rc;lia).
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;pay W;split;[lia|exact I]].
rewrite(proj1 M)in E,W;destruct(lookup_code Yi f vs)as[[body[ls sh]]|]eqn:L;[|injection E as<- <-;pay W;split;[lia|exact I]].
destruct(clock s=?0)eqn:C;[injection E as<- <-;contradiction|].
rewrite ?fix_clock_evaluate in E;destruct(evaluate(body,set_locals ls(dec_clock s)))as[ob u]eqn:B.
assert(No:ob<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaC YE body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(row_paid f args n ret args vs body ls sh s l ob u j Rw M K eq_refl Args L B No J)as[Ln Out].
destruct ob as[ob|];[destruct ob|];cbn beta iota in W;try solve[injection E as<- <-;pay W;split;[lia|exact I]].
2:{ destruct kind as[[[[[]x]|] [h|]]|];try discriminate Q;injection E as<- <-;pay W;split;try lia;exact I. }
destruct(negb _);[injection E as<- <-;pay W;split;[lia|exact I]|].
specialize(Out _ eq_refl).
destruct kind as[[[[[]x]|] [h|]]|];try discriminate Q;injection Q as<-;try(destruct(is_valid_value _ _ _ _);[|injection E as<- <-;pay W;split;[lia|exact I]]);injection E as<- <-;pay W;(split;[lia|cbn[rn rr]]); (eexists;split;[reflexivity|]);first[exact Out|exact K|exact(knows_set(set_locals(locals s)u)l x ret _ K Out)].
- unfold YgT in W;destruct(T f _)as[[n ret]|]eqn:Rw;[|discriminate Q].
destruct(price p _)as[p0|]eqn:P;[|discriminate Q];assert(Lo:rc o=YE(DecCall x sh f args p)+n+rc p0)by(injection Q as<-;reflexivity).
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;pay W;split;[lia|exact I]].
rewrite(proj1 M)in E,W;destruct(lookup_code Yi f vs)as[[body[ls ret']]|]eqn:L;[|injection E as<- <-;pay W;split;[lia|exact I]].
destruct(clock s=?0)eqn:C;[injection E as<- <-;contradiction|].
rewrite ?fix_clock_evaluate in E;destruct(evaluate(body,set_locals ls(dec_clock s)))as[ob u]eqn:B.
assert(No:ob<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaC YE body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(row_paid f args n ret args vs body ls ret' s l ob u j Rw M K eq_refl Args L B No J)as[Ln Out].
destruct ob as[ob|];[destruct ob|];cbn beta iota in W;try solve[injection E as<- <-;pay W;split;[lia|exact I]].
specialize(Out _ eq_refl).
destruct(bool_decide(shape_of v=sh));cbn[andb]in E,W;[|injection E as<- <-;pay W;split;[lia|exact I]].
destruct(bool_decide(shape_of v=ret'));[|injection E as<- <-;pay W;split;[lia|exact I]].
cbn beta iota in E,W.
destruct(YaC YE p(set_var x v(set_locals(locals s)u)))as[h Hh];rewrite Hh in W;pay W.
change(set_locals(locals(set_locals(locals s)u) |+ (x,v)) (set_locals(locals s)u))with(set_var x v(set_locals(locals s)u))in E.
destruct(evaluate(p,_))as[z y]eqn:Ev;injection E as<- <-.
refine(meets_scope x _ p0 z y _ h _ o _ _ Q);[|lia].
exact(IH p(set_var x v(set_locals(locals s)u))_ p0(YI _ _ _ _ B M) (knows_set(set_locals(locals s)u)l x ret v K Out)P z y h Ev Nt Hh).
- injection Q as<-;pay W;destruct(FLOOKUP _ _);[destruct(eval s e);[destruct(andb _ _)|]|];injection E as<- <-;done_with ltac:(exact I).
- injection Q as<-;pay W;destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;done_with ltac:(exact I)].
destruct(_<=? _)%N;injection E as<- <-;[|done_with ltac:(exact I)].
done_with ltac:(idtac);eexists;split;[reflexivity|exact(range_sound s l K e v V)].
- injection Q as<-;injection E as<- <-;pay W;done_with ltac:(exists l;auto).
Qed.
End Sound.
End Price.
  Definition known(m:YoJ) (T:list row)f args:option(N*rng):=match row_of T f args with Some r=>Some r|None=>match YaN m f with Some n=>Some(n,top)|None=>None end end.
Definition loop_price(m:YoJ)e q:=Ydp(YaN m) (While e q).
Definition body_price m T n p l:=price(known m T) (loop_price m)n p l.
  Fixpoint distinct(l:list mlstring):bool:=match l with[]=>true|x::r=>andb(negb(List.existsb(Yd0 x)r)) (distinct r)end.
  Definition sink T n(m:YoJ)f:YoJ:=match FLOOKUP Yi f with None=>m|Some(ps,(p,_))=>match body_price m T n p[]with None=>m|Some o=>match YaN m f with Some old=>if rc o<?old then m|+ (f,rc o)else m|None=>m|+ (f,rc o)end end end.
Section Tables.
Variable F:Type.
Definition row_fine(a:row):=row_ok F(fst a) (fst(snd a)) (snd(snd a)).
Lemma fit_sound a p(c:word 64):fit a p=true ->inside a(w2n c) ->inside p(w2n c).
Proof.
unfold fit;intros H A;apply orb_true_iff in H as[H|H].
- apply andb_true_iff in H as[H0 H1];apply N.leb_le in H0,H1;pose proof(flat_inside a c A);apply inside_of;lia.
- apply andb_true_iff in H as[H0 H];apply andb_true_iff in H as[H1 H];apply andb_true_iff in H as[H2 H3];apply N.ltb_lt in H0,H1;apply N.leb_le in H2,H3.
unfold inside in*;destruct(N.leb_spec(fst a) (snd a)),(N.leb_spec(fst p) (snd p));lia.
Qed.
Lemma fits_sound args pats vs:fits args pats=true ->List.Forall2 ranged args vs ->List.Forall2 ranged pats vs.
Proof.
revert args vs;induction pats as[|p q IH];intros[|a r]vs H V;cbn[fits]in H;try discriminate H;[exact V|].
apply andb_true_iff in H as[H H2];inversion V as[|? v ? w V0 Vr];subst.
constructor;[|exact(IH r w H2 Vr)];unfold ranged in*;destruct v as[[c]|?|? ?];try exact I;exact(fit_sound a p c H V0).
Qed.
Lemma known_ok m T:@Yds F(YaN m) ->List.Forall row_fine T ->rows_ok(known m T)F.
Proof.
intros Env All f args out H;unfold known in H;destruct(row_of T f args)as[r0|]eqn:Q.
- injection H as ->;induction All as[|[g[pats o]]T' Hd _ IH];cbn[row_of]in Q;[discriminate Q|].
destruct(Ydr f g)as[->|D];cbn[andb]in Q;[|exact(IH Q)].
destruct(fits args pats)eqn:Ft;[|exact(IH Q)];injection Q as ->.
intros ps body sh L s vs M Loc Sh V;exact(Hd ps body sh L s vs M Loc Sh(fits_sound _ _ _ Ft V)).
- destruct(YaN m f)as[n|]eqn:P;[|discriminate H];injection H as<-.
intros ps body sh L s vs M Loc Sh V r t k E Nt W;split;[exact(Env f ps body sh n L P s r t k M E Nt W)|intros v _;apply top_all].
Qed.
Lemma loop_ok m:@Yds F(YaN m) ->loops_ok(loop_price m)F.
Proof. intros Env e q n Q;exact(Yeg _ Env _ _ Q). Qed.
Lemma knows_none(s:state 64 F):knows s[].
Proof. intros x a u H;discriminate H. Qed.
Lemma updates_other(ps:list mlstring) (vs:list(panSem.v 64))x:List.existsb(Yd0 x)ps=false ->forall m:fmap mlstring(panSem.v 64),FLOOKUP(m|++ZIP(ps,vs))x=FLOOKUP m x.
Proof.
revert vs;induction ps as[|p ps IH];intros vs D m;[destruct vs;reflexivity|];destruct vs as[|v vs];[reflexivity|].
cbn[List.existsb]in D;apply orb_false_iff in D as[D0 D];cbn[ZIP];rewrite(proj2(FUPDATE_LIST_THM _)),(IH vs D),FLOOKUP_UPDATE.
destruct(Ydr x p);[discriminate D0|destruct(decide _);congruence].
Qed.
Lemma knows_args ps args vs(s:state 64 F):distinct ps=true ->List.Forall2 ranged args vs ->List.length ps=List.length args ->locals s=FEMPTY|++ZIP(ps,vs) ->knows s(List.combine ps args).
Proof.
intros Di V Le Loc x a u A E;rewrite Loc in E;revert E;generalize(FEMPTY:fmap mlstring(panSem.v 64)).
clear Loc;revert args vs Di V Le A;induction ps as[|p ps IH];intros args vs Di V Le A m E;[discriminate A|].
destruct args as[|b args];[discriminate Le|];inversion V as[|? v ? w V0 Vr];subst;cbn[List.combine rassoc distinct]in A,Di;apply andb_true_iff in Di as[Dp Di].
cbn[ZIP]in E;rewrite(proj2(FUPDATE_LIST_THM _))in E;destruct(Ydr x p)as[->|D].
- injection A as<-;apply negb_true_iff in Dp;rewrite(updates_other ps w p Dp),FLOOKUP_UPDATE in E;destruct(decide(p=p));[injection E as<-;exact V0|congruence].
- injection Le as Le;exact(IH args w Di Vr Le A _ E).
Qed.
Lemma sink_sound T n m f:@Yds F(YaN m) ->List.Forall row_fine T ->@Yds F(YaN(sink T n m f)).
Proof.
intros Env All;unfold sink;destruct(FLOOKUP Yi f)as[[ps[p sh]]|]eqn:D;[|exact Env].
destruct(body_price _ _ _ _ _)as[o|]eqn:B;[|exact Env].
assert(P:@Yds F(YaN(m|+ (f,rc o)))).
{ refine(YlM m f ps p sh _ Env D _);intros s r t k M E Nt W.
exact(proj1(price_sound _ _ n F(known_ok m T Env All) (loop_ok m Env)p s[]o M(knows_none s)B r t k E Nt W)). }
destruct(YaN m f)as[old|];[destruct(_<?_);[exact P|exact Env]|exact P].
Qed.
End Tables.
End QdpE.
Module QdpF.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe9 Qaz QbZ Qap QbR QT QN Qbt QdY QhR Qs5.
Import QdJG Qs5 QdIj QbQ Qbf Qpn QdpE QdJH.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
    Definition op_num(f:asm.binop):N:=match f with asm.Add=>1|asm.Sub=>2|asm.And=>3|asm.Or=>4|_=>0 end.
Definition cmp_num(f:asm.cmp):N:=match f with asm.Equal=>1|asm.Lower=>2|_=>0 end.
Definition shift_num(f:ast.shift):N:=match f with ast.Lsl=>1|ast.Lsr=>2|_=>0 end.
Definition same_num(a b:N):bool:=andb(negb(a=?0)) (a=?b).
Definition two(l:list(exp 64)):option(exp 64*exp 64):=match l with p::r=>match r with q::t=>match t with[]=>Some(p,q)|_=>None end|_=>None end|_=>None end.
Fixpoint exp_same(a b:exp 64):bool:=match a with|panLang.Const c=>match b with panLang.Const d=>w2n c=?w2n d|_=>false end|Var Local x=>match b with Var Local y=>Yd0 x y|_=>false end|Op f l=>match b with Op g m=>andb(same_num(op_num f) (op_num g)) (match two m with Some(r,s)=>match l with p::t=>match t with q::t'=>match t' with[]=>andb(exp_same p r) (exp_same q s)|_=>false end|_=>false end|_=>false end|None=>false end)|_=>false end|Panop f l=>match b with Panop g m=>match two m with Some(r,s)=>match l with p::t=>match t with q::t'=>match t' with[]=>andb(exp_same p r) (exp_same q s)|_=>false end|_=>false end|_=>false end|None=>false end|_=>false end|Cmp f p q=>match b with Cmp g r s=>andb(same_num(cmp_num f) (cmp_num g)) (andb(exp_same p r) (exp_same q s))|_=>false end|panLang.Shift f p q=>match b with panLang.Shift g r s=>andb(same_num(shift_num f) (shift_num g)) (andb(exp_same p r) (exp_same q s))|_=>false end|_=>false end.
Fixpoint prog_same(a b:prog 64):bool:=match a with|panLang.Skip=>match b with panLang.Skip=>true|_=>false end|Assign Local x e=>match b with Assign Local y f=>andb(Yd0 x y) (exp_same e f)|_=>false end|Seq p q=>match b with Seq r s=>andb(prog_same p r) (prog_same q s)|_=>false end|If e p q=>match b with If f r s=>andb(exp_same e f) (andb(prog_same p r) (prog_same q s))|_=>false end|_=>false end.
Lemma same_num_eq a b:same_num a b=true ->a=b/\a<>0.
Proof. unfold same_num;intro H;apply andb_true_iff in H as[H0 H];apply N.eqb_eq in H;apply negb_true_iff,N.eqb_neq in H0;split;assumption. Qed.
Lemma two_eq l r s:two l=Some(r,s) ->l=[r;s].
Proof. destruct l as[|p[|q[|? ?]]];cbn;intro H;try discriminate H;injection H as<- <-;reflexivity. Qed.
Lemma exp_same_eq:forall a b,exp_same a b=true ->a=b.
Proof.
fix IH 1;intros a b H;destruct a as[c|k x|es|i e|n fs|n e|sh e|e|e|f es|f es|f p q|f p q| | |];cbn[exp_same]in H;try discriminate H.
- destruct b as[d| | | | | | | | | | | | | | |];try discriminate H;apply N.eqb_eq in H;f_equal;apply word_eq_w2n;exact H.
- destruct k;[|discriminate H];destruct b as[|[]y| | | | | | | | | | | | | |];try discriminate H;destruct(Ydr x y);[congruence|discriminate H].
- destruct b as[| | | | | | | | |g m| | | | | |];try discriminate H;apply andb_true_iff in H as[H0 H];apply same_num_eq in H0 as[H0 Z].
destruct(two m)as[[r s]|]eqn:M;[|discriminate H];apply two_eq in M;subst m;destruct es as[|p[|q[|? ?]]];try discriminate H.
apply andb_true_iff in H as[H1 H2];rewrite(IH p r H1),(IH q s H2);f_equal;destruct f,g;cbn in H0,Z;congruence.
- destruct b as[| | | | | | | | | |g m| | | | |];try discriminate H.
destruct(two m)as[[r s]|]eqn:M;[|discriminate H];apply two_eq in M;subst m;destruct es as[|p[|q[|? ?]]];try discriminate H.
apply andb_true_iff in H as[H1 H2];rewrite(IH p r H1),(IH q s H2);destruct f,g;reflexivity.
- destruct b as[| | | | | | | | | | |g r s| | | |];try discriminate H;apply andb_true_iff in H as[H0 H];apply same_num_eq in H0 as[H0 Z];apply andb_true_iff in H as[H1 H2].
rewrite(IH p r H1),(IH q s H2);f_equal;destruct f,g;cbn in H0,Z;congruence.
- destruct b as[| | | | | | | | | | | |g r s| | |];try discriminate H;apply andb_true_iff in H as[H0 H];apply same_num_eq in H0 as[H0 Z];apply andb_true_iff in H as[H1 H2].
rewrite(IH p r H1),(IH q s H2);f_equal;destruct f,g;cbn in H0,Z;congruence.
Qed.
Lemma prog_same_eq:forall a b,prog_same a b=true ->a=b.
Proof.
fix IH 1;intros a b H;destruct a;cbn[prog_same]in H;try discriminate H;try(match goal with k:varkind|- _=>destruct k end;try discriminate H);destruct b;try discriminate H;try reflexivity;try(match goal with k:varkind|- _=>destruct k end;try discriminate H).
all:repeat match goal with H:andb _ _=true|- _=>apply andb_true_iff in H as[? ?]end;repeat match goal with H:exp_same _ _=true|- _=>apply exp_same_eq in H;subst|H:prog_same _ _=true|- _=>apply IH in H;subst|H:Yd0 ?x ?y=true|- _=>destruct(Ydr x y);[subst|discriminate H]end;reflexivity.
Qed.
Definition text:=((exp 64*prog 64)*N)%type.
Fixpoint text_price(L:list text)e q:option N:=match L with[]=>None|((f,r),n)::t=>if andb(exp_same f e) (prog_same r q)then Some n else text_price t e q end.
Definition any_loop L m e q:=match text_price L e q with Some n=>Some n|None=>loop_price m e q end.
  Inductive step:=Sink(n:nat) (f:string)|Row(n:nat) (f:string) (args:list rng).
Definition state2:=(YoJ*list row)%type.
Definition plan_price(L:list text) (a:state2)n p l:=price(known(fst a) (snd a)) (any_loop L(fst a))n p l.
Definition take(L:list text) (a:state2) (x:step):state2:=match x with|Sink n f=>match FLOOKUP Yi(strlit f)with None=>a|Some(ps,(p,_))=>match plan_price L a n p[]with None=>a|Some o=>match YaN(fst a) (strlit f)with Some old=>if rc o<?old then(fst a|+ (strlit f,rc o),snd a)else a|None=>(fst a|+ (strlit f,rc o),snd a)end end end|Row n f args=>match FLOOKUP Yi(strlit f)with None=>a|Some(ps,(p,_))=>match plan_price L a n p(List.combine(List.map fst ps)args)with None=>a|Some o=>if andb(distinct(List.map fst ps)) (Nat.eqb(List.length ps) (List.length args))then(fst a,(strlit f,(args,(rc o,match rr o with Some r=>r|None=>top end)))::snd a)else a end end end.
Section Sound.
Variable F:Type.
Variable L:list text.
Definition texts_ok:=List.Forall(fun a:text=>@Yb9 F YE(While(fst(fst a)) (snd(fst a))) (snd a))L.
Hypothesis Ls:texts_ok.
Definition good(a:state2):Prop:=@Yds F(YaN(fst a)) /\List.Forall(row_fine F) (snd a).
Lemma any_loop_ok m:@Yds F(YaN m) ->loops_ok(any_loop L m)F.
Proof.
intros Env e q n Q;unfold any_loop in Q;destruct(text_price L e q)as[k|]eqn:P;[|exact(loop_ok F m Env e q n Q)].
injection Q as<-;induction Ls as[|[[f r]c]t Hd _ IH];cbn[text_price]in P;[discriminate P|].
destruct(andb _ _)eqn:S;[|exact(IH Ls P)];injection P as<-;apply andb_true_iff in S as[S1 S2];apply exp_same_eq in S1;apply prog_same_eq in S2;subst;exact Hd.
Qed.
Lemma take_good a x:good a ->good(take L a x).
Proof.
intros[Env All];destruct x as[n f|n f args];cbn[take];destruct(FLOOKUP Yi(strlit f))as[[ps[p sh]]|]eqn:D;try(split;assumption);destruct(plan_price _ _ _ _ _)as[o|]eqn:B;try(split;assumption).
- assert(P:@Yds F(YaN(fst a|+ (strlit f,rc o)))).
{ refine(YlM(fst a) (strlit f)ps p sh _ Env D _);intros s r t k M E Nt W.
exact(proj1(price_sound _ _ n F(known_ok F(fst a) (snd a)Env All) (any_loop_ok(fst a)Env)p s[]o M(knows_none F s)B r t k E Nt W)). }
destruct(YaN(fst a) (strlit f))as[old|];[destruct(_<?_)|];split;assumption.
- destruct(andb _ _)eqn:Ok;[|split;assumption];apply andb_true_iff in Ok as[Di Le];apply Nat.eqb_eq in Le;split;[exact Env|].
constructor;[|exact All];intros ps' body sh' D' s vs M Loc Sh V r t k E Nt W;cbn[fst snd]in D',V;rewrite D in D';injection D' as<- <- <-.
assert(Kn:knows s(List.combine(List.map fst ps)args))by(apply(knows_args F _ _ vs);[exact Di|exact V|rewrite length_map;exact Le|exact Loc]).
pose proof(price_sound _ _ n F(known_ok F(fst a) (snd a)Env All) (any_loop_ok(fst a)Env)p s _ o M Kn B r t k E Nt W)as[Lk Out].
cbn[fst snd];split;[exact Lk|intros v ->;destruct Out as(b& -> &Ra);exact Ra].
Qed.
Theorem plan_good xs a:good a ->good(List.fold_left(take L)xs a).
Proof. revert a;induction xs as[|x xs IH];intros a G;[exact G|exact(IH _(take_good a x G))]. Qed.
End Sound.
Definition trial_text:list text:=[((YkTQ,YkTT),YkTa)].
Lemma trial_text_ok F:texts_ok F trial_text.
Proof. constructor;[exact(YkTb F)|constructor]. Qed.
End QdpF.
Module QdpG.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe9 Qaz QbZ QT QN QdY QhR Qs5 QBG QB4 QDY Qbf QbQ Qa5U Qfb QdJH Qik QdJZ QdJa.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work YK1 length_state.
Import Qdot Qdow.
Definition economical:=leaves|+ (strlit "memzero",QdVE.zero) |+ (strlit "memcpy",QdVE.copy).
Lemma economical_ok {F}:@Yds F(YaN economical).
Proof.
intros f ps p sh n Decl Lookup.
unfold economical,YaN in Lookup;rewrite FLOOKUP_UPDATE in Lookup.
destruct(decide _)as[A|C].
- subst f;injection Lookup as<-;exact(QdVE.Y1d F ps p sh Decl).
- rewrite FLOOKUP_UPDATE in Lookup;destruct(decide _)as[A|Z].
+subst f;injection Lookup as<-;exact(QdVE.zero_bound F ps p sh Decl).
+exact(Yd3y _ _ _ _ _ Decl Lookup).
Qed.
Definition compact_tree:list step:=[Row 8 "max" [(0,3);(0,3)];Row 300 "memcpy" [top;top;(0,256)];Row 300 "memzero" [top;(0,256)];Row 10 "alloc" [(0,256)];Row 12 "merkleize" [top;(0,8);(0,8);top]].
Definition tree_state:state2:=List.fold_left(take[])compact_tree(economical,[log_row]).
Lemma compact_good F:good F tree_state.
Proof.
unfold tree_state;apply(plan_good F[] (List.Forall_nil _)).
split;[apply economical_ok|constructor;[apply Ylbq|constructor]].
Qed.
Definition small_args:list rng:=[top;(0,8);(0,8);top].
Definition small_price:N:=Eval vm_compute in match snd tree_state with(_,(_, (x,_)))::_=>x|_=>0 end.
Print small_price.
Lemma small_good F:@spec_ok F(strlit "merkleize") (row_spec small_args small_price(0,0)).
Proof.
apply YkXY.
pose proof(compact_good F)as[G T].
exact(known_ok F _ _ G T(strlit "merkleize")small_args(small_price,(0,0))ltac:(vm_compute;reflexivity)).
Qed.
End QdpG.
Module QdpH.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe9 Qaz QbZ QT QN QdY QhR Qs5 QBG QB4 QDY Qbf QbQ Qa5U Qfb QdJH Qik QdJZ QdJa.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work YK1 length_state.
Import Qdot Qdow.
Definition economical:=leaves|+ (strlit "memzero",QdVE.zero) |+ (strlit "memcpy",QdVE.copy).
Lemma economical_ok {F}:@Yds F(YaN economical).
Proof.
intros f ps p sh n Decl Lookup.
unfold economical,YaN in Lookup;rewrite FLOOKUP_UPDATE in Lookup.
destruct(decide _)as[A|C].
- subst f;injection Lookup as<-;exact(QdVE.Y1d F ps p sh Decl).
- rewrite FLOOKUP_UPDATE in Lookup;destruct(decide _)as[A|Z].
+subst f;injection Lookup as<-;exact(QdVE.zero_bound F ps p sh Decl).
+exact(Yd3y _ _ _ _ _ Decl Lookup).
Qed.
Import QdpD QdpE QdpF.
Definition compact_tree:list step:=[Row 8 "max" [(0,3);(0,3)];Row 300 "memcpy" [top;top;(0,256)];Row 300 "memzero" [top;(0,256)];Row 10 "alloc" [(0,256)];Row 12 "merkleize" [top;(0,8);(0,8);top]].
Definition buckets lo hi d:=List.fold_left(take[]) (List.app(List.firstn 4 compact_tree) [Row 12 "merkleize" [top;(lo,hi);(0,8);top]]) (economical,[Ylca lo d;log_row]).
Lemma Ylcc F lo hi d:lo<=8 ->d<=3 ->(d=0 \/ (d=1/\2<=lo) \/ (d=2/\3<=lo) \/ (d=3/\5<=lo)) ->good F(buckets lo hi d).
Proof.
intros A B C;unfold buckets;apply(plan_good F[] (List.Forall_nil _)).
split;[apply economical_ok|constructor;[exact(Ylcb F lo d A B C)|constructor;[exact(Ylbq F)|constructor]]].
Qed.
Definition Ylcd:=200000.
Lemma branch F lo hi d:lo<=8 ->d<=3 ->(d=0 \/ (d=1/\2<=lo) \/ (d=2/\3<=lo) \/ (d=3/\5<=lo)) -> (let z:=buckets lo hi d in exists k,k<=Ylcd/\ known(fst z)(snd z) (strlit "merkleize") [top;(lo,hi);(0,8);top]=Some(k,(0,0))) ->row_ok F(strlit "merkleize") [top;(lo,hi);(0,8);top] (Ylcd,(0,0)).
Proof.
intros A B C(k&Le&Eq).
destruct(Ylcc F lo hi d A B C)as(G&T).
intros ps p sh Decl s vs M L Sh R r t j E N W.
destruct(known_ok F _ _ G T _ _ _ Eq ps p sh Decl s vs M L Sh R r t j E N W)as(P&Q).
split;[exact(N.le_trans _ k _ P Le)|exact Q].
Qed.
Definition small_args:list rng:=[top;(0,8);(0,8);top].
Definition small_price:N:=Ylcd.
Definition Ylce:row:=(strlit "merkleize",(small_args,(small_price,(0,0)))).
Lemma Ylcf F:row_fine F Ylce.
Proof.
change(row_ok F(strlit "merkleize") [top;(0,8);(0,8);top] (Ylcd,(0,0))).
intros ps p sh Decl s vs M L Sh R.
assert(C:forall v,ranged(0,8)v->ranged(0,1)v \/ranged(2,2)v \/ranged(3,4)v \/ranged(5,8)v).
{ intros[[w]| |]H;[|left;exact I|left;exact I].
change(inside(0,8)(w2n w))in H;apply YkXe in H;[|lia].
destruct(N.le_gt_cases(w2n w)1)as[H1|H1];[left|right;destruct(N.le_gt_cases(w2n w)2)as[H2|H2];[left|right;destruct(N.le_gt_cases(w2n w)4)as[H4|H4];[left|right]]];cbn[ranged];apply inside_of;cbn[fst snd];lia. }
inversion R as[|? v ? tail H Rest];subst.
inversion Rest as[|? y ? ys H1 T];subst.
destruct(C y H1)as[Y|[Y|[Y|Y]]].
- refine(branch F 0 1 0 ltac:(lia)ltac:(lia)ltac:(lia)_ ps p sh Decl s _ M L Sh _).
+exists 168625;vm_compute;split;[discriminate|reflexivity].
+constructor;[exact H|constructor;[exact Y|exact T]].
- refine(branch F 2 2 1 ltac:(lia)ltac:(lia)ltac:(lia)_ ps p sh Decl s _ M L Sh _).
+exists 146532;vm_compute;split;[discriminate|reflexivity].
+constructor;[exact H|constructor;[exact Y|exact T]].
- refine(branch F 3 4 2 ltac:(lia)ltac:(lia)ltac:(lia)_ ps p sh Decl s _ M L Sh _).
+exists 132935;vm_compute;split;[discriminate|reflexivity].
+constructor;[exact H|constructor;[exact Y|exact T]].
- refine(branch F 5 8 3 ltac:(lia)ltac:(lia)ltac:(lia)_ ps p sh Decl s _ M L Sh _).
+exists 119338;vm_compute;split;[discriminate|reflexivity].
+constructor;[exact H|constructor;[exact Y|exact T]].
Qed.
Lemma small_good F:@spec_ok F(strlit "merkleize") (row_spec small_args small_price(0,0)).
Proof. apply YkXY;exact(Ylcf F). Qed.
Definition tree_state:state2:=(economical,Ylce::snd QdpG.tree_state).
Lemma compact_good F:good F tree_state.
Proof. split;[apply economical_ok|constructor;[apply Ylcf|exact(proj2(QdpG.compact_good F))]]. Qed.
End QdpH.
Module QdpI.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe9 Qaz QbZ QT QN QdY QhR Qs5 QBG QB4 QDY QES QdJ8 QdQV QdTh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZs.
Import QdZt.
Import QdZu QdZx QdZy.
Import QdZz Qda3 Qpp.
Import QdJa Qfb Qdov QdpH.
Local Transparent Yi guestAst.
Lemma vector_decl:Yk4(strlit "htr_bytes_vector") [(strlit "p",One);(strlit "n",One);(strlit "out",One)] (Yh guestFn_htr_bytes_vector)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition tiny_table:specs:=[(strlit "heap_mark",Yfl 100);(strlit "heap_release",Yfl 100);(strlit "pack_bytes",packed);(strlit "merkleize",row_spec small_args small_price(0,0));(strlit "memcpy",YlHs);(strlit "memzero",YlHs)].
Lemma tiny_good F:@specs_ok F tiny_table.
Proof.
unfold tiny_table;repeat apply specs_cons.
- exact(Yhwz F).
- exact(Yhx0 F).
- exact(Ylbp F).
- exact(small_good F).
- exact(YlHt F _ 38 96 _(N.le_refl _) (N.le_refl _) (YkQm F)).
- exact(YlHt F _ 36 65 _ ltac:(discriminate)ltac:(discriminate) (YkQn F)).
- apply specs_nil.
Qed.
Definition vector_row:row:=(strlit "htr_bytes_vector",([top;(0,96);top],(500000,top))).
Lemma vector_good F:row_fine F vector_row.
Proof.
refine(YkXZ F(strlit "htr_bytes_vector") [top;(0,96);top]500000 top _).
apply(body_ok F tiny_table 30 _ _ _ _ _(tiny_good F)vector_decl eq_refl).
intros vs w kx kr Sh(Few&X&R).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[out]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
inversion Few as[|? ? ? ? _ A];inversion A as[|? ? ? ? B _];clear Few A;change(inside(0,96)(w2n n))in B;apply YkXe in B;[|lia].
unfold guestFn_htr_bytes_vector,tiny_table,YlHs;cbn[Yh body].
Ltac finish X R:=try solve[apply X;unfold small_price,Ylcd,after in*;lia|apply R;[unfold small_price,Ylcd,after in*;lia|apply top_all]].
repeat first[progress unfold packed|progress unfold row_spec|progress lwalk];finish X R.
- change(32<=4096);lia.
- change(w2n n<=4096);lia.
- change(w2n n<=96);lia.
- unfold small_args;repeat apply List.Forall2_cons;try apply List.Forall2_nil;try apply top_all;apply inside_of;cbn[fst snd];lia.
Qed.
Import Qbf QbQ Qdot Qik Qdow.
Definition cuts:list step:=[Sink 10 "htr_u64_at";Sink 10 "htr_withdrawal";Sink 10 "htr_deposit";Sink 10 "htr_wdreq";Sink 10 "htr_cons";Sink 10 "htr_bdep";Sink 10 "htr_bexit"].
Definition fast_leaves:=fst(List.fold_left(take[])cuts(economical,vector_row::snd tree_state)).
Lemma fast_sound {F}:@Yds F(YaN fast_leaves).
Proof.
unfold fast_leaves;refine(proj1(plan_good F[] (List.Forall_nil _)cuts(economical,vector_row::snd tree_state)_)).
split;[apply economical_ok|constructor;[apply vector_good|exact(proj2(compact_good F))]].
Qed.
Eval vm_compute in List.map(YaN fast_leaves)Ylbj.
End QdpI.
Module QdpJ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qe9 QU QT QN QQ QaO QdL QdKN QdKO QJ QaM QdPW.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QU QT Qbf Qb4 Qap QQ QN QbQ QbZ Qaz.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QgV Qaz Qap QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork QbQ Qva Qa3 Qe4.
Import Qgf.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import Qdou QdpC Qdp1 Qdp4 QdpI.
Definition selected_call f:prog 64:=Call(Some(None,None))f YUE.
Definition selected_price f:=Ydp(YaN fast_leaves)(selected_call f).
Import ListNotations.
Definition single_fee:N:=Eval vm_compute in 60+List.fold_right N.max 0(List.map(fun f=>match selected_price(strlit f)with Some k=>k|None=>0 end) ["htr_deposit";"htr_wdreq";"htr_cons";"htr_bdep";"htr_bexit"]).
Print single_fee.
Lemma picked_fine {F} w f(s:state 64 F)r t k:pick w YXn=Some f -> (match selected_price f with Some n=>n+60<=single_fee|None=>False end) ->mapped s ->Ya s YFx w ->evaluate(rb,s)=(r,t)->r<>Some TimeOut->source_work YE rb s=Some k->k<=single_fee.
Proof.
intros P;unfold selected_price;destruct(Ydp _ _)as[n|]eqn:Q;[|contradiction].
intros L M K E G W.
destruct(YaC YE(selected_call f)s)as(j&J).
destruct(Ylbv YUE w f YXn s j K P J)as(l&T&H).
unfold rb in*;rewrite W in T;injection T as<-.
destruct(evaluate(selected_call f,s))as[x u]eqn:X.
assert(B:x<>Some TimeOut).
{intro Bad;subst x;unfold selected_call in X.
rewrite(YkvA YUE w f _ s K P)in E;unfold counted_call in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,X in E;inversion E;congruence. }
pose proof(Yeg _ fast_sound _ _ Q s x u j M X B J)as C.
change(k<=50+10+j)in H;lia.
Qed.
Lemma one_kind {F} w f:pick w YXn=Some f ->List.In(f,1%nat)YUd -> (match selected_price f with Some n=>n+60<=single_fee|None=>False end) ->forall s:state 64 F,mapped s->Ya s YFx w->Qb4.Ybr s request_loop(Ylbk rg rb single_fee).
Proof.
intros P In Bound;refine(Ylbl rg rb single_fee(fun u:state 64 F=>Ya u YFx w) (fun _ H=>H)eq_refl _ _).
- intros a Ma Ka x t k;exact(picked_fine w f a x t k P Bound Ma Ka).
- intros a t Ma Ka E;unfold rb in E;rewrite(YkvA YUE w f _ a Ka P)in E.
refine(YkdZ YUd f YUE i_key(Var Local Ykuz)32 1(fun u=>Ya u YFx w)YkdS In(proj2 QdPW.request_shape)eq_refl _ a t Ma Ka E).
intros b u _ Kb G;split;[unfold Ya;rewrite(Ybf YFx(counted_call f YUE i_key)ltac:(vm_compute;reflexivity)_ _ _ G Logic.I);exact Kb|].
refine(Ykda _ _ _ _ _ _ _ G);vm_compute;reflexivity.
Qed.
Definition dispatch_loop_cost:=Ylbk rg rb single_fee.
Definition Ylcg {F}(s:state 64 F):=exists c,c<=4/\Ya s YFx(n2w c).
Lemma request_loop_work {F}(s:state 64 F):mapped s->Ylcg s->Qb4.Ybr s request_loop dispatch_loop_cost.
Proof.
intros M(c&B&K).
assert(C:c=0 \/c=1 \/c=2 \/c=3 \/c=4)by lia.
destruct C as[->|[->|[->|[->| ->]]]].
- exact(one_kind(n2w 0) (strlit "htr_deposit")eq_refl Ykus ltac:(vm_compute;discriminate)s M K).
- exact(one_kind(n2w 1) (strlit "htr_wdreq")eq_refl Ykut ltac:(vm_compute;discriminate)s M K).
- exact(one_kind(n2w 2) (strlit "htr_cons")eq_refl Ykuu ltac:(vm_compute;discriminate)s M K).
- exact(one_kind(n2w 3) (strlit "htr_bdep")eq_refl Ykuv ltac:(vm_compute;discriminate)s M K).
- exact(one_kind(n2w 4) (strlit "htr_bexit")eq_refl Ykuw ltac:(vm_compute;discriminate)s M K).
Qed.
End QdpJ.
Module QdpK.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qaz QbZ Qap QT QN QQ.
Open Scope N_scope.
Import Qb4 Qbf QJ QU Qmv.
Import Ast.
Local Opaque Yi evaluate source_work.
Definition keyed {F} k w p n:=forall s:state 64 F,mapped s->Ya s k w->Ybr s p n.
Lemma Ylch {F} k w c a b x sh f args tail: @Yds F c->c f=Some a->x<>k->@keyed F k w tail b-> @keyed F k w(DecCall x sh f args tail) (YE(DecCall x sh f args tail)+(a+b)).
Proof.
intros Env Price Ne Rest s M K.
apply QdXr.bound_call_args;[exact M| |].
- intros vs p ls rt A L;unfold lookup_code in L.
destruct(FLOOKUP Yi f)as[[ps[q ret]]|]eqn:D;[|discriminate].
destruct(andb _ _);[|discriminate];injection L as<- _ _.
intros r t j;exact(Env _ _ _ _ _ D Price(set_locals ls(dec_clock s))r t j M).
- intros v u Mu;apply Rest;[exact Mu|].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact K].
Qed.
Lemma Ylci {F} k w b x sh e tail:x<>k->@keyed F k w tail b-> @keyed F k w(Dec x sh e tail) ((1+operand_steps e)+b).
Proof.
intros Ne Rest s M K r t j E G W;refine(Yps _ _ _ _ _ _ _ _ _ _ E G W).
intros v _ u o h;apply Rest;[exact M|].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact K].
Qed.
End QdpK.
Module QdpL.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qaz QbZ QT QN.
Open Scope N_scope.
Import Qbf QJ QqJ.
Import Ast.
Import QbQ QdpJ QdpK QdPW QdpI.
Local Opaque Yi evaluate source_work.
Definition list_fee:N:=Eval vm_compute in match normal_quote_using(fun _ _=>Some dispatch_loop_cost) (YaN fast_leaves)YkvB with Some n=>n|None=>0 end.
Print list_fee.
Lemma list_work {F} c:c<=4->@keyed F YFx(n2w c)YkvB list_fee.
Proof.
intro C.
assert(Weaken:forall b,@keyed F YFx(n2w c)YkvB b->b<=list_fee->@keyed F YFx(n2w c)YkvB list_fee).
{ intros b Q B s M K r t j E G W;exact(N.le_trans _ _ _(Q s M K r t j E G W)B). }
eapply Weaken.
- unfold YkvB;cbn[Yh guestFn_htr_request_list body].
eapply Ylch;[exact fast_sound|vm_compute;reflexivity|discriminate|].
eapply Ylch;[exact fast_sound|vm_compute;reflexivity|discriminate|].
eapply Ylci;[discriminate|].
intros s M K;eapply YGq;[exact M| |].
+exact(request_loop_work s M(ex_intro _ c(conj C K))).
+eapply Yeg;[exact fast_sound|vm_compute;reflexivity].
- vm_compute;discriminate.
Qed.
End QdpL.
Module QdpM.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qaz QbZ Qap QT QN QQ Qbt.
Open Scope N_scope.
Import Qb4 QJ QU.
Import Ast.
Import QdPW Qdns.
Local Opaque Yi evaluate source_work.
Section Sites.
Variable list_fee:N.
Hypothesis list_work:forall {F} c,c<=4->forall s:state 64 F,mapped s->Ya s YFx(n2w c)->Ybr s YkvB list_fee.
Import lemmas.
Definition Ylcj(p:prog 64):option N:=match p with|panLang.Call(Some(None,None))f(Const w::_) =>if bool_decide(f=strlit "htr_request_list")then if w2n w<=? 4 then Some(YE p+list_fee)else None else None|_=>None end.
Lemma Ylck {F} p n:Ylcj p=Some n->@Yb9 F YE p n.
Proof.
destruct p;try discriminate;unfold Ylcj.
repeat match goal with|- (match ?x with _=>_ end) =_ ->_=>destruct x eqn:?;try discriminate end.
intro H;injection H as<-.
match goal with B:bool_decide(?f=strlit "htr_request_list")=true|- _=>apply bool_decide_spec in B;subst f end.
match goal with L:(w2n _<=? 4)=true|- _=>apply N.leb_le in L end.
intros s r t k M;refine(Yla7 _ _ _ _ M _ r t k).
intros body ls rt(vs&Args&Look&_);rewrite(proj1 M)in Look.
lazymatch type of Args with context[panLang.Const ?w] =>destruct(QdKN.YkdL _ _ _ _ _ _ _ _ 0%nat YFx One w QdPX.YkvH Look eq_refl(QdKN.YkdD s _ _ 0%nat(panLang.Const w)_ Args eq_refl eq_refl))as(-> &K);refine(list_work(w2n w)ltac:(assumption) (set_locals ls(dec_clock s))M _);rewrite n2w_w2n;exact K end.
Qed.
End Sites.
End QdpM.
Module QdpN.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qaz QbZ Qap QT QN Qbt.
Open Scope N_scope.
Import QJ.
Import Ast.
Import QbQ QdpI QBl.
Local Opaque Yi evaluate source_work.
Import QdpL.
Import lemmas.
Import QdpM.
Definition total_requests:=Eval vm_compute in match call_site_quote(Ylcj list_fee) (YaN fast_leaves)QdPX.requests with Some n=>n|None=>0 end.
Print total_requests.
Lemma requests_work {F}:@Yb9 F YE QdPX.requests total_requests.
Proof. refine(Yaaq(Ylcj list_fee) (Ylck list_fee(@list_work))_ fast_sound _ _ _);vm_compute;reflexivity. Qed.
End QdpN.
Module QdpO.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qe9 QT QN QdL QdKN QdKO QJ QaM QdPW.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qbf Qap QN QbQ Qbt QbZ.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QgV Qap QN QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork QbQ Qva Qa3 Qe4.
Import Qgf.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import Qdou QdpI.
Definition leaf_loop_fee(g:exp 64)(b:prog 64):option N:=option_map(Ylbk g b)(Ydp(YaN fast_leaves)b).
Lemma root_loop {F} g f args j price:List.In(f,j)YUd ->List.nth_error args j=Some scan_address ->leaf_loop_fee g(counted_call f args i_key)=Some price -> @Yb9 F YE(While g(counted_call f args i_key)) (YE(While g(counted_call f args i_key))+price).
Proof.
intros In Arg;unfold leaf_loop_fee;destruct(Ydp _ _)as[n|]eqn:Q;[|discriminate].
intros[= <-]s r t k M E G W;refine(N.le_trans _ _ _(Ylbl g(counted_call f args i_key)n(fun _:state 64 F=>True) (fun _ _=>Logic.I)eq_refl _ _ s M Logic.I r t k E G W) (N.le_add_l _ _)).
- intros a Ma _ x y i;exact(Yeg _ fast_sound _ _ Q a x y i Ma).
- apply(YkdZ YUd f args i_key(Var Local Ykuz)32 j);[exact YkdS|exact In|exact Arg|reflexivity|].
intros a z _ _ Run;split;[exact Logic.I|refine(Ykda _ _ _ _ _ _ _ Run);vm_compute;reflexivity].
Qed.
End QdpO.
Module QdpP.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qe9 QT QN QQ QdL QdKN QJ QaM QdPW.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qbf QQ QN QbQ QbZ.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QgV QN QT QQ QJ Qah QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork QbQ Qva Qa3 Qe4.
Import Qgf QdPX.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QaR Qe9 QbZ QT QN QQ QdY Qs5 QBG QB4 QDY QES QdJ8 QdJ7.
Import Qpp QdIj IRBackCapDecoderItems QdIl QdJM.
Import QdJN QJ QcM Qdoz QdpA Qdon QdpI QdpN Qgf Qaw Qah.
  Import QdpO.
Definition is_tx(b:prog 64):bool:=match b with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "htr_pbytes")|_=>false end.
Definition thin_loop_fee(g:exp 64)(b:prog 64):option N:=if is_tx b then Some QdpB.fee else leaf_loop_fee g b.
Definition thin_payload_fee:N:=Eval vm_compute in match normal_quote_using thin_loop_fee(YaN fast_leaves)payload with Some n=>n|None=>0 end.
Lemma leaves_reached {F} root(start:state 64 F):Yh1 root start(YaN fast_leaves).
Proof. intros f ps p sh n D Q;apply Ydz;exact(fast_sound _ _ _ _ _ D Q). Qed.
Section Phase.
Context {F:Type} (start:state 64 F).
Hypothesis Ms:mapped start.
Hypothesis Base:base_addr start=n2w 2701131776.
Hypothesis Fund:QdpB.funded start.
Lemma tx_loop_reached:YbY QG.entry_call start Y9i QdpB.fee.
Proof. exact(QdpB.tx_priced start Ms Base Fund). Qed.
Lemma payload_reached:YbY QG.entry_call start payload thin_payload_fee.
Proof.
refine(YVZ _ start thin_loop_fee _(leaves_reached _ start)_ _ _ _);[|vm_compute;reflexivity].
repeat split;intros price P.
- assert(E:price=QdpB.fee)by(revert P;vm_compute;congruence);subst price.
intros s r t k R M Run Nt W;exact(N.le_trans _ _ _(tx_loop_reached s r t k R M Run Nt W) (N.le_add_l _ _)).
- apply Ydz;change(leaf_loop_fee(Ykv3 YlcY) (loop_part YlcY)=Some price)in P.
exact(root_loop(Ykv3(site Ykv2 payload))_(Ykv4(site Ykv2 payload))_ price Ykur(proj2(proj2(proj2 Ykv5)))P).
Qed.
Definition thin_prices:=fast_leaves|+ (strlit "htr_requests",total_requests) |+ (strlit "htr_payload",thin_payload_fee).
Lemma thin_env:Yh1 QG.entry_call start(YaN thin_prices).
Proof.
intros f ps p sh n D Q;unfold YaN,thin_prices in Q;rewrite FLOOKUP_UPDATE in Q.
destruct(decide _)as[E|Ne].
{ subst f;injection Q as<-;destruct YkvQ as(ps' &rt&D');rewrite D in D';injection D' as _ ->_;exact payload_reached. }
rewrite FLOOKUP_UPDATE in Q;destruct(decide _)as[E|N2].
{ subst f;injection Q as<-;destruct requests_decl as(ps' &rt&D');rewrite D in D';injection D' as _ ->_;apply Ydz,requests_work. }
apply Ydz;exact(fast_sound _ _ _ _ _ D Q).
Qed.
End Phase.
Definition thin_merkle:N:=Eval vm_compute in match Ydp(YaN thin_prices) (Yh guestFn_htr_new_payload_request)with Some n=>n|None=>0 end.
Theorem thin_merkle_phase:forall input ctxt s0 k,evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->QdpB.funded(set_clock k s0) ->YbY QG.entry_call(set_clock k s0) (Yh guestFn_htr_new_payload_request)thin_merkle.
Proof.
intros input ctxt s0 k D Fund.
assert(Ms:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
pose proof(Qaw.Yac _ _ _ D)as B.
refine(YMW _ _(fun _ _=>None)_(thin_env(set_clock k s0)Ms B Fund)_ _ _ _);[repeat split|vm_compute;reflexivity].
Qed.
Print thin_payload_fee. Print thin_merkle.
End QdpP.
Module QdpQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM QvB Qav Qbp Qan QlY Qcr QlJ QG QcT QkC QaJ Qcj Qg0 QfT.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qcj.
Import Parameters.
Import QaJ Qav QPZ.
Import alignment.
Import QtW Qan QlY QcT Qcr.
Definition transaction_array_mark(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(f=strlit "nodedb_build") &&bool_decide(k=strlit "nodedb")|_=>false end.
Example early_array_exclusion:forallb(YaF transaction_array_mark YKO)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma skip_before_arrays {F} a b(s dest:state 64 F)p:code s=Yi ->excludes_site transaction_array_mark YKO a=true ->transaction_array_mark p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(YaU _ _ early_array_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem transaction_sponge_workspace {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->transaction_array_mark p=true ->reached QG.entry_call s p u ->Yb6 u Yc1 Yc0 YG.
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(skip_before_arrays YgB _ entry u p C eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(skip_before_arrays Ynl _ a u p Ca eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(skip_before_arrays YnR _ b u p Cb eq_refl Mark T2)as(c&Sponge&T3).
exact(Y94 entry a b c M Base Mem Sha Sponge p u T3).
Qed.
Example array_writers_exclusion:forallb(YaF transaction_array_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example array_init_exclusion:forallb(YaF transaction_array_mark YjX)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem transaction_array_heap {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->transaction_array_mark p=true ->reached QG.entry_call s p u ->YgH u.
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq YgB YoO)x p u)in Tail end.
destruct(Ya5 _ _ _ _ Tail)as[(<- & <-)|(q&t&Edge2&More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaU transaction_array_mark YjX array_init_exclusion YgB(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(YgB,?st)=(None,?a) |- _=>pose proof(Yy4 st a M Base Init)as(hp&fp&sp& (Ptr&_) &Lo&Hi&_&_&_&Align&_);pose proof(evaluate_invariants _ _ _ _ Init)as(_&_&_&_&BaseA&_);assert(InitRange:YgH a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));assert(C:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));assert(Rel:YV5 YoO a 0)by(apply(Yb2n YoO a C post_init_marks);intros lower Sites k sh tail inner Visit Low;exact(YbLX YoO a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));exact(YbdS YoO a 0 C B Rel transaction_array_mark array_writers_exclusion InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
Qed.
End QdpQ.
Module QdpR.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhQ QaM QaX Qa3 Qa6 Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa Qh7.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR Qac QaP QdpQ.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 Qke QaH4 QaH8 QaH5 Qbp QdpQ.
Definition outside_array_callers f:=negb(existsb(fun k=>bool_decide(f=k))(map strlit["main";"verify_stateless_new_payload";"run_attempt";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"process_transaction"])).
Example array_excluded_callers:forallb(YaF transaction_array_mark outside_array_callers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition crosses_decoder(q:prog 64):=forall F root(start s u:state 64 F)p,mapped start ->reached root start q s ->reached q s p u ->transaction_array_mark p=true ->exists d c,reached root start Yga d/\evaluate(Yga,d)=(None,c) /\reached YnX c p u.
Lemma crosses_sequence a b:excludes_site transaction_array_mark outside_array_callers a=true ->crosses_decoder b ->crosses_decoder(Seq a b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaU _ _ array_excluded_callers _ _ _ _(proj1(path_mapped _ _ _ _ M At))X Tail);congruence.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_declaration k sh e b:crosses_decoder b ->crosses_decoder(Dec k sh e b).
Proof.
intros T F root start s u p M At Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst;exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_allocation k sh args b:transaction_array_mark(DecCall k sh(strlit "alloc")args b)=false ->crosses_decoder b ->crosses_decoder(DecCall k sh(strlit "alloc")args b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst.
- pose proof(proj1(path_mapped _ _ _ _ M At))as C.
match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP _ _ array_excluded_callers _ _ _ _ _ _ C En eq_refl)as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaU _ _ array_excluded_callers q en p u C No Tail);congruence end.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_input:crosses_decoder(Seq Yga YnX).
Proof.
intros F root start s u p M At Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaU _ _ array_excluded_callers Yga _ p u(proj1(path_mapped _ _ _ _ M At))eq_refl Tail);congruence.
- eexists _,_;split;[eapply reached_child;[exact At|apply seq_left_run]|];split;eassumption.
Qed.
Theorem main_crosses_decoder:crosses_decoder(Yh guestFn_main).
Proof. repeat first[exact crosses_input|apply crosses_sequence;[reflexivity|]|apply crosses_allocation;[reflexivity|]|apply crosses_declaration]. Qed.
End QdpR.
Module QdpS.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qav QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QU QhQ QaM QaX Qa3 Qax Qa6 Qad Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaS Qhz QtJ Qoa Qbe Qh7 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaS QaP QaY QdpQ QU.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 Qke QaH4 QaH8 QaH5 Qbp QaHb QaHe QdpR QaHc QaHd.
Definition payload_hash_call:=discard "htr_new_payload_request" [local_arg "si";local_arg "root"].
Definition hash_then_verify:=Seq payload_hash_call Ya1l.
Lemma transaction_runs_payload_hash {F}(c u:state 64 F)p si low:mapped c ->Ya c(strlit "si")si ->YaK low(globals c) ->reached YnX c p u ->transaction_array_mark p=true ->exists h t root,Ya h(strlit "si")si/\Ya h(strlit "root")root/\memory h=memory c/\ low<=w2n root/\Yn h(Yab root(n2w 32)) /\w2n root+32<=w2n(Yab root(n2w 32)) /\ w2n(Yab root(n2w 32))<=w2n Yy/\reached YnX c payload_hash_call h/\ evaluate(payload_hash_call,h)=(None,t) /\reached Ya1l t p u.
Proof.
intros M Si(root&Ptr&Low&Fit)Path Mark;pose proof(proj1 M)as C.
destruct(Ya5 _ _ _ _ Path)as[(<- &_)|(q&en&Edge&Tail)];[discriminate Mark|].
unfold YnX in Edge;inversion Edge;subst.
- match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP _ _ array_excluded_callers _ _ _ _ _ _ C En eq_refl)as X end.
lazymatch type of Tail with reached ?body ?st _ _=>pose proof(YaU _ _ array_excluded_callers body st p u C X Tail);congruence end.
- lazymatch goal with En:QJ.entry_call _ _ _ _ _ _|- _=>destruct En as(vs&Args&L&Tick)end.
injection Args as<-;unfold lookup_code in L;rewrite C,Yez in L;destruct(_&&_)%bool in L;[injection L as B S T;rewrite<- B,<- S in*|discriminate L].
lazymatch goal with Run:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>destruct(YdX st z(n2w 32)v C eq_refl Run)as(r&Hp&Room&Ceiling& -> &Mem&G)end.
change(FLOOKUP(globals c)(strlit "heap_ptr")=Some(ValWord r))in Hp;rewrite Ptr in Hp;injection Hp as<-.
specialize(Room Fit);change(w2n root+32<=w2n(Yab root(n2w 32)))in Room.
lazymatch type of Tail with reached _ ?st _ _=>set(h:=st)in*end.
assert(Here:reached YnX c hash_then_verify h)by(eapply reached_child;[apply reached_root|exact Edge]).
change(reached hash_then_verify h p u)in Tail.
assert(Ch:code h=Yi)by exact(YJ _ _ C _ _ Here).
destruct(Ya5 _ _ _ _ Tail)as[(<- &_)|(q&v&Step&More)];[discriminate Mark|].
unfold hash_then_verify in Step;inversion Step;subst.
+lazymatch type of More with reached ?body ?st _ _=>pose proof(YaU _ _ array_excluded_callers payload_hash_call st p u Ch eq_refl More);congruence end.
+exists h,v,root;split;[unfold h,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Si|].
split;[apply YaT|];split;[exact Mem|];split;[exact Low|];split.
*unfold h,Yn;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
*split;[exact Room|];split;[exact Ceiling|];split;[eapply reached_child;[exact Here|apply seq_left_run]|];split;eassumption.
Qed.
End QdpS.
Module QdpT.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav Qaq QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhQ QaM QaX Qa3 Qa6 Qad Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaS Qhz QtJ Qoa Qh7 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaS Qac QaP QdpQ QU.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 Qke QaH4 QaH8 QaH5 Qah Qbp QaHb QaHe QdpR QaHc QaHd Qpa Qfj Qfe Qch QbI.
Example post_decoder_floor_checks:excludes_site YmH YmR YnX=true/\ check_marks[]YnX=true/\Yg5 YnX=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma post_decoder_reservation {F}(c u:state 64 F)p low:code c=Yi ->YaK low(globals c) ->reached YnX c p u ->transaction_array_mark p=true ->YaK low(globals u).
Proof.
intros C Floor Path Mark;destruct post_decoder_floor_checks as(NoInit&Marks&Pure).
refine(YnQ YnX c low C _ transaction_array_mark array_writers_exclusion Marks Pure Floor p u Path Mark).
intros q y args Visit Here;pose proof(YaU _ _(proj1 permanent_sponge_checks)YnX c q y C NoInit Visit)as Q.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Q.
Qed.
Theorem array_decoded_storage input ctxt s0 k p u array:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)p u ->transaction_array_mark p=true ->Yn u array ->exists d c base,reached QG.entry_call(set_clock k s0)Yga d/\evaluate(Yga,d)=(None,c) /\ reached YnX c p u/\ Yn d base/\ let si:=Yab base(n2w(LENGTH input)+n2w 8)%w in Ya c(strlit "si")si/\memory c si=panSem.Word(Yab si(n2w 96)) /\ memory c(Yab si(n2w 96))=panSem.Word(base+n2w 62)%w/\w2n(base+n2w 94)%w+27<=w2n array/\ w2n si+96<=w2n array/\w2n(Yab si(n2w 96))+136<=w2n array.
Proof.
intros D Path Mark Arr;set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
destruct(Ya5 _ _ _ _ Path)as[(<- &_)|(q&en&Edge&Tail)];[discriminate Mark|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct(main_crosses_decoder HostMemory _ start _ u p M Site Tail Mark)as(d&c&At&Run&Suffix).
destruct(Yc3Z input ctxt s0 k d c D At Run)as(base&Ptr&Local&Obj&Raw&Gap).
destruct(Yc3n input ctxt s0 k d c D At Run)as(other&Ptr2&Floor).
unfold Yn in Ptr2,Ptr;rewrite Ptr in Ptr2;injection Ptr2 as<-.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1(path_mapped _ _ _ _ M At)))as C.
destruct(post_decoder_reservation c u p _ C Floor Suffix Mark)as(hp&H&Bound&_).
unfold Yn in Arr;rewrite Arr in H;injection H as<-.
unfold Yc3j in Bound;apply N.max_lub_iff in Bound as(B1&B2);unfold Yc3f in B2.
exists d,c,base;repeat split;assumption||lia.
Qed.
End QdpT.
Module QdpU.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhQ QaM QaX Qa3 Qa6 Qbb QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa Qh7.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaP.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QaIE QaHm QaIG QaIH QaIJ QaII QaIK QaIN QZJ QaGS QaGT QaGU.
Import QaIP QaIQ QaGV QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QaIk QaID QgX QaIl QaIm QaIn.
End QdpU.
Module QdpV.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhQ QaM QaX Qa3 Qa6 Qbb QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa Qh7.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaP.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QaIE QaHm QaIG QaIH QaIJ QaII QaIK QaIN QZJ QaGS QaGT QaGU.
Import QaIP QaIQ QaGV QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QaIk QaID QgX QaIl QaIm QaIn QaIo QaIp.
Import QaIr QaIs QaIt QaIu QdpU QaIv QaIq.
End QdpV.
Module QdpW.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhQ QaM QaX Qa3 Qa6 Qbb QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa Qh7.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaP.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QaIE QaHm QaIG QaIH QaIJ QaII QaIK QaIN QZJ QaGS QaGT QaGU.
Import QaIP QaIQ QaGV QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QaIk QaID QgX QaIl QaIm QaIn QaIo QaIp QaIq QaIr QaIs QaIt QaIu QaIv QaIw QaLL QdpV.
End QdpW.
Module QdpX.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhQ QaM QaX Qa3 Qa6 Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa Qh7.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR Qac QaP QdpQ.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 Qke QaH4 QaH8 QaH5 Qbp QdpQ.
Definition outside_array_callers f:=negb(existsb(fun k=>bool_decide(f=k))(map strlit["main";"verify_stateless_new_payload";"run_attempt";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"process_transaction"])).
Example array_excluded_callers:forallb(YaF transaction_array_mark outside_array_callers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition crosses_decoder(q:prog 64):=forall F root(start s u:state 64 F)p,mapped start ->reached root start q s ->reached q s p u ->transaction_array_mark p=true ->exists d c,reached root start Yga d/\evaluate(Yga,d)=(None,c) /\reached root start YnX c/\reached YnX c p u.
Lemma crosses_sequence a b:excludes_site transaction_array_mark outside_array_callers a=true ->crosses_decoder b ->crosses_decoder(Seq a b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaU _ _ array_excluded_callers _ _ _ _(proj1(path_mapped _ _ _ _ M At))X Tail);congruence.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_declaration k sh e b:crosses_decoder b ->crosses_decoder(Dec k sh e b).
Proof.
intros T F root start s u p M At Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst;exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_allocation k sh args b:transaction_array_mark(DecCall k sh(strlit "alloc")args b)=false ->crosses_decoder b ->crosses_decoder(DecCall k sh(strlit "alloc")args b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst.
- pose proof(proj1(path_mapped _ _ _ _ M At))as C.
match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP _ _ array_excluded_callers _ _ _ _ _ _ C En eq_refl)as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaU _ _ array_excluded_callers q en p u C No Tail);congruence end.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_input:crosses_decoder(Seq Yga YnX).
Proof.
intros F root start s u p M At Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaU _ _ array_excluded_callers Yga _ p u(proj1(path_mapped _ _ _ _ M At))eq_refl Tail);congruence.
- eexists _,_;split;[eapply reached_child;[exact At|apply seq_left_run]|];split;[eassumption|split;[eapply reached_child;[exact At|exact Edge]|exact Tail]].
Qed.
Theorem main_crosses_decoder:crosses_decoder(Yh guestFn_main).
Proof. repeat first[exact crosses_input|apply crosses_sequence;[reflexivity|]|apply crosses_allocation;[reflexivity|]|apply crosses_declaration]. Qed.
End QdpX.
Module QdpY.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhQ QaM QaX Qa3 Qa6 Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa Qh7.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR Qac QaP QaY.
Import asm.
Import QwZ.
Import QaGJ Qa6m.
Import Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 Qke QaH4 QaH8 QaH5 Qbp.
Definition attempt_mark(p:prog 64):=match p with|Dec k _ _(Seq panLang.Skip(DecCall _ _ f _ _))=>bool_decide(k=strlit "pl") &&bool_decide(f=strlit "validate_headers") |_=>false end.
Definition Ylcl f:=negb(existsb(fun k=>bool_decide(f=k))(map strlit["main";"verify_stateless_new_payload";"run_attempt";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"process_transaction"])).
Example attempt_excluded_callers:forallb(YaF attempt_mark Ylcl)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition crosses_decoder(q:prog 64):=forall F root(start s u:state 64 F)p,mapped start ->reached root start q s ->reached q s p u ->attempt_mark p=true ->exists d c,reached root start Yga d/\evaluate(Yga,d)=(None,c) /\reached root start YnX c/\reached YnX c p u.
Lemma crosses_sequence a b:excludes_site attempt_mark Ylcl a=true ->crosses_decoder b ->crosses_decoder(Seq a b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaU _ _ attempt_excluded_callers _ _ _ _(proj1(path_mapped _ _ _ _ M At))X Tail);congruence.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_declaration k sh e b:attempt_mark(Dec k sh e b)=false ->crosses_decoder b ->crosses_decoder(Dec k sh e b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst;exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_allocation k sh args b:attempt_mark(DecCall k sh(strlit "alloc")args b)=false ->crosses_decoder b ->crosses_decoder(DecCall k sh(strlit "alloc")args b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst.
- pose proof(proj1(path_mapped _ _ _ _ M At))as C.
match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP _ _ attempt_excluded_callers _ _ _ _ _ _ C En eq_refl)as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaU _ _ attempt_excluded_callers q en p u C No Tail);congruence end.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_input:crosses_decoder(Seq Yga YnX).
Proof.
intros F root start s u p M At Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaU _ _ attempt_excluded_callers Yga _ p u(proj1(path_mapped _ _ _ _ M At))eq_refl Tail);congruence.
- eexists _,_;split;[eapply reached_child;[exact At|apply seq_left_run]|];split;[eassumption|];split;[eapply reached_child;[exact At|eapply seq_right_run;eassumption]|eassumption].
Qed.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhQ QaM QaX Qa3 Qa6 Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa Qh7.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR Qac QaP QaY.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 Qke QaH4 QaH8 QaH5 Qbp QaHb QaHe QdpR QaHc QaHd.
Definition payload_hash_call:=discard "htr_new_payload_request" [local_arg "si";local_arg "root"].
Definition hash_then_verify:=Seq payload_hash_call Ya1l.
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
Import QN QT QaM QJ QQ Q1Z Q09 Q4e QaX Q0F QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaGa QaGv QaGu QaGw QaM Qgn QaGb QaGc Qac QJP QaGd QaGY QaGW QaGO QZJ Q0F QaLL.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QaH0 QaGz QJP QwZ QaH3 QaH2 Qke QaHb QaH8 QaH5 Qbp QaHf QdpS QaLL QaIv QaII QdpT.
Local Opaque guestAst evaluate_decls.
Import QaHe QaHd QaHc QdpW QdpX.
End QdpY.
Module QdpZ.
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
Import QN QT QU Qaa QaM QJ QQ Qad QaZ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaM Qgn Qac Qad Qae Qaa.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QwZ Qke QaHb Qah Qaw QaHg Qag QaZ QaUj QaUk QdpS QdpQ QaS.
Local Opaque guestAst evaluate_decls.
Import QaUl QaHe QaUo Qcr Qan Qar.
Theorem verify_inherits_input_layout input ctxt s0 k d c p u base:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Yga d ->evaluate(Yga,d)=(None,c) ->reached YnX c p u ->transaction_array_mark p=true ->Yn d base ->let si:=Yab base(n2w(LENGTH input)+n2w 8)%w in let pl:=Yab si(n2w 96)in memory c si=panSem.Word pl ->memory c pl=panSem.Word(base+n2w 62)%w ->exists t,reached Ya1l t p u/\mapped t/\YZ t/\Yb6 t Yc1 Yc0 YG/\w2n YG<=w2n si/\w2n si<=w2n pl/\YaK(N.max(w2n si+96)(w2n pl+136))(globals t) /\Ya t(strlit "si")si/\memory t si=panSem.Word pl/\memory t pl=panSem.Word(base+n2w 62)%w/\ (forall a,w2n si<=w2n a ->w2n a+8<=N.max(w2n si+96)(w2n pl+136) ->memory t a=memory c a).
Proof.
intros D At Dec Path Mark Hp si pl Obj Raw.
set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YI _ _ _ _ Dec(path_mapped _ _ _ _ M At))as Mc.
destruct(Ycgm input ctxt s0 k d c D At Dec)as(other&scratch&fin&Hb&Low&Sc&Hfin&Cap&Si&Layout).
unfold Yn in Hp,Hb;rewrite Hp in Hb;injection Hb as<-;fold si in Si,Layout.
assert(Floor:YaK(w2n fin)(globals c))by(exists fin;split;[exact Hfin|lia]).
destruct(transaction_runs_payload_hash c u p si(w2n fin)Mc Si Floor Path Mark)as(h&t&root&Sih&Rth&Mem&Above&Heap&Room&Hi&Rh&Hash&Rt).
pose proof(path_mapped _ _ _ _ Mc Rh)as Mh.
destruct length_path_checks as(_&Post&_);pose proof(proj2(Yai _ _ Post YnX c payload_hash_call h(proj1 Mc)eq_refl Rh))as Sh.
pose proof(Ycgp h t si root(Yab root(n2w 32))scratch Mh Heap Hi Sih Rth(eq_trans Sh Sc)ltac:(pose proof(w2n_lt(Yab root(n2w 32)));lia)ltac:(rewrite Mem;apply(Ycgn _ _ fin);[lia|exact Layout])Hash)as Keep.
destruct Layout as(Ss&SiRoom&pl' &rq&n&P&_&_&_&_&_&_&Input).
rewrite(proj1 WORD_ADD_0),Obj in P;injection P as<-.
destruct Input as(Sp&PlRoom&_).
assert(Saved:forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
{ intros a A B;rewrite<-Mem;apply Keep;[lia|right;exact A|left;lia]. }
destruct(Yc3n input ctxt s0 k d c D At Dec)as(base' &Hb' &hp' &G' &Span&_).
unfold Yn in Hb';rewrite Hp in Hb';injection Hb' as<-.
change(Yn c hp')in G';unfold Yn in G',Hfin;rewrite Hfin in G';injection G' as<-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin)in Span.
assert(A:YaK(N.max(w2n si+96)(w2n pl+136))(globals t)).
{ apply(Ycgr h t _ Mh);[exists(Yab root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yac _ _ _ D).
destruct(Ych5 start d c h t base M Base At Dec Rh Hash Hp)as(AtArena&Sponge&Front&BaseCap).
destruct(Yc3Z input ctxt s0 k d c D At Dec)as(bb&PtrB&_&_&_&Gap).
unfold Yn in PtrB;rewrite Hp in PtrB;injection PtrB as<-;fold si in Gap.
rewrite Yo in Gap by(change(w2n Yy)with 2952790016 in BaseCap;change(dimword 64)with 18446744073709551616;lia).
assert(SiFit:w2n si+96<=w2n Yy)by lia.
assert(PlGap:w2n si<=w2n pl).
{ unfold pl;pose proof(YaAI si(n2w 96)ltac:(lia)ltac:(rewrite word_sub_w2n;[change(96<=w2n Yy-w2n si);lia|apply WORD_LS;lia]))as Space;change(w2n si+96<=w2n(Yab si(n2w 96)))in Space;lia. }
exists t;split;[exact Rt|];split;[exact(YI _ _ _ _ Hash Mh)|];split;[exact AtArena|];split;[exact Sponge|];split;[lia|];split;[exact PlGap|];split;[exact A|];split;[unfold Ya;rewrite(proj1(YyH _ _ _ _ Hash));exact Sih|].
split;[rewrite Saved by lia;exact Obj|];split;[rewrite Saved by lia;exact Raw|].
intros a AboveSi Inside;apply Saved;lia.
Qed.
End QdpZ.
Module Qdpa.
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
Import QN QT QU QaM Qdc Qbe QJ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdpR QdpQ Qav QwZ Qbp QbH.
Definition attempt_body:=Yh guestFn_run_attempt.
Definition forwards_attempt_input(q:prog 64):=forall F(s u:state 64 F)p si,code s=Yi ->Ya s(strlit "si")si ->reached q s p u ->transaction_array_mark p=true ->exists b,reached attempt_body b p u/\Ya b(strlit "si")si/\memory b=memory s/\globals b=globals s/\code b=code s/\ memaddrs b=memaddrs s.
Lemma forwards_attempt_here:forwards_attempt_input attempt_body.
Proof. intros F s u p si C Si Path _;exists s;repeat split;assumption. Qed.
Lemma forwards_decl k sh e q:k<>strlit "si" ->forwards_attempt_input q ->forwards_attempt_input(Dec k sh e q).
Proof.
intros Ne Next F s u p si C Si Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- &_)|(x&z&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst;lazymatch type of Tail with reached _ ?en _ _=>exact(Next F en u p si C ltac:(apply Yat;assumption)Tail Mark)end.
Qed.
Lemma forwards_left q rest:excludes_site transaction_array_mark outside_array_callers rest=true ->forwards_attempt_input q ->forwards_attempt_input(Seq q rest).
Proof.
intros Ex Next F s u p si C Si Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- &_)|(x&z&Edge&Tail)];[discriminate Mark|].
assert(Cz:code z=Yi)by(eapply YfB;eassumption).
inversion Edge;subst;[eapply Next;eassumption|].
pose proof(YaU _ _ array_excluded_callers _ _ _ _ Cz Ex Tail);congruence.
Qed.
Lemma forwards_entry {F} f child sh(s u:state 64 F)si pc ls rt p:FLOOKUP Yi f=Some([(strlit "si",One)],(child,sh)) ->forwards_attempt_input child ->code s=Yi ->Ya s(strlit "si")si ->QJ.entry_call s f[loc "si"]pc ls rt ->reached pc(set_locals ls(dec_clock s))p u ->transaction_array_mark p=true ->exists b,reached attempt_body b p u/\Ya b(strlit "si")si/\memory b=memory s/\globals b=globals s/\code b=code s/\ memaddrs b=memaddrs s.
Proof.
intros Fn Next C Si(vs&Args&Look&_)Tail Mark;cbn[extra.OPT_MMAP loc eval]in Args;rewrite Si in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as Body L S;subst pc ls rt|discriminate].
lazymatch type of Tail with reached _ ?en _ _=>exact(Next F en u p si C eq_refl Tail Mark)end.
Qed.
Lemma forwards_handler dst tag key handler f child sh:FLOOKUP Yi f=Some([(strlit "si",One)],(child,sh)) ->forwards_attempt_input child ->excludes_site transaction_array_mark outside_array_callers handler=true ->forwards_attempt_input(panLang.Call(Some(dst,Some(tag,(key,handler))))f[loc "si"]).
Proof.
intros Fn Next Ex F s u p si C Si Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- &_)|(x&z&Edge&Tail)];[discriminate Mark|].
assert(Cz:code z=Yi)by(eapply YfB;eassumption).
inversion Edge;subst;[eapply forwards_entry;eassumption|pose proof(YaU _ _ array_excluded_callers _ _ _ _ Cz Ex Tail);congruence].
Qed.
Lemma forwards_binding key sh f child rt q:FLOOKUP Yi f=Some([(strlit "si",One)],(child,rt)) ->forwards_attempt_input child ->transaction_array_mark(DecCall key sh f[loc "si"]q)=false ->excludes_site transaction_array_mark outside_array_callers q=true ->forwards_attempt_input(DecCall key sh f[loc "si"]q).
Proof.
intros Fn Next NotHere Ex F s u p si C Si Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- &_)|(x&z&Edge&Tail)];[congruence|].
assert(Cz:code z=Yi)by(eapply YfB;eassumption).
inversion Edge;subst;[eapply forwards_entry;eassumption|pose proof(YaU _ _ array_excluded_callers _ _ _ _ Cz Ex Tail);congruence].
Qed.
End Qdpa.
