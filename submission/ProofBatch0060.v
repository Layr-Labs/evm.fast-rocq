From Candidate Require Import ProofBatch0059 ProofBatch0047 ProofBatch0029 ProofBatch0033 ProofBatch0022 ProofBatch0035 ProofBatch0004 ProofBatch0000 ProofBatch0014 ProofBatch0024 ProofBatch0015 ProofBatch0013 ProofBatch0034 ProofBatch0018 ProofBatch0046 ProofBatch0049 ProofBatch0023 ProofBatch0050 ProofBatch0040 ProofBatch0009 ProofBatch0026 ProofBatch0001 ProofBatch0005 ProofBatch0044 ProofBatch0053 ProofBatch0052 ProofBatch0042 ProofBatch0006 ProofBatch0041 ProofBatch0008 ProofBatch0028 ProofBatch0056 ProofBatch0045 ProofBatch0037 ProofBatch0012 ProofBatch0038 ProofBatch0007 ProofBatch0030 ProofBatch0031 ProofBatch0043 ProofBatch0003 ProofBatch0019 ProofBatch0048 ProofBatch0016 ProofBatch0010 ProofBatch0017 ProofBatch0011 ProofBatch0025 ProofBatch0032 ProofBatch0039 ProofBatch0036 ProofBatch0051 ProofBatch0055 ProofBatch0027 ProofBatch0054.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit.
From Galette.HOL.src.list.src.list Require extra.
From InitE.InitE Require SourceSemantics Parameters Challenge NatE Observations SubmissionModel.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.coretypes Require option.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics Require ast.

Module Qb8S.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbNt QbNu QbJh QfM QbmR QbqO QdB QbY QPi Qan QaP QQ QT QN QU QJ Qao Qa3 Qaa Qad Qae QfQ QcF QaS Qah Qc8 Qba.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Ast.
Import QbWR QgH QbWS QbI0 QbFM Qam QbCy Qd9 QcJ Qgv Qab.
Import Qb8R QfV QdP QNm QeF Qf6 Qgc QZ Qfr QY.
Import extra.
Import SourceSemantics.
Import QcgO Qa2T Qgy Qch Qax Qfl QaU Qaf QG Qaj Qau Qac.
Import Qbv6 QbyX Qdl2 QcDH QcB Qa35.
Local Opaque guestAst.
Import QbaK Qcm Qih Qbv2 QdC Qai Qav.
Import lemmas.
Theorem YgaM input ctxt s0 k en caller site ls:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->reached QG.entry_call start YfU en ->
lreach YfU en site caller ->YJ site(strlit "build_mpt_indexed")Y61 ->
QJ.entry_call caller(strlit "build_mpt_indexed")Y61(Yh guestFn_build_mpt_indexed)ls One ->
(exists si pl count(hdr:word 64),Ya en(strlit "si")si /\memory en si=Word pl /\memory en(pl+n2w 56)%w=Word count /\
Ya caller(strlit "nwd")count /\w2n count<=2^32 /\w2n YF<=w2n(pl+n2w 56)%w /\
w2n(pl+n2w 56)%w+8<=w2n hdr /\Yho start(pl+n2w 56)%w /\
(forall rv fin,evaluate(YfU,en)=(Some(panSem.Return rv),fin) ->YaG(w2n hdr)(globals fin) /\memory fin(pl+n2w 56)%w=Word count)) /\Ybok start caller Y61.
Proof.
intros D start Sites At Lex Site Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yb56 start en M(Yad _ _ _ D)At)as Layout.
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(YaJe start en(proj1 M)At)as(h & bindings & rt & To & Act & Eq).
destruct(Ybf4 input ctxt s0 k h D To)
as(hdr & si & pl & arr & n & Ptr & Cap & Table & Si & Obj & Low & Room & Arr & Count & Bound & Ord & Size & Values).
destruct(YgaN input ctxt s0 k h hdr si pl D To Ptr Si Obj)
as(Digit & Gap & rows & count & Pair & CountBound & Front & Fit & Order).
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(YfU,One)))by(vm_compute;reflexivity).
assert(A:extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct(YpR h _ _ _ _ _ _ _ _[ValWord si] (YN _ _(proj1 M)_ _ To)Fn Act A)as(_ & B);subst en;subst bindings.
destruct(Yi2R input ctxt s0 k _ caller site hdr si pl arr n rows count ls D Sites At
Ptr Cap Table eq_refl Obj Low Room Arr Count Bound Ord Size Values Pair CountBound Front Fit Order Lex Site Enter)as(Num & Bounds).
destruct(YhG start M(Yad _ _ _ D)(YhK _(proj1 M)Sites))as[Prior Saved].
assert(Eq56:((pl+n2w 48)+n2w 8)%w=(pl+n2w 56)%w)by(rewrite <-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
split;[|exact Bounds];exists si,pl,count,hdr;split;[reflexivity|split;[exact Obj|split;[rewrite <-Eq56;exact(proj2 Pair)|]]].
split;[exact Num|split;[exact CountBound|split]].
- rewrite <-Eq56,Yq by(pose proof(w2n_lt hdr);lia);lia.
- assert(Off48:w2n(pl+n2w 48)%w=w2n pl+48)by(apply Yq;pose proof(w2n_lt hdr);lia).
pose proof Fit as Numeric;rewrite Off48 in Numeric.
assert(Slot:w2n(pl+n2w 56)%w=w2n pl+56)by(apply Yq;pose proof(w2n_lt hdr);lia).
split;[rewrite Slot;lia|split].
+ intros ws W;specialize(Digit ws W);rewrite Slot;lia.
+ intros rv fin Whole;split.
* eapply Ybx3;[exact(proj1 Me)|exists hdr;exact(conj Ptr(conj(N.le_refl _)Cap))|exact Whole].
* rewrite <-Eq56.
exact(proj2(YaKo input ctxt s0 k _ fin hdr si pl arr n rv 0(pl+n2w 48)%w rows count D At Ptr Cap Table eq_refl Obj Low Room Arr Count Bound Ord Size Values Pair Front Fit Order Prior Saved Whole(N.le_0_l _))).
Qed.
Theorem YeAI input ctxt s0 k en caller site ls:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->reached QG.entry_call start YfU en ->
lreach YfU en site caller ->YJ site(strlit "build_mpt_indexed")Y61 ->
QJ.entry_call caller(strlit "build_mpt_indexed")Y61(Yh guestFn_build_mpt_indexed)ls One ->
Ybok start caller Y61.
Proof.
intros D start Sites At Lex Here Enter;exact(proj2(YgaM input ctxt s0 k en caller site ls D Sites At Lex Here Enter)).
Qed.
End Qb8S.

Module QaMN.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaYD QcDE QcDG QaUs QbFR Qgc Qf6 Qad Qae QcF QG Qa3 QJ Qao Qaf QT QN QU Qau Qaj Qai Qac QbFY Qd9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Lemma root_handle_argument {F}(s:state 64 F)key dst ls h:
code s=Yi ->
QJ.entry_call s(strlit "mpt_root")[Var Local key;Var Local dst](Yh guestFn_mpt_root)ls One ->
Ya(set_locals ls(dec_clock s))(strlit "m")h ->Ya s key h.
Proof.
intros C Enter H;pose proof Enter as(vs & A & _).
cbn[extra.OPT_MMAP eval]in A.
destruct(FLOOKUP(locals s)key)as[v|]eqn:V;[|discriminate A].
destruct(FLOOKUP(locals s)dst)as[out|]eqn:O;[|discriminate A];injection A as <-.
destruct(YpR s _ _ _ _ _ _ _ _[v;out]C(proj2(proj2 wrapper_decls))Enter
ltac:(cbn[extra.OPT_MMAP eval];rewrite V,O;reflexivity))as(_ & ->).
unfold Ya in H;cbn[set_locals locals list.ZIP list.MAP List.map]in H;rewrite FLOOKUP_FUPDATE_LIST in H.
injection H as ->;exact V.
Qed.

Import QN8 Qa78 QNm Qb8S Qbv6 QbyX Qa35 QdB QdC QcB QQ.
Definition Yajx {F}(start:state 64 F):=forall en site caller args ls,
reached QG.entry_call start(Yh guestFn_execute_block)en ->lreach(Yh guestFn_execute_block)en site caller ->
YJ site(strlit "build_mpt_indexed")args ->QJ.entry_call caller(strlit "build_mpt_indexed")args(Yh guestFn_build_mpt_indexed)ls One ->
In args YZl ->YaNN start(set_locals ls(dec_clock caller)).
Theorem YkrU input ctxt s0 k entry site caller args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->YbPE start ->Yajx start ->
reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry ->
lreach(Yh guestFn_build_mpt_indexed)entry site caller ->YJ site(strlit "mpt_root")args ->
exists mark,Ya caller(strlit "m")mark /\YHr caller mark.
Proof.
intros D start Sites Rows Exec At Path Call.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YgLk start entry(proj1 M)At)as(body0 & u & q & c & xs & ls & To & Lex & Here & Enter & Eq & Cases).
destruct Cases as[(-> & Args)|(-> & A)].
- assert(Facts:Ybok start c xs).
{ destruct Args as[<-|[<-|[]]].
- exact(YgaL input ctxt s0 k u c q ls D To Lex Here Enter).
- exact(YeAI input ctxt s0 k u c q ls D Sites To Lex Here Enter). }
pose proof(Yfx2 start c xs ls(YcV _ _ _ _(YN _ _(proj1 M)_ _ To)Lex)Enter Facts)as F.
rewrite <-Eq in F;destruct F as(hdr & mark & arr & n & Fields & Order & Low & Cap & Table).
destruct(YhG start M(Yad _ _ _ D)(YhK _(proj1 M)Sites))as[Prior Saved].
exists mark;exact(Yjav input ctxt s0 k entry site caller args hdr mark arr n 0 D At Path Call Prior Saved Fields Order Low Cap Table(N.le_0_l _)).
- pose proof(Exec u q c xs ls To Lex Here Enter A)as F;rewrite <-Eq in F.
destruct F as(mark & arr & n & Fields & Order & Cap);exists mark.
exact(YiFI input ctxt s0 k entry site caller args mark arr n D At Path Call Rows Fields Order Cap).
Qed.
Theorem YjIl input ctxt s0 k fill:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->YbPE start ->Yajx start ->
reached QG.entry_call start(Yh guestFn__node_rlp_fill)fill ->
exists h node,Ya fill(strlit "node")node /\node<>n2w 0 /\
(YddD fill h node \/exists en site caller args,
reached QG.entry_call start(Yh guestFn_compute_state_root)en /\
lreach(Yh guestFn_compute_state_root)en site caller /\YJ site(strlit "mpt_root")args /\
((args=[Var Local(strlit "mpt");Var Local(strlit "root")] /\Ya caller(strlit "mpt")h) \/(args=[Var Local(strlit "state_mpt");Var Local(strlit "out")] /\Ya caller(strlit "state_mpt")h)) /\
Yl caller=Yl fill /\memory caller h=panSem.Word node).
Proof.
intros D start Sites Rows Inputs Visit;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YiJ9 start fill C Visit)as(root & h & node & Root & H & Dom & LoadNode & N & Nd & Frame & Typed).
exists h,node;split;[exact Nd|split;[exact N|]].
destruct(Ykty start root C Root)as(body & en & site & caller & args & ls & At & Path & Call & Enter & -> & Cases).
destruct Cases as[(-> & ->)|(-> & Cases)].
- left;apply Typed;destruct(YkrU input ctxt s0 k en site caller _ D Sites Rows Inputs At Path Call)as(mark & Mark & Handle).
pose proof(YcV _ _ _ _(YN _ _ C _ _ At)Path)as Code.
pose proof(root_handle_argument caller _ _ ls h Code Enter H)as Bound.
unfold Ya in Bound;rewrite Mark in Bound;injection Bound as <-;exact Handle.
- right;exists en,site,caller,args;refine(conj At(conj Path(conj Call(conj _(conj(eq_sym Frame)LoadNode))))).
pose proof(YcV _ _ _ _(YN _ _ C _ _ At)Path)as Code.
destruct Cases as[->| ->];[left|right];split;[reflexivity| |reflexivity|];exact(root_handle_argument caller _ _ ls h Code Enter H).
Qed.
End QaMN.

Module Qbla.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbbY Qa35 QbhH QaYC QG QJ Qao Qa3 QT QN QU Qac QQ Qau Qaj QdC QcB Qai.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QaYD QaIi QbfJ QzX QbhI.
Import Q6p QaMN Qa78.
Theorem YdF1 input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->
YbPE start ->Yajx start ->
YbQO start ->Ya6h QG.entry_call start.
Proof.
intros D start Pairs Row Entries Witness.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yad _ _ _ D)as Base.
destruct(YhG start M Base(YhK _(proj1 M)Pairs))as[Prior Saved].
apply(YjEf start(proj1 M)).
{ intros fill At;destruct(Ykss start fill M Base Prior Saved At)as(Map & Arenas & _ & Layout).
exact(conj Map(conj Arenas Layout)). }
intros fill At.
destruct(YjIl input ctxt s0 k fill D Pairs Row Entries At)
as(h & node & Node & Non & [Typed|(en & site & caller & args & En & Path & Call & Args & Eq & Word)]).
- left;exists h,node;exact(conj Node Typed).
- right;right.
destruct(YgLF start fill(proj1 M)At)as(root & handle & n & _ & _ & _ & _ & _ & N & _ & _ & Tag & _ & Miss & _ & Digest).
unfold Ya in N;rewrite Node in N;injection N as <-.
assert(Same:memory caller=memory fill)by exact(f_equal memory Eq).
destruct(Witness node h en site caller args En Path Call Args Word Non ltac:(now rewrite Same)
ltac:(now rewrite Same)ltac:(now rewrite Same))as(hp & live & kinds & Pool & In).
exists node,hp,live,kinds;exact(conj Node(conj Tag(conj(YiyM caller fill hp live kinds Eq Pool)In))).
Qed.

Import Base.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import Q22 QT Qkq Qau Qaj Qq1 QcB QQ Qkx QJ Qi1 Qq4 QqN QN QyG QYD QG QnM Q2W Qqt.

Open Scope N_scope.

Import QbhJ.
Import Qa35.
End Qbla.

Module Qdl3.
Import Base.
Import words.
Import mlstring.
Import string.
Import panSem.
Import QaQX QbqS Qa30 QaUs Q14 QL0 QQ6 QU.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YlAd `{pair_check : DescriptorPairCheck} {F}
(s t:state 64 F)h root ret arr n:
Ya s(strlit "m")h ->Ya s(strlit "root")root ->Yaue s h root ->
Yng s arr h n ->w2n arr+16*n<=w2n h ->
evaluate(YaKS,s)=(Some(panSem.Return ret),t) ->
YHr t h /\Yng t arr h n.
Proof.
intros M R Node Values Fit Run.
destruct(YhiH s t h root ret arr n M R Node Values Fit Run)as[Fields Final].
split;[apply YaBY;[|exact Fields]|exact Final].
apply(path_store_result s t h ret);[|exact Run].
exists root;split;[exact M|split;[exact R|]].
apply(proj2(Y36 s h root)).
destruct Node as(hp & live & kinds & Pool & _ & In).
exists hp,live,kinds;exact(conj Pool In).
Qed.
End Qdl3.

Module QcDI.
Import QaQX.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 Qb1T QfV QbmT QcF Qab Qaj QG QaS Qau QDv QauC.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QbFN Qc0 Qav QaEq Qam.
Import QbfE QbCc QbM9 QOc Q14 Qafr QaY QbN.
Local Opaque guestAst Yi evaluate.
Import Qcge QboM Qai QbCd.

Import QbI4 Qbk5 Qcqq Qa30 Qfh QaUs QeF Qcgc QanQ Qbjs QbmT.
Import Qa78 QbI5.
Local Opaque guestAst.
Definition Yg4E `{pair_check : DescriptorPairCheck} {F}(start:state 64 F):=forall s t h arr n ptr len ret,
reached QG.entry_call start setter_body s ->Ya s(strlit "m")h ->YHr s h ->
Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->(YuY h ptr len /\len<>n2w 0) ->
Yng s arr h n ->w2n arr+16*n<=w2n h ->
(exists out key,FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key /\w2n key+16<=w2n arr) ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->
YHr t h /\Yng t arr h n.
Theorem Yk7F input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
@Yg4E YeR6 _ start ->YbPE start.
Proof.
intros D start Effect row t h arr n i Seen Hr Typed Ar Count Ix LT Bound Room Values(key & Key & Safe)Run.
pose proof(structural_typed_handle row h Typed)as Graph.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base.
destruct(Ybu3 _ _ _ _ _ _ _ Run)as(st & last & Bind & Tail & ->).
destruct(Ya3 _ _ _ _ Tail)as(done_ & Step & Inc).
assert(Path:follows_route[binding_tail;seq_first]YkH row indexed_set_call st).
{ do 2 eexists;split;[reflexivity|split;[exact Bind|]];do 2 eexists;split;[reflexivity|split;[apply seq_left_run|split;reflexivity]]. }
pose proof(YbgF _ _ _ _ _ _ _ Seen Path)as At.
destruct(Yc1p start row st h(n2w i)M Base Seen Hr Ix Graph Path)as(H & Owned).
destruct(YbI _ _ _ _ _ Step Logic.I)as(vs & pc & ls & rt & v & mid & Args & Look & Call & _ & EndState).
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof(Yai _ _ _ _ _ _ _ _ _ C YaGw Look)as ->.
assert(Enter:QJ.entry_call st(strlit "mpt_set")YbsK setter_body ls rt)by(exists vs;split;[exact Args|split;[exact Look|eapply YkY;exact Step]]).
assert(Visit:reached QG.entry_call start setter_body(set_locals ls(dec_clock st)))by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
assert(ArgLocal:forall k,k<>strlit "klen" ->FLOOKUP(locals st)k=FLOOKUP(locals row)k).
{ destruct Path as(b & en & [= <-] & Bind0 & b2 & en2 & [= <-] & Edge & _ & <-);inversion Edge;subst.
destruct(YoS _ _ _ _ _ _ _ _ _ _ index_encoder_path(YN _ _(proj1 M)_ _ Seen)Bind0)as(pc0 & ls0 & rt0 & val & z & _ & _ & ->).
intros name N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Ast:Ya st(strlit "slice_arr")arr)by(unfold Ya;rewrite ArgLocal by discriminate;exact Ar).
assert(Ist:Ya st(strlit "i")(n2w i))by(unfold Ya;rewrite ArgLocal by discriminate;exact Ix).
destruct(YdAo row st h arr key(n2w i)n(YN _ _(proj1 M)_ _ Seen)Ix Key Safe Room Values
Typed Path)as(Fst & Vst & Gl).
destruct(YcHe start row YkH M Base eq_refl Seen)as(out & dst & Hash & Dst & Range);rewrite Key in Dst;injection Dst as <-.
assert(Ord:exists out key,FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals st)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key /\w2n key+16<=w2n arr)by(exists out,key;rewrite Gl;auto).
destruct(YdAp st arr h n i ls rt C Ast Ist Vst LT Enter)as(ptr & len & Ptr & Len & Good).
pose proof(Yc9c st h(strlit "m")_ _ _ _ ls rt C H Enter)as Hin.
subst done_;destruct(YcU _ _ _ _ Inc)as(val & _ & ->).
exact(Effect(set_locals ls(dec_clock st))mid h arr n ptr len v Visit Hin(YaBY st h Owned Fst)Ptr Len Good Vst Room Ord Call).
Qed.
End QcDI.

Module QcVB.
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
Import QN QaB QU Qpk QaQX Qan QaqJ Q8n Q28 Qfh Qa30 Qbz QaM QQ QbI5 Qdl3 QbqS Qaf QpS QJ QaX QcDI QwB QcCS QbWp QCa QyT QG QcUE QaUs QcCZ Qfx.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition YeBJ `{pair_check : DescriptorPairCheck} {F}(start:state 64 F):=forall(s t:state 64 F)h node vp vl arr count,
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YCc s ->
Ya s(strlit "m")h ->Ya s(strlit "root")node ->Y03 s h ->memory s h=Word node ->node<>n2w 0 ->(theWord(memory s node)=n2w 2 \/theWord(memory s node)=n2w 3) ->
YHr s h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vl ->YuY h vp vl ->Yng s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(YCc,s)=(None,t) ->exists r,Ya t(strlit "m")h /\Ya t(strlit "root")r /\Yaue t h r /\Yng t arr h count.
Theorem Yk7Q `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h arr n old ptr len:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y2g s ->
Ya s(strlit "m")h ->Ya s(strlit "root")old ->memory s h=Word old ->Y03 s h ->YHr s h ->
Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->YuY h ptr len ->len<>n2w 0 ->
Yng s arr h n ->w2n arr+16*n<=w2n h ->YeBJ start ->
evaluate(Y2g,s)=(None,t) ->exists r,Ya t(strlit "m")h /\Ya t(strlit "root")r /\Yaue t h r /\Yng t arr h n.
Proof.
intros M B At H R Cell Paths Typed P L Range Nonzero V Room Internal Run.
destruct(decide(old=n2w 0))as[->|Nz].
{ apply(YhiJ start s t h arr n M B At H R Paths);[exists ptr,len;auto|exact Run]. }
assert(Pos:(n2w 0<+len)%w=true).
{ apply WORD_LO;change(0<w2n len);destruct(N.eq_dec(w2n len)0)as[Eq|Ne];[exfalso;apply Nonzero;rewrite <-(n2w_w2n len),Eq;reflexivity|lia]. }
assert(Ptr:ptr<>n2w 0).
{ intro Eq;subst ptr;destruct(proj2 Range Pos)as(_ & Lo & _);change(w2n YF<=0)in Lo;vm_compute in Lo;lia. }
let g:=eval hnf in Y2g in lazymatch g with If ?guard _ _=>change(evaluate(If guard YBp YCc,s)=(None,t))in Run;
assert(G:eval s guard=Some(ValWord(n2w 0)))end.
{ cbn[eval extra.OPT_MMAP asm.word_cmp];rewrite P,L;cbn[ValWord];assert(X:bool_decide(ptr=n2w 0)=false)by(destruct(bool_decide(ptr=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]);assert(Y:bool_decide(len=n2w 0)=false)by(destruct(bool_decide(len=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]);rewrite X,Y;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ G))as Visit;rewrite(Yn1 _ _ _ _ G)in Run.
destruct(decide(theWord(memory s old)=n2w 1))as[Tag|Other].
- exact(YhiL start s t h old ptr len arr n M B Visit H R Paths Cell Nz Tag Typed P L Range V Room Run).
- assert(Tags:theWord(memory s old)=n2w 2 \/theWord(memory s old)=n2w 3).
{ destruct Typed as(hp & r & live & kinds & (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _) & (_ & _ & Edges) & Stored & Member).
rewrite Cell in Stored;injection Stored as <-;destruct Member as[Z|In];[contradiction|].
pose proof(proj1(Graph old In))as Tag;specialize(Edges old In);destruct(kinds old);cbn[YnA]in Tag;intuition congruence. }
exact(Internal s t h old ptr len arr n M B Visit H R Paths Cell Nz Tags Typed P L Range V Room Run).
Qed.
Theorem Yg4v `{pair_check : DescriptorPairCheck} {F}(start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->YeBJ start ->Yg4E start.
Proof.
intros M B Internal s t h arr n ptr len ret At H Typed Ptr Len(Valid & Nz)V Size(out & dst & O & D & OL & DL)E.
pose proof(structural_typed_handle s h Typed)as Own.
destruct(YaZo _ _ _ _ _ _ _ _ E)as(en & last & Edge & Tail & ->).
pose proof(YezY start s en h M B At H Own Edge)as(Hm & Data).
pose proof(Yg5e start s setter_body M B eq_refl At out O)as Sponge.
assert(WS:Ygm out<=w2n arr)by(unfold Ygm;apply N.max_lub;lia).
destruct(YhiI start s en h arr n out M B At H Typed V O WS Size Edge)as(Fields & Ven).
assert(Args:Ya en(strlit "vptr")ptr /\Ya en(strlit "vlen")len).
{ destruct(YoS _ _ _ _ _ _ _ _ _ _ setter_binding_path(YN _ _(proj1 M)_ _ At)Edge)as(pc & ls & rt & val & z & _ & _ & ->).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
pose proof(reached_child _ _ _ _ _ _ At Edge)as RootSite.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & end_ & Read & Rest & ->).
destruct(YES _ _ _ _ _ _ _ _ _ RootSite Tail)as(v2 & z & Read2 & _ & Parent & _).
rewrite Read in Read2;injection Read2 as <-.
destruct(YaEa en v Read)as(handle & old & Handle & Cell & ->).
unfold Ya in Handle;rewrite Hm in Handle;injection Handle as <-.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>destruct(YaB p q st end_ ret eq_refl Rest)as(before & Step & Store)end.
pose proof(reached_child _ _ _ _ _ _ Parent(seq_left_run _ _ _))as Site.
assert(Data':Y03(set_var(strlit "root")(ValWord old)en)h).
{ destruct Data as(hpv & o0 & d0 & root & sec & live & kinds & key & sz & Graph & Pair & More).
exists hpv,o0,d0,root,sec,live,kinds,key,sz;split;[exact Graph|split;[|exact More]].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pair. }
assert(HH:Ya(set_var(strlit "root")(ValWord old)en)(strlit "m")h)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hm).
assert(RR:Ya(set_var(strlit "root")(ValWord old)en)(strlit "root")old)by reflexivity.
destruct Args as(PtrE & LenE).
set(row:=set_var(strlit "root")(ValWord old)en)in *.
assert(Args':Ya row(strlit "vptr")ptr /\Ya row(strlit "vlen")len)by(unfold row,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct(Yk7Q start row before h arr n old ptr len M B Site HH RR Cell Data' (YaBY row h(YeqD row h Data')Fields) (proj1 Args') (proj2 Args')Valid Nz Ven Size Internal Step)as(r & Hafter & Rafter & Node & Vafter).
exact(YlAd before end_ h r ret arr n Hafter Rafter Node Vafter Size Store).
Qed.
End QcVB.

Module QbfK.
Import Base.
Import words.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QcVB QcDI Qa78 QcUN QcUM QaQX QQ QG QN QU Qaj Qau Qao QaSn.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem YfVy `{pair_check : DescriptorPairCheck} {F}(start:state 64 F):
YeBJ start.
Proof.
intros s t h node vp vl arr count M B At H Old Own Cell Nz Tags Typed P L Range Values Room Run.
exact(Yf01 false start s t h node vp vl arr count(n2w 0)
M B At H Old Own Cell Nz Tags Typed P L Range Values Room(N.le_0_l _)I
(Yf00 false start h(n2w 0)arr count M B)Run).
Qed.

Theorem Ycpx input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
YbPE(set_clock k s0).
Proof.
intros D;apply(Yk7F input ctxt s0 k D).
apply Yg4v.
- exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
- exact(Yad _ _ _ D).
- apply YfVy.
Qed.
End QbfK.

Module Qa2U.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qah QJ QN Qba Qfl Qmb QaNP.
Definition YU0:=strlit "wd_rlp_slices".
Local Definition Yd9B f:=Ydm f && negb(bool_decide(f=strlit "payload_header")).
Local Example withdrawals_closed:
forallb(entry_ok YU0 Yd9B)(functions guestAst)=true /\
keeps_key YU0 Yd9B YKl=true /\
keeps_key YU0 Yd9B(YaMt Yyk)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem YiFS {F}(header last resumed caller:state 64 F)r site:
code header=Yi -> code resumed=Yi ->
evaluate(YKl,header)=(r,last) ->
FLOOKUP(globals resumed)YU0=FLOOKUP(globals last)YU0 ->
reached(YaMt Yyk)resumed site caller ->
FLOOKUP(globals caller)YU0=FLOOKUP(globals header)YU0.
Proof.
intros C C' Run Resume Path. destruct withdrawals_closed as(Closed & Tail & Cont).
rewrite(proj2(Yam _ _ Closed _ _ _ _ C' Cont Path)),Resume.
exact(Yao _ _ Closed(_,header)C Tail _ _ Run).
Qed.
End Qa2U.

Module QaNh.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ Qbk QaVV QaU Qfl QN QG QaB Qax Qa2U QaOx Qab Qam Qey QdB Qaf QfH Qbi.
Local Definition YcHW(p:prog 64):=match p with
|panLang.Call _ f _=>bool_decide(f=strlit "execute_block")|_=>false end.
Local Example header_before_execute:
YeS Yav0 QG.entry_call=[Yyk] /\
forallb(cut_entry Yav0 YcHW(fun _=>true))(functions guestAst)=true /\
Ye0 Yav0 YcHW(fun _=>true)QG.entry_call=true /\
Ye0 Yav0 YcHW(fun _=>true)YoP=false /\
forallb(YaE YcHW YUQ)(functions guestAst)=true /\
excludes_site YcHW YUQ YfU=true.
Proof. vm_compute;repeat split;reflexivity. Qed.





Import Qe7 Qfs QaNP Qgo Qag.
Local Definition YcfV(p:prog 64):=match p with
|Seq(Call _ f(Var Global k::_))_=>bool_decide(f=strlit "build_mpt_indexed" /\k=strlit "wd_rlp_slices")
|_=>false end.
Local Definition YdyH f:=Yane f && negb(bool_decide(f=strlit "execute_block")).
Local Example withdrawals_spine:
forallb(YaE YcfV YdyH)(functions guestAst)=true /\
checked_spine YcfV YdyH YfU=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem YerP {F}(en rows caller h fin:state 64 F)ret site:
code en=Yi ->reached YfU en YKl rows ->
evaluate(YfU,en)=(Some(panSem.Return ret),fin) ->
reached constructor_tail(set_var(strlit "hdr")ret(set_locals(locals h)fin))site caller ->
FLOOKUP(globals caller)YU0=FLOOKUP(globals rows)YU0.
Proof.
intros C At Run Path. destruct withdrawals_spine as(Closed & Spine).
pose proof(YSE YcfV YdyH Closed YfU Spine en rows YKl C At eq_refl)as P.
destruct(evaluate(YKl,rows))as[result last]eqn:E.
destruct(YrI _ _ _ _ _ P _ _ E)as(t & Whole & Same).
rewrite Run in Whole;injection Whole as <- <-.
unfold Yx in Same;injection Same as Mem G.
eapply(YiFS rows last(set_var(strlit "hdr")ret(set_locals(locals h)fin))caller _ site);[exact(YN _ _ C _ _ At)|exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)|exact E| |exact Path].
change(FLOOKUP(globals fin)YU0=FLOOKUP(globals last)YU0);rewrite G;reflexivity.
Qed.
Import Qwe Qdf Qav.
Fixpoint returned_tail(mark:prog 64->bool)(p:prog 64):option(prog 64):=
if mark p then Some p else match p with
|Dec _ _ _ q|DecCall _ _ _ _ q=>returned_tail mark q
|Seq a q=>if ordinary_with_bytes a then returned_tail mark q else None
|_=>None end.
Lemma Yczq {F} mark p target:returned_tail mark p=Some target ->
forall root(start s t:state 64 F)ret,reached root start p s ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last,reached root start target u /\ evaluate(target,u)=(Some(panSem.Return ret),last).
Proof.
induction p;intros Check root start st fin ret Path Run;
cbn[returned_tail]in Check;
match type of Check with context[if ?test then _ else _]=>destruct test eqn:Test in Check end;
try solve[injection Check as <-;eauto];try discriminate.
- destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Path Run)as(v & last & _ & _ & R & E & _).
eapply IHp;eassumption.
- destruct(ordinary_with_bytes p1)eqn:Fall;[|discriminate].
destruct(Qav.Ydl p1 p2 st fin ret(fun x y v E=>YfQ p1 Fall x y _ E)Run)as(mid & A & B).
eapply IHp2;[exact Check|eapply reached_child;[exact Path|eapply seq_right_run;exact A]|exact B].
- destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Path Run)as(vs & b & ls & rt & val & z & last & _ & _ & _ & _ & R & E & _).
eapply IHp;eassumption.
Qed.
Local Example withdrawals_on_return:
returned_tail YcfV YfU=Some YKl.
Proof. vm_compute;reflexivity. Qed.



Import Qb0 Qah QQ.
End QaNh.

Module Qcq2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qa2U QaNh QaNP QbyX Qb8S QNm Qb0 QQ Qaj Qau Qaf QJ QG Qa3 QaM Qfs QcB Qav QaB Qc0 Qgu Qam QdB Qaa QT QN Qan Qad Qae QeF Qf6 QcF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YefS {F} mark target(u:state 64 F)p s:
caller_path mark target u p s ->forall root st,lreach root st p s ->lreach root st target u.
Proof.
induction 1;intros root st Hit;try exact Hit.
all:apply IHcaller_path;eapply lrs;[exact Hit|];econstructor;eassumption.
Qed.
End Qcq2.

Module QbWT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS.
Import QFQ Qam QaS QbY Qlb QcI.
Import Qf1 Qef.

Import QfM QnH.
Import Qgm Qbk3 QaM QfV QfQ QdB Qab.
Import Qfs QgO Qgo.
Import QgQ QbRQ QaNh QcG Qd8 Qct QeS QaNP QbyX Qaj QU.
Local Definition Yebe(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "nwd")|_=>false end.
Local Example withdrawal_count_path:
prefix_target Yebe[strlit "wr"]YbSE=Some Yv8 /\
YBT YbSE=true /\
forallb(YaE Yebe Qct.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem YexY {F}(s t rows:state 64 F)hdr ret:
mapped s ->Yo s hdr ->w2n hdr<=w2n Yy ->
evaluate(YfU,s)=(Some(panSem.Return ret),t) ->
reached YfU s YKl rows ->
exists dst arr,Ya rows(strlit "wr")dst /\
FLOOKUP(globals rows)(strlit "wd_rlp_slices")=Some(ValWord arr) /\
w2n hdr<=w2n dst /\ w2n dst+32<=w2n arr /\ w2n arr<=w2n Yy.
Proof.
intros M H Cap Run Hit;destruct withdrawal_root_steps as(A & B & Closed).
destruct(checked_prefix _ _ _ _ first_byte_site _ _ _ _ _(reached_root _ _)Run)as(first & lastb & Rb & _ & Byte).
destruct(Y9I _ _ _ _ _ _ Byte)as(c & Put & More).
assert(Rc:reached YfU s byte_tail c)by(eapply reached_child;[exact Rb|apply seq_right_run,Put]).
destruct(checked_prefix _ _ _ _ A _ _ _ _ _ Rc More)as(entry & z & At & _ & Body).
assert(Floor:YaG(w2n hdr)(globals entry)).
{ destruct payload_floor_checks as(_ & Marks & Pure & No);destruct permanent_sponge_checks as(C & _).
refine(Ym0 YfU s(w2n hdr) (proj1 M)_ YdeZ Closed Marks Pure _ _ entry At eq_refl).
- intros q y args Visit Here;pose proof(YaT _ _ C _ _ _ _(proj1 M)No Visit)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Off.
- exists hdr;exact(conj H(conj(N.le_refl _)Cap)). }
destruct Floor as(dst & Ptr & Low & Fit).
destruct(YaQF s entry z YfU(strlit "wr")YbSE 32 dst ret(path_mapped _ _ _ _ M At)Ptr Fit ltac:(vm_compute;reflexivity)At Body)as(bound & fin & Site & Mb & L & _ & Globals & Room & Limit & Tail).

destruct withdrawal_count_path as(WP & Flow & Obs).
destruct(checked_prefix _ _ _ _ WP YbSE bound bound fin ret(reached_root _ _)Tail)
as(post & last & Path & Slots & E).
assert(W:Ya post(strlit "wr")dst)by(unfold Ya;rewrite(Slots _(or_introl eq_refl)),L,FLOOKUP_UPDATE;reflexivity).
set(next:=Yaa dst(n2w 32)).
assert(Hp:Yo bound next)by(unfold Yo;rewrite Globals,FLOOKUP_UPDATE;reflexivity).
pose proof(Yo8 Yebe YbSE bound post Yv8(w2n next)Obs(proj1 Mb)Flow
(ex_intro _ next(conj Hp(conj(N.le_refl _)Limit)))Path eq_refl)as HpPost.
destruct(YcSL post last next dst ret(path_mapped _ _ _ _ Mb Path)HpPost W E)
as(arr & top & count & u & end_ & Pub & Phase & Count & Arr & Nwd & Wr & _ & Fits & CapTop & _).
assert(U:u=rows).
{ destruct QaNh.withdrawals_spine as(Cl & Sp).
apply(Yble _ _ Cl YfU s u rows YKl Sp(proj1 M)eq_refl);
[exact(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Path Pub))|exact Hit]. }
subst u;exists dst,arr;split;[exact Wr|split;[exact Arr|unfold next in *;lia]].
Qed.
End QbWT.

Module QcVC.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QU QcB QY.
Import Ast.
Import SourceSemantics.
Import QcqK Qgc QT QJ QG Qai Qf6 Qad QcF QaS Qan QeF Qfr QbaK QZ QcJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YhRh input ctxt s0 k s t hdr dst lower ret mark arr n:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_build_mpt_indexed)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Y7W s mark arr n ->(0<n ->Yw9 start hdr arr) ->
(0<n ->w2n YF<=w2n arr) ->YaG(w2n hdr)(globals s) ->
Ycw s hdr ->Ya s(strlit "out")dst ->
(w2n arr+16*n<=w2n dst \/w2n dst+32<=w2n arr) ->w2n dst+32<=dimword 64 ->
evaluate(Yh guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->
lower<=clock t ->Yod t arr mark n.
Proof.
intros D start At Prior Saved Call Order Floor Alloc Tab Out Apart Fit Run Time j J.
pose proof Call as(_ & _ & _ & _ & Room & Values).
destruct(Values j J)as(ptr & len & P & L & R).
set(slot:=(arr+n2w(16*j))%w).
assert(S:w2n slot=w2n arr+16*j)by(unfold slot;apply Yq;pose proof(w2n_lt mark);lia).
assert(Len:(slot+n2w 8)%w=YpN arr j).
{ unfold YpN,slot;rewrite <-WORD_ADD_ASSOC,word_add_n2w;reflexivity. }
assert(Ord:Yw9 start hdr slot).
{ destruct(Order ltac:(lia))as[Low|Keys];[left;lia|right;intros key H;specialize(Keys key H);lia]. }
destruct(Yf9g input ctxt s0 k s t hdr dst lower ret mark arr n slot ptr len
D At Prior Saved Call Order Ord ltac:(specialize(Floor ltac:(lia));lia)ltac:(lia)
(conj P(eq_ind_r(fun a=>memory s a=Word len)L Len))Alloc Tab Out ltac:(lia)Fit Run Time)as(P2 & L2).
exists ptr,len;rewrite Len in L2;auto.
Qed.
End QcVC.

Module QcgP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qa2U QaNh QaNP QbyX Qb8S QNm Qb0 QQ Qaj Qau Qaf QJ QG Qa3 QaM Qfs QcB Qav QaB Qc0 Qgu Qam QdB Qaa QT QN Qan Qad Qae QeF Qf6 QcF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qcq2 QbWT QcVC Qa2T Qbv6 QdC Qe7 Qgc Qd9 Qab QdP QY Qaj Qau QU.
Theorem YkQf input ctxt s0 k en rows ret last:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->reached QG.entry_call start YfU en ->
reached YfU en YKl rows ->evaluate(YKl,rows)=(Some(panSem.Return ret),last) ->
exists after hdr mark arr n,reached QG.entry_call start YKl rows /\
FLOOKUP(globals rows)YU0=Some(ValWord arr) /\
evaluate(panLang.Call(Some(None,None))(strlit "build_mpt_indexed")Y61,rows)=(None,after) /\
reached QG.entry_call start YI2 after /\Yo rows mark /\ Ya rows(strlit "nwd")(n2w n) /\ w2n YF<=w2n arr /\ n<=2^32 /\w2n arr+16*n<=w2n mark /\Yod after arr mark n /\
(0<n ->Yw9 start hdr arr) /\Ycw rows hdr /\w2n mark<=w2n Yy.
Proof.
intros D start Sites En Hit Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YN _ _(proj1 M)_ _ En)as Ce.
destruct QaNh.withdrawals_spine as(Closed & Spine).
pose proof(YSE _ _ Closed _ Spine en rows YKl Ce Hit eq_refl)as P.

destruct(YrI _ _ _ _ _ P _ _ Run)as(fin & Whole & Same).
destruct(YaJe start en(proj1 M)En)as(h & bindings & rt & To & Act & Eq).
destruct(Ybf4 input ctxt s0 k h D To)
as(base & si & pl & tx & count & Base & Cap0 & Tab0 & _).
assert(BaseEn:Yo en base)by(rewrite Eq;exact Base).
destruct(YexY en fin rows base ret(path_mapped _ _ _ _ M En)BaseEn Cap0 Whole Hit)
as(dst & array & Dest & Array & Dlow & Apart & End).
pose proof(YefS _ _ _ _ _ P _ _(lr0 _ _))as Lex.
set(call:=panLang.Call(Some(None,None))(strlit "build_mpt_indexed")Y61).
change(evaluate(Seq call YI2,rows)=(Some(panSem.Return ret),last))in Run.
destruct(YaB call _ rows last ret eq_refl Run)as(mid & Called & _).
destruct(YbI _ _ _ _ _ Called Logic.I)as(vs & b & ls & sh & v & u & Args & Look & Body & _ & Mid).
assert(Cr:code rows=Yi)by exact(YN _ _ Ce _ _ Hit).
assert(Entry:QJ.entry_call rows(strlit "build_mpt_indexed")Y61(Yh guestFn_build_mpt_indexed)ls One).
{ exists vs;split;[exact Args|split;[|exact(YkY _ _ _ _ Called)]].
unfold lookup_code in Look|-*;rewrite Cr,builder_decl in Look|-*;destruct(_ && _)%bool;congruence. }
pose proof(lrs _ _ _ _ _ _ Lex(l_seql call YI2 rows))as CallSite.
destruct(YeAI input ctxt s0 k en rows call ls D Sites En CallSite ltac:(split;reflexivity)Entry)
as(hdr & mark & arr & n & out & A & Hp & Bound & Room & Values & Order & Low & Cap & Table).

assert(ArgVals:arr=array /\out=ValWord dst /\ Ya rows(strlit "nwd")(n2w n)).
{ unfold Y61 in A;cbn[OPT_MMAP eval]in A;rewrite Array,Dest in A.
unfold Ya;destruct(FLOOKUP(locals rows)(strlit "nwd"));[injection A;intros;subst;auto|discriminate]. }
destruct ArgVals as[-> [-> Nwd]].
pose proof(Yn _ _ _ _ _ _ En Hit)as Rows.
assert(Site:reached QG.entry_call start call rows)by(eapply reached_child;[exact Rows|apply seq_left_run]).
assert(Enter:reached QG.entry_call start(Yh guestFn_build_mpt_indexed)(set_locals ls(dec_clock rows))).
{ eapply reached_child;[exact Site|apply called_run with(rt:=One);exact Entry]. }
assert(B:b=Yh guestFn_build_mpt_indexed /\sh=One).
{ unfold lookup_code in Look;rewrite Cr,builder_decl in Look;destruct(_ && _)%bool;split;congruence. }
destruct B as[-> ->].
destruct(YpR rows _ _ _ _ _ _ _ _ _ Cr builder_decl Entry A)as(_ & EqLs);subst ls.
destruct(YhG start M(Yad _ _ _ D)(YhK _(proj1 M)Sites))as[Pr Sv].
assert(Front:w2n YF<=w2n array)by(destruct Tab0 as(bs & tab & _ & _ & Bot & Gap & Fit & _);lia).
exists mid,hdr,mark,array,n;split;[exact Rows|split;[exact Array|split;[exact Called|]]].
split;[eapply reached_child;[exact Rows|apply seq_right_run;exact Called]|].
split;[exact Hp|];split;[exact Nwd|];split;[exact Front|];split;[exact Bound|split;[exact Room|split;[|auto]]].
subst mid;unfold Yod;cbn[set_locals memory].
eapply(YhRh input ctxt s0 k _ u hdr dst 0 v mark array n D Enter Pr Sv).
- unfold Y7W;split;[exact Hp|split;[reflexivity|split;[reflexivity|exact(conj Bound(conj Room Values))]]].
- exact Order.
- auto.
- exists mark;exact(conj Hp(conj Low Cap)).
- exact Table.
- reflexivity.
- right;exact Apart.
- pose proof(w2n_lt Yy);lia.
- exact Body.
- lia.
Qed.
End QcgP.

Module Qdl4.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import list.
Import QcCP Qad QaX.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import QcF QbY QaM ProtectedGlobal Qa2 QPi Qav.
Import QcqD Qb8w Q3z QaL Qee Qff.
Theorem Yi2A {F}(s t:state 64 F)base hp n dst hdr:
mapped s ->YIS s YNx YPS ->Yo s hp ->w2n hp<=w2n Yy ->
FLOOKUP(locals s)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) ->Ya s(strlit "rh")dst ->
n<=5 ->w2n hdr<=w2n base ->w2n base+80<=w2n hp ->w2n dst+32<=dimword 64 ->
Y8Q s base n(w2n hp) ->w2n YF<=w2n base ->
evaluate(discard "compute_requests_hash" header_request_args,s)=(None,t) ->globals t=globals s /\forall a,YaLY hdr a ->(w2n a+8<=w2n dst \/w2n dst+32<=w2n a) ->memory t a=memory s a.
Proof.
intros M SG H Cap Reqs Dest Small Low Room Fit Prefix Before E.
destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & z & Args & Look & Run & _ & ->).
unfold header_request_args,loc in Args;cbn[OPT_MMAP eval]in Args;rewrite Reqs,Dest in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "compute_requests_hash")=Some([(strlit "arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_compute_requests_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
Ltac param st := unfold st,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
destruct(YgTp entry z base hp n dst hdr rv M SG H Cap ltac:(param entry)ltac:(param entry)ltac:(param entry)
Small Before Room ltac:(lia)Fit Prefix Run)as(G & W).
exact(conj G W).
Qed.
Theorem Yi1Y {F}(s t:state 64 F)dst ret:
mapped s ->YbY s Yc3 Yc2 YF ->
Ya s(strlit "bh")dst ->w2n dst+32<=dimword 64 ->
evaluate(header_final_keccak,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(locals s)(strlit "h")=Some ret /\forall a,w2n YF<=w2n a ->(w2n a+8<=w2n dst \/w2n dst+32<=w2n a) ->memory t a=memory s a.
Proof.
intros M(St & Pad & As & Ap & Rs & Rp)Dst Fit E.
destruct(YaB(discard "keccak256" header_keccak_args)_ _ _ _ eq_refl E)as(u & Hash & End).
pose proof(Yhv _ _ _ _ Hash)as Lu.
assert(Len:exists n,eval s(YkL(strlit "pl")72)=Some(ValWord n)).
{ destruct(YbI _ _ _ _ _ Hash Logic.I)as(vs & pc & ls & sh & rv & z & Args & _).
unfold header_keccak_args in Args;cbn[OPT_MMAP]in Args;destruct(eval s(YkL(strlit "pl")64))in Args;[|discriminate Args].
destruct(eval s(YkL(strlit "pl")72))as[value|]eqn:V in Args;[|discriminate Args].
destruct(Yhm s _ _ V)as(w & Eq);exists w;rewrite Eq in V;exact V. }
destruct Len as(n & Len).
rewrite evaluate_eqn in End;cbn[evaluate_body eval loc]in End;rewrite Lu in End.
destruct(FLOOKUP(locals s)(strlit "h"))as[val|]eqn:H in End;[|discriminate End];destruct(_<=?_)in End;[injection End as <- <-|discriminate End].
split;[exact H|intros a Above Apart].
apply(YbmN s u(YkL(strlit "pl")64)(YkL(strlit "pl")72)(loc "bh")_ _ dst n(proj1 M)St Pad Dst Len As Ap ltac:(pose proof(w2n_lt YF);lia)ltac:(pose proof(w2n_lt YF);lia)Fit Hash(Yij a(memory s a))).
- unfold YxZ,Yh8,YnM;cbn[Yij cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
End Qdl4.

Module Qdl5.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.
Local Opaque guestAst Yi evaluate.
Import QaSY QaTD QL0 Qwe QAg QwB.
Import QbL Qat QaXI Qgh QaSm QaJ.
Import QaWD Qa1L.
Import Qmj QcJ QapR Q1f Qc0 Qav QlM.
Import Qa0S Qa1M.
Import Qa2P Qaj7 QHX Qa5f Qa3W Qa3X Qa9j.
Import Qai QEE Qam Qa72 Qa3Z QaVU QOc QanQ QamS Qad Qo5 Qdw.
Import QbmU Qgm QboO Qgo QfV QfO QfM Qfl QdB Qey.
Import QbCg.
Import Qgu QbWm QaW.
Import Qb10 Qanw.
Definition after_request_encoding:=match YI2 with DecCall _ _ _ _ q=>q|_=>Skip end.
Import Qdl4 Qb8w QcqD QbWC Qb16 Qaoz QxL Qx4 QbY QeF Qfr Qgc QZ Qav QaP.
Theorem YlNO {F}(start s t:state 64 F)mark arr nwd rh bh ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YI2 s ->
YaG(w2n mark)(globals s) ->w2n YF<=w2n arr ->w2n arr+16*nwd<=w2n mark ->
Ya s(strlit "rh")rh ->Ya s(strlit "bh")bh ->w2n rh+32<=w2n arr ->w2n bh+32<=w2n arr ->
Yod s arr mark nwd ->evaluate(YI2,s)=(Some(panSem.Return ret),t) ->
Yod t arr mark nwd.
Proof.
intros M0 Base At(base & Hp & Low & Limit)Front Room Rh Bh Rfit Bfit Values E.
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct(Yry _ _ _ _ _ _ _ _ _ _(reached_root _ _)E)as(vs & pc & ls & sh & val & z & fin & Args & Look & Enter & Call & X & Site & Tail & ->).
assert(Fn:FLOOKUP Yi(strlit "encode_execution_requests")=Some([(strlit "rq",One)],(Yh guestFn_encode_execution_requests,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdwC en z base val M Hp Limit Call)as(n & top & Bound & -> & Hz & Range & Pref & Keys & Older)end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in * end.

pose proof(Yn _ _ _ _ _ _ At Site)as Pub.
pose proof(YdRY start u M0 Base Pub)as SG.
pose proof(YdRX start u M0 Base Pub)as Layout.
assert(R:Ya u(strlit "rh")rh)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Rh).
assert(B:Ya u(strlit "bh")bh)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Bh).
destruct(YaB(discard "compute_requests_hash" header_request_args)header_final_keccak u fin ret eq_refl Tail)as(y & SHA & Kec).
destruct(Yi2A u y base top n rh mark(path_mapped _ _ _ _ M0 Pub)SG Hz(proj2 Range)
eq_refl R Bound Low(proj1 Range)ltac:(pose proof(w2n_lt arr);lia)Pref ltac:(lia)SHA)as(G & Wsha).
assert(By:Ya y(strlit "bh")bh)by(unfold Ya;rewrite(Yhv _ _ _ _ SHA);exact B).
assert(Ly:YbY y Yc3 Yc2 YF)by(unfold YbY;rewrite G;exact Layout).
destruct(Yi1Y y fin bh ret(YP _ _ _ _ SHA(path_mapped _ _ _ _ M0 Pub))
Ly By ltac:(pose proof(w2n_lt arr);lia)Kec)as(_ & Wkeccak).
assert(Same:forall a,w2n arr<=w2n a ->w2n a+8<=w2n mark ->memory fin a=memory s a).
{ intros a Lo Hi;rewrite Wkeccak by(try right;lia);rewrite Wsha by(first[split;lia|right;lia]);apply Older;lia. }
change(Yod fin arr mark nwd).
intros j J;destruct(Values j J)as(ptr & len & P & L & Rest).
exists ptr,len;split;[rewrite Same;try exact P|split;[rewrite Same;try exact L|exact Rest]];
unfold YpN;rewrite Yq by(pose proof(w2n_lt mark);lia);lia.
Qed.
End Qdl5.

Module QcDJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS.
Import QFQ Qam QaS QbY Qlb QcI.
Import Qf1 Qef.

Import QfM QnH.
Import Qgm Qbk3 QaM QfV QfQ QdB Qab.
Import Qfs QgO Qgo.
Import QgQ QbRQ QaNh QcG Qd8 Qct QeS QaNP QbyX Qaj QU.
Import QbWT QbWD Qcw QdP Qcq2 Qa3.
Local Definition at_count(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "nwd")|_=>false end.
Local Example digest_count_path which:
prefix_target at_count[YaGG which] (YaUU which)=Some Yv8 /\
YBT(YaUU which)=true /\
forallb(YaE at_count Qct.writer_family)(functions guestAst)=true /\
returned_tail QaNh.YcfV Yv8=Some YKl /\
checked_spine QaNh.YcfV QaNh.YdyH Yv8=true /\
keeps_local(YaGG which)Yv8 && nobind(YaGG which)Yv8=true /\
keeps_local(strlit "wr")Yv8 && nobind(strlit "wr")Yv8=true.
Proof. destruct which;vm_compute;repeat split;reflexivity. Qed.

Theorem YdCO {F} which(s t rows:state 64 F)hdr ret:
mapped s ->Yo s hdr ->w2n hdr<=w2n Yy ->
evaluate(YfU,s)=(Some(panSem.Return ret),t) ->
reached YfU s YKl rows ->
exists dst arr,Ya rows(YaGG which)dst /\
FLOOKUP(globals rows)(strlit "wd_rlp_slices")=Some(ValWord arr) /\
w2n hdr<=w2n dst /\ w2n dst+32<=w2n arr /\ w2n arr<=w2n Yy.
Proof.
intros M H Cap Run Hit;destruct(digest_steps which)as(A & B & Closed).
destruct(checked_prefix _ _ _ _ first_byte_site _ _ _ _ _(reached_root _ _)Run)as(first & lastb & Rb & _ & Byte).
destruct(Y9I _ _ _ _ _ _ Byte)as(c & Put & More).
assert(Rc:reached YfU s byte_tail c)by(eapply reached_child;[exact Rb|apply seq_right_run,Put]).
destruct(checked_prefix _ _ _ _ A _ _ _ _ _ Rc More)as(entry & z & At & _ & Body).
assert(Floor:YaG(w2n hdr)(globals entry)).
{ destruct payload_floor_checks as(_ & Marks & Pure & No);destruct permanent_sponge_checks as(C & _).
refine(Ym0 YfU s(w2n hdr) (proj1 M)_(YcOp which)Closed Marks Pure _ _ entry At ltac:(destruct which;reflexivity)).
- intros q y args Visit Here;pose proof(YaT _ _ C _ _ _ _(proj1 M)No Visit)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Off.
- exists hdr;exact(conj H(conj(N.le_refl _)Cap)). }
destruct Floor as(dst & Ptr & Low & Fit).
destruct(YaQF s entry z YfU(YaGG which) (YaUU which)32 dst ret(path_mapped _ _ _ _ M At)Ptr Fit ltac:(vm_compute;reflexivity)At Body)as(bound & fin & Site & Mb & L & _ & Globals & Room & Limit & Tail).

destruct(digest_count_path which)as(WP & Flow & Obs & RP & Sp0 & Keep & KeepWr).
destruct(checked_prefix _ _ _ _ WP(YaUU which)bound bound fin ret(reached_root _ _)Tail)
as(post & last & Path & Slots & E).
assert(W:Ya post(YaGG which)dst)by(unfold Ya;rewrite(Slots _(or_introl eq_refl)),L,FLOOKUP_UPDATE;destruct which;reflexivity).
set(next:=Yaa dst(n2w 32)).
assert(Hp:Yo bound next)by(unfold Yo;rewrite Globals,FLOOKUP_UPDATE;reflexivity).
pose proof(Yo8 at_count(YaUU which)bound post Yv8(w2n next)Obs(proj1 Mb)Flow
(ex_intro _ next(conj Hp(conj(N.le_refl _)Limit)))Path eq_refl)as HpPost.
destruct QaNh.withdrawals_spine as(Cl & Sp).
assert(Unique:forall u,reached Yv8 post YKl u ->u=rows).
{ intros u Pub;apply(Yble _ _ Cl YfU s u rows YKl Sp(proj1 M)eq_refl);
[exact(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Path Pub))|exact Hit]. }
destruct(Yczq _ _ _ RP _ post post last ret(reached_root _ _)E)as(again & fin2 & Pub & _).
pose proof(YSE _ _ Cl Yv8 Sp0 post again YKl(proj1(path_mapped _ _ _ _ Mb Path))Pub eq_refl)as P.
pose proof(YefS _ _ _ _ _ P _ _(lr0 _ _))as Lex.
pose proof(YiQ _ _ _ _ _ Keep Lex)as KeyEq.
pose proof(YiQ _ _ _ _ _ KeepWr Lex)as WrEq.
pose proof(Unique again Pub)as U1;subst again.
destruct(YexY s t rows hdr ret M H Cap Run Hit)as(wd & arr & Wr & Arr & Dlow & Apart & End).
assert(Wpost:Ya post(strlit "wr")wd)by(unfold Ya in *;rewrite <-WrEq;exact Wr).
destruct(YcSL post last next wd ret(path_mapped _ _ _ _ Mb Path)HpPost Wpost E)
as(arr2 & top & count & u & end_ & Pub2 & _ & _ & Arr2 & _ & _ & _ & Fits & _).
pose proof(Unique u Pub2)as U2;subst u;rewrite Arr in Arr2;injection Arr2 as <-.
exists dst,arr;split;[unfold Ya;rewrite KeyEq;exact W|split;[exact Arr|unfold next in *;lia]].
Qed.
End QcDJ.

Module Qcq3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qa2U QaNh QaNP QbyX Qb8S QNm Qb0 QQ Qaj Qau Qaf QJ QG Qa3 QaM Qfs QcB Qav QaB Qc0 Qgu Qam QdB Qaa QT QN Qan Qad Qae QeF Qf6 QcF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qcq2 Qe7 Qab QdP Qd9 QY QU QaS Qih.
Definition YgH8 {F}(start en fin:state 64 F)(n:N):=
exists si pl(hdr:word 64),Ya en(strlit "si")si /\memory en si=Word pl /\memory en(pl+n2w 56)%w=Word(n2w n) /\
w2n YF<=w2n(pl+n2w 56)%w /\w2n(pl+n2w 56)%w+8<=w2n hdr /\Yho start(pl+n2w 56)%w /\
YaG(w2n hdr)(globals fin) /\memory fin(pl+n2w 56)%w=Word(n2w n).
Theorem YjDz input ctxt s0 k en fin ret rows after n:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->reached QG.entry_call start YfU en ->
reached YfU en YKl rows ->
evaluate(YfU,en)=(Some(panSem.Return ret),fin) ->
evaluate(panLang.Call(Some(None,None))(strlit "build_mpt_indexed")Y61,rows)=(None,after) ->
Ya rows(strlit "nwd")(n2w n) ->YgH8 start en fin n.
Proof.
intros D start Sites En Hit Whole Called Num.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ C _ _ En)as Ce.
destruct QaNh.withdrawals_spine as(Closed & Spine).
pose proof(YSE _ _ Closed _ Spine en rows YKl Ce Hit eq_refl)as P.
pose proof(YefS _ _ _ _ _ P _ _(lr0 _ _))as Lex.
set(call:=panLang.Call(Some(None,None))(strlit "build_mpt_indexed")Y61).
destruct(YbI _ _ _ _ _ Called Logic.I)as(vs & b & ls & sh & v & u & Args & Look & Body & _ & Mid).
assert(Cr:code rows=Yi)by exact(YN _ _ Ce _ _ Hit).
assert(Entry:QJ.entry_call rows(strlit "build_mpt_indexed")Y61(Yh guestFn_build_mpt_indexed)ls One).
{ exists vs;split;[exact Args|split;[|exact(YkY _ _ _ _ Called)]].
unfold lookup_code in Look|-*;rewrite Cr,builder_decl in Look|-*;destruct(_ && _)%bool;congruence. }
pose proof(lrs _ _ _ _ _ _ Lex(l_seql call YI2 rows))as CallSite.
destruct(YgaM input ctxt s0 k en rows call ls D Sites En CallSite ltac:(split;reflexivity)Entry)
as[(si & pl & count & hdr & Si & Obj & Original & Nwd & _ & Front & Room & Digit & Kept)_].
unfold Ya in Num,Nwd;rewrite Num in Nwd;injection Nwd as <-.
exists si,pl,hdr;exact(conj Si(conj Obj(conj Original(conj Front(conj Room(conj Digit(Kept ret fin Whole))))))).
Qed.
End Qcq3.

Module Qcq4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qa2U QaNh QaNP QbyX Qb8S QNm Qb0 QQ Qaj Qau Qaf QJ QG Qa3 QaM Qfs QcB Qav QaB Qc0 Qgu Qam QdB Qaa QT QN Qan Qad Qae QeF Qf6 QcF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qcq2 QbWT QcVC Qbv6 QdC Qe7 Qgc Qd9 Qab QdP QY Qaj Qau QU.
Import QcgP Qdl5 QcDJ QbWD QcG Qct QcI QaS Qa0 Qcm QbO QeY Qba Qah Qd8 Qag Qax Qa2T QaP.
Local Definition Yfrz(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "encode_execution_requests")|_=>false end.
Local Example withdrawals_heap_returns:
forallb(YaE Yfrz Qct.writer_family)(functions guestAst)=true /\
YBT YKl=true.
Proof. vm_compute;split;reflexivity. Qed.

Import Qcq3.
Theorem Ye1w input ctxt s0 k en fin ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->reached QG.entry_call start YfU en ->
evaluate(YfU,en)=(Some(panSem.Return ret),fin) ->
exists rows arr n hdr mark,reached YfU en YKl rows /\
FLOOKUP(globals rows)YU0=Some(ValWord arr) /\
Ya rows(strlit "nwd")(n2w n) /\n<=2^32 /\w2n YF<=w2n arr /\
w2n arr+16*n<=w2n mark /\w2n mark<=w2n Yy /\
(0<n ->Yw9 start hdr arr) /\Ycw rows hdr /\(exists bs,FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs) /\w2n bs<=w2n arr) /\YaG(w2n mark)(globals fin) /\(Yod fin arr mark n /\ YgH8 start en fin n).
Proof.
intros D start Sites En Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M En)as Me.
destruct(Yczq _ _ _ QaNh.withdrawals_on_return _ en en fin ret(reached_root _ _)Run)
as(rows & last & Hit & E).
destruct(YkQf input ctxt s0 k en rows ret last D Sites En Hit E)
as(after & hdr & mark & arr & n & Rows & Addr & Called & After & Hp & Num & Front & Bound & Room & Values & Order & Table & Cap).
destruct QaNh.withdrawals_spine as(Closed & Spine).
pose proof(YSE _ _ Closed _ Spine en rows YKl(proj1 Me)Hit eq_refl)as P.
destruct(YrI _ _ _ _ _ P _ _ E)as(z & Whole & Same);rewrite Run in Whole;injection Whole as <-.
unfold Yx in Same;injection Same as Mem G.
destruct(YaJe start en(proj1 M)En)as(h & bindings & rt & To & Act & Eq).
destruct(Ybf4 input ctxt s0 k h D To)
as(base & si & pl & tx & count & Base & Cap0 & Tab0 & _).
assert(BaseEn:Yo en base)by(rewrite Eq;exact Base).
destruct(YdCO true en fin rows base ret Me BaseEn Cap0 Run Hit)as(rh & arr1 & R & A1 & RhBase & Rlow & _).
destruct(YdCO false en fin rows base ret Me BaseEn Cap0 Run Hit)as(bh & arr2 & B & A2 & _ & Blow & _).
change(FLOOKUP(globals rows)(strlit "wd_rlp_slices")=Some(ValWord arr))in Addr;rewrite Addr in A1,A2;injection A1 as <-;injection A2 as <-.
set(call:=panLang.Call(Some(None,None))(strlit "build_mpt_indexed")Y61)in *.
assert(FinHeap:YaG(w2n mark)(globals fin)).
{ rewrite G;eapply(Yhk YKl rows last(w2n mark)ret(YN _ _(proj1 Me)_ _ Hit));[reflexivity|reflexivity|reflexivity|exists mark;exact(conj Hp(conj(N.le_refl _)Cap))|exact E]. }
change(evaluate(Seq call YI2,rows)=(Some(panSem.Return ret),last))in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Called in E.
assert(Visit:reached YKl rows YI2 after)by(eapply reached_child;[apply reached_root|eapply seq_right_run;exact Called]).
destruct withdrawals_heap_returns as(Obs & Flow).
pose proof(Yo8 Yfrz YKl rows after YI2(w2n mark)Obs
(YN _ _(proj1 Me)_ _ Hit)Flow(ex_intro _ mark(conj Hp(conj(N.le_refl _)Cap)))Visit eq_refl)as Floor.
assert(Local:locals after=locals rows)by exact(Yhv _ _ _ _ Called).
assert(Rh:Ya after(strlit "rh")rh)by(unfold Ya;rewrite Local;exact R).
assert(Bh:Ya after(strlit "bh")bh)by(unfold Ya;rewrite Local;exact B).
assert(Bs:exists bs,FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs) /\w2n bs<=w2n arr).
{ destruct Tab0 as(bs & tab & B0 & _ & _ & Gap & Fit & _).
exists bs;split;[|lia].
rewrite(Yao _ _(proj1 block_pointer_after_init)(YfU,en)(proj1 Me)eq_refl _ _ Run).
rewrite Eq;exact B0. }
exists rows,arr,n,hdr,mark;split;[exact Hit|split;[exact Addr|split;[exact Num|split;[exact Bound|split;[exact Front|split;[exact Room|split;[exact Cap|split;[exact Order|split;[exact Table|split;[exact Bs|];split;[exact FinHeap|]]]]]]]]]].
split.
2:{ exact(YjDz input ctxt s0 k en fin ret rows after n D Sites En Hit Run Called Num). }
unfold Yod;rewrite Mem;exact(YlNO start after last mark arr n rh bh ret M
(Yad _ _ _ D)After Floor Front Room Rh Bh Rlow Blow Values E).
Qed.
End Qcq4.

Module QboZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB Qey QfP QaZ Q6N.
Local Definition YbYG(p:prog 64):=match p with Call _ f _=>bool_decide(f=strlit "execute_block")|_=>false end.
Local Example outside_constructor:forallb(YaE YbYG YUQ)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition Ya32(ds:list lexical_edge)(from target:prog 64):=forall F(s sys:state 64 F),
code s=Yi ->reached from s YoP sys ->
exists t,follows_route ds from s target t /\reached target t YoP sys.
Lemma Ycms ds a b target:YbYG(Seq a b)=false ->excludes_site YbYG YUQ a=true ->
Ya32 ds b target ->Ya32(seq_second::ds)(Seq a b)target.
Proof.
intros Off Ex Next F s sys C R;destruct(Ya5 _ _ _ _ R)as[(Eq & _)|(q & t & Edge & Tail)].
{ assert(M:YbYG YoP=true)by reflexivity;congruence. }
inversion Edge;subst;[pose proof(YaT _ _ outside_constructor _ _ _ _ C Ex Tail);discriminate|].
destruct(Next F _ sys(Ye5 _ _ _ _ C Edge)Tail)as(last & Path & Rest).
exists last;split;[eexists;eexists;split;[reflexivity|split;[exact Edge|exact Path]]|exact Rest].
Qed.
Lemma YfVz ds key sh f args q target:YUQ f=true ->
Ya32 ds q target ->Ya32(binding_tail::ds)(DecCall key sh f args q)target.
Proof.
intros Allowed Next F s sys C R;destruct(Ya5 _ _ _ _ R)as[(Eq & _)|(cmd & t & Edge & Tail)];[discriminate Eq|].
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(Yeh _ _ outside_constructor _ _ _ _ _ _ C E Allowed)as No end.
pose proof(YaT _ _ outside_constructor _ _ _ _(Ye5 _ _ _ _ C Edge)No Tail);discriminate.
- destruct(Next F _ sys(Ye5 _ _ _ _ C Edge)Tail)as(last & Path & Rest).
exists last;split;[eexists;eexists;split;[reflexivity|split;[exact Edge|exact Path]]|exact Rest].
Qed.
Lemma Ycmt p:Ya32[]p p.
Proof. intros F s sys C R;exists s;split;[split;reflexivity|exact R]. Qed.
Theorem YiFu:Ya32 YcDR Yqq YtF.
Proof. unfold YcDR;repeat first[apply Ycmt|apply Ycms;[reflexivity|vm_compute;reflexivity|]|apply YfVz;[reflexivity|]]. Qed.
Theorem YiFt:Ya32 YcFa YtF YnQ.
Proof. unfold YcFa;repeat first[apply Ycmt|apply Ycms;[reflexivity|vm_compute;reflexivity|]|apply YfVz;[reflexivity|]]. Qed.
End QboZ.

Module Qdl6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QaZ QbB Qd3 QaN Qa5 QA4 Qdz Qmb.
Open Scope N_scope.
Import Qo4 Qdb Qbz.
Import QaF4 QJF QcB QaL QaS QZ Quu Qae.
Import QbR QdB QcJ.
Import QaB Qgs QaOx QaGT Qci Qd5 Qbu.
Import Qgq QaU6 QaNQ QawY.
Import QaY QcN QaM Qe7 Qag Qcv QaZ Qa8 QU.
Import Qc2 Qa2 Qa0 Q6N QaUt QbY QaTF QhD QbL Qab QbP.
Import extra.
Import Qah Qba Qmv Qaa ProtectedGlobal Qan QfP QaKw Qgz QcF Qai Qw7 QaN Qb8G.
Import QboZ QaB.
Theorem YiFP {F}(start s sys:state 64 F)(hdr:word 64)lower:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yqq s ->
reached Yqq s YoP sys ->
YaG(w2n hdr)(globals s) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock sys ->
exists t,reached QG.entry_call start YtF t /\reached Yqq s YtF t /\reached YtF t YoP sys /\
Y7 t /\YaG(w2n hdr)(globals t) /\FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si") /\
(forall a,w2n YF<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a) .
Proof.
intros M Base At Sys(floor & Ptr & Low & Cap)Prior Saved Cut.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YiFu F s sys(proj1 Ms)Sys)as(t & Path & End).
assert(To:reached Yqq s YtF t).
{ destruct Path as(q1 & t1 & _ & E1 & q2 & t2 & _ & E2 & q3 & t3 & _ & E3 & q4 & t4 & _ & E4 & q5 & t5 & _ & E5 & Eq & Final);subst.
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3]|exact E4]|exact E5]. }
destruct(Yb0l start s lower M Base Prior Saved At ltac:(pose proof(YaH _ _ _ _ Sys);lia))as(hp & fp & sp & P & O).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
pose proof(Yb0m start s M Base At)as Scratch.
destruct allocated_hash_route as(U & Slot & Check & Pure).
pose proof(Yre _ _ _ _(strlit "si")s t U eq_refl(proj1 Ms)Path)as Si.
destruct Path as(q & b & [= <-] & Al & q2 & u & [= <-] & Ha & Steps).
destruct(YoS[seq_second;binding_tail;seq_second;seq_second]YapI _ _ _ _ _ YtF s b U(proj1 Ms)Al)
as(pc & ls & rt & ret & mid & (vs & Args & L & _) & Run & ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-;rewrite(proj1 Ms)in L.
destruct(YAB _ _ _ _(dec_clock s)mid hp fp sp ret(proj1 Ms)P O L Run)as(-> & Fit & Pm & Om & Mem).
lazymatch type of Ha with child_run _ ?en _ _=>set(b:=en)in * end.
assert(Hash:evaluate(discard "header_hash"[loc "hdr";loc "bh"],b)=(None,u))by(inversion Ha;subst;assumption).
assert(Mb:mapped b)by(exact(YP _(set_locals ls(dec_clock s))_ _ Run Ms)).
assert(Sc:YbY b Yc3 Yc2 YF).
{ destruct Scratch as(S & Pa & Rest);split;[|split;[|exact Rest]];change(globals b)with(globals mid);
[rewrite(Qa2.Ybw(strlit "keccak_st")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock s))mid _(proj1 Ms)Run);exact S |rewrite(Qa2.Ybw(strlit "keccak_pad")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock s))mid _(proj1 Ms)Run);exact Pa]. }
assert(Bh:Ya b(strlit "bh")hp)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(next:=Yaa hp(n2w 32))in *;change(w2n hp+32<=w2n next)in Fit.
destruct(YbHI b u(loc "hdr")(loc "bh")next fp sp Yc3 Yc2 YF hp Mb Pm Om Sc Bh ltac:(pose proof(w2n_lt next);lia)Hash)as(Pu & Su & W).
assert(Tail:unique_route[binding_tail;seq_second;seq_second]YapI Ybps YtF)by(exact(proj2(proj2 U))).
pose proof(YP _ _ _ _ Hash Mb)as Mu.
destruct(YfW _ _ _ _ _(YxG _ _ _ _ _ _ _ Tail Check(proj1 Mu)Steps))as(end_ & Prefix & Mg).
assert(Same:Yx t=Yx u)by(rewrite <-Mg;exact(Yf6 _ Ybmr _ Pure u end_ _(proj1 Mu)Prefix)).
pose proof(f_equal fst Same)as Mt;pose proof(f_equal snd Same)as Gt;change(memory t=memory u)in Mt;change(globals t=globals u)in Gt.
assert(Keep:forall a,w2n YF<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a A B;rewrite Mt,W by lia;change(memory mid a=memory s a);rewrite Mem;reflexivity).
exists t;split;[exact(Yn _ _ _ _ _ _ At To)|split;[exact To|split;[exact End|split]]].
- exists next,fp,sp;split;[unfold YaL;rewrite Gt;exact Pu|exact Om].
- split.
+ exists next;rewrite Gt;split;[exact(proj1 Pu)|split;[lia|exact(proj1(proj2 Om))]].
+ exact(conj Si Keep).
Qed.
End Qdl6.

Module Qb2f.
Import Qan Qbz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QaZ QbB Qd3 QaN Qa5 QA4 Qdz Qmb.
Open Scope N_scope.
Import Qo4 Qdb Qbz.
Import QaF4 QJF QcB QaL QaS QZ Quu Qae.
Import QbR QdB QcJ.
Import QaB Qgs QaOx QaGT Qci Qd5 Qbu.
Import Qgq QaU6 QaNQ QawY.
Import QaY QcN QaM Qe7 Qag Qcv QaZ Qa8 QU.
Import Qc2 Qa2 Qa0 Q6N QaUt QbY QaTF QhD QbL Qab QbP.
Import extra.
Import Qah Qba Qmv Qaa ProtectedGlobal Qgz QcF.
Import QboZ QfP Qbi Qdl6 QaB QfH.
Theorem YiFO {F}(start b sys:state 64 F)(hdr:word 64):
mapped start ->reached QG.entry_call start YtF b ->reached YtF b YoP sys ->
Y7 b ->YaG(w2n hdr)(globals b) ->
exists s,reached QG.entry_call start YnQ s /\reached YtF b YnQ s /\reached YnQ s YoP sys /\
Y7 s /\YaG(w2n hdr)(globals s) /\FLOOKUP(locals s)(strlit "si")=FLOOKUP(locals b)(strlit "si") /\
(forall a,w2n YF<=w2n a ->w2n a+8<=w2n hdr ->memory s a=memory b a) .
Proof.
intros M V Sys(hp & fp & sp & Ptr & Order) (floor & Hp & Low & High);rewrite(proj1 Ptr)in Hp;injection Hp as <-.
pose proof(path_mapped _ _ _ _ M V)as Mb.
destruct(YiFt F b sys(proj1 Mb)Sys)as(s & Steps & End).
assert(To:reached YtF b YnQ s).
{ destruct Steps as(q1 & t1 & _ & E1 & q2 & t2 & _ & E2 & q3 & t3 & _ & E3 & q4 & t4 & _ & E4 & Eq & Final);subst.
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3]|exact E4]. }
destruct count_validation_path as(_ & U & Slot & Spine & Pure).
pose proof(Yre _ _ _ _(strlit "si")b s U eq_refl(proj1 Mb)Steps)as Si.
destruct Steps as(q & c & [= <-] & Bound & Rest).
destruct(YoS[seq_second;seq_second;seq_second] (Ylj "validate_header")_ _ _ _ _ YnQ b c U(proj1 Mb)Bound)as(pc & ls & rt & rv & mid & (vs & Args & Look & _) & Run & ->).
assert(Fn:FLOOKUP Yi(strlit "is_valid_versioned_hashes")=Some([(strlit "si",One)],(Yh guestFn_is_valid_versioned_hashes,One)))by(vm_compute;reflexivity).
pose proof(Yai b _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Init:Ya7r entry entry hp fp sp)by(split;[exact Mb|exists hp;split;[exact Ptr|split;[exact Order|split;[lia|intros;reflexivity]]]]).
destruct(Ycdw entry entry mid hp fp sp _ Init Run Logic.I)as(_ & fin & Pf & Ofn & Gr & Cells).
lazymatch type of Rest with follows_route _ _ ?cont _ _=>set(c:=cont)in * end.
assert(Mc:mapped c)by(exact(YP _(set_locals ls(dec_clock b))_ _ Run Mb)).
assert(Tail:unique_route[seq_second;seq_second;seq_second] (Ylj "validate_header")YbAT YnQ)by(exact(proj2 U)).
destruct(YfW _ _ _ _ _(YxG _ _ _ _ _ _ _ Tail Spine(proj1 Mc)Rest))as(last & Prefix & Mg).
assert(Same:Yx s=Yx mid)by(rewrite <-Mg;exact(Yf6 no_reads YgZ _ Pure c last _(proj1 Mc)Prefix)).
pose proof(f_equal fst Same)as Mem;pose proof(f_equal snd Same)as Gl;change(memory s=memory mid)in Mem;change(globals s=globals mid)in Gl.
exists s;split;[exact(Yn _ _ _ _ _ _ V To)|split;[exact To|split;[exact End|split]]].
- exists fin,fp,sp;split;[unfold YaL;rewrite Gl;exact Pf|exact Ofn].
- split;[exists fin;rewrite Gl;split;[exact(proj1 Pf)|split;[lia|exact(proj1(proj2 Ofn))]]|].
split;[exact Si|intros;rewrite Mem;apply Cells;lia].
Qed.
Import QdC QcB Qau Qbv6.

Import Qai.
Theorem YerK {F}(start resumed before:state 64 F)(floor:word 64)lower:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->lower<=clock before ->
reached QG.entry_call start constructor_tail resumed ->reached constructor_tail resumed YoP before ->
YaG(w2n floor)(globals resumed) ->
exists v,reached QG.entry_call start YnQ v /\reached constructor_tail resumed YnQ v /\reached YnQ v YoP before /\
Y7 v /\YaG(w2n floor)(globals v) /\
(forall a,w2n YF<=w2n a ->w2n a+8<=w2n floor ->memory v a=memory resumed a).
Proof.
intros M Base Pr Sv Cut At Path Heap.
change(reached(Seq Skip Yqq)resumed YoP before)in Path.
destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
- destruct(Ya5 _ _ _ _ Tail)as[(Bad & _)|(? & ? & Impossible & _)];[discriminate Bad|inversion Impossible].
- match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
assert(S:reached QG.entry_call start Yqq resumed)by(eapply reached_child;[exact At|exact Edge]).
destruct(YiFP start resumed before floor lower M Base S Tail Heap Pr Sv Cut)
as(b & V & ToB & Next & A & H & _ & W).
destruct(YiFO start b before floor M V Next A H)
as(v & Valid & ToV & Path' & Av & Hv & _ & W').
assert(From:reached constructor_tail resumed Yqq resumed)by(eapply reached_child;[apply reached_root|exact Edge]).
exists v;split;[exact Valid|];split;[exact(Yn _ _ _ _ _ _ From(Yn _ _ _ _ _ _ ToB ToV))|split;[exact Path'|split;[exact Av|split;[exact Hv|]]]].
intros a L U;rewrite W',W by assumption;reflexivity.
Qed.

Theorem YfVu {F}(start resumed before:state 64 F)(floor:word 64):
mapped start ->base_addr start=n2w sourceBase ->Ygw start ->
reached QG.entry_call start constructor_tail resumed ->reached constructor_tail resumed YoP before ->
YaG(w2n floor)(globals resumed) ->
exists v,reached QG.entry_call start YnQ v /\reached constructor_tail resumed YnQ v /\reached YnQ v YoP before /\
Y7 v /\YaG(w2n floor)(globals v) /\
(forall a,w2n YF<=w2n a ->w2n a+8<=w2n floor ->memory v a=memory resumed a).
Proof.
intros M Base Sites At Path Heap.
destruct(YhG start M Base(YhK _(proj1 M)Sites))as[Prior Saved].
exact(YerK start resumed before floor 0 M Base Prior Saved(N.le_0_l _)At Path Heap).
Qed.
End Qb2f.

Module QcgQ.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QdB QfK Qbi Qab Qam QcN Qag.
Import Qey QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qaw Qhc Qha Qhb QfP.
Import Qhe Qg8 QcM QgN Qav.
Import QboZ Qb2f QaB QfH QbCo QeY Qdq.
Theorem Ydur input ctxt s0 k v before floor low:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YnQ v ->reached YnQ v YoP before ->
Y7 v ->YaG(w2n(floor:word 64))(globals v) ->
(exists ws,FLOOKUP(globals v)Yg3=Some(ValWord ws) /\w2n ws+640<=low) ->
exists env,reached QG.entry_call start Yo0 env /\reached Yo0 env YoP before /\
YaG(w2n floor)(globals env) /\
forall a,low<=w2n a ->w2n YF<=w2n a ->w2n a+8<=w2n floor ->memory env a=memory v a.
Proof.
intros D start Visit Next(hp & fp & sp & P & O) (top & Hp & Low & High) (ws & W & Region).
rewrite(proj1 P)in Hp;injection Hp as <-.

assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(YaVZ start v M(Yad _ _ _ D)Visit)as Sc.
change(reached(Seq YK1 Yo0)v YoP before)in Next.
destruct(Ya5 _ _ _ _ Next)as[(Bad & _)|(q & u & Edge & Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaT _ _ QboZ.outside_constructor YK1 _ _ before(proj1 Ms)eq_refl Rest)as Bad;discriminate Bad.
- match goal with E:evaluate(YK1,v)=(None,_) |- _=>pose proof E as Normal;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->)end.
assert(Fn:FLOOKUP Yi(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(Yxo,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
set(en:=set_locals ls(dec_clock v))in *.
assert(At:reached QG.entry_call start Yxo en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(YkY _ _ _ _ Normal)]]. }
destruct(Ybke en mid floor ws hp fp sp rv Ms P O Low Sc(YaSw start en ws M At W)Body)as(H & Keep).
eexists;split;[eapply reached_child;[exact Visit|exact Edge]|split;[exact Rest|split;[exact H|]]].
intros a A S U;apply Keep;lia.
Qed.

Theorem YiFN input ctxt s0 k v before floor low:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YnQ v ->reached YnQ v YoP before ->
Y7 v ->YaG(w2n(floor:word 64))(globals v) ->
(exists bs,FLOOKUP(globals v)(strlit "bs")=Some(ValWord bs) /\w2n bs<=low) ->
exists env,reached QG.entry_call start Yo0 env /\reached Yo0 env YoP before /\
YaG(w2n floor)(globals env) /\
forall a,low<=w2n a ->w2n YF<=w2n a ->w2n a+8<=w2n floor ->memory env a=memory v a.
Proof.
intros D start Visit Next Arenas Floor(bs & B & Low).
destruct(Ygbi input ctxt s0 k v D Visit)as(bb & ws & Bs & W & Room).
rewrite B in Bs;injection Bs as <-.
eapply(Ydur input ctxt s0 k v before floor low D Visit Next Arenas Floor).
exists ws;split;[exact W|lia].
Qed.
End QcgQ.

Module Qb8T.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP.
Import Qhe Qg8 QcM QgN Qav.
Import Qhf Qg9 Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import QdK QmZ Qhp.
Import QboZ Qba Qey Qgq QaB Qgz Qb2f QdC QcB Qdq.
Local Example outside_execute_call:forallb(YaE QboZ.YbYG Ydm)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YcPN {F}(s t:state 64 F):
code s=Yi ->reached Yzu s YoP t ->s=t.
Proof.
intros C At;destruct(Ya5 _ _ _ _ At)as[(Bad & _)|(q & u & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
- destruct(Ya5 _ _ _ _ Tail)as[(_ & Eq)|(child & child_state & E & Rest)];[congruence|].
inversion E;subst.
match goal with A:QJ.entry_call _ _ _ _ _ _ |- _=>
pose proof(Yeh _ _ outside_execute_call _ _ _ _ _ _ C A eq_refl)as No end.
pose proof(YaT _ _ outside_execute_call _ _ _ _(Ye5 _ _ _ _ C E)No Rest)as Bad;discriminate Bad.
- pose proof(YaT _ _ outside_execute_call YamO u YoP t(Ye5 _ _ _ _ C Edge)eq_refl Tail)as Bad;discriminate Bad.
Qed.
Local Lemma YiFx:Ya32 Ya0T Yo0 Yzu.
Proof. unfold Ya0T;repeat first[apply Ycmt|apply Ycms;[reflexivity|vm_compute;reflexivity|]]. Qed.

Import Qai.
Theorem YerM {F}(start s before:state 64 F)(floor:word 64)lower:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->lower<=clock before ->
reached QG.entry_call start Yo0 s ->reached Yo0 s YoP before ->
YaG(w2n floor)(globals s) ->
YaG(w2n floor)(globals before) /\
forall a,w2n a+8<=w2n floor ->memory before a=memory s a.
Proof.
intros M Base Prior Saved Cut Site Next(ptr & Ptr & Low & High).
pose proof(YaH _ _ _ _ Next)as Time.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YaG2 start s lower M Base Prior Saved Site ltac:(lia))as(hp & fp & sp & P & O).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
destruct(YiFx _ s before(proj1 Ms)Next)as(t & Path & Rest).
pose proof(Yd3 _ _ _ _ _ Path)as At.
pose proof(YcPN t before(YN _ _(proj1 Ms)_ _ At)Rest)as ->.
destruct execute_from_setup as(_ & U & Ch & _).
destruct(YfW _ _ _ _ _(YxG _ _ _ _ _ _ _ U Ch(proj1 Ms)Path))as(last & Run & Mg).
split.
- rewrite <-(f_equal snd Mg:globals last=globals before);refine(Yp8 _(Ytr _)_(YaHI _) (before_mark(Ylj "execute_block")Yo0)_ s last None Ms _ Run Logic.I);[vm_compute;reflexivity|exists hp;exact(conj(proj1 P)(conj Low High))].
- intros a Bound;rewrite <-(f_equal fst Mg:memory last=memory before);apply(YaMq s last hp fp sp Ms P O Run);lia.
Qed.

Theorem YfVx {F}(start s before:state 64 F)(floor:word 64):
mapped start ->base_addr start=n2w sourceBase ->Ygw start ->
reached QG.entry_call start Yo0 s ->reached Yo0 s YoP before ->
YaG(w2n floor)(globals s) ->
YaG(w2n floor)(globals before) /\
forall a,w2n a+8<=w2n floor ->memory before a=memory s a.
Proof.
intros M Base Sites Site Next H.
destruct(YhG start M Base(YhK _(proj1 M)Sites))as[Prior Saved].
exact(YerM start s before floor 0 M Base Prior Saved(N.le_0_l _)Site Next H).
Qed.
End Qb8T.

Module Qb8U.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import SourceSemantics.
Import QaB Qb2f QcgQ Qb8T QQ QG QJ QcB Qfl QfH Qan QaS Qaj Qau Qaa Qih QbCq QiM QN QT QeY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yduq input ctxt s0 k resumed before(floor slot:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->reached QG.entry_call start constructor_tail resumed ->
reached constructor_tail resumed YoP before ->Yho start slot ->
w2n YF<=w2n slot ->w2n slot+8<=w2n floor ->YaG(w2n floor)(globals resumed) ->
memory before slot=memory resumed slot.
Proof.
intros D start Sites At Path Digit Front Fit Heap.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yad _ _ _ D)as Base.
destruct(YfVu start resumed before floor M Base Sites At Path Heap)
as(v & Root & _ & Next & Arenas & Floor & Earlier).
destruct(Ya7M start v YnQ M Base(YGk _ _ D)eq_refl Root)as(ws & HpW & W).
destruct(Ydur input ctxt s0 k v before floor(w2n slot)D Root Next Arenas Floor(ex_intro _ ws(conj W(Digit ws HpW))))
as(env & E & Rest & Ae & Words).
destruct(YfVx start env before floor M Base Sites E Rest Ae)as(_ & End).
rewrite(End slot Fit),(Words slot(N.le_refl _)Front Fit);apply Earlier;assumption.
Qed.
End Qb8U.

Module QbWU.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QeY QaYA QaAc QgX Qbk Qba Qfz Qaa QJ Qaf Qao Qax QaU QG Qfl QaP Qcv Qag QT QN QU QcJ Qbi Qol QY QcN Qc8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaZ QaVV.
Import SourceSemantics.
Import Qa1N Qdo QcF Qan Qad Qae QeF Qf6 Qgc QbCl Qaj QgI.
Import Qa2T QbCp Qa33 QZ QbaK.
Import Qih Qdj.
Lemma YdyL input ctxt s0 k h si pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yyk h ->Ya h(strlit "si")si ->memory h si=Word pl ->
w2n YF<=w2n si /\ w2n si+96<=w2n pl /\Yho start si /\
(forall x,FLOOKUP(globals(YcA start))(strlit "mpt_key_scratch")=Some(ValWord x) ->w2n x+16<=w2n si).
Proof.
intros D start Site Si Obj;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Ye9 _ _ _ _ _ _(proj1 header_scan_checked)C Site)as(st & Reach & Route).
destruct(YaOH input ctxt s0 k st D Reach)
as(si0 & p & fin & key & Si0 & Pl & Obj0 & Gap & Key & Front & Room & _ & _ & arr & n & Arr & Num & Bound & _).
destruct(YaBw st h p arr n(YN _ _ C _ _ Reach)Pl Arr Num ltac:(lia)Route)
as(_ & Mem & G & _ & _ & Loc).
unfold Ya in Si,Si0;rewrite Loc,Si0 in Si;injection Si as <-.
rewrite Mem,Obj0 in Obj;injection Obj as <-.
destruct(YbsZ input ctxt s0 k st D Reach)
as(si' & p' & fin' & bs & Digit & S & P & O & Bot & W & Top & (hp & Hp & Floor & Limit) & (rows & cnt & R & N & _ & Small) & _).
unfold Ya in S,P;rewrite Si0 in S;injection S as <-;rewrite Obj0 in O;injection O as <-.
split;[lia|split;[exact W|split;[exact Digit|]]].
intros x X;unfold start in X;rewrite Key in X;injection X as <-;lia.
Qed.
Import Qbv2 QdB QaS QQ Qab Qau Qam Qa2T Qbv6 Qd9 Qcm QcB QdC Qai Qav QU.
Import extra.
Theorem YgWJ input ctxt s0 k en fin ret si0 pl0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->reached QG.entry_call start YfU en ->
Ya en(strlit "si")si0 ->memory en si0=Word pl0 ->evaluate(YfU,en)=(Some(panSem.Return ret),fin) ->
exists(hdr:word 64),Yho start si0 /\w2n YF<=w2n si0 /\w2n si0+16<=w2n hdr /\
YaG(w2n hdr)(globals fin) /\memory fin si0=Word pl0.
Proof.
intros D start Sites At Input Payload Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(YaJe start en(proj1 M)At)as(h & bindings & rt & To & Act & Eq).
destruct(Ybf4 input ctxt s0 k h D To)
as(hdr & si & pl & arr & n & Ptr & Cap & Table & Si & Obj & Low & Room & Arr & Count & Bound & Ord & Size & Values).
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(YfU,One)))by(vm_compute;reflexivity).
assert(A:extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct(YpR h _ _ _ _ _ _ _ _[ValWord si] (YN _ _(proj1 M)_ _ To)Fn Act A)as(_ & B);subst en;subst bindings.
change(Some(ValWord si)=Some(ValWord si0))in Input;injection Input as <-.
change(memory h si=Word pl0)in Payload;rewrite Obj in Payload;injection Payload as <-.
destruct(YdyL input ctxt s0 k h si pl D To Si Obj)as(Front & Gap & Digit & Keys).
destruct(YhG start M(Yad _ _ _ D)(YhK _(proj1 M)Sites))as[Prior Saved].
exists hdr;split;[exact Digit|split;[exact Front|split;[lia|split]]].
- eapply Ybx3;[exact(proj1 Me)|exists hdr;exact(conj Ptr(conj(N.le_refl _)Cap))|exact Run].
- destruct(memory h(si+n2w 8)%w)as[other]eqn:Other.
exact(proj1(YaKo input ctxt s0 k _ fin hdr si pl arr n ret 0 si pl other D At Ptr Cap Table eq_refl Obj Low Room Arr Count Bound Ord Size Values(conj Obj Other)Front ltac:(lia) (or_intror Keys)Prior Saved Run(N.le_0_l _))).
Qed.
Import QbWT QaNP QcDH Qa2U.
Theorem YkNJ input ctxt s0 k en fin ret rows si0 pl0 arr0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YfU en ->Ya en(strlit "si")si0 ->memory en si0=Word pl0 ->
evaluate(YfU,en)=(Some(panSem.Return ret),fin) ->reached YfU en YKl rows ->
FLOOKUP(globals rows)YU0=Some(ValWord arr0) ->
w2n(pl0+n2w 56)%w+8<=w2n arr0.
Proof.
intros D start At Input Payload Run Hit Array.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(YaJe start en(proj1 M)At)as(h & bindings & rt & To & Act & Eq).
destruct(Ybf4 input ctxt s0 k h D To)
as(hdr & si & pl & tx & n & Ptr & Cap & Table & Si & Obj & Low & Room & _).
destruct(Yjc6 input ctxt s0 k h hdr si pl D To Ptr Si Obj)as(wr & count & _ & _ & _ & Fit & _).
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(YfU,One)))by(vm_compute;reflexivity).
assert(A:OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[OPT_MMAP eval];rewrite Si;reflexivity).
destruct(YpR h _ _ _ _ _ _ _ _ _(YN _ _(proj1 M)_ _ To)Fn Act A)as(_ & B);subst en;subst bindings.
change(Some(ValWord si)=Some(ValWord si0))in Input;injection Input as <-.
change(memory h si=Word pl0)in Payload;rewrite Obj in Payload;injection Payload as <-.
destruct(YexY _ fin rows hdr ret Me Ptr Cap Run Hit)as(dst & a & _ & Published & Before & Apart & _).
change(FLOOKUP(globals rows)(strlit "wd_rlp_slices")=Some(ValWord arr0))in Array;rewrite Array in Published;injection Published as <-.
rewrite Yq in Fit by(pose proof(w2n_lt hdr);lia).
rewrite Yq by(pose proof(w2n_lt hdr);lia);lia.
Qed.
End QbWU.

Module Qb8V.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ Qbk QaVV QaU Qfl QN QG QaB Qax Qa2U QaOx Qab Qam Qey QdB Qaf QfH Qbi.
Import extra.
Import QaNh Qd9.
Theorem Yc3R {F}(start caller:state 64 F):
code start=Yi ->reached QG.entry_call start YoP caller ->
exists h en ret fin,reached QG.entry_call start Yyk h /\
reached QG.entry_call start YfU en /\
evaluate(YfU,en)=(Some(panSem.Return ret),fin) /\
reached QG.entry_call start constructor_tail(set_var(strlit "hdr")ret(set_locals(locals h)fin)) /\
reached constructor_tail(set_var(strlit "hdr")ret(set_locals(locals h)fin))YoP caller /\ FLOOKUP(locals en)(strlit "si")=FLOOKUP(locals h)(strlit "si").
Proof.
intros C At. destruct QaNh.header_before_execute as(Unique & Closed & Good & Bad & Outside & Safe).
destruct(Yft _ _ _ Closed _ _ _ _ C Good Bad At)as(q & h & Mark & H & Path).
pose proof(Yc9 Yav0 _ _ _ _ C H Mark)as Member.
rewrite Unique in Member;destruct Member as[<-|[]].
pose proof(YN _ _ C _ _ H)as Ch.
change(reached(DecCall(strlit "hdr")One(strlit "payload_header")[Var Local(strlit "si")]constructor_tail)h YoP caller)in Path.
destruct(Ya5 _ _ _ _ Path)as[(BadEq & _)|(q & b & Edge & Tail)];[discriminate BadEq|].
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(YfU,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);pose proof(Yai _ _ _ _ _ _ _ _ _ Ch Fn L)as -> end.
pose proof(YaT _ _ Outside YfU(set_locals ls(dec_clock h))YoP caller Ch Safe Tail)as No;discriminate No.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof E as Origin;destruct E as(vs & Args & L & _);pose proof(Yai _ _ _ _ _ _ _ _ _ Ch Fn L)as -> end.
do 4 eexists;split;[exact H|split;[eapply reached_child;[exact H|eapply bound_run;exact Origin]|split;[eassumption|split;[eapply reached_child;[exact H|exact Edge]|split;[exact Tail|]]]]].
cbn[OPT_MMAP eval]in Args;destruct(FLOOKUP(locals h)(strlit "si"))as[value|]eqn:Si;[injection Args as <-|discriminate].
assert(A:OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[value])by(cbn[OPT_MMAP eval];rewrite Si;reflexivity).
destruct(YpR h _ _ _ _ _ _ _ _ _ Ch Fn Origin A)as(_ & ->);reflexivity.
Qed.
Import Qc2 QU Qb0.
Lemma YfVk {F}(s block:state 64 F)si:
code s=Yi ->child_run YoP s Yjd block ->Ya s(strlit "si")si ->Ya block(strlit "si")si.
Proof.
intros C Edge Si;inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof E as Origin;destruct E as(vs & Args & Look & Tick)end.
change(OPT_MMAP(eval s)[loc "si";loc "hdr"]=Some vs)in Args.
cbn[OPT_MMAP eval loc]in Args;rewrite Si in Args.
destruct(FLOOKUP(locals s)(strlit "hdr"))as[hdr|]eqn:H;[injection Args as <-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(Yjd,One)))by(vm_compute;reflexivity).
assert(A:OPT_MMAP(eval s)[loc "si";loc "hdr"]=Some[ValWord si;hdr])by(cbn[OPT_MMAP eval loc];rewrite Si,H;reflexivity).
destruct(YpR _ _ _ _ _ _ _ _ _ _ C Fn Origin A)as(_ & ->);reflexivity.
Qed.
End Qb8V.

Module QcDK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgq QboZ Qbz Qbi Qd9 Qb8T Qey QJ Qaf Qax Qfl QaB Qcw QaP Qao QfH Qam QN QT Qb0 Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Definition YbIs(p:prog 64):=forall F(s caller:state 64 F),
code s=Yi ->reached p s YoP caller ->
FLOOKUP(locals caller)(strlit "si")=FLOOKUP(locals s)(strlit "si").
Local Lemma Yjfo p q:excludes_site QboZ.YbYG YUQ p=true ->
keeps_local(strlit "si")p=true ->YbIs q ->YbIs(Seq p q).
Proof.
intros Ex Frame Next F s caller C R.
destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(a & u & E & Tail)];[discriminate Bad|].
inversion E;subst.
- pose proof(YaT _ _ QboZ.outside_constructor _ _ _ _ C Ex Tail)as Bad;discriminate Bad.
- match goal with W:evaluate(p,s)=(None,_) |- _=>rewrite(Next F _ caller(Ye5 _ _ _ _ C E)Tail);exact(YeV _(p,s)Frame _ _ W(or_introl eq_refl))end.
Qed.
Local Lemma Yje6 key sh f args q:YUQ f=true ->key<>strlit "si" ->
YbIs q ->YbIs(DecCall key sh f args q).
Proof.
intros Allowed Ne Next F s caller C R.
destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(a & u & E & Tail)];[discriminate Bad|].
inversion E;subst.
- match goal with Call:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(Yeh _ _ QboZ.outside_constructor _ _ _ _ _ _ C Call Allowed)as No end.
pose proof(YaT _ _ QboZ.outside_constructor _ _ _ _(Ye5 _ _ _ _ C E)No Tail)as Bad;discriminate Bad.
- rewrite(Next F _ caller(Ye5 _ _ _ _ C E)Tail);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Local Lemma input_decl key sh exp q:key<>strlit "si" ->YbIs q ->YbIs(Dec key sh exp q).
Proof.
intros Ne Next F s caller C R.
destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(a & u & E & Tail)];[discriminate Bad|].
inversion E;subst;rewrite(Next F _ caller(Ye5 _ _ _ _ C E)Tail);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Theorem YfVt:YbIs constructor_tail.
Proof.
assert(Stop:YbIs Yzu)by(intros F s caller C Path;rewrite(YcPN s caller C Path);reflexivity).
repeat first[exact Stop|apply Yjfo;[vm_compute;reflexivity|vm_compute;reflexivity|]|apply Yje6;[vm_compute;reflexivity|discriminate|]|apply input_decl;[discriminate|]].
Qed.
End QcDK.

Module QcDL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import extra.
Import Qao Qch Qax Qb0 QbyQ QcR Qc2.
Import QaB QJF QaZ Ql7.
Import QaOx QaNh Qcq4 QcgP QbWT QG QcB Qf6 QeF QcF QaS Qan Qad Qaf Qfl QfH Qaa Qaj Qau QdB QaNP Qa2U Qmb QbyX.
Import SourceSemantics.
Import Qcq3 Qb8U QbWU Qb8V QcDK.
Lemma YeV3 {F}(start en:state 64 F):mapped start ->
reached QG.entry_call start Yjd en ->
exists u,reached QG.entry_call start YoP u /\child_run YoP u Yjd en.
Proof.
intros M Site;destruct execute_entry_origins as(Decl & Parents & Calls).
destruct(Ygb Ycmo Yl2 YbYH Decl Parents QG.entry_call start en Yjd
(proj1 M)eq_refl eq_refl Site eq_refl)as(p & u & At & Edge & [Impossible|(f & args & ls & rt & Name & Actual & (vs & A & L & _) & ->)]);[discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
pose proof(YaT Yb49(fun _=>true)Calls QG.entry_call start p u(proj1 M)eq_refl At)as Good.
destruct(YdIy p args Actual Good)as(-> & ->).
exists u;exact(conj At Edge).
Qed.

Theorem YiFo input ctxt s0 k block site caller:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->reached QG.entry_call start Yjd block ->
reached Yjd block site caller ->
exists resumed before rows arr n hdr mark,
reached QG.entry_call start constructor_tail resumed /\ reached constructor_tail resumed YoP before /\ reached YoP before site caller /\
FLOOKUP(globals caller)YU0=Some(ValWord arr) /\
Ya rows(strlit "nwd")(n2w n) /\n<=2^32 /\w2n YF<=w2n arr /\
w2n arr+16*n<=w2n mark /\w2n mark<=w2n Yy /\
reached QG.entry_call start YKl rows /\(0<n ->Yw9 start hdr arr) /\
Ycw rows hdr /\(exists bs,FLOOKUP(globals resumed)(strlit "bs")=Some(ValWord bs) /\w2n bs<=w2n arr) /\YaG(w2n mark)(globals resumed) /\Yod resumed arr mark n /\ child_run YoP before Yjd block /\
(exists en si pl,reached QG.entry_call start YfU en /\Ya en(strlit "si")si /\
memory en si=Word pl /\memory en(pl+n2w 56)%w=Word(n2w n) /\memory before(pl+n2w 56)%w=Word(n2w n) /\Ya block(strlit "si")si /\memory block si=Word pl /\w2n(pl+n2w 56)%w+8<=w2n arr).
Proof.
intros D start Sites At Inside.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YeV3 start block M At)as(before & A & Edge).
destruct(Yc3R start before(proj1 M)A)as(h & en & ret & fin & H & En & Whole & Resume & To & SiCall).
set(resumed:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in *.
pose proof(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _ To Edge)Inside)as Rest.
destruct(Ye1w input ctxt s0 k en fin ret D Sites En Whole)
as(rows & arr & n & hdr & mark & Hit & Addr & Num & Bound & Front & Room & Cap & Order & Table & Bs & Heap & Values & Payload).
assert(Ptr:FLOOKUP(globals caller)YU0=FLOOKUP(globals rows)YU0)
by(exact(YerP en rows caller h fin ret site(YN _ _(proj1 M)_ _ En)Hit Whole Rest)).
destruct Payload as(si & pl & initial & Si & Obj & Count & FrontCell & Fits & Digit & InitialFloor & FinalCount).
assert(CountBefore:memory before(pl+n2w 56)%w=Word(n2w n)).
{ rewrite(Yduq input ctxt s0 k resumed before initial(pl+n2w 56)%w D Sites Resume To Digit FrontCell Fits InitialFloor);exact FinalCount. }
destruct(YgWJ input ctxt s0 k en fin ret si pl D Sites En Si Obj Whole)as(orig & SiDigit & SiFront & SiFit & SiFloor & SiValue).
assert(PtrBefore:memory before si=Word pl).
{ rewrite(Yduq input ctxt s0 k resumed before orig si D Sites Resume To SiDigit SiFront ltac:(lia)SiFloor);exact SiValue. }
assert(SiBefore:Ya before(strlit "si")si).
{ unfold Ya in *;rewrite(YfVt _ resumed before(YN _ _(proj1 M)_ _ Resume)To).
unfold resumed;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;rewrite <-SiCall;exact Si. }
pose proof(YfVk before block si(YN _ _(proj1 M)_ _ A)Edge SiBefore)as SiBlock.
assert(PtrBlock:memory block si=Word pl)by(inversion Edge;subst;exact PtrBefore).
pose proof(YkNJ input ctxt s0 k en fin ret rows si pl arr D En Si Obj Whole Hit Addr)as CountRoom.
exists resumed,before,rows,arr,n,hdr,mark;split;[exact Resume|];split;[exact To|].
split;[eapply Yn;[eapply reached_child;[apply reached_root|exact Edge]|exact Inside]|].
split;[rewrite Ptr;exact Addr|];split;[exact Num|];split;[exact Bound|];split;[exact Front|];split;[exact Room|];split;[exact Cap|].
split;[exact(Yn _ _ _ _ _ _ En Hit)|];split;[exact Order|];split;[exact Table|];split;[exact Bs|];split;[exact Heap|];split;[exact Values|];split;[exact Edge|].
exists en,si,pl;repeat first[assumption|split].
Qed.
End QcDL.

Module Qbju.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import extra.
Import Qao Qch Qax Qb0 QbyQ QcR Qc2.
Import QaB QJF QaZ Ql7.
Import QaOx QaNh Qcq4 QcgP QbWT QG QcB Qf6 QeF QcF QaS Qan Qad Qaf Qfl QfH Qaa Qaj Qau QdB QaNP Qa2U Qmb QbyX.
Import SourceSemantics.
Import Qb2f QcgQ Qb8T QcM Qfj Qef QZ Quu.
Import Qah Qc8 Qfr QHc Qbk QbB Qba QaU Qc0 QC9 Qdj.
Theorem YiFv input ctxt s0 k resumed before arr(mark:word 64)n:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->reached QG.entry_call start constructor_tail resumed ->
reached constructor_tail resumed YoP before ->w2n YF<=w2n arr ->
w2n arr+16*n<=w2n mark ->(exists bs,FLOOKUP(globals resumed)(strlit "bs")=Some(ValWord bs) /\w2n bs<=w2n arr) ->
YaG(w2n mark)(globals resumed) ->Yod resumed arr mark n ->
(forall key,FLOOKUP(globals(YcA start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr) /\ YaG(w2n mark)(globals before) /\ Yod before arr mark n.
Proof.
intros D start Sites At Path Front Room(bs & B & Low)Alloc Rows.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yad _ _ _ D)as Base.
destruct(YfVu start resumed before mark M Base Sites At Path Alloc)
as(v & V & From & Next & Arenas & Av & Wv).
assert(Bv:FLOOKUP(globals v)(strlit "bs")=Some(ValWord bs)).
{ rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)constructor_tail resumed _ v(YN _ _(proj1 M)_ _ At)eq_refl From));exact B. }
destruct(YiFN input ctxt s0 k v before mark(w2n arr)D V Next Arenas Av(ex_intro _ bs(conj Bv Low)))
as(env & E & Rest & Ae & We).
destruct(YfVx start env before mark M Base Sites E Rest Ae)as(A & W).
split.
{ intros key K;destruct validation_after_init_checked as(Closed & Init & Bad).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Init Bad V)as(q & st & Q & R & T).
pose proof(Yc9 Yd6 _ _ _ _(proj1 M)R Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YcI9 input ctxt s0 k st _ v D R T)as(kk & bb & KR & BR & Order).
fold start in KR;rewrite K in KR;injection KR as <-;rewrite Bv in BR;injection BR as <-;lia. }
split;[exact A|].
assert(Same:forall a,w2n arr<=w2n a ->w2n a+8<=w2n mark ->memory before a=memory resumed a).
{ intros a Lo Hi;rewrite W,We,Wv;auto;lia. }
intros j J;destruct(Rows j J)as(ptr & len & P & L & R);exists ptr,len.
assert(Poff:w2n(arr+n2w(16*j))%w=w2n arr+16*j)by(apply Yq;pose proof(w2n_lt mark);lia).
assert(Loff:w2n(YpN arr j)=w2n arr+(16*j+8))by(unfold YpN;apply Yq;pose proof(w2n_lt mark);lia).
rewrite !Same by lia;auto.
Qed.
Import QcDL.
Theorem YfVv input ctxt s0 k block site caller:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->reached QG.entry_call start Yjd block ->
reached Yjd block site caller ->
exists rows arr n hdr mark,
reached QG.entry_call start YKl rows /\
FLOOKUP(globals caller)YU0=Some(ValWord arr) /\
Ya rows(strlit "nwd")(n2w n) /\n<=2^32 /\w2n YF<=w2n arr /\
w2n arr+16*n<=w2n mark /\w2n mark<=w2n Yy /\(0<n ->Yw9 start hdr arr) /\
(forall key,FLOOKUP(globals(YcA start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr) /\ YaG(w2n mark)(globals block) /\Yod block arr mark n /\
(exists en si pl,reached QG.entry_call start YfU en /\Ya en(strlit "si")si /\
memory en si=Word pl /\memory en(pl+n2w 56)%w=Word(n2w n) /\memory block(pl+n2w 56)%w=Word(n2w n) /\Ya block(strlit "si")si /\memory block si=Word pl /\w2n(pl+n2w 56)%w+8<=w2n arr).
Proof.
intros D start Sites At Path.
destruct(YiFo input ctxt s0 k block site caller D Sites At Path)
as(resumed & before & rows & arr & n & hdr & mark & A & To & _ & Ptr & Count & Bound & Front & Room & Cap & Hit & Order & _ & Bs & Alloc & Values & Edge & Source).
destruct(YiFv input ctxt s0 k resumed before arr mark n D Sites A To Front Room Bs Alloc Values)as(Key & Heap & Rows).
exists rows,arr,n,hdr,mark;split;[exact Hit|];split;[exact Ptr|];split;[exact Count|];split;[exact Bound|];split;[exact Front|];split;[exact Room|];split;[exact Cap|];split;[exact Order|].
split;[exact Key|];inversion Edge;subst;exact(conj Heap(conj Rows Source)).
Qed.
End Qbju.

Module Qdl7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbR Qg3 QagF Qf5 QaL QaS QQ Qak QJ Qaf Qa3 Qd9 Qc7 QZ Qad QT QN QU Qaa Qae Qam Qao QdP QaYD QcI ProtectedGlobal QaF QaJ QY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition Ycmr(p:prog 64):=forall F(s caller:state 64 F)target args bo frame,
mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
YaG(w2n bo+88)(globals s) ->owned_below frame bo ->holds frame(memory s) ->
lreach p s target caller ->YJ target(strlit "build_mpt_indexed")args ->
exists t,reached p s Yw4 t /\lreach Yw4 t target caller /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\YaG(w2n bo+88)(globals t) /\holds frame(memory t).

Lemma YiIx off val q:off<88 ->Ycmr q ->
Ycmr(Seq(Store(Yfl(strlit "bo")off)val)q).
Proof.
intros O Next F s caller target args bo frame M Bo Floor Below Held Path Here.
destruct(lreach_seq _ _ _ _ _ Path)as[(-> & _)|[Left|(u & W & Right)]];[contradiction| |].
{ exact(False_rect _(Yfo _ _ _ _ _ _ Left Here)). }
destruct(Ybi _ _ _ _ W)as(_ & G).
assert(Word:w2n(bo+n2w off)%w=w2n bo+off).
{ destruct Floor as(h & _ & Hi & _);apply Yq;pose proof(w2n_lt h);lia. }
assert(Keep:holds frame(memory u)).
{ apply(YaHi frame bo(memory s)(memory u));[|exact Below|exact Held].
intros a A;apply(Ysh s u(Yfl(strlit "bo")off)val(bo+n2w off)%w(w2n bo)M(Ydy s _ bo off Bo));[lia|exact W|lia]. }
destruct(Next F u caller target args bo frame(YP _ _ _ _ W M)ltac:(rewrite G;exact Bo)ltac:(rewrite G;exact Floor)Below Keep Right Here)as(t & R & Rest).
exists t;split;[eapply Yn;[eapply reached_child;[apply reached_root|eapply seq_right_run;exact W]|exact R]|exact Rest].
Qed.

Lemma YfW4 kind key sh args q:YNN kind<>strlit "build_mpt_indexed" ->
Ycmr q ->Ycmr(DecCall key sh(YNN kind)args q).
Proof.
intros Ne Next F s caller target xs bo frame M Bo Floor Below Held Path Here.
destruct(lreach_first _ _ _ _ Path)as[(-> & _)|(a & u & Edge & Tail)].
{ destruct Here as[Eq _];congruence. }
pose proof(YwQ _ _ _ _ Edge)as Step;inversion Edge;subst.
match goal with C:QJ.entry_call _ _ _ _ _ _ |- _=>rename C into Call end.
match goal with W:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>rename W into Run end.
assert(Fits:forall a,cells frame a ->w2n a+8<=w2n bo+88)by(intros addr Cell;specialize(Below addr Cell);lia).
destruct(YaFL kind _ _ _ _ _ _ _(w2n bo+88)frame M Call Floor Fits Held Run)as(Floor' & Held').
pose proof(YcgA kind _ _ _ _ _ _ _(proj1 M)Call Run(strlit "bo")(or_introl eq_refl))as B.
pose proof(YP _ _ _ _ Run M)as Map.
lazymatch type of Tail with lreach _ ?st _ _=>set(resume:=st)in * end.
destruct(Next F resume caller target xs bo frame Map(eq_trans B Bo)Floor' Below Held' Tail Here)as(t & R & Rest).
exists t;split;[eapply Yn;[eapply reached_child;[apply reached_root|exact Step]|exact R]|exact Rest].
Qed.

Theorem YiFy:Ycmr YrY.
Proof.
assert(Stop:Ycmr Yw4).
{ intros F s caller target args bo frame M Bo Floor Below Held Path Here;exists s;split;[apply reached_root|auto]. }
repeat first[exact Stop|apply YiIx;[vm_compute;reflexivity|]|apply(YfW4 BlockAllocate);[discriminate|]|apply(YfW4 BlockList);[discriminate|]].
Qed.
End Qdl7.

Module Qblb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbR Qg3 QagF Qf5 QaL QaS QQ Qak QJ Qaf Qa3 Qd9 Qc7 QZ Qad QT QN QU Qaa Qae Qam Qao QdP QaYD QcI ProtectedGlobal QaF QaJ QY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qdl7 Qab Qb0 Qaa QG QJF QcL QdC QcB Qai Qas7 Qbef Qhm Qaw Qav QcJ QaX QaB Qau Qnf QlL.
Import SourceSemantics Parameters.

Lemma YiFH {F}(en caller:state 64 F)target args:
lreach Yjd en target caller ->YJ target(strlit "build_mpt_indexed")args ->
exists s,reached Yjd en Yaq s /\lreach Yaq s target caller /\
memory s=memory en /\globals s=globals en.
Proof.
intros Path Here.
destruct(lreach_first _ _ _ _ Path)as[(-> & _)|(q & t & E & Rest)];[contradiction|].
pose proof(YwQ _ _ _ _ E)as First;inversion E;subst.
destruct(lreach_first _ _ _ _ Rest)as[(-> & _)|(q & s & E2 & More)];[contradiction|].
pose proof(YwQ _ _ _ _ E2)as Second;inversion E2;subst.
eexists;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact First]|exact Second]|split;[exact More|split;reflexivity]].
Qed.

Theorem YiFA {F}(start en caller:state 64 F)target args(mark:word 64)frame:
mapped start ->base_addr start=n2w sourceBase ->Ygw start ->
reached QG.entry_call start Yjd en -> lreach Yjd en target caller ->
YJ target(strlit "build_mpt_indexed")args ->
YaG(w2n mark)(globals en) ->owned_below frame mark ->holds frame(memory en) ->
exists t bo,reached Yjd en Yw4 t /\lreach Yw4 t target caller /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n mark<=w2n bo /\YaG(w2n bo+88)(globals t) /\holds frame(memory t).
Proof.
intros M Base Sites At Path Here Floor Below Held.
destruct(YiFH _ _ _ _ Path Here)as(s & Out & Rest & Mem & G).
pose proof(Yn _ _ _ _ _ _ At Out)as Begin.
destruct(YhG _ M Base(YhK _(proj1 M)Sites))as(Stand & Pair).
assert(Arenas:Y7 s).
{ refine(YkX Yid start s Yaq 0 output_observer_external output_observer_init eq_refl eq_refl _ _ _ M Base Stand Pair eq_refl Begin(N.le_0_l _)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Arenas as(bo & fp & sp & P & O).
pose proof(path_mapped _ _ _ _ M Begin)as Ms.
destruct(lreach_seq _ _ _ _ _ Rest)as[(-> & _)|[Left|(a & Alloc & R1)]];[contradiction|exact(False_rect _(Yfo _ _ _ _ _ _ Left Here))|].
destruct(lreach_seq _ _ _ _ _ R1)as[(-> & _)|[Left|(u & Clear & R2)]];[contradiction|exact(False_rect _(Yfo _ _ _ _ _ _ Left Here))|].
destruct Floor as(h & H & Lo & Cap);rewrite <-G in H;rewrite(proj1 P)in H;injection H as <-.
destruct(Ya5g s a u mark bo fp sp Ms P O Lo Alloc Clear)as(_ & _ & Keep).
assert(Fu:holds frame(memory u))by(eapply(YaHi frame mark(memory s));[exact Keep|exact Below|rewrite Mem;exact Held]).
destruct(allocated_block_frontier s a bo fp sp Ms P O Alloc)as(Bo & Pa & Oa & Space).
pose proof(YP _ _ _ _ Alloc Ms)as Ma.
assert(Gu:globals u=globals a)by(exact(Ybpg a u bo(proj1 Ma)Bo(proj1(proj2(proj2(proj2(proj2(proj2 O))))))ltac:(pose proof(w2n_lt(Yaa bo(n2w 88)));lia)Clear)).
assert(Au:YaG(w2n bo+88)(globals u))by(rewrite Gu;exists(Yaa bo(n2w 88));exact(conj(proj1 Pa)(conj Space(proj1(proj2 Oa))))).
destruct(YiFy F u caller target args bo frame(YP _ _ _ _ Clear Ma)ltac:(rewrite Gu;exact Bo)Au ltac:(intros x X;specialize(Below x X);lia)Fu R2 Here)as(t & R & T & B & Fl & Fh).
exists t,bo;split;[|exact(conj T(conj B(conj Lo(conj Fl Fh))))].
eapply Yn;[exact Out|];eapply Yn;[|exact R];eapply reached_child;[eapply reached_child;[apply reached_root|eapply seq_right_run;exact Alloc]|eapply seq_right_run;exact Clear].
Qed.
End Qblb.

Module Qblc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbR Qg3 QagF Qf5 QaL QaS QQ Qak QJ Qaf Qa3 Qd9 Qc7 QZ Qad QT QN QU Qaa Qae Qam Qao QdP QaYD QcI ProtectedGlobal QaF QaJ QY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qb2 QeB Qaw Qav Qah Qgt Qab QG QcB QdC Qai QY QaB QlL.
Import SourceSemantics Parameters.
Theorem YiFq {F}(start s caller:state 64 F)target args bo frame:
mapped start ->base_addr start=n2w sourceBase ->Ygw start ->
reached QG.entry_call start Yw4 s ->lreach Yw4 s target caller ->
YJ target(strlit "build_mpt_indexed")args ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
YaG(w2n bo+88)(globals s) ->owned_below frame bo ->holds frame(memory s) ->
exists t,reached Yw4 s YaW t /\lreach YaW t target caller /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\YaG(w2n bo+88)(globals t) /\holds frame(memory t).
Proof.
intros M Base Sites At Path Here Bo Floor Below Held.
destruct(YhG _ M Base(YhK _(proj1 M)Sites))as(Prior & Saved).
destruct(Yap4 start s 0 M Base Prior Saved At(N.le_0_l _))as(hp & fp & sp & P & O).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct Floor as(h & H & Low & High);rewrite(proj1 P)in H;injection H as <-.
rewrite bal_site_shape in Path.
destruct(lreach_seq _ _ _ _ _ Path)as[(-> & _)|[Left|(u & Run & R1)]];[contradiction|exact(False_rect _(Yfo _ _ _ _ _ _ Left Here))|].
destruct(lreach_seq _ _ _ _ _ R1)as[(-> & _)|[Left|(t & Skip & R2)]];[contradiction|exact(False_rect _(Yfo _ _ _ _ _ _ Left Here))|].
rewrite evaluate_eqn in Skip;injection Skip as <-.
assert(Visit:reached Yw4 s YaW u).
{ rewrite bal_site_shape;eapply reached_child;[eapply reached_child;[apply reached_root|eapply seq_right_run;exact Run]|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "bal_init")=Some([],(Yh guestFn_bal_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(Ydk4 entry mid hp rv Ms(proj1 P)(proj1 O)High(proj1(proj2(proj2(proj2(proj2(proj2 O))))))Body)
as(buf & stop & Stop & _ & Lo & _ & Space & _ & _ & Mem).
assert(Kept:FLOOKUP(globals mid)(strlit "bo")=FLOOKUP(globals s)(strlit "bo")).
{ refine(Yao _ YQr _(Yh guestFn_bal_init,entry) (proj1 Ms)_ _ _ Body);vm_compute;reflexivity. }
eexists;split;[exact Visit|split;[exact R2|split;[exact(eq_trans Kept Bo)|split]]].
- exists stop;split;[exact Stop|lia].
- apply(YaHi frame bo(memory s)(memory mid));[intros a Bound;apply Mem;lia|exact Below|exact Held].
Qed.
End Qblc.

Module QPU.
Import Base Classical.
Import words.
Import panSem.
Import QaL Qfh QeF Qfr QZ Qgc Quu.
Open Scope N_scope.

Definition Y5m(arr h:word 64)(count:N):heap_assertion.
Proof.
refine {|cells:=fun a=>exists j,j<count /\(a=(arr+n2w(16*j))%w \/a=YpN arr j);
holds:=fun m=>forall j,j<count ->exists ptr len,m(arr+n2w(16*j))%w=Word ptr /\
m(YpN arr j)=Word len /\YuY h ptr len /\len<>n2w 0|}.
intros m next Same Old j J;destruct(Old j J)as(ptr & len & P & L & R).
exists ptr,len;rewrite !Same;[auto|exists j;auto|exists j;auto].
Defined.




Theorem Yir5 {F}(s t:state 64 F)arr h i ptr len:
w2n arr+16*(i+1)<=w2n h ->Yod s arr h i ->
YuY h ptr len ->len<>n2w 0 ->
memory t(arr+n2w(16*i))%w=Word ptr ->memory t(YpN arr i)=Word len ->
(forall a,a<>(arr+n2w(16*i))%w ->a<>YpN arr i ->memory t a=memory s a) ->
Yod t arr h(i+1).
Proof.
intros Room Old R Nz Ptr Len Keep.
set(written:=fun a=>a=(arr+n2w(16*i))%w \/a=YpN arr i).
assert(W:Yva written(memory s)(memory t))by(intros a N;apply Keep;unfold written in N;tauto).
assert(Apart:Yh8(cells(Y5m arr h i))written).
{ intros a(j & J & [->| ->])[Eq|Eq];apply(f_equal w2n)in Eq;unfold YpN in Eq;
rewrite !Yq in Eq by(pose proof(w2n_lt h);lia);lia. }
pose proof(Y1c(Y5m arr h i)written(memory s)(memory t)W Apart Old)as Prior.
intros j J;destruct(N.eq_dec j i)as[->|Ne];[exists ptr,len;auto|apply Prior;lia].
Qed.
End QPU.

Module Qbc6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbju Qblb Qblc Qb2 QPU QaL Qf6 Qad QZ Qfr QeF Qg3 Qa2U QaNP Qan Qdj Qaa QJ Qao Qa3 Qb0 QcB QQ QG QaS Qaj Qau Qam QU Qae QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Qak QdP QcJ QdB Qnf QY Qc2 Qaa Qaf.
Import lemmas.
Lemma YeeS {F}(en caller:state 64 F)site args si pl:
Ya en(strlit "si")si ->memory en si=Word pl ->lreach Yjd en site caller ->
YJ site(strlit "build_mpt_indexed")args ->Ya caller(strlit "pl")pl.
Proof.
intros Si Obj Path Here.
destruct(lreach_dec _ _ _ _ _ _ _ Path)as[(-> & _)|(v & Read & Rest)];[contradiction|].
destruct(Yhm _ _ _ Read)as(w & ->);destruct(YJV _ _ _ _ Read)as(x & X & W).
unfold Ya in X;rewrite Si in X;injection X as <-.
unfold Yj in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as <-.
unfold Ya;lazymatch type of Rest with lreach ?body ?st _ _=>rewrite(YiQ(strlit "pl")body st site caller eq_refl Rest)end;reflexivity.
Qed.

Definition Yaaf pl arr mark n:=
Yayp(Yij(pl+n2w 56)%w(Word(n2w n))) (Y5m arr mark n).
Theorem Yice input ctxt s0 k block site caller args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->reached QG.entry_call start Yjd block ->
lreach Yjd block site caller ->YJ site(strlit "build_mpt_indexed")args ->
exists t bo pl arr n mark,reached Yjd block YaW t /\lreach YaW t site caller /\
Ya caller(strlit "pl")pl /\FLOOKUP(globals caller)YU0=Some(ValWord arr) /\
n<=2^32 /\w2n(pl+n2w 56)%w+8<=w2n arr /\w2n arr+16*n<=w2n mark /\ w2n mark<=w2n bo /\
(forall key,FLOOKUP(globals(YcA start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr) /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\YaG(w2n bo+88)(globals t) /\
owned_below(Yaaf pl arr mark n)mark /\ holds(Yaaf pl arr mark n)(memory t).
Proof.
intros D start Sites At Path Here.
destruct(YfVv input ctxt s0 k block site caller D Sites At(Yac _ _ _ _ Path))
as(rows & arr & n & hdr & mark & Hit & Ptr & Count & Bound & Front & Room & Cap & Order & Key & Alloc & Values & en & si & pl & _ & _ & _ & _ & Cnt & Si & Obj & Fits).
pose proof(YeeS block caller site args si pl Si Obj Path Here)as Pl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
set(frame:=Yaaf pl arr mark n).
assert(Geometry:forall a,cells(Y5m arr mark n)a ->w2n arr<=w2n a /\w2n a+8<=w2n mark).
{ intros a(j & J & [->| ->]);unfold YpN;rewrite Yq by(pose proof(w2n_lt mark);lia);lia. }
assert(Held:holds frame(memory block)).
{ split;[|exact(conj Cnt Values)];intros a Eq Cell;change(a=(pl+n2w 56)%w)in Eq;subst a;specialize(Geometry _ Cell);lia. }
assert(Below:owned_below frame mark).
{ intros a[Eq|Cell];[change(a=(pl+n2w 56)%w)in Eq;subst a;lia|exact(proj2(Geometry _ Cell))]. }
destruct(YiFA start block caller site args mark frame M(Yad _ _ _ D)Sites At Path Here Alloc Below Held)
as(mid & bo & Reach & Tail & Bo & Before & Fl & F).
destruct(YiFq start mid caller site args bo frame M(Yad _ _ _ D)Sites(Yn _ _ _ _ _ _ At Reach)Tail Here Bo Fl
ltac:(intros a Cell;specialize(Below a Cell);lia)F)as(t & Next & To & Bt & Ft & V).
exists t,bo,pl,arr,n,mark;split;[exact(Yn _ _ _ _ _ _ Reach Next)|];repeat first[assumption|split].
Qed.
End Qbc6.

Module Qbjv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbju Qblb Qblc Qb2 QPU QaL Qf6 Qad QZ Qfr QeF Qg3 Qa2U QaNP Qan Qdj Qaa QJ Qao Qa3 Qb0 QcB QQ QG QaS Qaj Qau Qam QU Qae QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import extra.
Import QcG Qct QcI Qd8 Qax QPi QNm Qgc Qfh Qaf Qaa Qd9 Qa8 QT Qau Qam.
Local Definition Yfrv(p:prog 64):=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "build_mpt_indexed")|_=>false end.
Local Example frontier_checks:
forallb(YaE Yfrv writer_family)(functions guestAst)=true /\
YBT YaW=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma YlxC {A B}(f:A->option B)x y z a b vs:
f x=Some a ->f y=Some b ->OPT_MMAP f[x;y;z]=Some vs ->
exists c,OPT_MMAP f[x;y;z]=Some[a;b;c].
Proof. intros X Y;cbn[OPT_MMAP];rewrite X,Y;destruct(f z)as[c|];[intros _;exists c;reflexivity|discriminate]. Qed.
End Qbjv.

Module QQc.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qa3 Qd9 QaYD QJ Qao Qaf QN QT Ql7 QNm QdP Qaa.

Fixpoint prefix_before_calls(depth:nat)(name:mlstring)(p:prog 64):option(prog 64):=
match depth with
|O=>Some p
|S n=>match p with
|Dec _ _ _ q=>prefix_before_calls n name q
|DecCall _ _ f _ q=>if bool_decide(f=name)then None else prefix_before_calls n name q
|Seq a b=>match allcalls name a with[]=>prefix_before_calls n name b|_=>None end
|_=>None end end.

Lemma YgE8 {F} depth name p q(s u:state 64 F)target args:
prefix_before_calls depth name p=Some q ->lreach p s target u ->YJ target name args ->
exists mid,reached p s q mid /\lreach q mid target u.
Proof.
revert p s;induction depth as[|d IH];intros p s Pr Path Here.
- injection Pr as ->;exists s;split;[apply reached_root|exact Path].
- destruct p;cbn[prefix_before_calls]in Pr;try discriminate Pr.
+ destruct(lreach_first _ _ _ _ Path)as[(-> & _)|(q0 & st & Edge & Rest)];[contradiction|].
pose proof(YwQ _ _ _ _ Edge)as Step;inversion Edge;subst.
destruct(IH _ _ Pr Rest Here)as(mid & At & Final);exists mid;split;[|exact Final].
eapply Yn;[eapply reached_child;[apply reached_root|exact Step]|exact At].
+ lazymatch type of Pr with context[allcalls name ?a]=>destruct(allcalls name a)eqn:No in Pr end;[|discriminate].
destruct(lreach_seq _ _ _ _ _ Path)as[(-> & _)|[Left|(v & Run & Rest)]];[contradiction| |].
* pose proof(Yfo _ _ _ _ _ _ Left Here)as Bad;rewrite No in Bad;contradiction.
* destruct(IH _ _ Pr Rest Here)as(mid & At & Final);exists mid;split;[|exact Final].
eapply Yn;[eapply reached_child;[apply reached_root|eapply seq_right_run;exact Run]|exact At].
+ destruct(bool_decide _)eqn:N in Pr;[discriminate|].
destruct(lreach_first _ _ _ _ Path)as[(-> & _)|(q0 & st & Edge & Rest)].
* destruct Here as[Same _];subst;rewrite(proj2(bool_decide_spec _)eq_refl)in N;discriminate.
* pose proof(YwQ _ _ _ _ Edge)as Step;inversion Edge;subst.
destruct(IH _ _ Pr Rest Here)as(mid & At & Final);exists mid;split;[|exact Final].
eapply Yn;[eapply reached_child;[apply reached_root|exact Step]|exact At].
Qed.

Example receipt_binding_before_builders:
prefix_before_calls 6(strlit "build_mpt_indexed")(Yh guestFn_execute_block)=Some Yth.
Proof. reflexivity. Qed.
End QQc.

Module QaD3.

Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Ql7 Qb2 Qb0 QcN QQc Qao Qd9 Qc2 Qa0 Qak QN Qa3 QJ QU QNm.
Open Scope N_scope.
Local Definition binding name:=match find_binding(strlit name)Yjd with Some p=>p|None=>Skip end.
Definition tx_root_allocation:=binding "txroot".
Definition Yc4v:=binding "rroot".
Definition YB8:=binding "bloom".
Definition withdrawal_root_allocation:=binding "wroot".
Definition YapY key size next:=DecCall(strlit key)One(strlit "alloc")[Const(n2w size)]next :prog 64.
Definition YaFW args:=discard "build_mpt_indexed" args.
Example final_execution_builder_shapes:
tx_root_allocation=YapY "txroot" 32(Seq(YaFW[loc "txs";loc "ntx";loc "txroot"])Yc4v) /\
Yc4v=YapY "rroot" 32(Seq(YaFW[loc "rcs";loc "ntx";loc "rroot"])YB8) /\
YB8=YapY "bloom" 256(Seq(discard "logs_bloom"[panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]);loc "bloom"])withdrawal_root_allocation).
Proof. repeat split;reflexivity. Qed.
Local Fixpoint tx_allocation_depth(p:prog 64):nat:=
match p with DecCall k _ _ _ q=>if decide(k=strlit "txroot")then O else S(tx_allocation_depth q)
|Dec _ _ _ q|Seq _ q=>S(tx_allocation_depth q)|_=>O end.




Import finite_map.
Import extra.
Import Qae QaL Qad Qaf QT Qat QdP.
Lemma YerO {F}(s caller:state 64 F)key size tail site args hp:
code s=Yi ->Yo s hp ->w2n hp<=w2n Yy ->
lreach(YapY key size tail)s site caller ->YJ site(strlit "build_mpt_indexed")args ->
exists u,lreach(YapY key size tail)s tail u /\lreach tail u site caller /\
Ya u(strlit key)hp /\memory u=memory s /\Yo u(Yaa hp(n2w size)) /\
w2n hp+w2n(n2w size:word 64)<=w2n(Yaa hp(n2w size)) /\w2n(Yaa hp(n2w size))<=w2n Yy.
Proof.
intros C Hp Cap Path Here.
destruct(Ynb _ _ _ _ _ _ _ _ Path)as[(-> & _)|(body & ls & rt & val & z & Entry & Run & Shape & Rest)];
[destruct Here as[Bad _];discriminate Bad|].
assert(A:OPT_MMAP(eval s)[Const(n2w size)]=Some[ValWord(n2w size)])by reflexivity.
assert(Rt:rt=One).
{ destruct Entry as(vs & Ar & L & _);rewrite A in Ar;injection Ar as <-;unfold lookup_code in L;rewrite C,Yet in L;destruct(_ && _)%bool in L;[injection L;auto|discriminate]. }
subst rt.
destruct(YpR s _ _ _ _ _ _ _ _ _ C Yet Entry A)as(-> & ->).
lazymatch type of Run with evaluate(_,?en)=_=>destruct(YdK en z _ val C eq_refl Run)as(ptr & P & Space & Limit & -> & Mem & G)end.
change(Yo s ptr)in P;unfold Yo in Hp,P;rewrite Hp in P;injection P as <-.
lazymatch type of Rest with lreach _ ?next _ _=>exists next end.
split;[eapply lrs;[apply lr0|eapply l_cont;[exact Entry|exact Run|reflexivity|reflexivity]]|].
split;[exact Rest|split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit key=strlit key));congruence|split;[exact Mem|split;[|auto]]]].
unfold Yo;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Ydvd {F}(s caller:state 64 F)call tail site args:
~In args(allcalls(strlit "build_mpt_indexed")call) ->
lreach(Seq call tail)s site caller ->YJ site(strlit "build_mpt_indexed")args ->
exists u,evaluate(call,s)=(None,u) /\lreach(Seq call tail)s tail u /\lreach tail u site caller.
Proof.
intros Ex Path Here;destruct(lreach_seq _ _ _ _ _ Path)as[(-> & _)|[Left|(u & Run & Rest)]].
- contradiction.
- exact(False_rect _(Ex(Yfo _ _ _ _ _ _ Left Here))).
- exists u;split;[exact Run|split;[eapply lrs;[apply lr0|apply l_seqr;exact Run]|exact Rest]].
Qed.
Lemma YbtT {F} p(s:state 64 F)q u r v:
lreach p s q u ->lreach q u r v ->lreach p s r v.
Proof. intros H R;induction R;[exact H|eapply lrs;eassumption]. Qed.
End QaD3.

Module QbWV.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD3 Ql7 Qa0 Qc2 QaL Qad Qaf QN QT QJ Qa3 Qao Qae QU QdP Qd9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YerN {F}(s caller:state 64 F)key actual site args next hp frame:
let call:=YaFW actual in let tail:=Seq call next in let root:=YapY key 32 tail in
code s=Yi ->lreach root s site caller ->YJ site(strlit "build_mpt_indexed")args ->
~In args(allcalls(strlit "build_mpt_indexed")call) ->Yo s hp ->w2n hp<=w2n Yy ->
holds frame(memory s) ->
(forall u z,lreach root s call u ->Ya u(strlit key)hp ->Yo u(Yaa hp(n2w 32)) ->
w2n hp+32<=w2n(Yaa hp(n2w 32)) ->w2n(Yaa hp(n2w 32))<=w2n Yy ->
holds frame(memory u) ->evaluate(call,u)=(None,z) ->
holds frame(memory z) /\Yo z(Yaa hp(n2w 32))) ->
exists z,lreach root s next z /\lreach next z site caller /\holds frame(memory z) /\
Yo z(Yaa hp(n2w 32)) /\w2n hp+32<=w2n(Yaa hp(n2w 32)) /\w2n(Yaa hp(n2w 32))<=w2n Yy.
Proof.
intros call tail root C Path Here Apart Hp Cap Held Preserve.
destruct(YerO s caller key 32 tail site args hp C Hp Cap Path Here)as(u & Step & Rest & Out & Mem & H & Room & Limit).
destruct(Ydvd u caller call next site args Apart Rest Here)as(z & Run & Edge & Fin).
assert(Call:lreach root s call u)by(eapply lrs;[exact Step|apply l_seql]).
assert(HeldU:holds frame(memory u))by(now rewrite Mem).
destruct(Preserve u z Call Out H Room Limit HeldU Run)as(Kept & Hafter).
exists z;split;[exact(YbtT _ _ _ _ _ _ Step Edge)|auto 8].
Qed.
End QbWV.

Module QbWW.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD3 QbWV Ql7 Qb0 Qa0 Qc2 QaL Qad Qaf QN QT QJ Qa3 Qao Qae QU QdP Qd9 QNm.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YiFL {F}(block s caller:state 64 F)site args hp frame:
code block=Yi ->lreach Yjd block tx_root_allocation s ->lreach tx_root_allocation s site caller ->
YJ site(strlit "build_mpt_indexed")args ->Some args=List.nth_error YZl 2 ->
Yo s hp ->w2n hp<=w2n Yy ->holds frame(memory s) ->
(forall u z key x y dest mark,let actual:=[x;y;Var Local(strlit key)]in
(Some actual=List.nth_error YZl 0 \/Some actual=List.nth_error YZl 1) ->
lreach Yjd block(YaFW actual)u ->Ya u(strlit key)dest ->Yo u mark ->
w2n hp<=w2n dest ->w2n dest+32<=w2n mark ->w2n mark<=w2n Yy ->
holds frame(memory u) ->evaluate(YaFW actual,u)=(None,z) ->
holds frame(memory z) /\Yo z mark) ->
exists b top,lreach Yjd block YB8 b /\lreach YB8 b site caller /\
Yo b top /\w2n hp+64<=w2n top /\w2n top<=w2n Yy /\holds frame(memory b).
Proof.
intros C Start Trail Here Which Hp Bound Held Preserve.
destruct final_execution_builder_shapes as(Tx & Rc & _).
assert(C0:=YcV _ _ _ _ C Start).
rewrite Tx in Start,Trail.
destruct(YerN s caller "txroot" [loc "txs";loc "ntx";loc "txroot"]site args Yc4v hp frame C0 Trail Here
ltac:(injection Which as ->;cbn;intros[Eq|[]];discriminate Eq)Hp Bound Held
ltac:(intros u z P O H Room Limit F0 Run;eapply Preserve;[left;reflexivity|exact(YbtT _ _ _ _ _ _ Start P)|exact O|exact H|lia|exact Room|exact Limit|exact F0|exact Run]))
as(r & Step & Rest & Fr & Hr & Grow & Cap).
pose proof(YbtT _ _ _ _ _ _ Start Step)as AtR.
assert(Cr:=YcV _ _ _ _ C AtR).
rewrite Rc in AtR,Rest.
destruct(YerN r caller "rroot" [loc "rcs";loc "ntx";loc "rroot"]site args YB8 _ frame Cr Rest Here
ltac:(injection Which as ->;cbn;intros[Eq|[]];discriminate Eq)Hr Cap Fr
ltac:(intros u z P O H Room Limit F0 Run;eapply Preserve;[right;reflexivity|exact(YbtT _ _ _ _ _ _ AtR P)|exact O|exact H|lia|exact Room|exact Limit|exact F0|exact Run]))
as(b & StepB & RestB & Fb & Hb & GrowB & CapB).
exists b,(Yaa(Yaa hp(n2w 32))(n2w 32));split;[exact(YbtT _ _ _ _ _ _ AtR StepB)|];repeat first[assumption|split|lia].
Qed.
End QbWW.

Module Qdl8.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.
Local Opaque guestAst Yi evaluate.
Import QaSY QaTD QL0 Qwe QAg QwB.
Import QbL Qad Qat QaXI Qgh QaSm QaJ.
Import QaWD Qa1L QEE.
Import Qmj QcJ QapR Q1f Qc0 Qav QlM.
Import Qa0S Qa1M.
Import Qa2P Qaj7 QHX Qa5f Qa3W Qa3X Qa9j QOc.
Import Qa72 QaNO Qm1 QiB QdK Qam ProtectedGlobal Qa2.
Import QbCf QbRR.
Definition YbYo {F}(s:state 64 F)(hdr:word 64):=
exists hp,Yo s hp /\ w2n hdr<=w2n hp /\ w2n hp<=w2n Yy /\
YbY s Yc3 Yc2 YF.
Lemma YeqN {F}(s t:state 64 F)hdr:
globals t=globals s ->YbYo s hdr ->YbYo t hdr.
Proof. unfold YbYo,Yo,YbY;intros ->;auto. Qed.
Lemma YiJ8 {F}(s t:state 64 F)hdr ret:
mapped s ->YbYo s hdr ->
evaluate(Yh guestFn__node_rlp_fill,s)=(Some(panSem.Return ret),t) ->YbYo t hdr.
Proof.
intros M(hp & Hp & Low & Fit & St & Pad & A & P & H & H2)E.
assert(Floor:YaG(w2n hdr)(globals s))by(exists hp;auto).
destruct(Yp8 _(Ytr _)_(Ydu9 _)_ Yeti s t _ M Floor E Logic.I)as(next & Next & L & Bound).
exists next;split;[exact Next|split;[exact L|split;[exact Bound|]]].
split;[|split;[|auto]].
- rewrite(YbD _ _(Ybw(strlit "keccak_st")12)(Yh guestFn__node_rlp_fill)ltac:(vm_compute;reflexivity)s t _(proj1 M)E);exact St.
- rewrite(YbD _ _(Ybw(strlit "keccak_pad")12)(Yh guestFn__node_rlp_fill)ltac:(vm_compute;reflexivity)s t _(proj1 M)E);exact Pad.
Qed.

Theorem YkQD {F} root(start s t:state 64 F)hp hdr node ret:
mapped start ->YalG root start ->reached root start(Yh guestFn_node_rlp)s ->
Yo s hp -> w2n hdr<=w2n hp ->Ya s(strlit "node")node ->
evaluate(Yh guestFn_node_rlp,s)=(Some(panSem.Return ret),t) ->
exists ptr len,ret=panSem.RStruct[ValWord ptr;ValWord len] /\YbYo t hdr.
Proof.
intros M(Runtime & _)At Hp Low Nd E.
destruct(Yc6B root start s t node ret M At Nd E)as(ptr & len & -> & Arms).
destruct(Runtime s hp At Hp)as(Cap & Layout).
assert(Initial:YbYo s hdr)by(exists hp;auto).
exists ptr,len;split;[reflexivity|].
destruct Arms as[(_ & G & _)|(en & z & rv & Ent & _ & Same & _ & Run & _ & G & _)].
- exact(YeqN s t hdr G Initial).
- apply(YeqN z t hdr G).
eapply YiJ8;[exact(path_mapped _ _ _ _ M Ent)| |exact Run].
apply(YeqN s en hdr);[rewrite Same;reflexivity|exact Initial].
Qed.
End Qdl8.

Module Qdl9.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.
Local Opaque guestAst Yi evaluate.
Import QaSY QOc QL0 Qwe.
Import Qa3X QbmS Qc0 QlM Qav Qa2P Qam Qaj7 QHX.

Import QEE QbRR QaTD QaWD Qak5 Qnk Qa1M.
Import Qb8J QaUs.
Import Qdl8 QcDm QcgH.
Theorem YiFM {F}(root:prog 64)(start s t:state 64 F)h hp hdr live kinds node ret:
mapped start ->w2n hdr<=w2n h ->YalG root start ->reached root start YadD s ->
YdT s h hp live kinds ->Ymw s h live kinds ->live node ->Ya s(strlit "node")node ->
evaluate(YadD,s)=(Some(panSem.Return ret),t) ->Yavq s t hdr.
Proof.
intros M Low Runtime At Pool Data In Nd E.
destruct(Yry _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & rt & val & z & last & Args & Look & Enter & Run & _ & Site & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nd in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "node_rlp")=Some([(strlit "node",One)],(Yh guestFn_node_rlp,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(N:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(YgrY root start en z h hp hdr live kinds node val M Low Runtime Enter Pool Data In N Run)as First.
pose proof Pool as(_ & _ & _ & Hp0 & _ & _ & Floor & _).
destruct(YkQD root start en z hp hdr node val M Runtime Enter Hp0 ltac:(lia)N Run)
as(ptr & len & -> & next & Hp & Base & Cap & Scratch).
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Na:Ya after(strlit "node")node)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(Addr:w2n hdr<=w2n(node+n2w 24)%w).
{ destruct Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & High & _ & Blocks & _).
specialize(High node In).
destruct Blocks as(Bounds & _);specialize(Bounds node In).
rewrite Yq;[lia|].
destruct(kinds node);cbn in Bounds;pose proof(w2n_lt hp);lia. }
pose proof(YfpE after last hdr node next ptr len ret(YN _ _(proj1 M)_ _ Site)Scratch Hp Cap Na eq_refl Addr Base Tail)as K.
intros addr Lo Top;change(memory last addr=memory en addr);rewrite(K addr Lo Top);apply First;assumption.
Qed.
Theorem YiFF {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node ret:
mapped start ->w2n hdr<=w2n h ->YalG root start ->reached root start(Yh guestFn_node_hash)s ->YdT s h hp live kinds ->
Ymw s h live kinds ->live node ->Ya s(strlit "node")node ->
evaluate(Yh guestFn_node_hash,s)=(Some(panSem.Return ret),t) ->Yavq s t hdr.
Proof.
intros M Low Runtime At P Data In Nd E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v & last & Read & _ & Site & Run & ->).
destruct(memory s(node+n2w 24)%w)as[cached]eqn:Cell;pose proof(Yyq s node 24 cached v Nd Cell Read)as ->.
lazymatch type of Run with evaluate(Seq ?p ?q,?st)=_=>set(en:=st)in *;set(test:=p)in * end.
assert(K:Ya en(strlit "cached")cached)by reflexivity.
destruct(decide(cached=n2w 0))as[->|Nonzero].
- assert(Skip:evaluate(test,en)=(None,en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
assert(Next:reached root start YadD en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
change(Yavq en last hdr);apply(YiFM root start en last h hp hdr live kinds node ret M Low Runtime Next P Data In);[unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd|exact Run].
- assert(Bd:bool_decide(cached=n2w 0)=false)by(destruct(bool_decide _)eqn:V;[apply bool_decide_spec in V;contradiction|reflexivity]).
assert(Done:evaluate(test,en)=(Some(panSem.Return(ValWord cached)),empty_locals en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;cbn[ValWord asm.word_cmp];rewrite Bd;cbn;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Done in Run;injection Run as _ <-;intros a _ _;reflexivity.
Qed.
Theorem YiFG {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node dst ret:
mapped start ->w2n hdr<=w2n h ->YalG root start ->reached root start nonempty_root_hash s ->
YdT s h hp live kinds ->Ymw s h live kinds ->live node ->Ya s(strlit "root")node ->Ya s(strlit "out")dst ->
w2n dst+32<=dimword 64 ->evaluate(nonempty_root_hash,s)=(Some(panSem.Return ret),t) ->YbFE s t hdr dst.
Proof.
intros M Hlow Runtime At Pool Data In R Out Fit E.
destruct(Yry _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & rt & val & z & last & Args & Look & Enter & Run & _ & Site & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite R in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "node_hash")=Some([(strlit "node",One)],(Yh guestFn_node_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(N:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Tz:Yavq en z hdr).
{ exact(YiFF root start en z h hp live kinds hdr node val M Hlow Runtime Enter Pool Data In N Run). }
lazymatch type of Tail with evaluate(Seq ?copy ?p,?st)=_=>set(after:=st)in *;destruct(YaB copy p after last ret eq_refl Tail)as(u & Copy & Return)end.
destruct(Yly u last(panLang.Const(n2w 0))(n2w 0)ret eq_refl Return)as(-> & ->).
assert(O:Ya after(strlit "out")dst)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
pose proof(YN _ _(proj1 M)_ _ Site)as C.
pose proof(Qee.copy_call_range after u(Var Local(strlit "out"))(Var Local(strlit "h"))(panLang.Const(n2w 32))dst 32 C O eq_refl eq_refl Fit Copy)as Away.
intros a A B Apart;change(memory u a=memory s a);rewrite Away by exact Apart;apply Tz;assumption.
Qed.
Theorem YiFC {F} (origin:prog 64)(start s t:state 64 F)h hdr dst ret:
mapped start ->w2n hdr<=w2n h ->YalG origin start ->reached origin start(Yh guestFn_mpt_root)s ->
YHr s h ->Ya s(strlit "m")h ->Ya s(strlit "out")dst ->
w2n dst+32<=dimword 64 ->evaluate(Yh guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->YbFE s t hdr dst.
Proof.
intros M Hlow Runtime At(hp & root & live & kinds & Pool & Data & Cell & Valid)H O Fit E.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(decide(root=n2w 0))as[->|Nz].
- destruct(empty_index_root_around s t h dst ret C H Cell O Fit E)as(G & Before).
intros a A B Apart;apply Before;exact Apart.
- destruct Valid as[Z|In];[contradiction|].
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v & last & Read & _ & Site & Run & ->).
destruct(YaEa s v Read)as(m & old & Key & Stored & ->);unfold Ya in Key;rewrite H in Key;injection Key as <-;rewrite Cell in Stored;injection Stored as <-.
set(en:=set_var(strlit "root")(ValWord root)s)in *.
assert(R:Ya en(strlit "root")root)by reflexivity.
lazymatch type of Run with evaluate(Seq ?p ?q,_)=_=>set(test:=p)in * end.
pose proof(branch_guard en _ root(n2w 0)R)as G;destruct(bool_decide(root=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|].
assert(Skip:evaluate(test,en)=(None,en))by(unfold test;rewrite(Yn1 _ _ _ _ G);rewrite evaluate_eqn;reflexivity).
assert(Next:reached origin start nonempty_root_hash en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
exact(YiFG origin start en last h hp live kinds hdr root dst ret M Hlow Runtime Next Pool Data In R O Fit Run).
Qed.
Theorem YiFD {F} (origin:prog 64)(start s t:state 64 F)h hdr dst mark ret:
mapped start ->w2n hdr<=w2n h ->YalG origin start ->reached origin start index_root_tail s ->
YHr s h ->Ya s(strlit "m")h ->Ya s(strlit "out")dst ->Ya s(strlit "mark")mark ->
w2n dst+32<=dimword 64 ->
evaluate(index_root_tail,s)=(Some(panSem.Return ret),t) ->YbFE s t hdr dst.
Proof.
intros M Hlow Runtime At Graph Mh Dh Mark Fit E.
destruct(YaB(panLang.Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "m");Var Local(strlit "out")])_ s t ret eq_refl E)as(after & Root & Rest).
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YbI _ _ _ _ _ Root Logic.I)as(args & root & rs & shape & value & mid & A & Find & Call & _ & ->).
cbn[OPT_MMAP eval]in A;rewrite Mh,Dh in A;injection A as <-.
assert(Decl:FLOOKUP Yi(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(Yh guestFn_mpt_root,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Decl Find)as ->.
assert(Entry:reached origin start(Yh guestFn_mpt_root)(set_locals rs(dec_clock s))).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_left_run]|].
apply called_run with(rt:=shape);exists[ValWord h;ValWord dst];split;[cbn[OPT_MMAP eval];rewrite Mh,Dh;reflexivity|];split;[exact Find|exact(YkY _ _ _ _ Root)]. }
unfold lookup_code in Find;rewrite C,Decl in Find;destruct(_ && _)%bool in Find;[|discriminate Find];injection Find as <- <-.
pose proof(YiFC origin start _ mid h hdr dst value M Hlow Runtime Entry Graph eq_refl eq_refl Fit Call)as Tmid.
destruct(YaB(panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])_ _ t ret eq_refl Rest)as(released & Release & End).
destruct(Yabp(set_locals(locals s)mid)released mark(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Mark Release)as(_ & Mem & Gr).
destruct(Yly released t(panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
intros a A B Apart;change(memory released a=memory s a);rewrite Mem;apply Tmid;assumption.
Qed.
End Qdl9.

Module Qdma.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import Qa3V QbN.
Import QbmT Qafr QcF.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qdf.
Import QbCd QbfE Q14 QOc.
Import QaVU Qb1W QboM Qai.

Import Qf6 Qau Qaj Qad QaM Qa30 Qgc QbFS Qbjs QeF Qfh Qak5 Qa3Z QapS QwB Qdz.
Import QaUs QanQ QQ.
Import Qa78 QaL.
Theorem YiFB {F}(start head t:state 64 F)mark arr n frame:
mapped start ->base_addr start=n2w sourceBase ->YbPE start ->
reached QG.entry_call start Yur head ->Ya head(strlit "m")mark ->
YHr head mark ->Ya head(strlit "slice_arr")arr ->Ya head(strlit "n")(n2w n) ->
n<=2^32 ->w2n arr+16*n<=w2n mark ->Yod head arr mark n ->
(0<n ->forall key,FLOOKUP(globals(YcA start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr) ->
holds frame(memory head) ->
(forall s u i,reached QG.entry_call start YkH s ->Ya s(strlit "m")mark ->
YHr s mark ->Ya s(strlit "slice_arr")arr ->Ya s(strlit "n")(n2w n) ->
Ya s(strlit "i")(n2w i) ->i<n ->Yod s arr mark n ->
holds frame(memory s) ->evaluate(YkH,s)=(None,u) ->holds frame(memory u)) ->
evaluate(Yur,head)=(None,t) ->YHr t mark /\holds frame(memory t).
Proof.
intros M Base RowResult Site Hm Initial Arr Count Bound Room V Order Held RowFrame Loop.
assert(All:forall fuel s,clock s=fuel ->reached Yur head Yur s ->Ya s(strlit "m")mark ->
YHr s mark ->Ya s(strlit "slice_arr")arr ->Ya s(strlit "n")(n2w n) ->Yod s arr mark n ->
holds frame(memory s) ->evaluate(Yur,s)=(None,t) ->YHr t mark /\holds frame(memory t)).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s <- Path Tree Typed A N Values Fs E.
change(evaluate(While(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))YkH,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n"))))as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On in E;[|injection E as <-;exact(conj Typed Fs)].
destruct(clock s=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
pose proof(reached_child _ _ _ _ _ _ Path(while_body_run _ _ _ _ G Nz Tick))as Visit;pose proof(Yn _ _ _ _ _ _ Site Visit)as Row.
rewrite fix_clock_evaluate in E;destruct(evaluate(YkH,dec_clock s))as[[r|]u]eqn:B in E.
- pose proof(YfQ YkH eq_refl _ _ _ B)as Exit;destruct r;discriminate || contradiction.
- destruct(lower_true s _ _ _ G Nz)as(ix & up & Ix & U & Lt);change(FLOOKUP(locals s)(strlit "n")=Some(ValWord up))in U;rewrite N in U;injection U as <-.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
assert(Iw:Ya s(strlit "i")(n2w(w2n ix)))by(now rewrite n2w_w2n).
destruct(Ybtc start(dec_clock s)YkH M Base eq_refl Row)as(key & K & Kr & _).
destruct(RowResult(dec_clock s)u mark arr n(w2n ix)Row Tree Typed A N Iw Lt Bound Room Values
(ex_intro _ key(conj Kr(Order ltac:(lia)key K)))B)as(Tu & Vu).
pose proof(RowFrame(dec_clock s)u(w2n ix)Row Tree Typed A N Iw Lt Values Fs B)as Fu.
assert(TreeU:Ya u(strlit "m")mark)by(unfold Ya;rewrite(Ybl(strlit "m")YkH eq_refl _ _ _ B Logic.I);exact Tree).
pose proof(evaluate_clock _ _ _ _ B)as Drop;change(clock u<=clock s-1)in Drop.
apply(IH(clock u)ltac:(lia)u eq_refl(reached_child _ _ _ _ _ _ Path(while_next_run _ _ _ _ _ _ G Nz Tick B(or_introl eq_refl)))TreeU Tu);try assumption.
+ unfold Ya;rewrite(Ybl(strlit "slice_arr")YkH eq_refl _ _ _ B Logic.I);exact A.
+ unfold Ya;rewrite(Ybl(strlit "n")YkH eq_refl _ _ _ B Logic.I);exact N. }
exact(All _ head eq_refl(reached_root _ _)Hm Initial Arr Count V Held Loop).
Qed.
End Qdma.

Module Qdmb.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 Qb1T QfV QbmT QcF Qab Qaj QG QaS Qau QDv QauC.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QbFN Qc0 Qav QaEq Qam.
Import QbfE QbCc QbM9 QOc Q14 Qafr QaY QbN.
Local Opaque guestAst Yi evaluate.
Import Qcge QboM Qai QbCd.

Import QbI4 Qbk5 Qcqq Qfh QaUs QeF Qcgc QanQ Qbjs QbmT.
Import QaVU Qa30 Qfk QaQX QbI5 Qb8x.
Import QbaK QcVB QcDI QbfK.
Theorem YiFJ input ctxt s0 k row t h arr n i key slot first second:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YkH row ->YHr row h ->Ya row(strlit "m")h ->
Ya row(strlit "slice_arr")arr ->Ya row(strlit "n")(n2w n) ->Ya row(strlit "i")(n2w i) ->
i<n ->n<=2^32 ->w2n arr+16*n<=w2n h ->Yod row arr h n ->
FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr ->
w2n key+16<=w2n slot ->w2n slot+16<=w2n h ->YIM row slot first second ->
evaluate(YkH,row)=(None,t) ->YIM t slot first second.
Proof.
intros D start Seen Typed Hr Ar Count Ix LT Bound Room Values Key Safe Before Fits W Run.
pose proof(structural_typed_handle row h Typed)as Graph.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base.
destruct(Ybu3 _ _ _ _ _ _ _ Run)as(st & last & Bind & Tail & ->).
destruct(Ya3 _ _ _ _ Tail)as(done_ & Step & Inc).
assert(Path:follows_route[binding_tail;seq_first]YkH row indexed_set_call st).
{ do 2 eexists;split;[reflexivity|split;[exact Bind|]];do 2 eexists;split;[reflexivity|split;[apply seq_left_run|split;reflexivity]]. }
pose proof(YbgF _ _ _ _ _ _ _ Seen Path)as At.
destruct(Yc1p start row st h(n2w i)M Base Seen Hr Ix Graph Path)as(H & Owned).
destruct(YbI _ _ _ _ _ Step Logic.I)as(vs & pc & ls & rt & v & mid & Args & Look & Call & _ & EndState).
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof(Yai _ _ _ _ _ _ _ _ _ C YaGw Look)as ->.
assert(Enter:QJ.entry_call st(strlit "mpt_set")YbsK setter_body ls rt)by(exists vs;split;[exact Args|split;[exact Look|eapply YkY;exact Step]]).
assert(Visit:reached QG.entry_call start setter_body(set_locals ls(dec_clock st)))by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
assert(ArgLocal:forall k,k<>strlit "klen" ->FLOOKUP(locals st)k=FLOOKUP(locals row)k).
{ destruct Path as(b & en & [= <-] & Bind0 & b2 & en2 & [= <-] & Edge & _ & <-);inversion Edge;subst.
destruct(YoS _ _ _ _ _ _ _ _ _ _ index_encoder_path(YN _ _(proj1 M)_ _ Seen)Bind0)as(pc0 & ls0 & rt0 & val & z & _ & _ & ->).
intros name N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Ast:Ya st(strlit "slice_arr")arr)by(unfold Ya;rewrite ArgLocal by discriminate;exact Ar).
assert(Ist:Ya st(strlit "i")(n2w i))by(unfold Ya;rewrite ArgLocal by discriminate;exact Ix).
destruct(YdAo row st h arr key(n2w i)n(YN _ _(proj1 M)_ _ Seen)Ix Key Safe Room Values
Typed Path)as(Fst & Vst & Gl).
destruct(YcHe start row YkH M Base eq_refl Seen)as(out & dst & Hash & Dst & Range);rewrite Key in Dst;injection Dst as <-.
assert(Wst:YIM st slot first second)by(apply(Yf8W row st key(n2w i)slot first second(YN _ _(proj1 M)_ _ Seen)Ix Key Before);[pose proof(w2n_lt h);lia|exact W|exact Path]).
assert(Ord:exists out key,FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals st)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key /\w2n key+16<=w2n slot)by(exists out,key;rewrite Gl;auto).
destruct(YdAp st arr h n i ls rt C Ast Ist Vst LT Enter)as(ptr & len & Ptr & Len & Good).
pose proof(Yc9c st h(strlit "m")_ _ _ _ ls rt C H Enter)as Hin.
subst done_;destruct(YcU _ _ _ _ Inc)as(val & _ & ->).
pose proof(Yg4v(pair_check:=YerA first second)start M Base(YfVy start))as Effect.
destruct(Effect(set_locals ls(dec_clock st))mid h slot 1 ptr len v Visit Hin(YaBY st h Owned Fst)Ptr Len Good
(proj1(YdRs st slot h first second)Wst)ltac:(lia)Ord Call)as(_ & After).
exact(proj2(YdRs mid slot h first second)After).
Qed.
End Qdmb.

Module Qdmc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qdma Qdmb QbfK QaL QbaK Qa78 QanQ Qdj QT QU Qaj7 QHX QaVU Qfh QeF QaUs QG QQ QN QJ Qaj Qau Qam.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YiFK input ctxt s0 k head t mark arr n frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yur head ->Ya head(strlit "m")mark ->
YHr head mark ->Ya head(strlit "slice_arr")arr ->Ya head(strlit "n")(n2w n) ->
n<=2^32 ->w2n arr+16*n<=w2n mark ->Yod head arr mark n ->
(0<n ->forall key,FLOOKUP(globals(YcA start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr) ->
(forall a,cells frame a ->w2n a+16<=w2n mark /\
(forall key,FLOOKUP(globals(YcA start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n a)) ->
holds frame(memory head) ->evaluate(Yur,head)=(None,t) ->YHr t mark /\holds frame(memory t).
Proof.
intros D start Site H Typed Arr Count Bound Room Values Order Cells Held Loop.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yad _ _ _ D)as Base.
apply(YiFB start head t mark arr n frame M Base(Ycpx input ctxt s0 k D)Site H Typed Arr Count Bound Room Values Order Held);[|exact Loop].
intros row u i Row Tree Tr A N Ix Lt V Keep Run.
destruct(Ybtc start row YkH M Base eq_refl Row)as(key & K & Kr & _).
apply(holds_local frame(memory row)(memory u));[|exact Keep].
intros slot Read;destruct(Cells slot Read)as(Fit & Low).
destruct(memory row slot)as[first]eqn:P;destruct(memory row(slot+n2w 8)%w)as[second]eqn:S.
exact(proj1(YiFJ input ctxt s0 k row u mark arr n i key slot first second D Row Tr Tree A N Ix Lt Bound Room V Kr
(Order ltac:(lia)key K) (Low key K)Fit(conj P S)Run)).
Qed.
End Qdmc.

Module Qdmd.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.
Local Opaque guestAst Yi evaluate.
Import QaSY QaTD QL0 Qwe QAg QwB.
Import QbL Qat QaXI Qgh QaSm QaJ.
Import QaWD Qa1L.
Import Qmj QcJ QapR Q1f Qc0 Qav QlM.
Import Qa0S Qa1M.
Import Qa2P Qaj7 QHX Qa3W Qa3X Qa9j.
Import QEE Qam Qa72 Qa3Z QaVU QOc QanQ QamS Qad Qo5 Qdw.


Import Qa30 QaUs QbRR QcL Qa5f Qai QfO.
Import QbaK QcU9 QcDm Qb8J Qbjs Qgc Qf6 QbI4 QbWs QgI QbI5.
Import Qdl9 Qdmc QN8 QaL.
Theorem YiFr input ctxt s0 k s t mark dst lower ret arr n frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_build_mpt_indexed)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Y7W s mark arr n ->(0<n ->Y0q start arr) ->
w2n mark<=w2n Yy ->Ya s(strlit "out")dst ->w2n dst+32<=dimword 64 ->
(forall a,cells frame a ->w2n YF<=w2n a /\ w2n a+16<=w2n mark /\
Y0q start a /\ (w2n a+8<=w2n dst \/ w2n dst+32<=w2n a)) ->
holds frame(memory s) ->evaluate(Yh guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->
lower<=clock t ->holds frame(memory t).
Proof.
intros D start At Prior Saved Call Order Fit Out Dfit Cells Held E Time.
pose proof(proj1 Call)as Hp.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as B;pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(Yry _ _ _ _ _ _ _ _ _ _(reached_root _ _)E)as(vs & pc & ls & rt & val & z & last & Args & Look & Enter & Run & X & Site & Tail & ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ C YM5 Look)as ->.
destruct(Yly(set_locals ls(dec_clock s))z(Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(Yry _ _ _ _ _ _ _ _ _ _ Site Tail)as(av & body & ps & sh & h & fin & end_ & A & L & Ent & New & _ & Init & Body & ->).
cbn in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yh guestFn_mpt_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code en)with(code s)in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[|discriminate L];injection L as <- <- <-.
lazymatch type of New with evaluate(_,?st)=_=>set(inside:=st)in * end.
assert(R:Ya inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:Ya inside(strlit "secured")(n2w 0))by reflexivity.
destruct(YaXg inside fin mark _ _ h C Hp Fit R S New)as((-> & Room & Cap & G & Mem) & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(u:=st)in * end.
destruct(Yb7H start u M B(Yn _ _ _ _ _ _ At Init))as(h & Key & Owned).
assert(H:Ya u(strlit "m")mark)by reflexivity;unfold Ya in Key;rewrite H in Key;injection Key as <-.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Init Body)as(v & final & Read & _ & To & Phase & ->).
set(head:=set_var(strlit "i")v u)in *.
change(evaluate(Seq Yur index_root_tail,head)=(Some(panSem.Return ret),final))in Phase.
rewrite(evaluate_eqn(Seq _ _))in Phase;cbn[evaluate_body]in Phase;rewrite fix_clock_evaluate in Phase.
destruct(evaluate(Yur,head))as[[r|]post]eqn:Loop.
{ injection Phase as -> _;pose proof(YfQ Yur eq_refl _ _ _ Loop)as Bad;contradiction. }
rename Phase into Finish.
assert(LocalHead:reached(Yh guestFn_build_mpt_indexed)s Yur head)by(eapply reached_child;[exact To|apply seq_left_run]).
pose proof(Yn _ _ _ _ _ _ At LocalHead)as Head.
assert(Post:reached QG.entry_call start index_root_tail post)by(eapply Yn;[exact At|];eapply reached_child;[exact To|apply seq_right_run;exact Loop]).
assert(O:Ya head(strlit "out")dst)by(unfold head,u,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Out).
assert(Mark:Ya head(strlit "mark")mark)by(unfold head,u,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I0:Ya head(strlit "i")(n2w 0))by(injection Read as <-;unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Keys:forall key,In key[strlit "slice_arr";strlit "n"] ->FLOOKUP(locals head)key=FLOOKUP(locals s)key)
by(intros key[<-|[<-|[]]];unfold head,u,en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Old:forall a,w2n a+8<=w2n mark ->memory head a=memory s a)by(intros a Small;change(memory fin a=memory s a);apply Mem;left;lia).
destruct Call as(_ & Arr0 & N0 & Bound & Size & V0).
destruct(YcXF s head mark arr n(conj Hp(conj Arr0(conj N0(conj Bound(conj Size V0)))))Keys Old)as(Ah & Nh & Vh).
assert(Hm:Ya head(strlit "m")mark)by(unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H).
assert(Typed:YHr head mark)by(apply YaBY;[exact(YbYk u mark Owned)|exact(YcPe head mark Owned)]).
assert(HeldHead:holds frame(memory head)).
{ apply(holds_local frame(memory s)(memory head));[|exact Held];intros a Cell;apply Old;destruct(Cells a Cell)as(_ & Small & _);lia. }
destruct(YiFK input ctxt s0 k head post mark arr n frame D Head Hm Typed Ah Nh Bound Size Vh Order
ltac:(intros a Cell;destruct(Cells a Cell)as(_ & Small & KeyBefore & _);exact(conj Small KeyBefore))HeldHead Loop)as(Tree & HeldPost).
assert(Handle:Ya post(strlit "m")mark)by(unfold Ya;rewrite(Ybl(strlit "m")Yur eq_refl head post None Loop Logic.I);exact Hm).
assert(EndFrame:YbFE post final mark dst).
{ apply(YiFD index_root_tail post post final mark mark dst mark ret(path_mapped _ _ _ _ M Post) (N.le_refl _) (Yfej start post final ret lower M B Prior Saved Post Finish Time) (reached_root _ _)Tree Handle);try assumption.
- unfold Ya;rewrite(Ybl(strlit "out")Yur eq_refl head post None Loop Logic.I);exact O.
- unfold Ya;rewrite(Ybl(strlit "mark")Yur eq_refl head post None Loop Logic.I);exact Mark. }
change(holds frame(memory final));apply(holds_local frame(memory post)(memory final));[|exact HeldPost].
intros a Cell;destruct(Cells a Cell)as(Base & Small & _ & Apart);apply EndFrame;try assumption;lia.
Qed.
End Qdmd.

Module QbR8.
Import Base Classical.
Import finite_map.
Import extra.
Import panSem.
Import Ast.
Import QN.
Lemma YbJX {F}(s:state 64 F)f(vs:list(panSem.v 64))ps fn sh b ls rt:
code s=Yi ->FLOOKUP Yi f=Some(ps,(fn,sh)) ->
lookup_code(code s)f vs=Some(b,(ls,rt)) ->
b=fn /\ls=FEMPTY |++ list.ZIP(List.map fst ps,vs) /\rt=sh.
Proof.
intros C Decl L;unfold lookup_code in L;rewrite C,Decl in L;destruct(_ && _)%bool in L;[injection L;auto|discriminate L].
Qed.
End QbR8.

Module Qbeh.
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
Import Qdmd QN8 Qgc Qaf QN QT QJ QU Qd9 Qav Qc0 QbmU Qad QaL QG QQ QcB QdC Qau Qam Qa0 Qan Qaj Qai QNm Qao Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbR8.
Local Lemma YjBR {A B}(f:A->option B)x y z c vs:
f z=Some c ->OPT_MMAP f[x;y;z]=Some vs ->exists a b,vs=[a;b;c].
Proof. intros Z;cbn[OPT_MMAP];rewrite Z;destruct(f x), (f y);try discriminate;intros[= <-];eauto. Qed.

Theorem Ydup input ctxt s0 k s t x y out dst hp frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->let args:=[x;y;Var Local out]in
reached QG.entry_call start(discard "build_mpt_indexed" args)s ->
(forall ls,QJ.entry_call s(strlit "build_mpt_indexed")args(Yh guestFn_build_mpt_indexed)ls One ->
YaNN start(set_locals ls(dec_clock s))) ->
Ya s out dst ->Yo s hp ->w2n dst+32<=dimword 64 ->
(forall a,cells frame a ->w2n YF<=w2n a /\w2n a+16<=w2n hp /\
Y0q start a /\ (w2n a+8<=w2n dst \/ w2n dst+32<=w2n a)) ->
holds frame(memory s) ->evaluate(discard "build_mpt_indexed" args,s)=(None,t) ->
holds frame(memory t) /\Yo t hp.
Proof.
intros D start Sites args Site Inputs Out Hp Dest Cells Held Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YN _ _(proj1 M)_ _ Site)as C.
destruct(YhG _ M(Yad _ _ _ D)(YhK _(proj1 M)Sites))as(Prior & Saved).
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & body & ls & rt & val & z & A & Look & Body & _ & ->).
destruct(YjBR(eval s)x y(Var Local out)_ _ Out A)as(v & w & ->).
assert(E:QJ.entry_call s(strlit "build_mpt_indexed")args body ls rt)
by(exists[v;w;ValWord dst];exact(conj A(conj Look(YkY _ _ _ _ Run)))).
destruct(YbJX s _ _ _ _ _ _ _ _ C builder_decl Look)as(-> & -> & ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(Inputs _ E)as(mark & arr & n & Call & Order & Cap).
pose proof(proj1 Call)as H;change(Yo s mark)in H;unfold Yo in H;rewrite Hp in H;injection H as <-.
assert(At:reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry)by(eapply reached_child;[exact Site|apply called_run with(rt:=One);exact E]).
assert(O:Ya entry(strlit "out")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
split;[|exact(Yf9h entry z hp val C Hp Body)].
exact(YiFr input ctxt s0 k entry z hp dst 0 val arr n frame D At Prior Saved Call Order Cap O Dest Cells Held Body(N.le_0_l _)).
Qed.
End Qbeh.

Module QaKx.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qee Qa0 Qayh Qdl Qik Qav QcJ QfZ Qfk.
Definition finish_list_tail :=
match Yh guestFn_rlp_finish_list with Dec _ _ _(DecCall _ _ _ _ q)=>q|_=>Skip end.
Definition finish_copy_dst:exp 64:=Op asm.Add[loc "dst";loc "hl"].
Definition finish_copy_source:exp 64:=Op asm.Add[loc "dst";Const(n2w 9)].
Import QcUu Qaeb Qagp QaX.
Theorem YiK9 {F}(s t:state 64 F)dst h n ret:
mapped s ->Ya s(strlit "dst")dst ->Ya s(strlit "hl")(n2w h) ->
Ya s(strlit "payload")(n2w n) ->1<=h<=9 ->w2n dst+9+n+32<dimword 64 ->
evaluate(finish_list_tail,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(h+n)) /\globals t=globals s /\YdA s t(w2n dst)(9+n).
Proof.
intros M D H P B Fit E.
set(copy:=discard "memcpy"[finish_copy_dst;finish_copy_source;loc "payload"]).
set(header:=discard "rlp_encode_list_header"[loc "dst";loc "payload"]).
change(evaluate(Seq copy(Seq header(panLang.Return(Op asm.Add[loc "hl";loc "payload"]))),s)=(Some(panSem.Return ret),t))in E.
destruct(YaB copy _ _ _ _ eq_refl E)as(u & Copy & R).
destruct(YaB header _ _ _ _ eq_refl R)as(v & Header & End).
assert(A:eval s finish_copy_dst=Some(ValWord(dst+n2w h)%w))by
(unfold finish_copy_dst;cbn[eval OPT_MMAP loc];rewrite D,H;change(Some(ValWord(dst+(n2w h+n2w 0))%w)=Some(ValWord(dst+n2w h)%w));rewrite(proj1 WORD_ADD_0);reflexivity).
assert(Pos:w2n(dst+n2w h)%w=w2n dst+h)by(apply Yq;lia).
destruct(QfZ.copy_call_range s u finish_copy_dst finish_copy_source(loc "payload")_ n(proj1 M)A P
ltac:(lia)ltac:(lia)Copy)as(Lu & W).
assert(Gu:globals u=globals s)by(exact(globals_check_sound _ YzT copy eq_refl s u _(proj1 M)Copy)).
pose proof(YP _ _ _ _ Copy M)as Mu.
destruct(YbI _ _ _ _ _ Header Logic.I)as(vs & pc & ls & rt & val & z & Args & Look & Call & _ & ->).
change(OPT_MMAP(eval u)[loc "dst";loc "payload"]=Some vs)in Args.
cbn[OPT_MMAP eval loc]in Args;rewrite Lu,D,P in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(Yh guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mu),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?entry)=_ =>
destruct(Ybx2 entry z dst val(proj1 Mu)eq_refl ltac:(lia)Call)as(k & K & _ & Gz & Z)end.
assert(Rv:eval(set_locals(locals u)z)(Op asm.Add[loc "hl";loc "payload"])=Some(ValWord(n2w(h+n)))).
{ cbn[eval OPT_MMAP loc set_locals locals];rewrite Lu,H,P;change(Some(@ValWord 64(n2w h+(n2w n+n2w 0))%w)=Some(ValWord(n2w(h+n))));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
destruct(Yly _ _ _ _ _ Rv End)as(-> & ->).
split;[reflexivity|split;[exact(eq_trans Gz Gu)|intros a Outside;change(memory z a=memory s a);rewrite Z by(cbn[set_locals dec_clock]in *;lia);apply W;lia]].
Qed.

Theorem Ydvk {F}(s t:state 64 F)dst n ret:
mapped s ->Ya s(strlit "dst")dst ->Ya s(strlit "payload_end")(dst+n2w(9+n))%w ->
w2n dst+9+n+32<dimword 64 ->evaluate(Yh guestFn_rlp_finish_list,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(Yj4(n2w n)+n)) /\globals t=globals s /\YdA s t(w2n dst)(9+n).
Proof.
intros M D P Fit Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & z & V & E & ->).
cbn[eval OPT_MMAP]in V;rewrite P,D in V.
change(Some(ValWord((dst+n2w(9+n))-(dst+n2w 9))%w)=Some v)in V.
rewrite <-word_add_n2w,WORD_ADD_ASSOC,WORD_ADD_SUB2 in V;injection V as <-.
set(st:=set_var(strlit "payload")(ValWord(n2w n))s)in E.
assert(Pay:Ya st(strlit "payload")(n2w n))by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ygn2 st z(n2w n)finish_list_tail ret M Pay E)
as(entry & fin & Tail & Mem & Gl & L & Me & Ge & We & _).
assert(Ds:Ya entry(strlit "dst")dst)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(H:Ya entry(strlit "hl")(n2w(Yj4(n2w n))))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Pn:Ya entry(strlit "payload")(n2w n))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Pay).
destruct(YiK9 entry fin dst _ n ret Me Ds H Pn(YaOo _)Fit Tail)as(R & G & Out).
split;[exact R|split;[exact(eq_trans Gl(eq_trans G Ge))|intros a Outside;change(memory z a=memory s a);rewrite Mem,Out by exact Outside;exact(f_equal(fun m=>m a)We)]].
Qed.
End QaKx.

Module QaKa.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qee Qa0 Qayh Qdl Qik Qav QcJ QfZ Qfk.
Import QMr Q2I.
Import Parameters.
Import QaIG.
Import Qagp QaKx Qaeb QaY QMr Q2I.
Definition older_words {F}(s t:state 64 F)floor:=forall a,w2n a+8<=floor ->memory t a=memory s a.
Lemma YeXz {F}(s u:state 64 F)a b dst endp:
mapped s ->eval s a=Some(ValWord dst) ->eval s b=Some(ValWord endp) ->
w2n dst+9<=w2n endp ->w2n endp+32<dimword 64 ->
evaluate(YLT(strlit "rlp_finish_list")[a;b],s)=(None,u) ->
exists size,Ya u(strlit "w")(n2w size) /\1<=size /\w2n dst+size<=w2n endp /\
globals u=globals s /\older_words s u(w2n dst) /\
forall k,k<>strlit "w" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros M A B Lo Fit Call;destruct(YapK _ _ _ _ Call)as(vs & pc & ls & sh & val & z & Args & Look & Run & ->).
cbn[OPT_MMAP]in Args;rewrite A,B in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "rlp_finish_list")=Some([(strlit "dst",One);(strlit "payload_end",One)],(Yh guestFn_rlp_finish_list,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
set(n:=w2n endp-(w2n dst+9)).
assert(Off:9+n+w2n dst=w2n endp)by(unfold n;lia).
assert(V:(dst+n2w(9+n))%w=endp)by(rewrite <-(n2w_w2n dst)at 1;rewrite word_add_n2w,N.add_comm,Off,n2w_w2n;reflexivity).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(D:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(E:Ya entry(strlit "payload_end")(dst+n2w(9+n))%w)by(rewrite V;unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ydvk entry z dst n val M D E ltac:(lia)Run)as(-> & G & Mem).
pose proof(YaOo(n2w n))as Size.
exists(Yj4(n2w n)+n);split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[lia|split;[lia|split;[exact G|split;[intros addr Low;apply Mem;left;lia|]]]].
intros k K;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End QaKa.

Module QaLF.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qee Qa0 Qayh Qdl Qik Qav QcJ QfZ Qfk.
Import QMr Q2I.
Import Parameters.
Import QaKa QaIG.
Lemma YgOs {F} (s u:state 64 F)dest src size p:
mapped s ->eval s dest=Some(ValWord p) ->w2n p+128<dimword 64 ->
evaluate(YLT(strlit "rlp_encode_bytes")[dest;src;size],s)=(None,u) ->
exists bytes,Ya u(strlit "w")(n2w bytes) /\1<=bytes /\w2n p+bytes<=YabJ p /\
globals u=globals s /\older_words s u(w2n p) /\
forall k,k<>strlit "w" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros M D Fit Call;destruct(YapK _ _ _ _ Call)as(vs & pc & ls & sh & val & z & Args & Look & Run & ->).
cbn[OPT_MMAP]in Args;rewrite D in Args;destruct(eval s src)as[source|]in Args;[|discriminate Args];destruct(eval s size)as[w|]in Args;[|discriminate Args];injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YLl,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool eqn:Valid in Look;[injection Look as <- <- <-|discriminate Look].
apply Bool.andb_true_iff in Valid as[_ Shape];apply bool_decide_spec in Shape.
assert(Sh:shape_of w=One)by(repeat match goal with H:list.LIST_REL _(_::_)_ |- _=>inversion H;clear H;subst end;cbn in *;auto).
destruct w as[[n]| |];try discriminate Sh.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Base:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")n)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbWu entry z p n val M Base Nn Fit Run)as(k & Lo & Bound & -> & G & Mem).
exists k;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[exact Lo|split;[exact Bound|split;[exact G|split;[intros a Low;apply Mem;left;exact Low|]]]].
intros key K;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End QaLF.

Module QcVD.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qee Qa0 Qayh Qdl Qik Qav QcJ QfZ Qfk.
Import QMr Q2I.
Import Parameters.
Import QaIG.
Lemma YgOx {F} (s u:state 64 F)dest src width p:
mapped s ->eval s dest=Some(ValWord p) ->9<=width<=55 ->w2n p+128<dimword 64 ->
evaluate(YLT(strlit "rlp_encode_bytes")[dest;src;Const(n2w width)],s)=(None,u) ->
Ya u(strlit "w")(n2w(1+width)) /\w2n p+(1+width)<=heapEnd+31 /\
globals u=globals s /\YdA s u(w2n p)(1+width) /\
forall k,k<>strlit "w" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros M D Width Fit Call;destruct(YapK _ _ _ _ Call)as(vs & pc & ls & sh & val & z & Args & Look & Run & ->).
cbn[OPT_MMAP]in Args;rewrite D in Args;destruct(eval s src)as[source|]in Args;[|discriminate Args];injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YLl,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Base:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")(n2w width))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Id:w2n(n2w width:word 64)=width)by(rewrite w2n_n2w,N.mod_small;lia).
destruct(Ydf6 entry z p _ val M Base Nn ltac:(rewrite Id;exact Width)Fit Run)as(R & Bound & G & Mem).
rewrite Id in R,Bound,Mem;subst val;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[exact Bound|split;[exact G|split;[exact Mem|]]];intros k K;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _) ;congruence.
Qed.
End QcVD.

Module QaLG.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qee Qa0 Qayh Qdl Qik Qav QcJ QfZ Qfk.
Import QMr Q2I.
Import Parameters.
Import QaIG.
Import QaY QcVD Qex Qvy.
Definition YbJw:=match first_loop(Yh guestFn_encode_logs)with Some(_,p)=>p|None=>Skip end.
Definition YfeD:exp 64:=Op asm.Add[panLang.Load One(Op asm.Add[loc "log";Const(n2w 8)]);Panop Mul[loc "j";Const(n2w 32)]].
Definition YlzF:=YLT(strlit "rlp_encode_bytes")[loc "t";YfeD;Const(n2w 32)].
Definition topic_step:=Seq YlzF(Seq(Assign Local(strlit "t")(Op asm.Add[loc "t";loc "w"]))(Assign Local(strlit "j")(increment(strlit "j")(n2w 1)))).
Definition YccO:=Cmp asm.Less(loc "j")(loc "nt").


Definition Yd2f {F}(start s:state 64 F)base limit:=
mapped s /\ exists ptr,Ya s(strlit "t")ptr /\ base<=w2n ptr<=limit /\
globals s=globals start /\(forall a,w2n a+8<=base ->memory s a=memory start a) /\
forall k,k<>strlit "t" ->k<>strlit "j" ->k<>strlit "w" ->FLOOKUP(locals s)k=FLOOKUP(locals start)k.
Lemma YlTl {F}(start s u:state 64 F)base limit:
heapEnd+31<=limit ->limit+128<dimword 64 ->Yd2f start s base limit ->
evaluate(topic_step,s)=(None,u) ->Yd2f start u base limit.
Proof.
intros Max Fit(M & p & P & Bound & G & Mem & Local)Run.
destruct(Ya3 _ _ _ _ Run)as(x & Call & Tail);destruct(Ya3 _ _ _ _ Tail)as(y & Advance & Inc).
destruct(YgOx s x(loc "t")YfeD 32 p M P ltac:(lia)ltac:(lia)Call)as(W & End & Gx & Writes & Kept).
assert(Px:Ya x(strlit "t")p)by(unfold Ya;rewrite Kept by discriminate;exact P).
destruct(YcU _ _ _ _ Advance)as(v & Read & ->);cbn[eval OPT_MMAP loc]in Read;rewrite Px,W in Read.
change(Some(ValWord(p+(n2w 33+n2w 0))%w)=Some v)in Read;rewrite(proj1 WORD_ADD_0)in Read;injection Read as <-.
destruct(YcU _ _ _ _ Inc)as(z & _ & ->).
split;[exact(YP _ _ _ _ Run M)|exists(p+n2w 33)%w].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[rewrite Yq by lia;lia|split;[exact(eq_trans Gx G)|split]].
- intros a A;change(memory x a=memory start a);rewrite Writes by(left;lia);apply Mem,A.
- intros k Kt Kj Kw;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat match goal with |- context[if ?test then _ else _]=>destruct test;try congruence end;rewrite Kept by assumption;apply Local;assumption.
Qed.
Theorem Yh7H {F}(s t:state 64 F)p limit:
mapped s ->Ya s(strlit "t")p ->w2n p<=limit ->heapEnd+31<=limit ->limit+128<dimword 64 ->
evaluate(While YccO topic_step,s)=(None,t) ->Yd2f s t(w2n p)limit.
Proof.
intros M P Bound Max Fit;apply(YaCD(fun u=>Yd2f s u(w2n p)limit)YccO topic_step).
- reflexivity.
- intros;assumption.
- intros;eapply YlTl;eassumption.
- split;[exact M|exists p;repeat split;try assumption;try lia;intros;reflexivity].
Qed.
End QaLG.

Module QaD4.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qee Qa0 Qayh Qdl Qik Qav QcJ QfZ Qfk.
Import QMr Q2I.
Import Parameters.
Import QaIG.
Import Qagp QaKx Qaeb QaY QMr Q2I.
Import QaKa QaLF Qex QaLG.
Definition Yau2 k src:prog 64:=Assign Local(strlit k)(Op asm.Add[loc src;loc "w"]).
Lemma YaqC {F} k src(s t:state 64 F)p n:Ya s(strlit src)p ->
Ya s(strlit "w")(n2w n) ->evaluate(Yau2 k src,s)=(None,t) ->
t=set_var(strlit k)(ValWord(p+n2w n)%w)s.
Proof.
intros P W E;destruct(YcU _ _ _ _ E)as(v & Read & ->);cbn[eval OPT_MMAP loc]in Read;rewrite P,W in Read.
change(Some(ValWord(p+(n2w n+n2w 0))%w)=Some v)in Read;rewrite(proj1 WORD_ADD_0)in Read;injection Read as <-;reflexivity.
Qed.
Definition Y78 n:=panLang.Load One(Op asm.Add[loc "log";Const(n2w n)]).
Definition YcQj a b:=YLT(strlit "rlp_finish_list")[loc a;loc b].
Definition Yjw6:=YLT(strlit "rlp_encode_bytes")[loc "r";Y78 24;Y78 32].
Definition Ydvl:=Seq(YcQj "tstart" "t")(Seq(Yau2 "r" "tstart")
(Seq Yjw6(Seq(Yau2 "r" "r")(Seq(YcQj "q" "r")(Seq(Yau2 "q" "q")
(Assign Local(strlit "i")(increment(strlit "i")(n2w 1)))))))).
Fixpoint Ybbh(p:prog 64):option(prog 64):=match p with
|Dec _ _ _ q|DecCall _ _ _ _ q=>Ybbh q
|Seq(While _ _)q=>Some q
|Seq _ q=>Ybbh q|_=>None end.


Theorem YiLN {F}(s t:state 64 F)row topics endp:
mapped s ->Ya s(strlit "q")row ->Ya s(strlit "tstart")topics ->Ya s(strlit "t")endp ->
w2n row+9<=w2n topics ->w2n topics+9<=w2n endp ->w2n endp<=heapEnd+40 ->
evaluate(Ydvl,s)=(None,t) ->
exists q,Ya t(strlit "q")q /\w2n row<=w2n q<=heapEnd+49 /\globals t=globals s /\older_words s t(w2n row).
Proof.
intros M Q T E R0 R1 Max Run;assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(Ya3 _ _ _ _ Run)as(a & Finish & Tail);destruct(Ya3 _ _ _ _ Tail)as(b & Inc & Tail2).
destruct(YeXz s a(loc "tstart")(loc "t")topics endp M T E R1 ltac:(lia)Finish)as(n & Wa & N & End & Ga & A & La).
assert(Ta:Ya a(strlit "tstart")topics)by(unfold Ya;rewrite La by discriminate;exact T).
pose proof(YaqC "r" "tstart" _ _ _ _ Ta Wa Inc)as ->;set(pa:=(topics+n2w n)%w);set(b:=set_var(strlit "r")(ValWord pa)a)in *.
assert(B:Ya b(strlit "r")pa)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Pa:w2n pa=w2n topics+n)by(unfold pa;apply Yq;lia).
assert(Qb:Ya b(strlit "q")row)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,La by discriminate;exact Q).
destruct(Ya3 _ _ _ _ Tail2)as(c & Data & Tail3);destruct(Ya3 _ _ _ _ Tail3)as(d & Inc2 & Tail4).
assert(Ma:mapped a)by exact(YP _ _ _ _ Finish M).
destruct(YgOs b c(loc "r")(Y78 24)(Y78 32)pa Ma B ltac:(lia)Data)as(k & Wc & K & Bound & Gc & C & Lc).
unfold YabJ in Bound.
assert(Rc:Ya c(strlit "r")pa)by(unfold Ya;rewrite Lc by discriminate;exact B).
pose proof(YaqC "r" "r" _ _ _ _ Rc Wc Inc2)as ->;set(pc:=(pa+n2w k)%w);set(d:=set_var(strlit "r")(ValWord pc)c)in *.
assert(Pc:w2n pc=w2n pa+k)by(unfold pc;apply Yq;lia).
assert(Rd:Ya d(strlit "r")pc)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Qd:Ya d(strlit "q")row)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lc by discriminate;exact Qb).
destruct(Ya3 _ _ _ _ Tail4)as(e & Compact & Tail5);destruct(Ya3 _ _ _ _ Tail5)as(f & Inc3 & Inc4).
destruct(YeXz d e(loc "q")(loc "r")row pc(YP _ _ _ _ Data Ma)Qd Rd ltac:(lia)ltac:(lia)Compact)as(h & We & H & Ce & Ge & Keep & Le).
assert(Qe:Ya e(strlit "q")row)by(unfold Ya;rewrite Le by discriminate;exact Qd).
pose proof(YaqC "q" "q" _ _ _ _ Qe We Inc3)as ->;destruct(YcU _ _ _ _ Inc4)as(z & _ & ->).
exists(row+n2w h)%w;split;[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[rewrite Yq by lia;lia|split;[exact(eq_trans Ge(eq_trans Gc Ga))|]].
intros addr Low;change(memory e addr=memory s addr);rewrite Keep by lia;change(memory c addr=memory s addr);rewrite C by lia;apply A;lia.
Qed.
End QaD4.

Module QaMO.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qee Qa0 Qayh Qdl Qik Qav QcJ QfZ Qfk.
Import QMr Q2I.
Import Parameters.

Import Qagp QaKx Qaeb QaY QMr Q2I.
Import QaKa QaLF Qex.
Import QaC QaD4 QaLG QaIG Qvy.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Theorem Yh7F {F}(s t:state 64 F)q:
mapped s ->Ya s(strlit "q")q ->w2n q<=heapEnd+49 ->evaluate(YbJw,s)=(None,t) ->
exists next,Ya t(strlit "q")next /\w2n q<=w2n next<=heapEnd+49 /\globals t=globals s /\older_words s t(w2n q).
Proof.
intros M Q Max Run;assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(YdH _ _ _ _ _ _ Run)as(logval & z & _ & Run1 & ->).
destruct(YdH _ _ _ _ _ _ Run1)as(r & z1 & Read & Run2 & ->).
set(u:=set_var(strlit "log")logval s)in *.
assert(Qu:Ya u(strlit "q")q)by(unfold u;at_words).
change(eval u(increment(strlit "q")(n2w 9))=Some r)in Read;rewrite(Ybc _ _ _ _ Qu)in Read;injection Read as <-.
set(r:=(q+n2w 9)%w);set(b:=set_var(strlit "r")(ValWord r)u)in *.
assert(R:w2n r=w2n q+9)by(unfold r;apply Yq;lia).
destruct(Yhj _ _ _ _ _ _ _ Run2)as(vs & pc & ls & sh & val & mid & last & Args & Look & Call & Tail & ->).
change(OPT_MMAP(eval b)[loc "r";Y78 0;Const(n2w 20)]=Some vs)in Args.
assert(Rb:Ya b(strlit "r")r)by(unfold b;at_words).
cbn[OPT_MMAP]in Args;change(eval b(loc "r")=Some(ValWord r))in Rb;rewrite Rb in Args;destruct(eval b(Y78 0))as[src|]in Args;[|discriminate Args];injection Args as <-.
assert(Mb:mapped b)by exact M.
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YLl,One)))by(vm_compute;reflexivity).
lazymatch type of Look with lookup_code ?cd _ _=_=>change cd with(code b)in Look end;unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(D:Ya entry(strlit "dst")r)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")(n2w 20))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ydf6 entry mid r(n2w 20)val M D Nn ltac:(change(9<=20<=55);lia)ltac:(lia)Call)as(Val & Fit & G & W).
change(val=ValWord(n2w 21))in Val;subst val;change(w2n r+21<=heapEnd+31)in Fit.
set(c:=set_var(strlit "w")(ValWord(n2w 21))(set_locals(locals b)mid))in *.
destruct(Ya3 _ _ _ _ Tail)as(d & Advance & Decl).
assert(Rc:Ya c(strlit "r")r)by(unfold c,b;at_words).
assert(Wc:Ya c(strlit "w")(n2w 21))by(unfold c;at_words).
pose proof(YaqC "r" "r" c d r 21 Rc Wc Advance)as ->.
set(ts:=(r+n2w 21)%w);set(d:=set_var(strlit "r")(ValWord ts)c)in *.
assert(Ts:w2n ts=w2n r+21)by(unfold ts;apply Yq;lia).
destruct(YdH _ _ _ _ _ _ Decl)as(v & z2 & V & Decl2 & ->);assert(Vr:Ya d(strlit "r")ts)by(unfold d;at_words).
change(FLOOKUP(locals d)(strlit "r")=Some v)in V;rewrite Vr in V;injection V as <-.
set(e:=set_var(strlit "tstart")(ValWord ts)d)in *.
destruct(YdH _ _ _ _ _ _ Decl2)as(v & z3 & V & Decl3 & ->).
assert(Re:Ya e(strlit "r")ts)by(unfold e;at_words).
change(eval e(increment(strlit "r")(n2w 9))=Some v)in V;rewrite(Ybc _ _ _ _ Re)in V;injection V as <-.
set(ptr:=(ts+n2w 9)%w);set(f:=set_var(strlit "t")(ValWord ptr)e)in *.
destruct(YdH _ _ _ _ _ _ Decl3)as(nt & z4 & _ & Decl4 & ->).
destruct(YdH _ _ _ _ _ _ Decl4)as(j & z5 & _ & Both & ->).
lazymatch type of Both with evaluate(_,?st)=_=>set(head:=st)in * end.
change(evaluate(Seq(While YccO topic_step)Ydvl,head)=(None,z5))in Both.
destruct(Ya3 _ _ _ _ Both)as(v & Loop & Finish).
assert(Ptr:w2n ptr=w2n ts+9)by(unfold ptr;apply Yq;lia).
assert(Hp:Ya head(strlit "t")ptr)by(unfold head,f;at_words).
assert(Ht:Ya head(strlit "tstart")ts)by(unfold head,f,e;at_words).
assert(Hq:Ya head(strlit "q")q)by(unfold head,f,e,d,c,b,u;at_words).
assert(Mh:mapped head)by exact(YP _ _ _ _ Call M).
destruct(Yh7H head v ptr(heapEnd+40)Mh Hp ltac:(lia)ltac:(lia)ltac:(lia)Loop)
as(Mv & endp & End & Interval & Gv & Mem & Local).
assert(Qv:Ya v(strlit "q")q)by(unfold Ya;rewrite Local by discriminate;exact Hq).
assert(Tv:Ya v(strlit "tstart")ts)by(unfold Ya;rewrite Local by discriminate;exact Ht).
destruct(YiLN v z5 q ts endp Mv Qv Tv End ltac:(lia)ltac:(lia)ltac:(lia)Finish)as(next & Result & Bound & Gz & Old).
exists next;split;[repeat(apply YcI;[discriminate|]);exact Result|split;[exact Bound|split;[exact(eq_trans Gz(eq_trans Gv G))|]]].
intros a Low;change(memory z5 a=memory s a);rewrite Old,Mem by lia;change(memory mid a=memory s a);apply W;left;lia.
Qed.
End QaMO.

Module QaWE.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qee Qa0 Qayh Qdl Qik Qav QcJ QfZ Qfk.
Import QMr Q2I.
Import Parameters.

Import Qagp QaKx Qaeb QaY QMr Q2I.
Import QaKa QaLF Qex.
Import QaC QaD4 QaLG QaIG Qvy.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaMO Qdf QaP Qav QaX Qak.
Import ast.
Definition YazV:=match first_loop(Yh guestFn_add_to_bloom)with Some(_,p)=>p|None=>Skip end.
Definition YaTz:=Cmp asm.Less(loc "idx")(Const(n2w 6)).


Lemma YhMm {F}(s t:state 64 F)bloom:
Ya s(strlit "bloom")bloom ->w2n bloom<=heapEnd ->
evaluate(YazV,s)=(None,t) ->Ya t(strlit "bloom")bloom /\older_words s t(w2n bloom).
Proof.
intros B Fit Run.
destruct(YdH _ _ _ _ _ _ Run)as(bit & z & _ & Run1 & ->).
destruct(YdH _ _ _ _ _ _ Run1)as(index & z1 & _ & Run2 & ->).
destruct(YdH _ _ _ _ _ _ Run2)as(byte & z2 & Shift & Run3 & ->).
lazymatch type of Shift with eval ?st _=_=>set(u:=st)in * end.
change(eval u(panLang.Shift ast.Lsr(loc "bit_index")(Const(n2w 3)))=Some byte)in Shift.
cbn[eval loc]in Shift;unfold u in Shift;cbn[set_var set_locals locals]in Shift;rewrite FLOOKUP_UPDATE in Shift.
destruct index as[[w]| |];try discriminate Shift;injection Shift as <-.
set(offset:=word_lsr w 3).
assert(Range:w2n offset<=2305843009213693951)by(unfold offset;rewrite w2n_lsr;change(w2n w/8<=2305843009213693951);pose proof(w2n_lt w)as Bound;change(w2n w<18446744073709551616)in Bound;lia).
destruct(YdH _ _ _ _ _ _ Run3)as(bv & z3 & _ & Stage & ->).
lazymatch type of Stage with evaluate(_,?st)=_=>set(head:=st)in * end.
destruct(Ya3 _ _ _ _ Stage)as(a & Store & Advance);destruct(YcU _ _ _ _ Advance)as(v & _ & ->).
assert(Bh:Ya head(strlit "bloom")bloom)by(unfold head,u;at_words).
assert(Off:Ya head(strlit "byte_index")offset)by(unfold head,u,offset;at_words).
assert(Addr:eval head(Op asm.Add[loc "bloom";loc "byte_index"])=Some(ValWord(bloom+offset)%w))by(cbn[eval loc OPT_MMAP];rewrite Bh,Off;change(Some(ValWord(bloom+(offset+n2w 0))%w)=Some(ValWord(bloom+offset)%w));rewrite(proj1 WORD_ADD_0);reflexivity).
assert(Room:w2n bloom+w2n offset<dimword 64)by(assert(Phys:heapEnd+2305843009213693951<dimword 64)by(vm_compute;reflexivity);lia).
assert(Pos:w2n(bloom+offset)%w=w2n bloom+w2n offset)by(rewrite <-(n2w_w2n offset)at 1;apply Yq;lia).
destruct(YDQ _ _ _ _ _(w2n bloom+w2n offset)1 Addr ltac:(lia)Store)as(L & _ & W).
split;[repeat(apply YcI;[discriminate|]);unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;exact Bh|].
intros a' Low;change(memory a a'=memory s a');apply W;left;lia.
Qed.
Theorem YhMt {F}(s t:state 64 F)bloom:
Ya s(strlit "bloom")bloom ->w2n bloom<=heapEnd ->
evaluate(While YaTz YazV,s)=(None,t) ->older_words s t(w2n bloom).
Proof.
intros B Fit Run;assert(Inv:Ya t(strlit "bloom")bloom /\older_words s t(w2n bloom)).
{ refine(YaCD(fun u=>Ya u(strlit "bloom")bloom /\older_words s u(w2n bloom))YaTz YazV eq_refl(fun _ H=>H)_ s t _ Run).
- intros u v(U & Old)E;destruct(YhMm u v bloom U Fit E)as(V & W);split;[exact V|intros a Low;rewrite W by exact Low;apply Old,Low].
- split;[exact B|intros a _;reflexivity]. }
exact(proj2 Inv).
Qed.
End QaWE.

Module QaYE.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qee Qa0 Qayh Qdl Qik Qav QcJ QfZ Qfk.
Import QMr Q2I.
Import Parameters.

Import Qagp QaKx Qaeb QaY QMr Q2I.
Import QaKa QaLF Qex.
Import QaC QaD4 QaLG QaIG Qvy.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaMO Qdf QaP Qav QaX Qak.
Import ast.
Import Qad QaWE QawG QaGs Qae Qavp Qw3 Qff QbY QaL Qa0 Qag Qpi.
Definition YbC5 := discard "keccak256"[loc "entry";loc "n";loc "h"].
Lemma YhMo {F}(s t:state 64 F)st pad front dst n:
mapped s ->YbY s st pad front ->Ya s(strlit "n")(n2w n) ->
Ya s(strlit "h")dst ->n<dimword 64 ->w2n dst+32<=dimword 64 ->
evaluate(YbC5,s)=(None,t) ->
forall a,w2n front<=w2n a ->w2n a+8<=w2n dst ->memory t a=memory s a.
Proof.
intros M(St & Pad & Al & Ap & Sp & Pf)Nn Out Fit Room Call.
destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Run & _ & ->).
change(OPT_MMAP(eval s)[loc "entry";loc "n";loc "h"]=Some vs)in Args;cbn[OPT_MMAP eval loc]in Args;rewrite Nn,Out in Args.
destruct(FLOOKUP(locals s)(strlit "entry"))as[v|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yt1,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
intros a High Low;lazymatch type of Run with evaluate(_,?entry)=_=>apply(Yazs entry z st pad dst n val(proj1 M)St Pad eq_refl eq_refl Fit Al Ap ltac:(pose proof(w2n_lt front);lia)ltac:(pose proof(w2n_lt front);lia)Room Run(Yij a(memory entry a)))end.
- unfold YxZ,Yh8,YnM;cbn[Yij cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
Theorem Yhxu {F}(s t:state 64 F)hp bloom st pad front n ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->YbY s st pad front ->
Ya s(strlit "n")(n2w n) ->n<dimword 64 ->Ya s(strlit "bloom")bloom ->w2n bloom<=heapEnd ->
evaluate(Yh guestFn_add_to_bloom,s)=(Some(panSem.Return ret),t) ->
forall a,w2n front<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n bloom ->memory t a=memory s a.
Proof.
intros M Heap Fit Layout Nn Small B Cap Run.
destruct(YcSv _ _ _ hp ret M Heap Run)as(b & fin & Mb & Lb & Data & Alloc & End).
assert(Gb:globals b=globals s)by exact(f_equal snd Data).
assert(Hb:Yo b hp)by(unfold Yo;rewrite Gb;exact Heap).
destruct(Yber b fin(strlit "h")(Const(n2w 32))_ 32 hp ret Mb Hb Fit ltac:(vm_compute;reflexivity)eq_refl Alloc)as(c & last & Mc & Lc & Mem & Hc & Room & Top & Body & Last & _ & Gc).
destruct(YaB YbC5 _ _ _ _ eq_refl Body)as(u & Hash & Tail).
assert(Nc:Ya c(strlit "n")(n2w n))by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE,Lb,FLOOKUP_UPDATE;exact Nn).
assert(Bc:Ya c(strlit "bloom")bloom)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE,Lb,FLOOKUP_UPDATE;exact B).
assert(Dst:Ya c(strlit "h")hp)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
assert(LayoutC:YbY c st pad front)by(unfold YbY in *;rewrite Gc,Gb,!FLOOKUP_UPDATE;exact Layout).
pose proof(YhMo c u st pad front hp n Mc LayoutC Nc Dst Small ltac:(change(w2n(n2w 32:word 64))with 32 in *;pose proof(w2n_lt Yy);lia)Hash)as W.
assert(Bu:Ya u(strlit "bloom")bloom)by(unfold Ya;rewrite(Ybl(strlit "bloom")YbC5 eq_refl _ _ _ Hash Logic.I);exact Bc).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(idx & z & _ & Both & ->).
set(head:=set_var(strlit "idx")idx u)in *;assert(Bh:Ya head(strlit "bloom")bloom)by(unfold head;at_words).
destruct(Ydl(While YaTz YazV)_ head z ret(fun a b w E=>YfQ(While YaTz YazV)eq_refl a b _ E)Both)as(v & Loop & Tail2).
destruct(YaB Y8P _ _ _ _ eq_refl Tail2)as(e & Release & R).
pose proof(YP _ _ _ _ Hash Mc)as Mu;pose proof(YP _ head _ _ Loop Mu)as Mv.
pose proof(YaQ2 v e(proj1 Mv)Release)as Rel;pose proof(return_state _ _ _ _ R)as ->.
intros a High Low Older;rewrite End,Last;change(memory e a=memory s a);rewrite Rel,(YhMt head v bloom Bh Cap Loop a Older);change(memory u a=memory s a);rewrite W,Mem by assumption;exact(f_equal(fun x=>fst x a)Data).
Qed.
End QaYE.

Module QaZP.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qee Qa0 Qayh Qdl Qik Qav QcJ QfZ Qfk.
Import QMr Q2I.
Import Parameters.

Import Qagp QaKx Qaeb QaY QMr Q2I.
Import QaKa QaLF Qex.
Import QaC QaD4 QaLG QaIG Qvy.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaMO Qdf QaP Qav QaX Qak.
Import ast.
Import Qad QaWE QawG QaGs Qae Qavp Qw3 Qff QbY QaL Qa0 Qag Qpi.
Import QaYE QlM Qah Qjr.
Lemma Ylo0 {F}(s t:state 64 F)hp:Ya s(strlit "mark")hp ->
evaluate(While YaTz YazV,s)=(None,t) ->Ya t(strlit "mark")hp.
Proof.
intros H;apply(YaCD(fun u=>Ya u(strlit "mark")hp)YaTz YazV eq_refl(fun _ I=>I));[|exact H].
intros u v U E;pose proof(Yor(strlit "mark")YazV 0 eq_refl u hp U)as Keep;rewrite E in Keep;cbn[Yuo]in Keep;rewrite(proj1 WORD_ADD_0)in Keep;exact Keep.
Qed.
Theorem YfnC {F}(s t:state 64 F)hp ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
evaluate(Yh guestFn_add_to_bloom,s)=(Some(panSem.Return ret),t) ->Yo t hp.
Proof.
intros M H Fit Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & val & mid & last & Args & Look & Mark & Alloc & ->).
injection Args as <-;assert(Fn:FLOOKUP Yi(strlit "heap_mark")=Some([],(Yh guestFn_heap_mark,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Mark with evaluate(_,?en)=_=>change(evaluate(panLang.Return(Var Global(strlit "heap_ptr")),en)=(Some(panSem.Return val),mid))in Mark end.
rewrite evaluate_eqn in Mark;cbn[evaluate_body eval set_locals dec_clock set_clock globals]in Mark;unfold Yo in H;rewrite H in Mark;destruct(_<=?_)in Mark;[injection Mark as <- <-|discriminate Mark].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mk:Ya b(strlit "mark")hp)by(unfold b;at_words).
destruct(Yber b last(strlit "h")(Const(n2w 32))_ 32 hp ret M H Fit ltac:(vm_compute;reflexivity)eq_refl Alloc)as(c & fin & Mc & Lc & _ & _ & _ & _ & Body & _ & G & _).
assert(Kc:Ya c(strlit "mark")hp)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE;exact Mk).
destruct(YaB YbC5 _ _ _ _ eq_refl Body)as(u & Hash & Tail).
assert(Ku:Ya u(strlit "mark")hp)by(unfold Ya;rewrite(Ybl(strlit "mark")YbC5 eq_refl _ _ _ Hash Logic.I);exact Kc).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(idx & z & _ & Both & ->);set(head:=set_var(strlit "idx")idx u)in *.
assert(Kh:Ya head(strlit "mark")hp)by(unfold head;at_words).
destruct(Ydl(While YaTz YazV)_ head z ret(fun a b w E=>YfQ(While YaTz YazV)eq_refl a b _ E)Both)as(v & Loop & Tail2).
destruct(YaB Y8P _ _ _ _ eq_refl Tail2)as(e & Rel & R).
pose proof(YP _ _ _ _ Hash Mc)as Mu;pose proof(YP _ head _ _ Loop Mu)as Mv.
destruct(Yabp v e hp(proj1 Mv)(Ylo0 head v hp Kh Loop)Rel)as(_ & _ & Store).
pose proof(return_state _ _ _ _ R)as ->;unfold Yo;change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord hp));rewrite G;change(FLOOKUP(globals e)(strlit "heap_ptr")=Some(ValWord hp));rewrite Store,FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YgVI {F}(s t:state 64 F)st pad front ret:code s=Yi ->
YbY s st pad front ->evaluate(Yh guestFn_add_to_bloom,s)=(Some(panSem.Return ret),t) ->
YbY t st pad front.
Proof.
intros C(St & Pad & Bounds)Run;destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(A & B).
pose proof(Yao _ _ A(Yh guestFn_add_to_bloom,s)C eq_refl _ _ Run)as S.
pose proof(Yao _ _ B(Yh guestFn_add_to_bloom,s)C eq_refl _ _ Run)as P.
unfold YbY;rewrite S,P;auto.
Qed.
End QaZP.

Module Qavt.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qee Qa0 Qayh Qdl Qik Qav QcJ QfZ Qfk.
Import QMr Q2I.
Import Parameters.

Import Qagp QaKx Qaeb QaY QMr Q2I.
Import QaKa QaLF Qex.
Import QaC QaD4 QaLG QaIG Qvy.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaMO Qdf QaP Qav QaX Qak.
Import ast.
Import Qad QaWE QawG QaGs Qae Qavp Qw3 Qff QbY QaL Qa0 Qag Qpi.
Import QaYE QlM Qah Qjr.
Import QaZP Qne.
Section Bloom.
Context {F:Type}(origin:state 64 F)(hp out st pad front addr:word 64).
Hypothesis Hi:w2n hp<=w2n Yy.
Hypothesis Cap:w2n out<=heapEnd.
Hypothesis High:w2n front<=w2n addr.
Hypothesis Hlow:w2n addr+8<=w2n hp.
Hypothesis Olow:w2n addr+8<=w2n out.
Definition bloom_inv(s:state 64 F):=mapped s /\Ya s(strlit "out")out /\Yo s hp /\
YbY s st pad front /\memory s addr=memory origin addr.
Definition bloom_safe p:=forall(s t:state 64 F),bloom_inv s ->evaluate(p,s)=(None,t) ->bloom_inv t.
Lemma bloom_set s k v:k<>strlit "out" ->bloom_inv s ->bloom_inv(set_var k v s).
Proof.
intros Diff(M & O & H & S & W);split;[exact M|split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|auto]].
Qed.
Lemma bloom_leave s t k:k<>strlit "out" ->bloom_inv t ->bloom_inv(YcP s t k).
Proof.
intros Diff(M & O & H & S & W);split;[exact M|split;[apply YcI;assumption|auto]].
Qed.
Lemma bloom_dec k sh e q:k<>strlit "out" ->bloom_safe q ->bloom_safe(Dec k sh e q).
Proof. intros K Step s t Inv Run;destruct(YdH _ _ _ _ _ _ Run)as(v & u & _ & Tail & ->);apply bloom_leave;[exact K|apply(Step _ _(bloom_set _ _ _ K Inv)Tail)]. Qed.
Lemma bloom_seq p q:bloom_safe p ->bloom_safe q ->bloom_safe(Seq p q).
Proof. intros P Q s t Inv Run;destruct(Ya3 _ _ _ _ Run)as(u & A & B);exact(Q _ _(P _ _ Inv A)B). Qed.
Lemma bloom_while g p:ordinary_with_bytes p=true ->bloom_safe p ->bloom_safe(While g p).
Proof. intros Safe Step;exact(YaCD bloom_inv g p Safe(fun _ H=>H)Step). Qed.
Lemma bloom_assign k e:k<>strlit "out" ->bloom_safe(Assign Local k e).
Proof. intros K s t Inv Run;destruct(YcU _ _ _ _ Run)as(v & _ & ->);apply bloom_set;assumption. Qed.
Lemma bloom_add src width:width<dimword 64 ->bloom_safe(discard "add_to_bloom"[loc "out";src;Const(n2w width)]).
Proof.
intros Small s t(M & O & H & S & W)Call;pose proof(YP _ _ _ _ Call M)as Mt.
destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Run & _ & ->).
change(OPT_MMAP(eval s)[loc "out";src;Const(n2w width)]=Some vs)in Args;cbn[OPT_MMAP]in Args;change(eval s(loc "out")=Some(ValWord out))in O;rewrite O in Args;destruct(eval s src)as[v|]in Args;[|discriminate Args];injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "add_to_bloom")=Some([(strlit "bloom",One);(strlit "entry",One);(strlit "n",One)],(Yh guestFn_add_to_bloom,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(B:Ya entry(strlit "bloom")out)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")(n2w width))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
split;[exact Mt|split;[exact O|split;[exact(YfnC entry z hp val M H Hi Run)|split;[exact(YgVI entry z st pad front val(proj1 M)S Run)|]]]].
exact(eq_trans(Yhxu entry z hp out st pad front width val M H Hi S Nn Small B Cap Run addr High Hlow Olow)W).
Qed.
Definition bloom_log_row:=match first_loop(Yh guestFn_logs_bloom)with Some(_,p)=>p|None=>Skip end.
Definition bloom_rows:=While(Cmp asm.Less(loc "i")(loc "n"))bloom_log_row.
Lemma checked_bloom_rows:bloom_safe bloom_rows.
Proof.
unfold bloom_rows,bloom_log_row;cbn[first_loop Yh guestFn_logs_bloom body].
repeat first[apply bloom_while;[reflexivity|]|apply bloom_dec;[discriminate|]|apply bloom_seq|apply bloom_assign;discriminate|apply bloom_add;vm_compute;reflexivity].
Qed.
End Bloom.
Theorem YeG8 {F}(s t:state 64 F)hp out st pad front ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->YbY s st pad front ->
Ya s(strlit "out")out ->w2n out<=heapEnd ->
evaluate(Yh guestFn_logs_bloom,s)=(Some(panSem.Return ret),t) ->
forall addr,w2n front<=w2n addr ->w2n addr+8<=w2n hp ->w2n addr+8<=w2n out ->memory t addr=memory s addr.
Proof.
intros M H Hi S O Cap Run addr High Low Old.
destruct(YaB(YEx(loc "out")(Const(n2w 256)))_ _ _ _ eq_refl Run)as(u & Clear & Tail).
assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(YNX s u(loc "out")(Const(n2w 256))out 256(proj1 M)O eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Clear)as(L & G & W).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(n & z & _ & Run1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ Run1)as(p & z1 & _ & Run2 & ->).
destruct(returned_decl _ _ _ _ _ _ _ Run2)as(i & z2 & _ & Both & ->).
lazymatch type of Both with evaluate(_,?st)=_=>set(head:=st)in * end.
destruct(Ydl bloom_rows _ head z2 ret(fun a b w E=>YfQ bloom_rows eq_refl a b _ E)Both)as(v & Loop & Done).
pose proof(return_state _ _ _ _ Done)as ->.
assert(Mu:mapped u)by exact(YP _ _ _ _ Clear M).
assert(Bh:Ya head(strlit "out")out)by(unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;exact O).
assert(Hh:Yo head hp)by(change(Yo u hp);unfold Yo;rewrite G;exact H).
assert(Sh:YbY head st pad front)by(change(YbY u st pad front);unfold YbY;rewrite G;exact S).
assert(Init:bloom_inv s hp out st pad front addr head)by(split;[exact Mu|split;[exact Bh|split;[exact Hh|split;[exact Sh|apply W;left;exact Old]]]]).
exact(proj2(proj2(proj2(proj2(checked_bloom_rows s hp out st pad front addr Hi Cap High Low Old head v Init Loop))))).
Qed.
End Qavt.

Module QbR9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS.
Import QFQ Qam QaS QbY Qlb QcI.
Import Qf1 QiB.
Import QaL Qav Qc0 Qc2 Qa0.
Definition Ydj6(p:prog 64):=match p with
|panLang.Call _ f _=>bool_decide(f=strlit "logs_bloom")|_=>false end.
Lemma YhMq:forallb(YaE Ydj6 YIr)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ye8z {F} a b(s dest:state 64 F)p:
code s=Yi ->excludes_site Ydj6 YIr a=true ->Ydj6 p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(YaT _ _ YhMq _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem YdOX {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
Ydj6 p=true ->reached QG.entry_call s p u ->YbY u Yc3 Yc2 YF.
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(Ye8z Yf2 _ entry u p C eq_refl Mark Tail)as(a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(Ye8z Ymg _ a u p Ca eq_refl Mark T1)as(b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(Ye8z YmB _ b u p Cb eq_refl Mark T2)as(c & Sponge & T3).
exact(Yaaj entry a b c M Base Mem Sha Sponge p u T3).
Qed.
End QbR9.

Module QbJi.
Import extra.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS.
Import QFQ Qam QaS QbY Qlb QcI.
Import Qf1 QiB.
Import Qavt QaL Qav Qc0 Qc2 Qa0.
Import QbR9 Qab.
Import QbR8.
Theorem YfVs {F}(start s t:state 64 F)expr out hp frame:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(discard "logs_bloom"[expr;loc "bloom"])s ->
Ya s(strlit "bloom")out ->Yo s hp ->w2n hp<=w2n Yy ->w2n out<=heapEnd ->
(forall a,cells frame a ->w2n YF<=w2n a /\w2n a+8<=w2n hp /\w2n a+8<=w2n out) ->
holds frame(memory s) ->evaluate(discard "logs_bloom"[expr;loc "bloom"],s)=(None,t) ->
holds frame(memory t).
Proof.
intros M Base At Out Hp Cap Fit Cells Held Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(YdOX start s(discard "logs_bloom"[expr;loc "bloom"])M Base eq_refl At)as Scratch.
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & body & ls & rt & val & z & A & Look & Body & _ & ->).
change(OPT_MMAP(eval s)[expr;loc "bloom"]=Some vs)in A.
cbn[OPT_MMAP eval loc]in A;rewrite Out in A;destruct(eval s expr)as[v|]in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "logs_bloom")=Some([(strlit "logs",One);(strlit "out",One)],(Yh guestFn_logs_bloom,One)))by(vm_compute;reflexivity).
destruct(YbJX s _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as(-> & -> & ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(O:Ya entry(strlit "out")out)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
apply(holds_local frame(memory s)(memory z));[|exact Held];intros a Own.
destruct(Cells a Own)as(High & Low & Before);exact(YeG8 entry z hp out _ _ _ val Ms Hp Cap Scratch O Fit Body a High Low Before).
Qed.
End QbJi.

Module Qdme.

Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Ql7 Qb2 Qb0 QcN QQc Qao Qd9 Qc2 Qa0 Qak QN Qa3 QJ QU QNm.
Open Scope N_scope.
Import extra.
Import QaD3 Qae Qaf QT Qat QdP.
Local Definition YlTo:=match withdrawal_root_allocation with DecCall _ _ _ _ q=>q|_=>Skip end.
Local Definition YhsB:=match YlTo with Seq _ q=>q|_=>Skip end.
Local Definition YlTn:=List.nth 2 YZl[].
Local Example actual_withdrawal_output:
withdrawal_root_allocation=YapY "wroot" 32(Seq(YaFW YlTn)YhsB) /\
allcalls(strlit "build_mpt_indexed")YhsB=[].
Proof. split;reflexivity. Qed.

Theorem YiFE {F}(s caller:state 64 F)site args:
code s=Yi ->lreach withdrawal_root_allocation s site caller ->YJ site(strlit "build_mpt_indexed")args ->
memory caller=memory s.
Proof.
intros C Path Here;rewrite(proj1 actual_withdrawal_output)in Path.
destruct(Ynb _ _ _ _ _ _ _ _ Path)as[(-> & _)|(body & ls & rt & val & z & Entry & Run & Shape & Rest)];
[destruct Here as[Bad _];discriminate Bad|].
assert(A:OPT_MMAP(eval s)[Const(n2w 32)]=Some[ValWord(n2w 32)])by reflexivity.
destruct(YpR s _ _ _ _ _ _ _ _ _ C Yet Entry A)as(-> & ->).
lazymatch type of Run with evaluate(_,?en)=_=>destruct(YdK en z _ val C eq_refl Run)as(ptr & _ & _ & _ & -> & Mem & _)end.
destruct(lreach_seq _ _ _ _ _ Rest)as[(-> & _)|[Left|(u & _ & Right)]];[contradiction| |].
- destruct(lreach_first _ _ _ _ Left)as[(_ & ->)|(p & st & Edge & _)];[exact Mem|inversion Edge].
- pose proof(Yfo _ _ _ _ _ _ Right Here)as Bad;rewrite(proj2 actual_withdrawal_output)in Bad;contradiction.
Qed.
End Qdme.

Module QbWX.
Import Qaa.
Import Base Classical.
Import words.

Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbJi QaD3 Qdme Qa0 Qc2 QaL Qad Qaf QN QT QJ Qa3 Qao Qae QQ QG Qan Qaj QU Qab QdP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YhMk {F}(start s caller:state 64 F)site args hp frame:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YB8 s ->
lreach YB8 s site caller ->YJ site(strlit "build_mpt_indexed")args ->
Yo s hp ->w2n hp<=w2n Yy ->
(forall a,cells frame a ->w2n YF<=w2n a /\w2n a+8<=w2n hp) ->
holds frame(memory s) ->holds frame(memory caller).
Proof.
intros M Base At Path Here Hp Bound Cells Held.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct final_execution_builder_shapes as(_ & _ & Shape).
rewrite Shape in Path,At.
destruct(YerO s caller "bloom" 256 _ site args hp C Hp Bound Path Here)
as(u & Step & Rest & Out & Mem & H & Room & Limit).
set(expr:=panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]):exp 64).
set(call:=discard "logs_bloom"[expr;loc "bloom"]).
change(lreach(Seq call withdrawal_root_allocation)u site caller)in Rest.
destruct(Ydvd u caller call withdrawal_root_allocation site args
ltac:(change(~In args[]);auto)Rest Here)as(z & Bloom & Next & To).
pose proof(Yn _ _ _ _ _ _ At(Yac _ _ _ _ Step))as A.
assert(B:reached QG.entry_call start call u)by(eapply reached_child;[exact A|apply seq_left_run]).
assert(HeldU:holds frame(memory u))by(now rewrite Mem).
assert(Phys:w2n Yy<=heapEnd)by(vm_compute;discriminate || reflexivity).
assert(HeldZ:holds frame(memory z)).
{ apply(YfVs start u z expr hp(Yaa hp(n2w 256))frame M Base B Out H Limit ltac:(lia));try assumption.
intros a Cell;destruct(Cells a Cell)as(Front & Old);repeat split;try assumption;lia. }
rewrite(YiFE z caller site args(YcV _ _ _ _(YN _ _(proj1 M)_ _ A)Next)To Here);exact HeldZ.
Qed.
End QbWX.

Module QaIj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QaZ QbB Qd3 QaN Qa5 QA4 Qdz Qmb.
Open Scope N_scope.
Import Qo4 Qdb Qbz.
Import QaF4 QJF QcB QaL QaS QZ Quu Qae.
Import QbR QdB QcJ.
Import QaB Qgs QaOx QaGT Qci Qd5 Qbu.
Import Qgq QaU6 QaNQ QawY.
Import QaY QcN QaM Qe7 Qag Qcv QaZ Qa8 QU.
Import Qc2 Qa2 Qa0 Q6N QaUt QbY QaTF QhD QbL Qab QbP.
Import extra.
Import QaEu QJ6 Qee.
Import Qbs QlM QaP Qak Qdw.
Import QbJa QbR2 Qfk Qam Qat Qad QaFy QaN.
Import Qei Qfo Qaf Qac Qkp QbWE.
Import Q9l.
Import Qb8F QfP.
Import ProtectedGlobal Qa2.
Import Qaa Qb8G QcqF QHH.
 
Definition YaGl {F}(s:state 64 F)si pl frontier:=exists hp fp sp st pad,
YaL s hp fp sp /\YbK hp fp sp /\YbY s st pad frontier /\
w2n frontier<=w2n si /\w2n si+8<=w2n hp /\memory s si=panSem.Word pl /\
w2n frontier<=w2n(pl+n2w 40)%w /\w2n(pl+n2w 40)%w+8<=w2n hp /\YaXW(memory s)pl 40.
Lemma Yib6 {F}(s:state 64 F)si pl fr:YaGl s si pl fr ->YgER s si.
Proof. intros(hp & fp & sp & st & pad & H);exists hp,fp,sp,pl,st,pad,fr;exact H. Qed.
Lemma counted_same {F}(s t:state 64 F)si pl fr:Yx t=Yx s ->YaGl s si pl fr ->YaGl t si pl fr.
Proof.
intros Same(hp & fp & sp & st & pad & H).
pose proof(f_equal fst Same)as Mem;pose proof(f_equal snd Same)as Gr;change(memory t=memory s)in Mem;change(globals t=globals s)in Gr.
exists hp,fp,sp,st,pad;unfold YaL,YbY,YaXW in *;rewrite Gr,Mem;exact H.
Qed.
Section Explicit.
Variable Q:word 64->word 64->Prop.
Definition Yeke {F}(s:state 64 F)si:=exists pl fr,YaGl s si pl fr /\Q si pl.


Theorem YlIF {F}(s t:state 64 F)si pl fr ret:mapped s ->YaGl s si pl fr ->
evaluate(Yh guestFn_is_valid_versioned_hashes,s)=(Some(panSem.Return ret),t) ->YaGl t si pl fr.
Proof.
intros M(hp & fp & sp & st & pad & P & O & Sc & Lo & Sr & Obj & PlLo & Pr & k & Bound & Count)Run.
assert(Init:Ya7r s s hp fp sp)by(split;[exact M|exists hp;split;[exact P|split;[exact O|split;[reflexivity|intros;reflexivity]]]]).
destruct(Ycdw s s t hp fp sp _ Init Run Logic.I)as(_ & fin & Pf & Ofn & G & Cells).
assert(Keys:forall key,List.In key[strlit "keccak_st";strlit "keccak_pad"] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key)
by(intros key K;exact(YbD key _(@Qa2.Ybw F key 14)_(YlIH key K)s t _(proj1 M)Run)).
exists fin,fp,sp,st,pad;split;[exact Pf|split;[exact Ofn|split;[unfold YbY;rewrite !Keys by(simpl;auto);exact Sc|]]].
split;[exact Lo|split;[lia|split;[rewrite Cells by exact Sr;exact Obj|split;[exact PlLo|split;[lia|exists k;split;[exact Bound|rewrite Cells by exact Pr;exact Count]]]]]].
Qed.


End Explicit.
End QaIj.

Module QcVE.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import Qey QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5.
Import Qih Qbv2 Qa33.
Import QaVV Qfd Qaz.
Import Qc1 Qcs QaP Qcv Qa6z Qac QkR Qd3 QaYA Qol QcJ Qa1N Qa6E QbCl Qdj QbCp.
Import QaKw Qbk QeY QcqJ QfP Qcm QbaK QaIj.
Example allocation_after_state_init:
forallb(cut_entry Yd6 Y7R YLF)(functions guestAst)=true /\
Ye0 Yd6 Y7R YLF QG.entry_call=true /\
Ye0 Yd6 Y7R YLF Yqq=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example allocation_excluded:forallb(YaE Y7R YUQ)(functions guestAst)=true /\
excludes_site Y7R YUQ YfU=true /\Y7R Yqq=true /\
Y7R constructor_tail=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YecR f:=negb(existsb(fun n=>bool_decide(f=strlit n))
["main";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"verify_stateless_new_payload";"run_attempt"]).
Definition YfpY:=match Yqq with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example allocation_once:forallb(YaE Y7R YecR)(functions guestAst)=true /\
excludes_site Y7R YecR YfpY=true /\YecR(strlit "alloc")=true /\
Yqq=DecCall(strlit "bh")One(strlit "alloc")[panLang.Const(n2w 32)]YfpY.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YcHp:Y7R Yqq=true.
Proof. exact(proj1(proj2(proj2 allocation_excluded))). Qed.
 
Lemma YhBJ {F}(s u:state 64 F):code s=Yi ->reached Yqq s Yqq u ->u=s.
Proof.
intros C R;destruct(Ya5 _ _ _ _ R)as[(_ & ->)|(a & t & Edge & Rest)];[reflexivity|exfalso].
destruct allocation_once as(Table & Cont & Alloc & Shape).
pose proof YcHp as Mk;revert Edge;rewrite Shape;intro Edge;rewrite Shape in Mk.
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(Yeh _ _ Table _ _ _ _ _ _ C E Alloc)as No end.
pose proof(YaT _ _ Table _ _ _ _(Ye5 _ _ _ _ C Edge)No Rest)as Off;rewrite Shape in Off;congruence.
- pose proof(YaT _ _ Table _ _ _ _(Ye5 _ _ _ _ C Edge)Cont Rest)as Off;rewrite Shape in Off;congruence.
Qed.
Lemma YdhS {F} p q(s u:state 64 F):
Y7R(Seq p q)=false ->excludes_site Y7R(fun _=>false)p=true ->
code s=Yi ->reached(Seq p q)s Yqq u ->
exists t,evaluate(p,s)=(None,t) /\reached(Seq p q)s q t /\reached q t Yqq u.
Proof.
intros Off Ex C Visit;destruct(Ya5 _ _ _ _ Visit)as[(Eq & _)|(r & st & Edge & Sub)].
{ pose proof YcHp as Bad;rewrite <-Eq in Bad;congruence. }
inversion Edge;subst;[pose proof(YaT Y7R(fun _=>false)ltac:(vm_compute;reflexivity)_ _ _ _ C Ex Sub)as No;pose proof YcHp;congruence|eexists;split;[eassumption|split;[eapply reached_child;[apply reached_root|exact Edge]|exact Sub]]].
Qed.
Lemma Yeav {F} k e p(s u:state 64 F):
Y7R(Dec k One e p)=false ->reached(Dec k One e p)s Yqq u ->
exists v,eval s e=Some v /\reached(Dec k One e p)s p(set_var k v s) /\reached p(set_var k v s)Yqq u.
Proof.
intros Off Path;destruct(Ya5 _ _ _ _ Path)as[(Eq & _)|(r & st & Edge & Sub)].
{ pose proof YcHp as Bad;rewrite <-Eq in Bad;congruence. }
inversion Edge;subst;eexists;split;[eassumption|split;[eapply reached_child;[apply reached_root|exact Edge]|exact Sub]].
Qed.
Theorem YhBL {F}(s sys:state 64 F)pl arr n:
code s=Yi ->Ya s(strlit "pl")pl ->memory s(pl+n2w 32)%w=Word arr ->memory s(pl+n2w 40)%w=Word(n2w n) ->
n<9223372036854775808 ->reached Yec s Yqq sys ->
exists h,reached Yec s Yyk h /\reached Yyk h Yqq sys /\Yb6F h arr n /\memory h=memory s /\globals h=globals s /\memaddrs h=memaddrs s /\be h=be s /\FLOOKUP(locals h)(strlit "si")=FLOOKUP(locals s)(strlit "si").
Proof.
intros C Pl Arr Count Cap Path;rewrite checked_header_scan_shape in Path;unfold YchV in Path.
lazymatch type of Path with reached(Seq ?a ?b)?st _ _=>destruct(YdhS a b st sys eq_refl eq_refl C Path)as(s1 & Skip & R1 & P1)end;rewrite evaluate_eqn in Skip;injection Skip as <-.
lazymatch type of P1 with reached(Dec ?k One ?e ?b)?st _ _=>destruct(Yeav k e b st sys eq_refl P1)as(v & Read & R2 & P2)end.
destruct(Yhm _ _ _ Read)as(w & ->);pose proof(Ym5 _ _ _ _(Ybc _ _ _ _ Pl)Read)as A;rewrite Arr in A;injection A as <-.
set(s2:=set_var(strlit "txs")(ValWord arr)s)in *.
assert(Pl2:Ya s2(strlit "pl")pl)by(unfold s2,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pl).
lazymatch type of P2 with reached(Dec ?k One ?e ?b)?st _ _=>destruct(Yeav k e b st sys eq_refl P2)as(v & ReadN & R3 & P3)end.
destruct(Yhm _ _ _ ReadN)as(w & ->);pose proof(Ym5 _ _ _ _(Ybc _ _ _ _ Pl2)ReadN)as A;change(memory s(pl+n2w 40)%w=Word w)in A;rewrite Count in A;injection A as <-.
lazymatch type of P3 with reached(Dec ?k One ?e ?b)?st _ _=>destruct(Yeav k e b st sys eq_refl P3)as(v & [= <-] & R4 & P4)end.
lazymatch type of P4 with reached _ ?en _ _=>set(entry:=en)in * end.
lazymatch type of P4 with reached(Seq ?a ?b)?st _ _=>destruct(YdhS a b st sys eq_refl eq_refl C P4)as(mid & Scan & R5 & Suffix)end.
assert(Args:Ya entry(strlit "txs")arr /\Ya entry(strlit "ntx")(n2w n) /\Ya entry(strlit "i")(n2w 0)).
{ unfold entry,s2,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(T & Nn & I);destruct(YeLS entry mid arr n Cap T Nn I Scan)as(Pos & Same).
lazymatch type of Suffix with reached(Seq ?a ?b)?st _ _=>destruct(YdhS a b st sys eq_refl eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Scan)C)Suffix)as(h & Final & R6 & End)end;rewrite evaluate_eqn in Final;injection Final as <-.
exists mid;split;[rewrite checked_header_scan_shape;unfold YchV;eapply Yn;[exact R1|];eapply Yn;[exact R2|];eapply Yn;[exact R3|];eapply Yn;[exact R4|];eapply Yn;[exact R5|exact R6]|].
pose proof(Yf6 _(@YgZ F)YbhD eq_refl entry _ _ C Scan)as Data.
destruct(evaluate_invariants _ _ _ _ Scan)as(Dom & _ & Byte & _).
split;[exact End|split;[exact Pos|split;[exact Same|split;[exact(f_equal snd Data)|split;[exact Dom|split;[exact Byte|]]]]]].
transitivity(FLOOKUP(locals entry)(strlit "si"));[exact(Ybl(strlit "si")YbhD eq_refl _ _ _ Scan Logic.I)|].
unfold entry,s2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YhBC input ctxt s0 k sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yqq sys ->
exists h hdr si pl key bs arr n,Yho start si /\reached QG.entry_call start Yyk h /\
reached Yyk h Yqq sys /\
Yo h hdr /\w2n hdr<=w2n Yy /\Ycw h hdr /\Ya h(strlit "si")si /\
memory h si=Word pl /\FLOOKUP(globals(YcA start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n YF<=w2n key /\w2n key+16<=w2n si /\w2n si+96<=w2n pl /\
w2n pl+136<=w2n bs /\w2n bs<=w2n hdr /\FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\Yal2(memory h)pl /\
memory h(pl+n2w 32)%w=Word arr /\memory h(pl+n2w 40)%w=Word(n2w n) /\n<=2^32 /\
(0<n ->w2n YF<=w2n arr /\Yw9 start hdr arr) /\w2n arr+16*n<=w2n hdr /\Yod h arr hdr n.
Proof.
intros D start Root;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct allocation_after_state_init as(Closed & Init & Bad).
destruct(Yft _ _ _ Closed _ _ _ _ C Init Bad Root)as(q & st & K & Reach & From).
pose proof(Yc9 Yd6 _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YaBQ input ctxt s0 k st D Reach)as(hdr & H & Hi & Layout).
destruct(YaOH input ctxt s0 k st D Reach)
as(si & pl & fin & key & Si & Pl & Obj & Gap & Key & Front & Room & Floor & Size & arr & n & Arr & Num & Bound & Order & Fits & Raw).
destruct(YbsZ input ctxt s0 k st D Reach)
as(si' & pl' & cap & bs & Digit & Si' & Pl' & Obj' & _ & _ & Gap' & _ & Slice & Bs & Above).
unfold Ya in Si',Pl';rewrite Si in Si';injection Si' as <-;rewrite Pl in Pl';injection Pl' as <-.
destruct(YhBL st sys pl arr n(YN _ _ C _ _ Reach)Pl Arr Num ltac:(lia)From)
as(h & Here & Rest & Pos & Mem & Gl & Dom & Byte & Loc).
assert(Htop:w2n bs<=w2n hdr)by(destruct Layout as(owner & tab & B & _ & _ & Sep & End & _);rewrite Bs in B;injection B as <-;lia).
exists h,hdr,si,pl,key,bs,arr,n;split;[exact Digit|];split;[exact(Yn _ _ _ _ _ _ Reach Here)|split;[exact Rest|]].
split;[unfold Yo;rewrite Gl;exact H|split;[exact Hi|]].
split;[apply(Yqm st h hdr hdr Layout(N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]|].
split;[unfold Ya;rewrite Loc;exact Si|];assert(Fin:w2n fin<=w2n hdr)by(destruct Floor as(stop & G & Lo & _);unfold Yo in H;rewrite H in G;injection G as <-;lia).
split;[rewrite Mem;exact Obj|split;[exact Key|split;[exact Front|split;[exact Room|split;[exact Gap|split;[lia|split;[exact Htop|split;[rewrite Gl;exact Bs|split;[rewrite Mem;exact Slice|]]]]]]]]].
split;[rewrite Mem;exact Arr|split;[rewrite Mem;exact Num|split;[lia|]]].
split;[intro PosN;specialize(Order PosN);split;[lia|right;intros key' Z;unfold start in Z;rewrite Key in Z;injection Z as <-;lia]|].
split;[lia|apply(Ycdr st h arr fin hdr n Raw Pos);[lia|lia|intros;rewrite Mem;auto]].
Qed.
 
Theorem YhBA input ctxt s0 k s si lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yqq s ->Ya s(strlit "si")si ->
lower<=clock s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
exists pl(hdr:word 64),YaGl s si pl YF /\Yho start si /\w2n si+96<=w2n pl /\w2n pl+136<=w2n hdr.
Proof.
intros D start At SiS Cut Prior Saved;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YhBC input ctxt s0 k s D At)
as(h & hdr & si0 & pl & key & bs & arr & n & Digit & Site & Path & H & Hi & Table & Si & Obj & Key & Front & KeyHi & Gap & PlHi & BsHi & Bs & Slice & Arr & Count & Bound & Ord & Room & V).
pose proof(path_mapped _ _ _ _ M Site)as Mh.
pose proof YcHp as Mk.
change(reached(DecCall(strlit "hdr")One(strlit "payload_header")[Var Local(strlit "si")]constructor_tail)h Yqq s)in Path.
destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(q & b & Edge & Tail)].
{ exfalso;pose proof(f_equal Y7R Bad)as E;rewrite Mk in E;vm_compute in E;discriminate E. }
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(YfU,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mh)Fn L)as -> end.
pose proof(YaT _ _(proj1 allocation_excluded)YfU(set_locals ls(dec_clock h))Yqq s(proj1 Mh) (proj1(proj2 allocation_excluded))Tail)as No;congruence.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof E as Origin;destruct E as(vs & Args & L & _)end.
change(extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Si in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 Mh),Fn in L;destruct(_ && _)%bool in L;[injection L as PC LS SH;subst;try clear SH|discriminate L].
lazymatch goal with E:evaluate(YfU,?en)=(Some(panSem.Return ?rv),?last) |- _=>set(entry:=en)in *;rename E into Run end.
assert(AtE:reached QG.entry_call start YfU entry)by(eapply reached_child;[exact Site|eapply bound_run;exact Origin]).
assert(S:Ya entry(strlit "si")si0)by reflexivity.
pose proof(YaH _ _ _ _ Tail)as Cl.
lazymatch type of Run with evaluate(_,_)=(Some(panSem.Return ?rv),?last)=>set(fin:=last)in *;set(ret:=rv)in * end.
set(out:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in *.
change(clock s<=clock fin)in Cl.
assert(Keep:forall a,w2n si0<=w2n a ->w2n a+16<=w2n hdr ->memory fin a=memory h a).
{ intros a Lo Top;destruct(memory h a)as[first]eqn:A;destruct(memory h(a+n2w 8)%w)as[second]eqn:B.
assert(OrdA:Yw9 start hdr a)by(right;intros k' K;unfold start in K;rewrite Key in K;injection K as <-;lia).
exact(proj1(YaKo input ctxt s0 k entry fin hdr si0 pl arr n ret lower a first second D AtE H Hi Table S Obj ltac:(lia)ltac:(lia)Arr Count Bound Ord Room V ltac:(split;[exact A|exact B])ltac:(lia)Top OrdA Prior Saved Run ltac:(lia))). }
 
change(reached(Seq panLang.Skip Yqq)out Yqq s)in Tail.
destruct(YdhS panLang.Skip Yqq out s eq_refl eq_refl(proj1(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site Edge)))Tail)as(t & Skip & _ & Self).
rewrite evaluate_eqn in Skip;injection Skip as <-.
pose proof(YhBJ out s(proj1(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site Edge)))Self)as ->.
assert(SiEq:si=si0)by(unfold Ya in SiS;unfold out in SiS;cbn[set_var set_locals locals]in SiS;rewrite FLOOKUP_UPDATE in SiS;destruct(decide _)as[Eq|_];[discriminate Eq|];unfold Ya in Si;rewrite Si in SiS;injection SiS as <-;reflexivity).
subst si.
destruct(Yb0l start out lower M(Yad _ _ _ D)Prior Saved At Cut)as(hp & fp & sp & P & O).
assert(Floor:YaG(w2n hdr)(globals out))by(exact(Ybx3 entry fin(w2n hdr)ret(proj1 Mh)ltac:(exists hdr;split;[exact H|lia])Run)).
assert(HpHi:w2n hdr<=w2n hp)by(destruct Floor as(z & Z & Lo & _);pose proof(proj1 P)as Hp0;change(FLOOKUP(globals out)(strlit "heap_ptr")=Some(ValWord hp))in Hp0;rewrite Hp0 in Z;injection Z as <-;lia).
assert(Pl40:w2n(pl+n2w 40)%w=w2n pl+40)by(rewrite Yq;[reflexivity|pose proof(w2n_lt hdr);lia]).
exists pl,hdr;split;[|split;[exact Digit|split;[exact Gap|lia]]].
exists hp,fp,sp,Yc3,Yc2;split;[exact P|split;[exact O|split;[exact(Yb0m start out M(Yad _ _ _ D)At)|]]].
split;[lia|split;[lia|split;[change(memory fin si0=Word pl);rewrite Keep by lia;exact Obj|split;[lia|split;[lia|]]]]].
exists n;split;[exact Bound|change(memory fin(pl+n2w 40)%w=Word(n2w n));rewrite Keep by lia;exact Count].
Qed.
End QcVE.

Module Qdmf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QaZ QbB Qd3 QaN Qa5 QA4 Qdz Qmb.
Open Scope N_scope.
Import Qo4 Qdb Qbz.
Import QaF4 QJF QcB QaL QaS QZ Quu Qae.
Import QbR QdB QcJ.
Import QaB Qgs QaOx QaGT Qci Qd5 Qbu.
Import Qgq QaU6 QaNQ QawY.
Import QaY QcN QaM Qe7 Qag Qcv QaZ Qa8 QU.
Import Qc2 Qa2 Qa0 Q6N QaUt QbY QaTF QhD QbL Qab QbP.
Import extra.
Import QaEu QJ6 Qee.
Import Qbs QlM QaP Qak Qdw.
Import QbJa QbR2 Qfk Qam Qat Qad QaFy QaN.
Import Qei Qfo Qaf Qac Qkp QbWE.
Import Q9l.
Import Qb8F QfP.
Import ProtectedGlobal Qa2.
Import Qaa Qb8G QcqF QHH.
Import QaIj Qg8 Qdq QbCo QbCq.
 
Theorem Yib4 {F} root(start s t:state 64 F)si pl fr ret(I:state 64 F ->Prop):
mapped start ->reached root start Yxo s ->I(Yl s) ->
(forall u,I(Yl u) ->YaGl u si pl fr) ->
YwI root start I Ya3R ->
evaluate(Yxo,s)=(Some(panSem.Return ret),t) ->YaGl t si pl fr.
Proof.
intros M Site Count Layout Writers Run.
destruct installed_header_fee_prefix as(Route & Check).
destruct(YgP _ _ _ _ Route _ _ _ _ _ Site Run)as(u & last & Path & Reach & _ & End).
pose proof(YfXz root start I(proj1 M)Writers _ _ _ _ Path Site Check Count)as Inv.
destruct(Layout u Inv)as(hp & fp & sp & st & pad & P & O & Sc & Lo & Hi & Obj & PlLo & PlHi & k & Cap & Cell).
destruct(YgnH u last hp fp sp st pad fr ret(path_mapped _ _ _ _ M Reach)P O Sc End)as(Ptr & Scratch & W).
destruct(YrI _ _ _ _ _ Path _ _ End)as(z & Body & Mg);rewrite Run in Body;injection Body as <-.
apply(counted_same last t si pl fr Mg);exists hp,fp,sp,st,pad;split;[exact Ptr|split;[exact O|split;[exact Scratch|]]].
split;[exact Lo|split;[exact Hi|split;[rewrite W by assumption;exact Obj|split;[exact PlLo|split;[exact PlHi|]]]]].
exists k;split;[exact Cap|rewrite W by assumption;exact Cell].
Qed.
Theorem Yi2V {F}(start en t:state 64 F)ws si pl fr ret:
mapped start ->reached QG.entry_call start Yxo en ->FLOOKUP(globals en)Yg3=Some(ValWord ws) ->
YaGl en si pl fr ->w2n ws+640<=w2n si ->w2n ws+640<=w2n(pl+n2w 40)%w ->
evaluate(Yxo,en)=(Some(panSem.Return ret),t) ->YaGl t si pl fr.
Proof.
intros M Root Ws(hp & fp & sp & st & pad & P & O & Sc & Lo & Hi & Obj & PlLo & PlHi & k & Cap & Cell)Above AbovePl Run.
pose proof(YaSw start en ws M Root Ws)as Words.
assert(Men:mapped en)by(exact(path_mapped _ _ _ _ M Root)).
set(I:=fun u:state 64 F=>YaL u hp fp sp /\YbY u st pad fr /\memory u si=panSem.Word pl /\ memory u(pl+n2w 40)%w=panSem.Word(n2w k)).
apply(Yib4 Yxo en en t si pl fr ret I Men(reached_root _ _)ltac:(unfold I;auto 6));[| |exact Run].
- intros u(Ptr & Scratch & A & B);exists hp,fp,sp,st,pad;repeat first[assumption|split|exists k].
- intros f vs pc ls sh H L u v val Reach E(Ptr & Scratch & A & B).
assert(Keys:forall key,List.In key YcJS ->FLOOKUP(globals v)key=FLOOKUP(globals u)key)
by(intros key K;exact(Qa2.Ybw key 9 f(digit_writer_keys f key H K)vs pc ls sh L u v _(YN _ _(proj1 Men)_ _ Reach)E)).
pose proof(Words f vs pc ls sh H L u v val Reach E si Above)as W.
pose proof(Words f vs pc ls sh H L u v val Reach E(pl+n2w 40)%w AbovePl)as V.
unfold I,YaL,YbY;change(globals(Yl v))with(globals v);change(memory(Yl v))with(memory v).
rewrite !Keys by(simpl;auto 6);rewrite W,V;auto 6.
Qed.
Import Qaj Qan QJ QcVE Qih Qdj QiM Qau QdC QcB Qai Qah.
Definition Yhs8 {F}(start:state 64 F)(si pl:word 64):=forall ws,Yo(YcA start)ws ->
w2n ws+640<=w2n si /\w2n ws+640<=w2n(pl+n2w 40)%w.


 




 
End Qdmf.

Module Qa36.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QaZ QbB Qd3 QaN Qa5 QA4 Qdz Qmb.
Open Scope N_scope.
Import Qo4 Qdb Qbz.
Import QaF4 QJF QcB QaL QaS QZ Quu Qae.
Import QbR QdB QcJ.
Import QaB Qgs QaOx QaGT Qci Qd5 Qbu.
Import Qgq QaU6 QaNQ QawY.
Import QaY QcN QaM Qe7 Qag Qcv QaZ Qa8 QU.
Import Qc2 Qa2 Qa0 Q6N QaUt QbY QaTF QhD QbL Qab QbP.
Import extra.
Import QaEu QJ6 Qee.
Import Qbs QlM QaP Qak Qdw.
Import QbJa QbR2 Qfk Qam Qat Qad QaFy QaN.
Import Qei Qfo Qaf Qac Qkp QbWE.
Import Q9l.
Import Qb8F QfP.
Import ProtectedGlobal Qa2.
Import Qaa Qb8G QcqF QHH.
Import Qao Qax QbyQ QcR.
Import QaIj Qdmf QcVE QbCq Qdq QiM Qaj Qau Qan QJ Qah Qai Qch.
Lemma YdTL {F} ds p(s:state 64 F)q t:follows_route ds p s q t ->clock t<=clock s.
Proof.
revert p s;induction ds as[|d rest IH];intros p s R;[destruct R as[_ ->];lia|].
destruct R as(b & u & _ & Edge & Tail);pose proof(YA8 _ _ _ _ Edge);pose proof(IH _ _ Tail);lia.
Qed.
 
Definition Yfeg {F}(start:state 64 F)lower:=forall s si,
reached QG.entry_call start Yo0 s ->lower<=clock s ->Ya s(strlit "si")si ->
exists hp fp sp pl,YaL s hp fp sp /\YbK hp fp sp /\w2n si+8<=w2n hp /\
memory s si=panSem.Word pl /\w2n(pl+n2w 40)%w+8<=w2n hp /\YaXW(memory s)pl 40.
Section Timed.
Variable Q:word 64->word 64->Prop.
Variable lower:N.
Theorem Ylyc {F}(start:state 64 F):mapped start ->
(forall s si,reached QG.entry_call start Yqq s ->lower<=clock s ->Ya s(strlit "si")si ->Yeke Q s si) ->
forall t si,reached QG.entry_call start YtF t ->lower<=clock t ->Ya t(strlit "si")si ->Yeke Q t si.
Proof.
intros M Counts t si Site Cut Si;destruct allocated_hash_route as(U & Slot & Check & Pure).
destruct(Ye9 _ _ _ _ _ _ U(proj1 M)Site)as(s & At & Path);pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(Yre _ _ _ _ _ _ _ U Slot(proj1 Ms)Path)as Vars;pose proof(YdTL _ _ _ _ _ Path)as Later.
destruct(Counts s si At ltac:(lia)ltac:(unfold Ya in *;rewrite <-Vars;exact Si))as(pl & front & (hp & fp & sp & st & pad & P & O & Scratch & Lo & Hi & Obj & PlLo & PlHi & k & Cap & Cell) & Qp).
destruct Path as(q & b & [= <-] & Al & q2 & u & [= <-] & Ha & Steps).
destruct(YoS[seq_second;binding_tail;seq_second;seq_second]YapI _ _ _ _ _ YtF s b U(proj1 Ms)Al)
as(pc & ls & rt & ret & mid & (vs & Args & L & _) & Run & ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-;rewrite(proj1 Ms)in L.
destruct(YAB _ _ _ _(dec_clock s)mid hp fp sp ret(proj1 Ms)P O L Run)as(-> & Fit & Pm & Om & Mem).
lazymatch type of Ha with child_run _ ?en _ _=>set(b:=en)in * end.
assert(Hash:evaluate(discard "header_hash"[loc "hdr";loc "bh"],b)=(None,u))by(inversion Ha;subst;assumption).
assert(Mb:mapped b)by(exact(YP _(set_locals ls(dec_clock s))_ _ Run Ms)).
assert(Sc:YbY b st pad front).
{ destruct Scratch as(S & Pa & Rest);split;[|split;[|exact Rest]];change(globals b)with(globals mid);
[rewrite(Qa2.Ybw(strlit "keccak_st")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock s))mid _(proj1 Ms)Run);exact S |rewrite(Qa2.Ybw(strlit "keccak_pad")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock s))mid _(proj1 Ms)Run);exact Pa]. }
assert(Bh:Ya b(strlit "bh")hp)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(next:=Yaa hp(n2w 32))in *;change(w2n hp+32<=w2n next)in Fit.
destruct(YbHI b u(loc "hdr")(loc "bh")next fp sp st pad front hp Mb Pm Om Sc Bh ltac:(pose proof(w2n_lt next);lia)Hash)as(Pu & Su & W).
assert(Tail:unique_route[binding_tail;seq_second;seq_second]YapI Ybps YtF)by(exact(proj2(proj2 U))).
pose proof(YP _ _ _ _ Hash Mb)as Mu.
destruct(YfW _ _ _ _ _(YxG _ _ _ _ _ _ _ Tail Check(proj1 Mu)Steps))as(end_ & Prefix & Mg).
assert(Same:Yx t=Yx u)by(rewrite <-Mg;exact(Yf6 _ Ybmr _ Pure u end_ _(proj1 Mu)Prefix)).
pose proof(f_equal fst Same)as Mt;pose proof(f_equal snd Same)as Gt;change(memory t=memory u)in Mt;change(globals t=globals u)in Gt.
exists pl,front;split;[|exact Qp];exists next,fp,sp,st,pad;unfold YaL,YbY;rewrite Gt,Mt.
split;[exact Pu|split;[exact Om|split;[exact Su|split;[exact Lo|split;[lia|]]]]].
assert(Keep:forall a,w2n front<=w2n a ->w2n a+8<=w2n hp ->memory u a=memory s a)by(intros a A B;rewrite W by lia;change(memory mid a=memory s a);rewrite Mem;reflexivity).
split;[rewrite Keep by assumption;exact Obj|split;[exact PlLo|split;[lia|exists k;split;[exact Cap|rewrite Keep by assumption;exact Cell]]]].
Qed.
Theorem Ylyd {F}(start:state 64 F):mapped start ->
(forall s si,reached QG.entry_call start Yqq s ->lower<=clock s ->Ya s(strlit "si")si ->Yeke Q s si) ->
(forall si pl fr s en out ret,reached QG.entry_call start YnQ s ->Ya s(strlit "si")si ->
reached YK1 s Yxo en ->YaGl en si pl fr ->Q si pl ->
evaluate(Yxo,en)=(Some(panSem.Return ret),out) ->YaGl out si pl fr) ->
Yfeg start lower.
Proof.
intros M Counts Writers t si At Cut Si.
destruct count_validation_path as(Entry & U & Slot & Spine & Pure).
destruct(Ye9 _ _ _ _ start t Entry(proj1 M)At)as(s & Vs & q & z & [= <-] & Edge & _ & ->).
assert(Check:evaluate(YK1,s)=(None,t))by(inversion Edge;subst;assumption);pose proof(YA8 _ _ _ _ Edge)as Late1.
assert(Sis:Ya s(strlit "si")si)by(unfold Ya in *;rewrite(proj1(YxW _ _ _ _ Check))in Si;exact Si).
destruct(Ye9 _ _ _ _ start s U(proj1 M)Vs)as(b & V & Steps).
pose proof(path_mapped _ _ _ _ M V)as Mb.
pose proof(Yre _ _ _ _ _ _ _ U Slot(proj1 Mb)Steps)as Vars;pose proof(YdTL _ _ _ _ _ Steps)as Late2.
destruct(Ylyc start M Counts b si V ltac:(lia)ltac:(unfold Ya in *;rewrite <-Vars;exact Sis))as(pl & fr & Pre & Qp).
destruct Steps as(q & c & [= <-] & Bound & Rest).
destruct(YoS[seq_second;seq_second;seq_second] (Ylj "validate_header")_ _ _ _ _ YnQ b c U(proj1 Mb)Bound)as(pc & ls & rt & rv & mid & (vs & Args & Look & _) & Run & ->).
assert(Fn:FLOOKUP Yi(strlit "is_valid_versioned_hashes")=Some([(strlit "si",One)],(Yh guestFn_is_valid_versioned_hashes,One)))by(vm_compute;reflexivity).
pose proof(Yai b _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
lazymatch type of Run with evaluate(_,?en)=_=>pose proof(YlIF Q en mid si pl fr rv Mb Pre Run)as Post end.
lazymatch type of Rest with follows_route _ _ ?cont _ _=>set(c:=cont)in * end.
assert(Mc:mapped c)by(exact(YP _(set_locals ls(dec_clock b))_ _ Run Mb)).
assert(Tail:unique_route[seq_second;seq_second;seq_second] (Ylj "validate_header")YbAT YnQ)by(exact(proj2 U)).
destruct(YfW _ _ _ _ _(YxG _ _ _ _ _ _ _ Tail Spine(proj1 Mc)Rest))as(last & Prefix & Mg).
assert(Same:Yx s=Yx mid)by(rewrite <-Mg;exact(Yf6 no_reads YgZ _ Pure c last _(proj1 Mc)Prefix)).
assert(PreS:YaGl s si pl fr)by(exact(counted_same mid s si pl fr Same Post)).
destruct(YbI _ _ _ _ _ Check Logic.I)as(args & pc2 & ps & sh & ret & out & Args2 & L & Eval & _ & ->).
assert(Clock:clock s<>0)by(intro Z;pose proof Check as Bad;rewrite(evaluate_eqn YK1)in Bad;cbn[evaluate_body YK1]in Bad;rewrite Args2,L,Z in Bad;discriminate Bad).
assert(Fn2:FLOOKUP Yi(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(Yxo,One)))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ M Vs)as Ms.
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn2 L)as ->.
assert(HeaderEntry:reached YK1 s Yxo(set_locals ps(dec_clock s))).
{ eapply reached_child;[apply reached_root|eapply called_run with(rt:=sh);exists args;repeat split;eassumption]. }
apply YjqJ;apply(Yib6 _ _ pl fr);exact(Writers si pl fr s _ out ret Vs Sis HeaderEntry PreS Qp Eval).
Qed.
End Timed.

Theorem Ylyb {F}(start pub:state 64 F)n:mapped start ->
reached QG.entry_call start Yth pub ->Ya pub(strlit "ntx")n ->
exists en si pl,reached QG.entry_call start Yjd en /\clock pub<=clock en /\Ya en(strlit "si")si /\
memory en si=panSem.Word pl /\Yj en pl 40=panSem.Word n.
Proof.
intros M Site N;destruct(Ye9 _ _ _ _ _ _ block_array_path(proj1 M)Site)as(st & At & Tail).
pose proof(YdTL _ _ _ _ _ Tail)as T0;destruct Tail as(q & after & [= <-] & Edge & Steps).
assert(Alloc:evaluate(YtI,st)=(None,after))by(inversion Edge;subst;assumption).
pose proof(Yre[seq_second;binding_tail;seq_second]YbCm(Seq YpV YrY)Yth(strlit "ntx")after pub(proj2 block_array_path) (proj2 count_read_path) (eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1(path_mapped _ _ _ _ M At)))Steps)as Slots.
rewrite(Yam5 _ _ _ _ _ Alloc)in Slots.
destruct(Ye9 _ _ _ _ _ _(proj1 count_read_path) (proj1 M)At)as(en & Re & a & u & [= <-] & E1 & b & v & [= <-] & E2 & _ & <-).
pose proof(YA8 _ _ _ _ E1)as T1;pose proof(YA8 _ _ _ _ E2)as T2;inversion E1;subst;inversion E2;subst.
lazymatch goal with V:eval en _=Some ?x|-_=>destruct(Yhm _ _ _ V)as(pl & ->);destruct(YJV en(strlit "si")0 pl V)as(si & Si & Object)end.
lazymatch goal with V:eval(set_var _ _ en)_=Some ?x|-_=>destruct(Yhm _ _ _ V)as(count & ->);destruct(YJV _(strlit "pl")40 count V)as(pl2 & Pl & C)end.
unfold Ya in Pl;cbn[locals set_var set_locals]in Pl;rewrite FLOOKUP_UPDATE in Pl;injection Pl as <-.
unfold Ya in N;rewrite Slots in N;cbn[locals set_var set_locals]in N;rewrite FLOOKUP_UPDATE in N;injection N as <-.
exists en,si,pl;split;[exact Re|split;[lia|];split;[exact Si|split;[unfold Yj in Object;rewrite(proj1 WORD_ADD_0)in Object;exact Object|exact C]]].
Qed.
Theorem timed_execute_caller {F}(start en:state 64 F):mapped start ->
reached QG.entry_call start Yjd en ->
exists u,reached QG.entry_call start YoP u /\clock en<=clock u /\
globals en=globals u /\memory en=memory u /\memaddrs en=memaddrs u /\
FLOOKUP(locals en)(strlit "si")=FLOOKUP(locals u)(strlit "si").
Proof.
intros M Site;destruct execute_entry_origins as(Decl & Parents & Calls).
destruct(Ygb Ycmo Yl2 YbYH Decl Parents QG.entry_call start en Yjd
(proj1 M)eq_refl eq_refl Site eq_refl)as(p & u & At & Edge & [Impossible|(f & args & ls & rt & Name & Actual & (vs & A & L & _) & ->)]);[discriminate Impossible|].
pose proof(YA8 _ _ _ _ Edge)as T;apply bool_decide_spec in Name;subst f.
pose proof(YaT Yb49(fun _=>true)Calls QG.entry_call start p u(proj1 M)eq_refl At)as Good.
destruct(YdIy p args Actual Good)as(-> & ->).
exists u;split;[exact At|split;[exact T|repeat split;try reflexivity]].
cbn[extra.OPT_MMAP loc eval]in A;destruct(FLOOKUP(locals u)(strlit "si"))as[tx|]eqn:Si in A;[|discriminate A].
destruct(FLOOKUP(locals u)(strlit "hdr"))as[idx|]eqn:Ix in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(Yjd,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <-|discriminate L].
cbn[set_locals locals];rewrite Si;reflexivity.
Qed.
Theorem Yhh6 {F}(start pub:state 64 F)n:mapped start ->
reached QG.entry_call start Yth pub ->Ya pub(strlit "ntx")n ->
exists s si,reached QG.entry_call start Yo0 s /\clock pub<=clock s /\Ya s(strlit "si")si /\
forall hp fp sp previous,YaL s hp fp sp ->YbK hp fp sp ->
w2n si+8<=w2n hp ->memory s si=panSem.Word previous ->w2n(previous+n2w 40)%w+8<=w2n hp ->Yj s previous 40=panSem.Word n.
Proof.
intros M Site N;destruct(Ylyb start pub n M Site N)as(en & si & pl & At & T0 & Si & Obj & Count).
destruct(timed_execute_caller start en M At)as(c & Call & T1 & _ & Mc & _ & SiC).
destruct execute_from_setup as(Q & U & Ch & Slot).
destruct(Ye9 _ _ _ _ start c Q(proj1 M)Call)as(z & Z & q & y & [= <-] & Edge & _ & ->).
assert(Eq:z=c)by(inversion Edge;subst;reflexivity);subst z.
destruct(Ye9 _ _ _ _ start c U(proj1 M)Z)as(s & Src & Steps).
pose proof(YdTL _ _ _ _ _ Steps)as T2;pose proof(path_mapped _ _ _ _ M Src)as Ms.
destruct(YfW _ _ _ _ _(YxG _ _ _ _ _ _ _ U Ch(proj1 Ms)Steps))as(last & Run & Mg).
change(follows_route(seq_second::seq_second::Y0E)Yo0 s Yzu c)in Steps.
destruct Steps as(q & i & [= <-] & Sk & b & j & [= <-] & Al & Rest).
assert(Sk':evaluate(panLang.Skip,s)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as <-.
assert(Alloc:evaluate(YafQ,s)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route Y0E(Ylj "execute_block")Yall Yzu)by(exact(proj2(proj2 U))).
pose proof(Yre _ _ _ _ _ _ _ U' Slot(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 Ms))Rest)as Slots.
exists s,si;split;[exact Src|split;[lia|];split;[unfold Ya in *;rewrite SiC,Slots,(Yam5 _ _ _ _ _ Alloc)in Si;exact Si|]].
intros hp fp sp previous P O Low Orig Lp;pose proof(YaMq s last hp fp sp Ms P O Run)as Frame.
assert(Rel:forall a,w2n a+8<=w2n hp ->memory en a=memory s a)by(intros a Bound;rewrite Mc,<-(f_equal fst Mg:memory last=memory c);apply Frame,Bound).
rewrite(Rel si Low),Orig in Obj;injection Obj as <-;unfold Yj in *;rewrite <-(Rel _ Lp);exact Count.
Qed.

Lemma YlyA {F}(start:state 64 F)lower:
mapped start ->Yfeg start lower ->forall u n,
reached QG.entry_call start Yth u ->lower<=clock u ->Ya u(strlit "ntx")n ->w2n n*16+16<dimword 64.
Proof.
intros M Count u n Site Cut N;destruct(Yhh6 start u n M Site N)as(s & si & At & Late & Si & Transfer).
destruct(Count s si At ltac:(lia)Si)as(hp & fp & sp & pl & P & O & SiFit & Obj & PlFit & k & Cap & Word).
pose proof(Transfer _ _ _ _ P O SiFit Obj PlFit)as Stored;unfold Yj in Stored;rewrite Word in Stored;injection Stored as <-.
rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;change(k<=4294967296)in Cap;lia).
change(dimword 64)with 18446744073709551616;change(k<=4294967296)in Cap;lia.
Qed.
Example validation_call_keeps_workspace':
keeps_key Yg3 YJm YK1=true /\Ylj "validate_header" YnQ=true.
Proof. vm_compute;split;reflexivity. Qed.
 
Theorem Ygbg input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yfeg start lower.
Proof.
intros D start Prior Saved.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
apply(Ylyd(Yhs8 start)lower start M).
- intros s si At Cut Si.
destruct(YhBA input ctxt s0 k s si lower D At Si Cut Prior Saved)as(pl & hdr & Layout & Digit & Gap & PlHi).
exists pl,YF;split;[exact Layout|].
intros ws Hw;specialize(Digit ws Hw).
rewrite Yq by(pose proof(w2n_lt hdr);lia);lia.
- intros si pl fr s en out ret Vs Sis Entry Layout Above Run.
destruct validation_call_keeps_workspace' as(Keeps & Mark).
destruct(Ya7M start s YnQ M(Yad _ _ _ D) (YGk _ _ D)Mark Vs)as(ws & Hw & Ws).
assert(Root:reached QG.entry_call start Yxo en)by(eapply Yn;[eapply reached_child;[exact Vs|apply seq_left_run]|exact Entry]).
assert(Wen:FLOOKUP(globals en)Yg3=Some(ValWord ws)).
{ rewrite(proj2(Yam _ _ workspace_table_checked YK1 s Yxo en(proj1(path_mapped _ _ _ _ M Vs))Keeps Entry));exact Ws. }
destruct(Above ws Hw)as(SiAbove & PlAbove).
exact(Yi2V start en out ws si pl fr ret M Root Wen Layout SiAbove PlAbove Run).
Qed.
 
Theorem YcUk input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
forall u n,reached QG.entry_call start Yth u ->lower<=clock u ->Ya u(strlit "ntx")n ->w2n n*16+16<dimword 64.
Proof.
intros D start Prior Saved.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
exact(YlyA start lower M(Ygbg input ctxt s0 k lower D Prior Saved)).
Qed.
End Qa36.

Module QbbZ.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ Qhj QaP.
Open Scope N_scope.

Import Classical.
Import string.
Import QaM QaP.
Definition bound_shape {F}(s:state 64 F)key sh:=
exists v,FLOOKUP(locals s)key=Some v /\ shape_of v=sh.
Definition Ye7w key(accept:shape->bool)name actual known:=
if bool_decide(key=name:>mlstring)then accept actual else known.
Fixpoint shape_spine(mark:prog 64->bool)key(accept:shape->bool)known p:bool:=
if mark p then known else match p with
|Dec k actual _ b|DecCall k actual _ _ b=>shape_spine mark key accept(Ye7w key accept k actual known)b
|Seq a b=>shape_spine mark key accept(known && framed key a)b
|_=>false end.
Lemma Yfwx {F} key sh accept k actual known(s t:state 64 F)v:
(forall sh',accept sh'=true -> sh'=sh) -> shape_of v=actual -> (known=true ->bound_shape s key sh) ->
Ye7w key accept k actual known=true ->bound_shape(set_var k v(set_locals(locals s)t))key sh.
Proof.
intros Sound A Before;unfold Ye7w;destruct(bool_decide(key=k))eqn:K.
- apply bool_decide_spec in K;subst k;intro S;apply Sound in S;subst actual.
exists v;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|congruence].
- intro Live;destruct(Before Live)as(w & W & S);exists w;split;[|exact S].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst k;assert(bool_decide(key=key)=true)by(apply bool_decide_spec;reflexivity);congruence|exact W].
Qed.
Theorem Ye7x {F} mark target(u:state 64 F)p s key sh accept :
(forall sh',accept sh'=true ->sh'=sh) ->
caller_path mark target u p s ->forall known,shape_spine mark key accept known p=true ->
(known=true ->bound_shape s key sh) ->bound_shape u key sh.
Proof.
intro Sound;induction 1;intros known Check Live.
- destruct target;cbn[shape_spine]in Check;rewrite H in Check;exact(Live Check).
- cbn[shape_spine]in Check;rewrite H in Check;apply(IHcaller_path _ Check).
change(set_var k v s)with(set_var k v(set_locals(locals s)s));apply Yfwx;auto.
- cbn[shape_spine]in Check;rewrite H in Check;apply(IHcaller_path _ Check).
intros Both;apply andb_true_iff in Both as(K & Frame);destruct(Live K)as(v & V & S).
exists v;split;[rewrite(Ybl _ _ Frame _ _ _ H0 Logic.I);exact V|exact S].
- cbn[shape_spine]in Check;rewrite H in Check;apply(IHcaller_path _ Check);apply Yfwx;auto.
Qed.
End QbbZ.

Module QOq.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Q4I Qg7 QfO Qcg QeZ.
Import QY QMl QdC Qana QaP QlA QjZ Qjm.
Import alignment.
Import Qax QAc Qa8 Qfs QaM Qci Qbu Qbe Qag Qbv Qyb Qd1 Qao Qbr Qbw QbU.
Import Qab Qam QjH Qti QcG Qd8 Qdg QfC Qlb QcI QaS Qg7.
Import Qch QcR QarF.
Import QOi Qkr.
Import QSo QPw QgF Qbk QaU Qbi QbN Qbz QaN.
Definition YaRU(p:prog 64):=match p with
|Store(Op asm.Add[Var Local k;_])_=>bool_decide(k=strlit "stable_lp")|_=>false end.
Definition outside_transaction f:=YnH f &&negb(bool_decide(f=strlit "process_transaction")).
Definition YalP:prog 64:=Assign Local(strlit "i")(Const(n2w 0)).
Definition YbwW(p:prog 64):=match p with
|Dec k sh e(Seq a(Seq b c))=>Some(k,sh,e,a,b,excludes_site YaRU outside_transaction c)
|_=>None end.
Definition YbQH:=Some(strlit "stable_lp",One,YaLa,YalP,YahV,true).
Example stable_element_paths:
forallb(cut_entry YbQG YaRU(fun _=>true))(functions guestAst)=true /\
Ye0 YbQG YaRU(fun _=>true)YbZ=true /\
Ye0 YbQG YaRU(fun _=>true)Yaeu=false /\
map YbwW(YeS YbQG YbZ)=[YbQH;YbQH] /\
forallb(YaE YaRU outside_transaction)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma Ye9U p:YbwW p=YbQH ->
exists rest,p=Dec(strlit "stable_lp")One YaLa(Seq YalP(Seq YahV rest)) /\
excludes_site YaRU outside_transaction rest=true.
Proof.
destruct p;try discriminate;destruct p;try discriminate;destruct p2;try discriminate.
unfold YbQH;intros E;injection E as -> -> -> -> -> Ex;eauto.
Qed.

Local Opaque YbZ guestAst Yi.
End QOq.

Module QaJb.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Q4I Qg7 QfO Qcg QeZ.
Import QY QMl QdC Qana QaP QlA QjZ Qjm.
Import alignment.
Import Qax QAc Qa8 Qfs QaM Qci Qbu Qbe Qag Qbv Qyb Qd1 Qao Qbr Qbw QbU.
Import Qab Qam QjH Qti QcG Qd8 Qdg QfC Qlb QcI QaS Qg7.
Import Qch QcR QarF.
Import QOi Qkr.
Import QbbZ QOq QbD.
Inductive receipt_payload:= receipt_first |receipt_second | receipt_log_pointer.
Definition YdLv k:=match k with receipt_log_pointer=>strlit "stable_logs"|_=>strlit "rc" end.
Definition YeQE k:=match k with receipt_log_pointer=>One|_=>Comb[One;One]end.
Definition Ybif k(p:prog 64):=match k,p with
|receipt_first,Store _(RField 0(Var Local n))=>bool_decide(n=strlit "rc")
|receipt_second,Store _(RField 1(Var Local n))=>bool_decide(n=strlit "rc")
|receipt_log_pointer,Store(Var Local x)(Var Local n)=>bool_decide(x=strlit "rl") &&bool_decide(n=strlit "stable_logs")
|_,_=>false end.
Definition YaXY k(p:prog 64):=match p with Seq a b=>Ybif k a &&negb(Ybif k b)|_=>false end.
Definition YdLp k s:=match k,s with
|receipt_log_pointer,One=>true|receipt_first,Comb[One;One]|receipt_second,Comb[One;One]=>true|_,_=>false end.
Lemma Yflj k sh:YdLp k sh=true ->sh=YeQE k.
Proof. destruct k,sh;cbn[YdLp YeQE];try discriminate;try reflexivity;
repeat match goal with |-context[match ?x with _=>_ end]=>destruct x;try discriminate end;reflexivity. Qed.
Example receipt_payload_sites:forall k,
Yb8d(Ybif k)(YaXY k) /\
forallb(YaE(YaXY k)Yxc)(functions guestAst)=true /\
checked_spine(YaXY k)Yxc YbZ=true /\
shape_spine(YaXY k)(YdLv k)(YdLp k)false YbZ=true.
Proof. destruct k;vm_compute;repeat split;reflexivity. Qed.

Theorem YddF {F}(s u:state 64 F)k a e v:
code s=Yi ->reached YbZ s(Store a e)u ->Ybif k(Store a e)=true ->
eval u e=Some v ->exists w,v=ValWord w.
Proof.
intros C At Mark V;destruct(receipt_payload_sites k)as(Origin & Closed & Check & Shape).
destruct(YbNr _ _ _ _ _ Origin C At Mark)as(p & x & Parent & Edge & Seen).
pose proof(YSE _ _ Closed _ Check _ _ _ C Parent Seen)as Way.
destruct(Ye7x _ _ _ _ _ _ _ _(Yflj k)Way false Shape ltac:(discriminate))as(raw & Var & Sh).
destruct p;try discriminate Seen;cbn[YaXY]in Seen;apply andb_true_iff in Seen as(L & R).
apply negb_true_iff in R;destruct(seq_child_cases _ _ _ _ _ Edge)as[[E ->]|[E _]];subst;try congruence.
destruct k;cbn[Ybif]in Mark.
all:repeat match type of Mark with context[match ?y with _=>_ end]=>destruct y;try discriminate Mark end.
all:try apply andb_true_iff in Mark as(_ & Mark);apply bool_decide_spec in Mark;subst.
all:cbn[YdLv]in Var;cbn[YeQE]in Sh.
1,2:destruct(YKh raw Sh)as(w & z & ->);cbn[eval]in V;rewrite Var in V;injection V as <-;eauto.
destruct(Ye4 raw Sh)as(w & ->);cbn[eval]in V;rewrite Var in V;injection V as <-;eauto.
Qed.
End QaJb.

Module QAG.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Q4I Qg7 QfO Qcg QeZ.
Import QY QMl QdC Qana QaP QlA QjZ Qjm.
Import alignment.
Import Qax QAc Qa8 Qfs QaM Qci Qbu Qbe Qag Qbv Qyb Qd1 Qao Qbr Qbw QbU.
Import Qab Qam QjH Qti QcG Qd8 Qdg QfC Qlb QcI QaS Qg7.
Import Qch QcR QarF.
Import QOi Qkr.
Import QbbZ QbD.
Import QPw QOq QaJb QJa QcJ Qak QSo.
Definition YOx high:exp 64:=Op asm.Add
([Ya7(strlit "bo")32;Panop Mul[Var Local(strlit "index");Const(n2w 16)]]++
(if high:bool then[Const(n2w 8)]else[])).
Definition YaY6 :list(exp 64*exp 64):=
[(YOx false,RField 0(Var Local(strlit "rc")));
(YOx true,RField 1(Var Local(strlit "rc")));
(Var Local(strlit "slot"),panLang.Load One(YaIh(strlit "lp")));
(Var Local(strlit "rl"),Var Local(strlit "stable_logs"))].
Definition YeoJ p:=YaQR p && negb(YaQO p || Ya9W p || YaRU p).
Example remaining_stores_checked:
filter YeoJ(invariant_sites YJq YbZ) =
map(fun ae=>Store(fst ae)(snd ae))YaY6 /\
filter YaRU(invariant_sites YJq YbZ)=[Yaeu].
Proof. vm_compute;split;reflexivity. Qed.

Theorem YbN2 {F}(s u:state 64 F)a e v:
code s=Yi ->reached YbZ s(Store a e)u ->List.In(a,e)YaY6 ->
eval u e=Some v ->exists w,v=ValWord w.
Proof.
intros C At[E|[E|[E|[E|[]]]]]V;injection E as <- <-.
- exact(YddF s u receipt_first _ _ v C At eq_refl V).
- exact(YddF s u receipt_second _ _ v C At eq_refl V).
- exact(Yhm u _ v V).
- exact(YddF s u receipt_log_pointer _ _ v C At eq_refl V).
Qed.
End QAG.

Module Qb8W.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QN QT QX9 Qkp.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QaI7 QN4 QhP.
Import QbV0 Qad QaV Qat.
Lemma Yi23 {F}:@YVT(strlit "EvmErr")F(Yh guestFn_alloc).
Proof.
apply(YRC _(fun f=>bool_decide(f=strlit "trap_with"))).
- intros F0 f vs b ls rt A L;apply bool_decide_spec in A;subst f;unfold lookup_code in L.
rewrite YLJ in L;destruct(_ && _)%bool in L;[injection L as <- _ _;apply Yffw|discriminate L].
- vm_compute;reflexivity.
Qed.
Lemma YjuD {F}:@YVT(strlit "EvmErr")F(Yh guestFn_lst_push).
Proof.
apply(YRC _(fun f=>(bool_decide(f=strlit "alloc") || bool_decide(f=strlit "memcpy"))%bool)).
- intros F0 f vs b ls rt A L;apply Bool.orb_true_iff in A as[A|A];apply bool_decide_spec in A;subst f;unfold lookup_code in L.
+ rewrite Yet in L;destruct(_ && _)%bool in L;[injection L as <- _ _;apply Yi23|discriminate L].
+ rewrite(proj2 scan_code_lookup)in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];intros s t err _;exact(Ygoh s t _ err).
- vm_compute;reflexivity.
Qed.

Lemma YgOJ {F}(s t:state 64 F)r:
code s=Yi -> evaluate(Yh guestFn_lst_push,s)=(r,t) ->Yaf r ->
exists v,r=Some(panSem.Return v).
Proof.
intros C E Flow;destruct r as[[| | | |v|tag err|ev]|];try contradiction;[eauto|].
cbn[Yaf]in Flow;subst tag;exfalso;exact(YjuD s t err C E).
Qed.
End Qb8W.

Module QOl.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Q4I Qg7 QfO Qcg QeZ.
Import QY QMl QdC Qana QaP QlA QjZ Qjm.
Import alignment.
Import Qax QAc Qa8 Qfs QaM Qci Qbu Qbe Qag Qbv Qyb Qd1 Qao Qbr Qbw QbU.
Import Qab Qam QjH Qti QcG Qd8 Qdg QfC Qlb QcI QaS Qg7.
Import Qch QcR QarF.
Import QOi Qkr.
Import QbbZ QbD.
Import QPw QOq QaJb QJa QcJ Qak QSo.
Import QaU Qb8W QAG Qqq QaV.
Definition YM8(stable:bool):=if stable then strlit "rl" else strlit "slot".
Definition YR8(stable:bool):N:=if stable then 72 else 40.
Definition Y1S stable: list(exp 64):=[Ya7(strlit "bo")(YR8 stable);Const(n2w 8)].
Definition YakO stable:exp 64:=if stable:bool then Var Local(strlit "stable_logs")else panLang.Load One(YaIh(strlit "lp")).
Definition YadV stable:=Store(Var Local(YM8 stable))(YakO stable).
Definition YcwP stable(p:prog 64):=if stable:bool then Ybif receipt_log_pointer p else
match p with Store(Var Local k)(panLang.Load One(Op asm.Add[Var Local name;_]))=>
bool_decide(k=strlit "slot") && bool_decide(name=strlit "lp")|_=>false end.
Definition YaJC stable(p:prog 64):=match p with Seq a b=>YcwP stable a &&negb(YcwP stable b)|_=>false end.
Definition YcwN(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "lst_push")|_=>false end.
Definition YaMA(p:prog 64):=match p with DecCall k sh f args _=>Some(k,sh,f,args)|_=>None end.
Definition YaYO stable:=Some(YM8 stable,One,strlit "lst_push",Y1S stable).
Definition Ybwz(p:prog 64):=match p with DecCall _ _ f _ _|Call _ f _=>bool_decide(f=strlit "lst_push")|_=>false end.
Example receipt_push_bindings :
map YaMA(filter Ybwz(invariant_sites YJq YbZ))=
[YaYO false;YaYO true].
Proof. vm_compute;reflexivity. Qed.
Example pushed_store_origins:forall stable,
Yb8d(YcwP stable)(YaJC stable) /\
Yb8d(YaJC stable)YcwN /\
map YaMA(YeS(Yi6(YaJC stable))YbZ)=
[YaYO stable;YaYO stable].
Proof. destruct stable;vm_compute;repeat split;reflexivity. Qed.
Definition Yb8e {F}(s:state 64 F)frame:=forall stable tail u l,
reached YbZ s(DecCall(YM8 stable)One(strlit "lst_push")(Y1S stable)tail)u ->
eval u(Ya7(strlit "bo")(YR8 stable))=Some(ValWord l) ->YaDO u l(cells frame).

Lemma YaxN {F}stable(u:state 64 F)b ls rt:
code u=Yi ->QJ.entry_call u(strlit "lst_push")(Y1S stable)b ls rt ->
exists l,eval u(Ya7(strlit "bo")(YR8 stable))=Some(ValWord l) /\ b=Yh guestFn_lst_push /\
set_locals ls(dec_clock u)=YR9 u l.
Proof.
intros C(vs & A & L & _);cbn[Y1S extra.OPT_MMAP]in A.
destruct(eval u(Ya7(strlit "bo")(YR8 stable)))as[val|]eqn:E;[|discriminate A].
destruct(Yhm u _ _ E)as[l ->];injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
exists l;repeat split.
Qed.

Lemma YeUy stable p:YaMA p=YaYO stable ->
exists tail,p=DecCall(YM8 stable)One(strlit "lst_push")(Y1S stable)tail.
Proof. destruct p;try discriminate;intro E;injection E as -> -> -> ->;eauto. Qed.

Theorem Yky0 {F}(s:state 64 F)frame p args:
code s=Yi -> Yb8e s frame ->List.In p(invariant_sites YJq YbZ) ->
YJ p(strlit "lst_push")args ->
YcC YbZ s(fun st=>holds frame(memory st))p(strlit "lst_push")args.
Proof.
intros C Slots In Here.
assert(Push:Ybwz p=true)by(destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity).
assert(Member:List.In p(filter Ybwz(invariant_sites YJq YbZ)))by(apply filter_In;auto).
pose proof(in_map YaMA _ _ Member)as Sig;rewrite receipt_push_bindings in Sig.
assert(Site:exists stable tail,p=DecCall(YM8 stable)One(strlit "lst_push")(Y1S stable)tail).
{ destruct Sig as[E|[E|[]]];[exists false|exists true];apply YeUy;symmetry;exact E. }
destruct Site as(stable & tail & ->);destruct Here as(_ & <-).
intros u b ls rt r z At Live Enter Run Flow.
pose proof(YN _ _ C _ _ At)as Cu.
destruct(YaxN stable u b ls rt Cu Enter)as(l & Operand & -> & State).
destruct(YgOJ(set_locals ls(dec_clock u))z r Cu Run Flow)as[v ->].
rewrite State in Run;destruct(Slots stable tail u l At Operand z v Run)as(ptr & _ & Keep).
apply(holds_local frame(memory u)(memory z));[|exact Live];intros a Own;exact(proj2(Keep a Own)).
Qed.

Theorem YeUE {F}stable(s u:state 64 F)frame dst:
code s=Yi ->Yb8e s frame ->reached YbZ s(YadV stable)u ->
eval u(Var Local(YM8 stable))=Some(ValWord dst) ->forall a,cells frame a ->a<>dst.
Proof.
intros C Slots At Addr.
destruct(pushed_store_origins stable)as(First & Second & Shapes).
assert(Mark:YcwP stable(YadV stable)=true)by(destruct stable;reflexivity).
destruct(YbNr _ _ _ _ _ First C At Mark)as(q & y & Seen & Edge & Q).
destruct q;try discriminate Q.
cbn[YaJC]in Q;apply andb_true_iff in Q as(L & R);apply negb_true_iff in R.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[E ->]|[E _]];subst;try congruence.
assert(SeqMark:YaJC stable(Seq(YadV stable)q2)=true)by(cbn[YaJC];rewrite Mark,R;reflexivity).
destruct(YbNr _ _ _ _ _ Second C Seen SeqMark)as(p & x & Prev & Link & B).
destruct p;try discriminate B;cbn[YcwN]in B;apply bool_decide_spec in B;subst.
assert(Fn:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
pose proof(YN _ _ C _ _ Prev)as Cx.
inversion Link;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _ |- _ =>
destruct H as(vs & _ & Lookup & _);pose proof(Yai _ _ _ _ _ _ _ _ _ Cx Fn Lookup)as Bad;discriminate Bad end.
- lazymatch type of Prev with reached _ _ ?cmd _=>
pose proof(Yc9(Yi6(YaJC stable))_ _ _ cmd C Prev SeqMark)as Mem;
pose proof(in_map YaMA _ _ Mem)as Sig;rewrite Shapes in Sig;
assert(Eq:YaMA cmd=YaYO stable)by(destruct Sig as[<-|[<-|[]]];reflexivity)end.
injection Eq as Ekey Eshape Eargs;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _ |- _ =>
destruct(YaxN stable _ _ _ _ Cx H)as(l0 & Operand & Body & State);subst;rewrite State in * end.
rewrite Eshape in Prev.
match goal with H:evaluate(Yh guestFn_lst_push,_)=(Some(panSem.Return ?v),?z) |- _ =>
destruct(Slots stable _ _ _ Prev Operand z v H)as(ptr & Value & Keep)end.
rewrite Value in Addr.
cbn[eval set_var set_locals locals]in Addr;rewrite FLOOKUP_UPDATE in Addr;destruct(decide _)in Addr;[injection Addr as <-|contradiction].
intros a A;exact(proj1(Keep a A)).
Qed.
End QOl.

Module Qabg.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qbw Qah Qax QaI7 QX9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Closed.
Variable tag:mlstring.
Variable allowed:funname->bool.
Definition Ycml(p:prog 64):bool:=match p with
|Dec _ _ _ _|Seq _ _|If _ _ _|While _ _|Call _ _ _|DecCall _ _ _ _ _=>false
|panLang.Break|panLang.Continue|Primitive _ _ _=>false
|_=>negb(avoids_exception tag(fun _=>false)p)end.
Hypothesis table_closed:forallb(YaE Ycml allowed)(functions guestAst)=true.
Local Lemma Yjre {F} (f:funname)(vs:list(panSem.v 64))b ls rt:
(fun _:funname=>false)f=true ->lookup_code Yi f vs=Some(b,(ls,rt)) ->@YVT tag F b.
Proof. discriminate 1. Qed.
Lemma Yciz {F}(x:prog 64*state 64 F):
code(snd x)=Yi ->excludes_site Ycml allowed(fst x)=true ->
forall err t,evaluate x<>(Some(Exception tag err),t).
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros Cs Q err t E.
assert(Desc:forall q u,child_run p st q u ->forall z,evaluate(q,u)<>(Some(Exception tag err),z)).
{ intros q u Step;apply(IH(q,u)(YLd _ _ _ _ Step)).
- exact(YN _ _ Cs _ _(reached_child _ _ _ _ _ _(reached_root p st)Step)).
- exact(YDk _ _ table_closed _ _ _ _ Cs Step Q). }
assert(Leaf:avoids_exception tag(fun _=>false)p=true ->False).
{ intros Safe;exact(@YRC tag(fun _=>false) (@Yjre)F p Safe st t err Cs E). }
clear IH;destruct p;try solve[apply Leaf;cbn[excludes_site Ycml]in Q;
rewrite Bool.andb_true_r,Bool.negb_involutive in Q;exact Q].
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try discriminate E.
all:try solve[destruct(OPT_MMAP _ _)as[vs|]in E;[destruct(pan_primop _ _)in E;[destruct(is_valid_value _ _ _ _)in E|]|];discriminate E].
- destruct(eval st e)as[v|]eqn:V;[|discriminate E];destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate E].
destruct(evaluate(p,_))as[r u]eqn:B;injection E as -> _;exact(Desc _ _(dec_run _ _ _ _ _ _ V S)_ B).
- destruct(evaluate(p1,st))as[[res|]u]eqn:L.
+ injection E as -> <-;exact(Desc _ _(seq_left_run _ _ _)_ L).
+ exact(Desc _ _(seq_right_run _ _ _ _ L)_ E).
- destruct(eval st e)as[[[w]| | ]|]eqn:G;try discriminate E;pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);exact(Desc _ _ Step _ E).
- destruct(eval st e)as[[[w]| | ]|]eqn:G;try discriminate E;destruct(negb _)eqn:Z;[|discriminate E].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock st=?0)eqn:C;[discriminate E|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st))as[[res|]u]eqn:R;[destruct res|];try discriminate E.
all:try solve[injection E as -> -> <-;exact(Desc _ _(while_body_run _ _ _ _ G Nz C)_ R)].
all:exact(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C R ltac:(auto))_ E).
- destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock st=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m l b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]u]eqn:B;[destruct res as[| | | |val|label exn|event]|];try discriminate E.
+ destruct(negb _)in E;[discriminate E|];destruct o as[[[[k name]|]h]|];try discriminate E;destruct(is_valid_value _ _ _ _)in E;discriminate E.
+ pose proof(Desc _ _(called_run o _ _ _ _ _ _ Entry)u)as D.
destruct o as[[dst[[caught[binding body]]|]]|];try solve[injection E as -> -> _;exact(D B)].
destruct(bool_decide(label=caught))eqn:T;[apply bool_decide_spec in T;subst caught|injection E as -> -> _;exact(D B)].
destruct(FLOOKUP(eshapes st)label)as[shape|]eqn:Sh;[|discriminate E].
destruct(_ && _)%bool eqn:Ok in E;[|discriminate E];apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
exact(Desc _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V)_ E).
- destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock st=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Ent:entry_call st m0 l b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]u]eqn:B;[destruct res|];try discriminate E.
+ destruct(_ && _)%bool eqn:Sh;[|discriminate E];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[r z]eqn:Tail;injection E as -> _.
exact(Desc _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Ent B S T)_ Tail).
+ injection E as -> -> _;exact(Desc _ _(bound_run _ _ _ _ _ _ _ _ _ Ent)_ B).
Qed.
End Closed.
End Qabg.

Module QPQ.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Q4I Qg7 QfO Qcg QeZ.
Import QY QMl QdC Qana QaP QlA QjZ Qjm.
Import alignment.
Import Qax QAc Qa8 Qfs QaM Qci Qbu Qbe Qag Qbv Qyb Qd1 Qao Qbr Qbw QbU.
Import Qab Qam QjH Qti QcG Qd8 Qdg QfC Qlb QcI QaS Qg7.
Import Qch QcR QarF.
Import QOi Qkr.
Import QbbZ QbD.
Import QPw QOq QaJb QJa QcJ Qak QSo.
Import QAG QOl.
Definition YTE high:= RField(if high:bool then 1 else 0)(Var Local(strlit "rc")):exp 64.
End QPQ.

Module Qa6G.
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
Import QaB QT QU Qbd Qdl QfZ QQ Qat QN Qik Qad Qae.
Import Qbc.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation cpbody:=(Yh guestFn_acct_copy).
Lemma Yaur {F}(s t:state 64 F)hp rv:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->evaluate(cpbody,s)=(Some(panSem.Return rv),t) ->
let next:=Yaa hp(n2w 56)in rv=ValWord hp /\w2n hp+56<=w2n next<=w2n Yy /\globals t=globals s |+(strlit "heap_ptr",ValWord next) /\ YdA s t(w2n hp)56.
Proof.
intros M H Hi Run next;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & val & z & last & Args & Look & Alloc & Tail & ->).
change(Some[ValWord(n2w 56)]=Some vs)in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(YdK en z(n2w 56)val(proj1 M)eq_refl Alloc)as(base & Ptr & Grow & Top & -> & Mem & G)end.
change(Yo s base)in Ptr;unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as <-;specialize(Grow Hi).
set(b:=set_var(strlit "b")(ValWord hp)(set_locals(locals s)z))in *.
set(copy:=copy_call(Var Local(strlit "b"))(Var Local(strlit "a"))(Const(n2w 56))).
destruct(YaB copy(panLang.Return(Var Local(strlit "b")))b last rv eq_refl Tail)as(u & Write & Ret).
assert(Cb:code b=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 M))).
assert(Key:Ya b(strlit "b")hp)by(unfold b;apply YaS).
destruct(QfZ.copy_call_range b u(Var Local(strlit "b"))(Var Local(strlit "a")) (Const(n2w 56))hp 56 Cb Key eq_refl ltac:(vm_compute;reflexivity)ltac:(pose proof(w2n_lt next);change(w2n hp+56<=w2n next)in Grow;lia)Write)as(Lu & Range).
assert(Gu:globals u=globals b)by(exact(globals_check_sound _ YzT copy eq_refl b u _ Cb Write)).
assert(Ku:Ya u(strlit "b")hp)by(unfold Ya;rewrite Lu;exact Key).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;unfold Ya in Ku;rewrite Ku in Ret;destruct(_<=?_)in Ret;[injection Ret as <- <-|discriminate Ret].
split;[reflexivity|split;[exact(conj Grow Top)|split;[change(globals u=globals s |+(strlit "heap_ptr",ValWord next));rewrite Gu;exact G|intros a Old;change(memory u a=memory s a);rewrite Range by exact Old;exact(f_equal(fun m=>m a)Mem)]]].
Qed.
End Qa6G.

Module Qav4.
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
Import QaB QT QU Qbd Qdl QfZ QQ Qat QN Qik Qad Qae.
Import Qbc.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa6G.
Definition YaN7 {F}(s t:state 64 F)(floor next:word 64):=
globals t=globals s |+(strlit "heap_ptr",ValWord next) /\forall a,w2n a+8<=w2n floor ->memory t a=memory s a.
Local Abbreviation cpbody:=(Yh guestFn_acct_copy).
Lemma YfmT {F}(s t:state 64 F)hp rv:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->evaluate(cpbody,s)=(Some(panSem.Return rv),t) ->
let next:=Yaa hp(n2w 56)in rv=ValWord hp /\w2n hp+56<=w2n next<=w2n Yy /\YaN7 s t hp next.
Proof.
intros M H Hi Run next;destruct(Yaur s t hp rv M H Hi Run)as(R & B & G & Range).
refine(conj R(conj B(conj G _)));intros a Old;exact(Range a(or_introl Old)).
Qed.
End Qav4.

Module QaHS.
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
Import Qav4 Qbe QaB QT Q8d QU QQ Qab Qaf QJ Qac Qe4 Qbs QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YaVz {F}(s t:state 64 F)hp:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->evaluate(YW4,s)=(None,t) ->
Ya t(strlit "a")hp /\w2n hp+56<=w2n(Yaa hp(n2w 56))<=w2n Yy /\YaN7 s t hp(Yaa hp(n2w 56)).
Proof.
intros M H Hi Run.
destruct(YcW s t(Some(strlit "a"))(strlit "acct_copy")[Var Local(strlit "a")]Run)as(pc & ls & rt & rv & z & (vs & A & L & NZ) & Body & Frame & Bind).
assert(Fn:FLOOKUP Yi(strlit "acct_copy")=Some([(strlit "a",One)],(Yh guestFn_acct_copy,One)))by(vm_compute;reflexivity).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
lazymatch type of Body with evaluate(_,?en)=_=>destruct(YfmT en z hp rv M H Hi Body)as(-> & Bound & G & W)end.
split;[unfold Ya;rewrite Bind;cbn[YCU];rewrite FLOOKUP_UPDATE;reflexivity|split;[exact Bound|]].
split;[change(globals(Yl t)=globals s |+(strlit "heap_ptr",ValWord(Yaa hp(n2w 56))));rewrite Frame;exact G|intros a Low;change(memory(Yl t)a=memory s a);rewrite Frame;exact(W a Low)].
Qed.
Lemma YfmE {F} root(start b fin:state 64 F)hp rv:
mapped start ->reached root start Yab7 b ->Yo b hp ->w2n hp<=w2n Yy ->
evaluate(Yab7,b)=(Some(panSem.Return rv),fin) ->
exists mid post,reached root start Ywb mid /\
evaluate(Ywb,mid)=(Some(panSem.Return rv),post) /\Yl fin=Yl post /\clock fin=clock post /\
YaN7 b mid hp(Yaa hp(n2w 56)) /\w2n hp+56<=w2n(Yaa hp(n2w 56))<=w2n Yy /\
memaddrs mid=memaddrs b /\be mid=be b.
Proof.
intros M Next H Hi Rest.
destruct(YaB YW4 YUa b fin rv eq_refl Rest)as(u & Copy & Add).
pose proof(path_mapped _ _ _ _ M Next)as Mb.
destruct(YaVz b u hp Mb H Hi Copy)as(Ac & Range & Fr).
assert(AtU:reached root start YUa u)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(YeE _ _ _ _ _ _ _ _ _ _ AtU Add)as(args & add & l & sh & nb & sum & post & Args & Lk & SumAt & Plus & St & Rem & Finish & Cpost).
pose proof(YQ1 _ _ _ _ _ u fin rv args add l sh nb sum Add Args Lk Plus)as Shape.
pose proof(path_mapped _ _ _ _ M AtU)as Mu;rewrite(proj1 Mu)in Lk.
lazymatch type of Plus with evaluate(_,?en)=_=>pose proof(YbP 8(strlit "u256_add")ltac:(vm_compute;reflexivity)args add l sh Lk en sum _(proj1 Mu)Plus)as Data end.
lazymatch type of Rem with evaluate(_,?en)=_=>set(st:=en)in * end.
assert(Word:Ya st(strlit "a")hp)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ac).
assert(Nb:FLOOKUP(locals st)(strlit "nb")=Some nb)by(unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaB(Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))Ywb st post rv eq_refl Rem)as(mid & StoreRun & After).
assert(AtMid:reached root start Ywb mid)by(eapply reached_child;[exact St|apply seq_right_run;exact StoreRun]).
destruct(YbpA st mid hp nb Word Nb Shape ltac:(pose proof(w2n_lt(Yaa hp(n2w 56)));lia)StoreRun)as(Gm & Keep).
assert(Fm:YaN7 b mid hp(Yaa hp(n2w 56))).
{ destruct Fr as(G & W);injection Data as Md Gd;split;[rewrite Gm;change(globals sum=globals b |+(strlit "heap_ptr",ValWord(Yaa hp(n2w 56))));rewrite Gd;exact G|intros a Old;rewrite Keep by exact Old;change(memory sum a=memory b a);rewrite Md;exact(W a Old)]. }
destruct(evaluate_invariants _ _ _ _ Copy)as(Du & _ & Bu & _);destruct(evaluate_invariants _ _ _ _ Plus)as(Ds & _ & Bs & _);destruct(evaluate_invariants _ _ _ _ StoreRun)as(Dm & _ & Bm & _).
exists mid,post;split;[exact AtMid|split;[exact After|split;[exact Finish|split;[exact Cpost|split;[exact Fm|split;[exact Range|]]]]]].
split;[rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du|rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu].
Qed.
End QaHS.

Module QaS1.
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
Import QaB QT Q8d QaHS QaL QQ Qab Qaf QJ Qac Qe4 Qbs QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation lookup_body:=(Yh guestFn_get_account).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Definition Yak6 {F} root(start:state 64 F)body(P Q:state 64 F->Prop):=
forall u v rv,reached root start body u ->evaluate(body,u)=(Some(panSem.Return rv),v) ->P u ->Q v.
Definition Ybfe {F}(frame:heap_assertion)(s:state 64 F):=
holds frame(memory s) /\exists hp,Yo s hp /\owned_below frame hp /\w2n hp<=w2n Yy.
Lemma YfFC {F} root(start mid post:state 64 F)frame rv:
mapped start ->Yak6 root start commit_body(Ybfe frame) (fun s=>holds frame(memory s)) ->
reached root start Ywb mid ->Ybfe frame mid ->
evaluate(Ywb,mid)=(Some(panSem.Return rv),post) ->holds frame(memory post).
Proof.
intros M Commit At Ready After.
set(args:=[Var Local(strlit "addr");Var Local(strlit "a")]:list(exp 64)).
destruct(YaB(Call(Some(None,None))(strlit "modify_state_commit")args)(panLang.Return(Const(n2w 0)))mid post rv eq_refl After)as(u & Invoke & Ret).
destruct(YcW mid u None(strlit "modify_state_commit")args Invoke)as(body & ps & sh & v & last & Entry & CallRun & Frame & _).
assert(AtCall:reached root start(Call(Some(None,None))(strlit "modify_state_commit")args)mid)by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Child:reached root start body(set_locals ps(dec_clock mid)))by(eapply reached_child;[exact AtCall|eapply called_run;exact Entry]).
destruct Entry as(xs & _ & D & _).
assert(Fn2:FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit_body,One)))by(vm_compute;reflexivity).
pose proof(Yai mid _ _ _ _ _ _ _ _(YN _ _(proj1 M)_ _ At)Fn2 D)as ->.
pose proof(Commit _ _ _ Child CallRun Ready)as Kept.
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;injection Ret as _ <-.
change(holds frame(memory(Yl u)));rewrite Frame;exact Kept.
Qed.
Theorem Yikb {F} root(start:state 64 F)frame:
mapped start ->
Yak6 root start lookup_body(fun s=>holds frame(memory s)) (Ybfe frame) ->
Yak6 root start commit_body(Ybfe frame) (fun s=>holds frame(memory s)) ->
Yak6 root start credit_body(fun s=>holds frame(memory s)) (fun s=>holds frame(memory s)).
Proof.
intros M Lookup Commit s t rv Site Run Input;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YeE _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & ret & z & fin & A & L & Enter & Look & Next & Rest & End & Cfin).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(lookup_body,One)))by(vm_compute;reflexivity).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as ->.
destruct(Lookup _ _ _ Enter Look Input)as(Live & hp & H & Owned & Hi).
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(YfmE _ start b fin hp rv M Next H Hi Rest)as(mid & post & At & After & Finish & _ & (G & W) & Range & _).
assert(Ready:Ybfe frame mid).
{ split;[exact(YaHi frame hp(memory b)(memory mid)W Owned Live)|].
exists(Yaa hp(n2w 56));split;[unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity|split;[intros a Own;specialize(Owned a Own);lia|lia]]. }
pose proof(YfFC _ _ _ _ _ _ M Commit At Ready After)as Kept.
change(holds frame(memory(Yl t)));rewrite End;change(holds frame(memory(Yl fin)));rewrite Finish;exact Kept.
Qed.
End QaS1.

Module QbmY.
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
Import QaB QT Q8d QU QaHS QaS1 QZ QaJ QaL QQ Qab Qaf QJ Qac Qe4 Qbs QN Qc7 Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation clear_body:=(Yh guestFn_clear_account_preserving_balance).
Definition YcLr:=match clear_body with Seq _ q=>q|_=>Skip end.
Definition Yh3k:=match YcLr with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition YbV9:=match Yh3k with Seq _ q=>q|_=>Skip end.
Definition Ycii:=match YbV9 with Seq _ q=>q|_=>Skip end.

Lemma YfGV {F}(s t:state 64 F)hp off value frame:
mapped s ->Ya s(strlit "a")hp ->w2n hp+off<dimword 64 ->owned_below frame hp ->
holds frame(memory s) ->evaluate(Store(increment(strlit "a")(n2w off))value,s)=(None,t) ->
holds frame(memory t) /\globals t=globals s /\Ya t(strlit "a")hp.
Proof.
intros M A Room Owned Live E;destruct(Ybi _ _ _ _ E)as(L & G).
split;[|split;[exact G|unfold Ya;rewrite L;exact A]].
apply(holds_local frame(memory s)(memory t));[|exact Live].
intros x Cell;refine(Ysh s t _ _ _(w2n hp)M(Ybc _ _ _ _ A)_ E x _).
- rewrite Yq by exact Room;lia.
- specialize(Owned x Cell);lia.
Qed.
Theorem Yh32 {F} root(start:state 64 F)frame:
mapped start ->
Yak6 root start(Yh guestFn_destroy_storage) (fun s=>holds frame(memory s))(fun s=>holds frame(memory s)) ->
Yak6 root start(Yh guestFn_get_account) (fun s=>holds frame(memory s))(Ybfe frame) ->
Yak6 root start(Yh guestFn_modify_state_commit)(Ybfe frame)(fun s=>holds frame(memory s)) ->
Yak6 root start clear_body(fun s=>holds frame(memory s))(fun s=>holds frame(memory s)).
Proof.
intros M Destroy Lookup Commit s t rv Site Run Live;pose proof(path_mapped _ _ _ _ M Site)as Ms.
set(args:=[Var Local(strlit "addr")]:list(exp 64)).
destruct(YaB(Call(Some(None,None))(strlit "destroy_storage")args)YcLr s t rv eq_refl Run)as(u & Invoke & Tail).
destruct(YcW s u None(strlit "destroy_storage")args Invoke)as(body & ps & sh & v & last & Entry & CallRun & Frame & _).
assert(AtCall:reached root start(Call(Some(None,None))(strlit "destroy_storage")args)s)by(eapply reached_child;[exact Site|apply seq_left_run]).
assert(Child:reached root start body(set_locals ps(dec_clock s)))by(eapply reached_child;[exact AtCall|eapply called_run;exact Entry]).
destruct Entry as(xs & _ & D & _).
assert(Fn:FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(Yh guestFn_destroy_storage,One)))by(vm_compute;reflexivity).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 Ms)Fn D)as ->.
assert(Lu:holds frame(memory u))by(change(holds frame(memory(Yl u)));rewrite Frame;exact(Destroy _ _ _ Child CallRun Live)).
assert(AtU:reached root start YcLr u)by(eapply reached_child;[exact Site|apply seq_right_run;exact Invoke]).
destruct(YeE _ _ _ _ _ _ _ _ _ _ AtU Tail)as(vs & pc & ls & rt & ret & z & fin & A & L & Enter & Look & Next & Rest & End & _).
assert(Fn2:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai u _ _ _ _ _ _ _ _(YN _ _(proj1 M)_ _ AtU)Fn2 L)as ->.
destruct(Lookup _ _ _ Enter Look Lu)as(Lz & hp & H & Owned & Hi).
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(YaB YW4 YbV9 b fin rv eq_refl Rest)as(c & Copy & Writes).
pose proof(path_mapped _ _ _ _ M Next)as Mb.
destruct(YaVz b c hp Mb H Hi Copy)as(Ac & Range & (G & W)).
assert(Lc:holds frame(memory c))by(exact(YaHi frame hp(memory b)(memory c)W Owned Lz)).
assert(AtC:reached root start YbV9 c)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(YaB(Store(increment(strlit "a")(n2w 0))(Const(n2w 0)))Ycii c fin rv eq_refl Writes)as(d & Zero & More).
pose proof(w2n_lt(Yaa hp(n2w 56)))as Limit.
destruct(YfGV c d hp 0 _ frame(path_mapped _ _ _ _ M AtC)Ac ltac:(lia)Owned Lc Zero)as(Ld & Gd & Ad).
assert(AtD:reached root start Ycii d)by(eapply reached_child;[exact AtC|apply seq_right_run;exact Zero]).
destruct(YaB(Store(increment(strlit "a")(n2w 48))(Var Global(strlit "empty_code_hash")))Ywb d fin rv eq_refl More)as(mid & Hash & After).
destruct(YfGV d mid hp 48 _ frame(path_mapped _ _ _ _ M AtD)Ad ltac:(lia)Owned Ld Hash)as(Lm & Gm & _).
assert(At:reached root start Ywb mid)by(eapply reached_child;[exact AtD|apply seq_right_run;exact Hash]).
assert(Ready:Ybfe frame mid).
{ split;[exact Lm|];exists(Yaa hp(n2w 56));split;[unfold Yo;rewrite Gm,Gd,G,FLOOKUP_UPDATE;reflexivity|split;[intros x Cell;specialize(Owned x Cell);lia|lia]]. }
change(holds frame(memory(Yl t)));rewrite End;exact(YfFC _ _ _ _ _ _ M Commit At Ready After).
Qed.
End QbmY.

Module QMN.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Q4I Qg7 QfO Qcg QeZ.
Import QY QMl QdC Qana QaP QlA QjZ Qjm.
Import alignment.
Import Qax QAc Qa8 Qfs QaM Qci Qbu Qbe Qag Qbv Qyb Qd1 Qao Qbr Qbw QbU.
Import Qab Qam QjH Qti QcG Qd8 Qdg QfC Qlb QcI QaS Qg7.
Import Qch QcR QarF.
Import QOi Qkr.
Import QbbZ QbD.
Import QPw QOq QaJb QJa QcJ Qak QSo.
Import QAG QOl.
Import Qabg QPQ QaV.
Definition YeXB:=map strlit["create_ether";"encode_receipt";"clear_account_preserving_balance"].
Definition Ykyx:=map strlit[
"_rlp_validate_items_body";"acct_copy";"acct_empty";"acct_is_empty";"acct_new";
"add_to_bloom";"alloc";"clear_account_preserving_balance";"create_ether";"decode_account_from_leaf";
"destroy_account";"destroy_storage";"encode_logs";"encode_receipt";"get_account";
"get_account_optional";"get_pre_state_account_optional";"heap_mark";"heap_release";"htab_del";
"htab_find_leaf";"htab_first_diff";"htab_get";"htab_grow";"htab_item";
"htab_new_internal";"htab_new_leaf";"htab_new_node";"htab_set";"jdel";
"jset";"keccak256";"keccak_absorb_block";"keccak_f1600";"key_to_nibbles";
"logs_bloom";"logs_encoded_bound";"memcpy";"memeq";"memzero";
"modify_state_commit";"mpt_fail";"record_pre_state_read";"rlp_be_len";"rlp_decode_fully";
"rlp_encode_bytes";"rlp_encode_list_header";"rlp_encode_word";"rlp_fail";"rlp_finish_list";
"rlp_header_len";"rlp_item";"rlp_item_header";"rlp_item_total";"rlp_item_total_unchecked";
"rlp_list_count";"rlp_list_header_len";"rlp_list_to_slices";"rlp_put_be";"rlp_read_length";
"rlp_validate_items";"rlp_write_header";"scratch_alloc";"scratch_mark";"scratch_release";
"set_account";"sk_make";"trap_with";"trie_lookup";"trie_walk";
"u256_add";"u256_is_zero";"ws_account_leaf";"ws_get_account_optional"].
Definition Ybjo(f:funname):=existsb(fun k=>bool_decide(f=k))Ykyx.
Example checked_receipt_family:
forallb(YaE(Ycml(strlit "EvmErr"))Ybjo)(functions guestAst)=true /\
forallb Ybjo YeXB=true.
Proof. vm_compute;split;reflexivity. Qed.
End QMN.

Module Qiw.
Import Base Classical.
Import panLang.
Import panSem.
Import QJ Qao QaM Qbu Q0w Qbi Qaa.
Local Opaque evaluate.
Section Origin.
Context {F:Type}.
Definition YbDz(p:prog 64)(s:state 64 F)(q:prog 64)(t:state 64 F):=
forall site u f args b ls rt,reached q t site u ->YJ site f args ->
QJ.entry_call u f args b ls rt ->reached p s b(set_locals ls(dec_clock u)).
Lemma YeP p(s:state 64 F)site u f args b ls rt:
reached p s site u ->YJ site f args ->QJ.entry_call u f args b ls rt ->
reached p s b(set_locals ls(dec_clock u)).
Proof.
intros At Here Enter;destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];eapply reached_child;[exact At|eapply called_run;exact Enter|exact At|eapply bound_run;exact Enter].
Qed.
Lemma Y4Z mark p(s:state 64 F):YbDz p s(before_mark mark p)s.
Proof.
revert s;induction p;intros origin site0 state0 fn argv body0 vars retshape At Here Enter;
cbn[before_mark]in At;destruct(mark _)eqn:Hit in At.
all:try solve[destruct(Ya5 _ _ _ _ At)as[(<- & <-)|(q & z & Edge & _)];[contradiction|inversion Edge]].
all:try solve[eapply YeP;[exact At|exact Here|exact Enter]].
all:destruct(Ya5 _ _ _ _ At)as[(<- & <-)|(q & z & Edge & Tail)];try contradiction.
all:try solve[eapply reached_child;[apply reached_root|cbn[YJ]in Here;destruct Here as[-> ->];eapply bound_run;exact Enter]].
all:inversion Edge;subst.
all: first[
eapply Yn;[eapply reached_child;[constructor|eapply dec_run;[eassumption|reflexivity]]|exact(IHp _ _ _ _ _ _ _ _ Tail Here Enter)]
|eapply Yn;[eapply reached_child;[constructor|apply seq_left_run]|eapply YeP;[exact Tail|exact Here|exact Enter]]
|eapply Yn;[eapply reached_child;[constructor|eapply seq_right_run;eassumption]|exact(IHp2 _ _ _ _ _ _ _ _ Tail Here Enter)]
|eapply Yn;[eapply reached_child;[constructor|eapply bound_run;eassumption]|eapply YeP;[exact Tail|exact Here|exact Enter]]
|eapply Yn;[eapply reached_child;[constructor|eapply continuation_run;first[eassumption|reflexivity]]|exact(IHp _ _ _ _ _ _ _ _ Tail Here Enter)]].
Qed.
End Origin.
End Qiw.

Module QbCz.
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
Import QbP QT QaS1 Qhp QdK QaL QQ Qab Qaf Qac QaS Qe4 Qei QN Qvc Qam.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation empty_body:=(Yh guestFn_acct_empty).
Local Abbreviation get_body:=(Yh guestFn_get_account).
Definition after_optional:=match get_body with DecCall _ _ _ _ q=>q|_=>Skip end.
End QbCz.

Module Qawk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf QG QQ Qaa QbB QaU Qch Qax Qbt Qxk QvL Qrv Qat Qad Qae QU Qct QbG Qbk QbJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QA8 QcG QcI Qdg Qd8.
Lemma scoped_sole_parent {F} root mark parent(wrapper u:state 64 F)q:
Ypz mark parent ->excludes_site(YhI mark(Yi6 mark))(fun _=>true)root=true ->
mark root=false ->collect_sites(Yi6 mark)root=[] ->code wrapper=Yi ->
reached root wrapper q u ->mark q=true ->
exists x,reached root wrapper parent x /\child_run parent x q u.
Proof.
intros((D & P) & Only & _)Good Off Empty C At Mark.
destruct(Ygb mark _ _ D P root wrapper u q C Good Off At Mark)
as(b & x & Visit & Edge & [Here|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(Yc9 _ _ _ _ _ C Visit Here)as I.
unfold YeS in I,Only;rewrite Empty in I;cbn[List.app]in I;change(List.flat_map(Ya23(Yi6 mark))(functions guestAst)=[parent])in Only;rewrite Only in I;destruct I as[<-|[]];exists x;auto.
Qed.
Lemma YdVt {F} root(wrapper caller:state 64 F)(floor:N)call tail name n mark seqmark allocmark:
let seq:=Seq call tail in let bind:=Ya63 name n seq in
Ypz mark seq ->Ypz seqmark bind ->
excludes_site(YhI mark(Yi6 mark))(fun _=>true)root=true ->
excludes_site(YhI seqmark(Yi6 seqmark))(fun _=>true)root=true ->
mark root=false ->seqmark root=false ->mark call=true ->seqmark seq=true ->
allocmark bind=true ->(forallb(YaE allocmark Qct.writer_family)(functions guestAst)=true) ->
collect_sites(Yi6 mark)root=[] ->collect_sites(Yi6 seqmark)root=[] ->YBT root=true ->
tail<>call ->Yh guestFn_alloc<>seq ->n<dimword 64 ->
code wrapper=Yi ->YjF(Ykk floor)wrapper ->
reached root wrapper call caller ->
exists dst,Ya caller name dst /\floor<=w2n dst /\w2n dst+n<=w2n Yy.
Proof.
intros seq bind Parent Grand Ex Gex Off Goff Hit Ghit Mark Table S1 S2 FloorCheck Neq Diff Fit C Floor At.
destruct(scoped_sole_parent root mark seq wrapper caller call Parent Ex Off S1 C At Hit)as(mid & Visit & Edge).
change(child_run(Seq call tail)mid call caller)in Edge.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[_ ->]|[Bad _]];[|congruence].
destruct(scoped_sole_parent root seqmark bind wrapper mid seq Grand Gex Goff S2 C Visit Ghit)as(en & Alloc & Step).
destruct(Yo8 allocmark root wrapper en bind floor Table C FloorCheck Floor Alloc Mark)as(hp & Pointer & Low & Hi).
pose proof(YN _ _ C _ _ Alloc)as Ce.
unfold bind,Ya63 in Step;inversion Step;subst;
match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & A & L & _);injection A as <- end.
all:unfold lookup_code in L;rewrite Ce,Yet in L;destruct(_ && _)%bool in L;[|discriminate L].
- injection L as E _ _;exfalso;apply Diff;exact E.
- injection L as E Loc _;subst.
lazymatch goal with Call:evaluate(_,?st)=(Some(panSem.Return ?rv),?z) |- _=>
destruct(YdK st z(n2w n)rv Ce eq_refl Call)as(dst & Old & Room & End & -> & _)end.
change(Yo en dst)in Old;unfold Yo in Old,Pointer;rewrite Pointer in Old;injection Old as <-.
exists hp;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence|].
specialize(Room Hi);rewrite w2n_n2w,N.mod_small in Room by exact Fit;lia.
Qed.

Import QjH QarF.
End Qawk.

Module QCv.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf Qao Qax Qch Qxk QtD Qae Qtg QCi QA8 Qa0 Qw3 Qee Qff QbY Qan Qad QG QZ QhG Qaa QQ Qbt QU QaL Qg0 QaU QbB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QBp Qawk QjH Qjr Qah Qdv Qdg QcI Qct.
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Definition Yglx f:=existsb(fun k=>bool_decide(f=k))(map strlit[
"_rlp_validate_items_body";"alloc";"decode_account_from_leaf";"get_account_optional";"get_pre_state_account_optional";
"heap_mark";"heap_release";"htab_find_leaf";"htab_first_diff";"htab_get";
"htab_grow";"htab_new_internal";"htab_new_leaf";"htab_new_node";"htab_set";
"keccak256";"keccak_absorb_block";"keccak_f1600";"key_to_nibbles";"memcpy";
"memeq";"memzero";"mpt_fail";"record_pre_state_read";"rlp_decode_fully";
"rlp_fail";"rlp_item";"rlp_item_header";"rlp_item_total";"rlp_item_total_unchecked";
"rlp_list_count";"rlp_list_to_slices";"rlp_read_length";"rlp_validate_items";"scratch_alloc";
"scratch_mark";"scratch_release";"trap_with";"trie_lookup";"trie_walk";
"ws_account_leaf";"ws_get_account_optional"]).
Example only_lookup_hash:forallb(YaE YaIT Yglx)(functions guestAst)=true /\
excludes_site YaIT Yglx query=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition YaxP {F}(s:state 64 F)(base:word 64):=w2n YF<=w2n base /\
YbY s Yc3 Yc2 YF.
Example fixed_receipt_sponge:forall k,List.In k(map strlit["keccak_st";"keccak_pad"]) ->
keeps_key k YRw Ybe=true /\keeps_key k YRw YbZ=true /\Yc8o k=true.
Proof. intros k[<-|[<-|[]]];vm_compute;repeat split;reflexivity. Qed.
Theorem YbOw {F}(start wrapper ret:state 64 F)base:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybe wrapper ->
evaluate(Ybe,wrapper)=(Some(panSem.Return(ValWord base)),ret) ->YaxP ret base.
Proof.
intros M B Enter Run;pose proof(YN _ _(proj1 M)_ _ Enter)as C.
destruct(YCf _ _ _ C Run)as(out & V & Hp & _);unfold ValWord in V;injection V as <-.
destruct(YlSm start wrapper base M B Enter Hp)as(Floor & Layout).
destruct(Layout _ _(reached_root _ _))as(St & Pad & Rest).
assert(Keep:forall k,List.In k(map strlit["keccak_st";"keccak_pad"]) ->FLOOKUP(globals ret)k=FLOOKUP(globals wrapper)k).
{ intros k Name;destruct(fixed_receipt_sponge k Name)as(G & _ & T);exact(Yao _ _ T(Ybe,wrapper)C G _ _ Run). }
split;[exact Floor|unfold YbY;rewrite(Keep _ ltac:(left;reflexivity)),(Keep _ ltac:(right;left;reflexivity));auto].
Qed.


Lemma Yduc p:hash_site p=true ->p=YI0.
Proof.
destruct p;try discriminate 1;unfold hash_site;repeat match goal with
| |- context[match ?x with _=>_ end]=>destruct x;try discriminate 1 end.
intro H;repeat rewrite Bool.andb_true_iff in H;destruct H as(((F & A) & N) & H);apply bool_decide_spec in F,A,N,H;subst;reflexivity.
Qed.
End QCv.

Module Qaq7.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf Qao QhG Qba Qqj Qax Qch Qss QtD QhV Qcs Qad QG QZ Qaa QQ Qdv Qbt QU Qbc QaL Qg0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QBK QMN QAc Qbt QjH QiO Qah ProtectedGlobal QcI Qct Qdg QeM Qam.
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Local Abbreviation nib:=(Yh guestFn_key_to_nibbles).




Example lookup_nibble_arguments:
forallb(YaE Yawm Ybjo)(functions guestAst)=true /\
excludes_site Yawm Ybjo query=true /\keeps_key YaD YsQ YbZ=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qaq7.

Module Qxi.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QaM Qbu QJ Qag.
Open Scope N_scope.
Local Opaque evaluate.

Theorem YA3 {F} mark target(u:state 64 F)p s:
caller_path mark target u p s ->
exists t,evaluate(before_mark mark p,s)=(None,t) /\clock t=clock u.
Proof.
induction 1.
- rewrite(before_target _ _ H);exists u;rewrite evaluate_eqn;auto.
- destruct IHcaller_path as(t & Tail & Mem).
cbn[before_mark];rewrite H,evaluate_eqn;cbn[evaluate_body];rewrite H0.
destruct(bool_decide _)eqn:Sh;[unfold set_var,upd_locals in Tail;rewrite Tail;eexists;split;[reflexivity|exact Mem]|].
match type of Sh with bool_decide ?P=false=>assert(Q:bool_decide P=true)by(apply bool_decide_spec;congruence);congruence end.
- cbn[before_mark];rewrite H,evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H0;exact IHcaller_path.
- destruct IHcaller_path as(t & Tail & Mem);destruct H0 as(vs & Args & Look & Cl).
cbn[before_mark];rewrite H,evaluate_eqn;cbn[evaluate_body];rewrite Args,Look.
destruct(clock s=?0)eqn:C;[apply N.eqb_eq in C;contradiction|];rewrite fix_clock_evaluate,H1.
destruct(_ && _)%bool eqn:Shapes.
+ lazymatch goal with |- context[evaluate(before_mark mark q,?st)]=>change(evaluate(before_mark mark q,st)=(None,t))in Tail end;rewrite Tail;eexists;split;[reflexivity|exact Mem].
+ apply Bool.andb_false_iff in Shapes;destruct Shapes as[Bad|Bad];match type of Bad with bool_decide ?P=false=>assert(Q:bool_decide P=true)by(apply bool_decide_spec;congruence);congruence end.
Qed.
Import QfO.
End Qxi.

Module QNn.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Definition YbgK:=match Yh guestFn_lst_push with
|Dec _ _ _(Dec _ _ _(Seq(If _ yes _)_))=>yes|_=>panLang.Skip end.
Local Lemma split_normal {F} p q(s t:state 64 F):evaluate(Seq p q,s)=(None,t) ->
exists u,evaluate(p,s)=(None,u) /\evaluate(q,u)=(None,t).
Proof. rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate;destruct(evaluate(p,s))as[[r|]u]eqn:E;[discriminate|eauto]. Qed.

Theorem YewC {F}(s t:state 64 F)l hp count:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->16*count<dimword 64 ->
Ya s(strlit "esz")(n2w 8) ->Ya s(strlit "cap")(n2w count) ->
Ya s(strlit "n")(n2w count) ->Ya s(strlit "l")l ->
evaluate(YbgK,s)=(None,t) ->
Yj t l 0=panSem.Word hp /\Yj t l 16=panSem.Word(n2w(count*2)) /\
(forall key,FLOOKUP(locals t)key=FLOOKUP(locals s)key) /\w2n hp+16*count<=w2n Yy /\
forall a,(w2n a+8<=w2n hp \/w2n hp+8*count<=w2n a) ->a<>(l+n2w 0)%w ->a<>(l+n2w 16)%w ->memory t a=memory s a.
Proof.
intros M Hp Limit Size Es Cap N L Run.
cbv[YbgK Yh guestFn_lst_push body]in Run.
lazymatch type of Run with evaluate(DecCall _ _ _[?e] ?tail,_)=_ =>
assert(A:eval s e=Some(ValWord(n2w(8*count*2))))by(cbn[eval extra.OPT_MMAP];rewrite Es,Cap;change(Some(ValWord((((n2w 8:word 64)*n2w count)*n2w 2)%w))=Some(ValWord(n2w(8*count*2))));now rewrite !word_mul_n2w);
destruct(Yb4x s t _ e tail _ hp M Hp Limit A Run)as(b & fin & Mb & Lb & Mem & H & Room & Hi & Tail & Mt & _ & _ & End)
end.
rewrite w2n_n2w in Room;rewrite N.mod_small in Room by lia.
destruct(split_normal _ _ _ _ Tail)as(u & Copy & Stores);destruct(split_normal _ _ _ _ Stores)as(v & Put & SetCap).
assert(B:Ya b(strlit "np")hp /\Ya b(strlit "esz")(n2w 8) /\Ya b(strlit "n")(n2w count) /\Ya b(strlit "cap")(n2w count) /\Ya b(strlit "l")l)by(unfold Ya;rewrite Lb,!FLOOKUP_UPDATE;auto).
destruct B as(Np & Esb & Nb & Cb & Lb').
lazymatch type of Copy with evaluate(Call _ _[?dst;?src;?len],_)=_ =>
assert(Len:eval b len=Some(ValWord(n2w(8*count))))by(cbn[eval extra.OPT_MMAP];rewrite Esb,Nb;change(Some(ValWord(((n2w 8:word 64)*n2w count)%w))=Some(ValWord(n2w(8*count))));now rewrite word_mul_n2w);
destruct(copy_call_range b u dst src len hp(8*count) (proj1 Mb)Np Len ltac:(change(w2n(Yaa hp(n2w(8*count*2)))<=2952790016)in Hi;change(dimword 64)with 18446744073709551616;lia)ltac:(pose proof(w2n_lt Yy);lia)Copy)as(Loc & Keep)
end.
assert(Lu:Ya u(strlit "l")l)by(unfold Ya;now rewrite Loc).
assert(Npu:Ya u(strlit "np")hp)by(unfold Ya;now rewrite Loc).
destruct(YbE u v _(Var Local(strlit "np"))_ hp(Ybc u _ l(n2w 0)Lu)Npu Put)as(_ & Base & Other).
pose proof(proj1(Ybi _ _ _ _ Put))as Lv.
assert(Lv':Ya v(strlit "l")l)by(unfold Ya;now rewrite Lv,Loc).
assert(Cv:Ya v(strlit "cap")(n2w count))by(unfold Ya;now rewrite Lv,Loc).
lazymatch type of SetCap with evaluate(Store _ ?e,_)=_ =>
assert(Val:eval v e=Some(ValWord(n2w(count*2))))by(cbn[eval extra.OPT_MMAP];rewrite Cv;change(Some(ValWord(((n2w count:word 64)*n2w 2)%w))=Some(ValWord(n2w(count*2))));now rewrite word_mul_n2w);
destruct(YbE _ _ _ _ _ _(Ybc v _ l(n2w 16)Lv')Val SetCap)as(_ & NewCap & OtherCap)end.
split;[unfold Yj;rewrite Mt,OtherCap;[exact Base|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]|split;[unfold Yj;now rewrite Mt|]].
split.
- intro key;rewrite End;unfold YcP;cbn[locals set_locals];rewrite FLOOKUP_pan_res_var_thm,(proj1(Ybi _ _ _ _ SetCap)),Lv,Loc,Lb,FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- split;[lia|intros a Side NotBase NotCap;rewrite Mt,OtherCap,Other by assumption;rewrite Keep by exact Side;now rewrite Mem].
Qed.
End QNn.

Module QaKy.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Theorem Yf2i {F}(s t:state 64 F)l hp count rv:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->16*count<dimword 64 ->
Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 8) ->
Yj s l 8=panSem.Word(n2w count) ->Yj s l 16=panSem.Word(n2w count) ->
evaluate(Yh guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->
rv=ValWord(hp+n2w count*n2w 8)%w /\Yj t l 0=panSem.Word hp /\Yj t l 8=panSem.Word(n2w(count+1)) /\Yj t l 16=panSem.Word(n2w(count*2)) /\w2n hp+16*count<=w2n Yy /\
forall a,(w2n a+8<=w2n hp \/w2n hp+8*count<=w2n a) ->
(forall i,List.In i[0;8;16] ->a<>(l+n2w i)%w) ->memory t a=memory s a.
Proof.
intros M H Lim Room List Size N Cap Run.
set(n:=n2w count:word 64)in *;set(esz:=n2w 8:word 64)in *.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & z & Read & B & ->).
pose proof(YsV s _ l 8 _ _ List N Read)as ->.
set(one:=set_var(strlit "n")(ValWord n)s)in *.
assert(L:Ya one(strlit "l")l)by(unfold one,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact List).
destruct(returned_decl _ _ _ _ _ _ _ B)as(v & last & ReadCap & SeqRun & ->).
pose proof(YsV one _ l 16 _ _ L Cap ReadCap)as ->.
lazymatch type of SeqRun with evaluate(_,?en)=_=>set(entry:=en)in SeqRun end.
assert(Bind:Ya entry(strlit "l")l /\Ya entry(strlit "n")n /\Ya entry(strlit "cap")n /\Ya entry(strlit "esz")esz).
{ unfold entry,one,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Bind as(Le & Ne & Ce & Se).
lazymatch type of SeqRun with evaluate(Seq ?p ?q,_)=_=>destruct(YaB p q _ _ _ eq_refl SeqRun)as(g & Guard & Tail)end.
rewrite evaluate_eqn in Guard;cbn[evaluate_body eval]in Guard;rewrite Ne,Ce in Guard;cbn[ValWord word_cmp]in Guard.
assert(Low:(n<+n)%w=false)by(rewrite word_lo_w2n,N.ltb_irrefl;reflexivity).
rewrite Low in Guard;cbn iota in Guard.
destruct(YewC entry g l hp count M H Lim Room Se Ce Ne Le Guard)as(Data & Cap' & Bindings & Span & Keep).
assert(Lg:Ya g(strlit "l")l /\Ya g(strlit "n")n /\Ya g(strlit "esz")esz)by(unfold Ya;rewrite !Bindings;auto).
destruct Lg as(Lg & Ng & Sg).
destruct(YcM _ _ _ _ _ _ Tail)as(u & Put & End).
destruct(YbE _ _ _ _ _ _(Ybc g _ l(n2w 8)Lg) (Ybc g _ n(n2w 1)Ng)Put)as(_ & New & Other).
pose proof(proj1(Ybi _ _ _ _ Put))as Loc.
assert(Lu:Ya u(strlit "l")l /\Ya u(strlit "n")n /\Ya u(strlit "esz")esz)by(unfold Ya;rewrite Loc;auto).
destruct Lu as(Lu & Nu & Su).
assert(Du:Yj u l 0=panSem.Word hp).
{ unfold Yj;rewrite Other;[exact Data|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]. }
rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
lazymatch type of End with context[eval u(Op Add[?a;?b])]=>set(addr:=a)in End;set(scale:=b)in End end.
assert(Bs:eval u scale=Some(ValWord(n*esz)%w)).
{ unfold scale;cbn[eval extra.OPT_MMAP];rewrite Nu,Su;reflexivity. }
cbn[eval extra.OPT_MMAP]in End;destruct(eval u addr)as[base|]eqn:R;[|discriminate End].
pose proof(YsV u _ l 0 _ _ Lu Du R)as ->.
rewrite Bs in End;cbn in End;rewrite(proj1 WORD_ADD_0)in End.
injection End as <- <-;split;[reflexivity|split;[exact Du|split]].
- change(memory u(l+n2w 8)%w=panSem.Word(n2w(count+1)));rewrite New;unfold n;now rewrite word_add_n2w.
- split;[change(memory u(l+n2w 16)%w=panSem.Word(n2w(count*2)));rewrite Other;[exact Cap'|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]|split;[exact Span|]].
intros a Side Apart;change(memory u a=memory entry a);rewrite Other by(apply Apart;cbn;auto);apply Keep;[exact Side|apply Apart;cbn;auto|apply Apart;cbn;auto].
Qed.

Theorem YiTw {F}(s t:state 64 F)l hp count rv:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->16*count<dimword 64 ->
Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 8) ->
Yj s l 8=panSem.Word(n2w count) ->Yj s l 16=panSem.Word(n2w count) ->
evaluate(Yh guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->
rv=ValWord(hp+n2w count*n2w 8)%w /\w2n hp+16*count<=w2n Yy /\
forall a,(w2n a+8<=w2n hp \/w2n hp+8*count<=w2n a) ->
(forall i,List.In i[0;8;16] ->a<>(l+n2w i)%w) ->memory t a=memory s a.
Proof.
intros M H Lim Room List Size N Cap Run.
destruct(Yf2i s t l hp count rv M H Lim Room List Size N Cap Run)as(Ptr & _ & _ & _ & Span & Keep);auto.
Qed.
End QaKy.

Module QLD.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QaKy QaL.
Definition YiXv(l hp:word 64)(count:N):footprint:=fun a=>
(exists i,List.In i[0;8;16] /\a=(l+n2w i)%w) \/
(w2n hp<w2n a+8 /\w2n a<w2n hp+8*(count+1)).
Definition Ylgm(l data n:word 64):footprint:=fun a=>a=(l+n2w 8)%w \/a=(data+n*n2w 8)%w.
Lemma YaWR {F}(s:state 64 F)l data hp count cap P:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->16*cap<dimword 64 ->count<=cap ->
Yj s l 0=panSem.Word data ->Yj s l 8=panSem.Word(n2w count) ->Yj s l 16=panSem.Word(n2w cap) ->
(count<cap ->Yh8 P(Ylgm l data(n2w count))) ->
(count=cap ->w2n hp+16*count<=w2n Yy ->Yh8 P(YiXv l hp count)) ->
YaDO s l P.
Proof.
intros M H Limit Size Fit Base N Cap Spare Grow z rv Run;set(en:=YR9 s l)in *.
destruct(N.lt_ge_cases count cap)as[Room|Full].
- assert(Lt:w2n(n2w count:word 64)<w2n(n2w cap:word 64))by(rewrite !w2n_n2w,!N.mod_small by lia;lia).
destruct(Ycbj en z l data(n2w count) (n2w cap) (n2w 8)rv eq_refl eq_refl Base N Cap Lt Run)as(-> & _ & Keep).
exists(data+n2w count*n2w 8)%w;split;[reflexivity|intros a Read;specialize(Spare Room a Read);split;[intro Eq;apply Spare;now right|apply Keep;intro Eq;apply Spare;now left]].
- assert(Eq:count=cap)by lia;subst cap.
destruct(YiTw en z l hp count rv M H Limit Size eq_refl eq_refl N Cap Run)as(-> & Span & Keep).
assert(Addr:w2n(hp+n2w count*n2w 8)%w=w2n hp+count*8)by(rewrite word_mul_n2w,Yq by(pose proof(w2n_lt Yy);lia);reflexivity).
exists(hp+n2w count*n2w 8)%w;split;[reflexivity|intros a Read;specialize(Grow eq_refl Span a Read);split].
+ intro Eq;subst a;apply Grow;right;rewrite Addr;lia.
+ apply Keep;[destruct(N.le_gt_cases(w2n a+8)(w2n hp));[auto|right;apply NNPP;intro No;apply Grow;right;lia]|].
intros i I Eq;apply Grow;left;exists i;auto.
Qed.
End QLD.

Module QfB.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QaKy QLD QaL.
Definition YfF {F}(s:state 64 F)l data count cap:=
Yj s l 0=panSem.Word data /\Yj s l 8=panSem.Word(n2w count) /\Yj s l 16=panSem.Word(n2w cap).
Theorem YbMN {F}(s t:state 64 F)l data hp count cap rv:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->16*cap<dimword 64 ->count<=cap ->
YfF s l data count cap ->
evaluate(Yh guestFn_lst_push,YR9 s l)=(Some(panSem.Return rv),t) ->
let spare:=count<?cap in let base:=if spare then data else hp in let capacity:=if spare then cap else 2*cap in
rv=ValWord(base+n2w count*n2w 8)%w /\YfF t l base(count+1)capacity /\
(spare=false ->w2n hp+16*cap<=w2n Yy).
Proof.
intros M Hp Limit Size Fit(Base & N & Cap)Run;cbn zeta;set(en:=YR9 s l)in *.
destruct(count<?cap)eqn:Room.
- apply N.ltb_lt in Room.
assert(Lt:w2n(n2w count:word 64)<w2n(n2w cap:word 64))by(rewrite !w2n_n2w,!N.mod_small by lia;lia).
destruct(Ycbj en t l data(n2w count)(n2w cap)(n2w 8)rv eq_refl eq_refl Base N Cap Lt Run)as(-> & Count & Keep).
split;[reflexivity|split;[|discriminate]];unfold YfF;rewrite <-word_add_n2w;split;[|split;[exact Count|]];
unfold Yj;rewrite Keep;[exact Base|intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate|exact Cap|intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate].
- apply N.ltb_ge in Room;assert(Eq:count=cap)by lia;subst cap.
destruct(Yf2i en t l hp count rv M Hp Limit Size eq_refl eq_refl N Cap Run)as(-> & B & C & K & Span & _).
unfold YfF;rewrite(N.mul_comm 2 count);auto.
Qed.
End QfB.

Module QrA.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Q4I Qg7 QfO Qcg QeZ.
Import QY QMl QdC Qana QaP QlA QjZ Qjm.
Import alignment.
Import Qax QAc Qa8 Qfs QaM Qci Qbu Qbe Qag Qbv Qyb Qd1 Qao Qbr Qbw QbU.
Import Qab Qam QjH Qti QcG Qd8 Qdg QfC Qlb QcI QaS Qg7.
Import Qch QcR QarF.
Import QOi Qkr.
Import QbbZ QbD.
Import QPw QOq QaJb QJa QcJ Qak QSo.
Import QAG QOl.
Import QPQ QLD QfB Qqq.
Definition Yc8X(out base:word 64)bytes:=
(w2n base+bytes<=w2n out \/ w2n out+96<=w2n base) /\w2n base+bytes<=w2n Yy.








Example push_excludes_heap_writers:forallb(YaE YcwN Qct.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End QrA.

Module Qayk.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Q4I Qg7 QfO Qcg QeZ.
Import QY QMl QdC Qana QaP QlA QjZ Qjm.
Import alignment.
Import QAc Qa8 Qfs QaM Qci Qbu Qbe Qag Qbv Qyb Qd1 Qao Qbr Qbw QbU.
Import QjH Qbt Qam QeM QiH.
Import QarF QxU Qde Qdv Qab.
Import QJa QrA.
Import QgF Qbk Qba Qez QaU Qby Qah Qdl Qbc Qaf.
Definition YecJ:=outside_names(map strlit
["execute_block";"process_message_call";"process_checked_system_transaction";"process_general_purpose_requests";
"process_transaction";"process_unchecked_system_transaction";"process_withdrawals"]).
Example receipt_key_checks:
forallb(cut_entry Yd6 YaPt YecJ)(functions guestAst)=true /\
Ye0 Yd6 YaPt YecJ QG.entry_call=true /\
Ye0 Yd6 YaPt YecJ Ybe=false /\
keeps_key sk_key Ydm Ybe=true /\ keeps_key sk_key Ydm YbZ=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YaeU {F}(start en:state 64 F):
code start=Yi ->reached QG.entry_call start Ybe en ->
exists st,reached QG.entry_call start Yec st /\reached Yec st Ybe en.
Proof.
intros C Enter;destruct receipt_key_checks as(Closed & Init & Bad & _).
destruct(Yft _ _ _ Closed _ _ _ _ C Init Bad Enter)as(q & st & K & Reach & Sub).
pose proof(Yc9 Yd6 _ _ _ _ C Reach K)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
exists st;auto.
Qed.
End Qayk.

Module QbtJ.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Q4I Qg7 QfO Qcg QeZ.
Import QY QMl QdC Qana QaP QlA QjZ Qjm.
Import alignment.
Import QAc Qa8 Qfs QaM Qci Qbu Qbe Qag Qbv Qyb Qd1 Qao Qbr Qbw QbU.
Import QjH Qbt Qam QeM QiH.
Import QxU Qde Qdv Qab.
Import QJa QrA.
Import QgF Qbk Qba Qez QaU Qby Qah Qdl Qbc Qaf.
Import Qax QcG Qct Qpw Qcu QpR QcA QbO Qd8 QcI ProtectedGlobal QaN Qdg Qlb QfC QarF.
Definition YeXM(p:prog 64):=match p with
|Seq(Call _ f _)_=>bool_decide(f=strlit "htab_set")
|DecCall k _ f _ _=>bool_decide(k=strlit "old") &&bool_decide(f=strlit "htab_get")
|_=>false end.
End QbtJ.

Module QaO3.
Import Base Classical.
Import words.
Import lemmas.
Import extra.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.

Import QU QdQ QdB Qpi QaY QcJ QN QT Qc2.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YeXJ:exp 64:=Op asm.Sub[loc "start";Const(n2w 1)].
Definition YdQk:=panLang.RStruct[YeXJ;Op asm.Add[loc "w";Const(n2w 1)]].
Definition YeXG:=panLang.RStruct[loc "start";loc "w"].
Lemma Ykzk {F} g val(s t:state 64 F)buf w ret:
Ya s(strlit "start")(buf+n2w 1)%w ->Ya s(strlit "w")w ->
evaluate(Seq(If g(Seq(StoreByte YeXJ val)(panLang.Return YdQk))Skip)
(panLang.Return YeXG),s)=(Some(panSem.Return ret),t) ->
ret=panSem.RStruct[ValWord buf;ValWord(w+n2w 1)%w] \/
ret=panSem.RStruct[ValWord(buf+n2w 1)%w;ValWord w].
Proof.
intros Start Width Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[test]| |]|]eqn:G;try discriminate Run;destruct(negb _)in Run.
2:{ rewrite(evaluate_eqn Skip)in Run;right;pose proof(Yuw _ _ _ _ Run)as R.
cbn[YeXG eval OPT_MMAP loc]in R;rewrite Start,Width in R;injection R as <-;reflexivity. }
lazymatch type of Run with context[evaluate(?p,s)]=>destruct(evaluate(p,s))as[[res|]z]eqn:Body end.
- injection Run as -> ->;destruct(Y9I _ _ _ _ _ _ Body)as(u & Put & R).
pose proof(Yuw _ _ _ _ R)as E;pose proof(YaEA _ _ _ _ Put)as L.
left;cbn[YdQk YeXJ eval OPT_MMAP loc]in E;rewrite L,Start,Width in E.
change(Some(panSem.RStruct[ValWord((buf+n2w 1)-n2w 1)%w;ValWord(w+(n2w 1+n2w 0))%w])=Some ret)in E.
rewrite WORD_ADD_SUB,(proj1 WORD_ADD_0)in E;injection E as <-;reflexivity.
- destruct(Ya3 _ _ _ _ Body)as(u & _ & Bad);rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;
destruct(eval u YdQk);[destruct(_<=?_)|];discriminate Bad.
Qed.

Import Parameters.
Definition YdP5(buf:word 64)(yes no:exp 64)ret:Prop:=
yes=YdQk ->no=YeXG ->64<=w2n buf ->
exists ptr n,(ptr=buf \/ptr=(buf+n2w 1)%w) /\1<=n<=heapEnd /\
ret=panSem.RStruct[ValWord ptr;ValWord(n2w n)].
End QaO3.

Module Qb2g.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qee Qa0 Qayh Qdl Qik Qav QcJ QfZ Qfk.
Import QMr Q2I.
Import Parameters.

Import Qagp QaKx Qaeb QaY QMr Q2I.
Import QaKa QaLF Qex.
Import QaC QaD4 QaLG QaIG Qvy.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaMO Qdf QaP Qav QaX Qak.
Definition YbgY := While(Cmp asm.Less(loc "i")(loc "n"))YbJw.
Definition YgZg {F}(s t:state 64 F)base:=mapped t /\exists next,Ya t(strlit "q")next /\
base<=w2n next<=heapEnd+49 /\globals t=globals s /\older_words s t base.
Theorem Yh7G {F}(s t:state 64 F)q:
mapped s ->Ya s(strlit "q")q ->w2n q<=heapEnd+49 ->evaluate(YbgY,s)=(None,t) ->YgZg s t(w2n q).
Proof.
intros M Q Fit;apply(YaCD(fun u=>YgZg s u(w2n q))_ YbJw).
- reflexivity.
- intros;assumption.
- intros u v(Mu & p & P & Bound & G & Old)Run.
destruct(Yh7F u v p Mu P(proj2 Bound)Run)as(next & N & Range & Gv & Mem).
split;[exact(YP _ _ _ _ Run Mu)|exists next;split;[exact N|split;[lia|split;[congruence|]]]].
intros a A;rewrite Mem by lia;exact(Old a A).
- split;[exact M|exists q;repeat split;try assumption;try lia;intros;reflexivity].
Qed.
Definition Ydvm:=DecCall(strlit "total")One(strlit "rlp_finish_list")[loc "dst";loc "q"](panLang.Return(loc "total")).
Theorem YiA7 {F}(s t:state 64 F)dst ret:
mapped s ->Ya s(strlit "dst")dst ->w2n dst<=heapEnd+40 ->
evaluate(Yh guestFn_encode_logs,s)=(Some(panSem.Return ret),t) ->
exists size,1<=size /\w2n dst+size<=heapEnd+49 /\ret=ValWord(n2w size) /\globals t=globals s /\older_words s t(w2n dst).
Proof.
intros M D Fit Run;assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(n & z & _ & Run1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ Run1)as(p & z1 & _ & Run2 & ->).
destruct(returned_decl _ _ _ _ _ _ _ Run2)as(q & z2 & Read & Run3 & ->).
lazymatch type of Read with eval ?st _=_=>set(u:=st)in * end.
assert(Du:Ya u(strlit "dst")dst)by(unfold u;at_words).
change(eval u(increment(strlit "dst")(n2w 9))=Some q)in Read;rewrite(Ybc _ _ _ _ Du)in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ Run3)as(i & z3 & _ & Run4 & ->).
lazymatch type of Run4 with evaluate(_,?st)=_=>set(head:=st)in * end.
change(evaluate(Seq YbgY Ydvm,head)=(Some(panSem.Return ret),z3))in Run4.
destruct(Ydl YbgY Ydvm head z3 ret(fun a b w E=>YfQ YbgY eq_refl a b _ E)Run4)as(v & Loop & Tail).
assert(Dh:Ya head(strlit "dst")dst)by(unfold head;at_words).
set(base:=(dst+n2w 9)%w);assert(Q:Ya head(strlit "q")base)by(unfold head,base;at_words).
assert(Pos:w2n base=w2n dst+9)by(unfold base;apply Yq;lia).
destruct(Yh7G head v base M Q ltac:(lia)Loop)as(Mv & endp & E & Bound & Gv & Mem).
assert(Dv:Ya v(strlit "dst")dst)by(unfold Ya;rewrite(Ybl(strlit "dst")YbgY eq_refl _ _ _ Loop Logic.I);exact Dh).
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(vs & pc & ls & sh & val & mid & last & Args & Look & Call & R & ->).
change(OPT_MMAP(eval v)[loc "dst";loc "q"]=Some vs)in Args;cbn[OPT_MMAP eval loc]in Args;rewrite Dv,E in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "rlp_finish_list")=Some([(strlit "dst",One);(strlit "payload_end",One)],(Yh guestFn_rlp_finish_list,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mv),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
set(payload:=w2n endp-(w2n dst+9));assert(Off:9+payload+w2n dst=w2n endp)by(unfold payload;lia).
assert(V:(dst+n2w(9+payload))%w=endp)by(rewrite <-(n2w_w2n dst)at 1;rewrite word_add_n2w,N.add_comm,Off,n2w_w2n;reflexivity).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(De:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ee:Ya entry(strlit "payload_end")(dst+n2w(9+payload))%w)by(rewrite V;unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ydvk entry mid dst payload val Mv De Ee ltac:(lia)Call)as(-> & G & W).
set(size:=Yj4(n2w payload)+payload)in *.
lazymatch type of R with evaluate(_,?st)=_=>set(bound:=st)in * end.
assert(Result:eval bound(loc "total")=Some(ValWord(n2w size)))by(unfold bound;cbn[eval loc set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yly _ _ _ _ _ Result R)as(-> & ->).
pose proof(YaOo(n2w payload));exists size;split;[unfold size;lia|split;[unfold size;lia|split;[reflexivity|split;[exact(eq_trans G Gv)|]]]].
intros addr Low;change(memory mid addr=memory s addr);rewrite W by(left;lia);apply Mem;lia.
Qed.
End Qb2g.

Module Qbq0.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qee Qa0 Qayh Qdl Qik Qav QcJ QfZ Qfk.
Import QMr Q2I.
Import Parameters.

Import Qagp QaKx Qaeb QaY QMr Q2I.
Import QaKa QaLF Qex.
Import QaC QaD4 QaLG QaIG Qvy.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaMO Qdf QaP Qav QaX Qak.
Import Qb2g QdB Qpi.
Definition YbRy:exp 64:=Op asm.Sub[loc "start";Const(n2w 1)].
Lemma YjSK {F} g val yes no(s t:state 64 F)buf ret:
Ya s(strlit "start")(buf+n2w 1)%w ->
evaluate(Seq(If g(Seq(StoreByte YbRy val)(panLang.Return yes))Skip)(panLang.Return no),s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\older_words s t(w2n buf).
Proof.
intros S Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;destruct(eval s g)as[[[test]| |]|]eqn:G;try discriminate Run;destruct(negb _)in Run.
2:{ rewrite(evaluate_eqn Skip)in Run;pose proof(return_state _ _ _ _ Run)as ->;split;[reflexivity|intros a _;reflexivity]. }
lazymatch type of Run with context[evaluate(?p,s)]=>destruct(evaluate(p,s))as[[res|]z]eqn:Body end.
- injection Run as -> ->;destruct(Y9I _ _ _ _ _ _ Body)as(u & Put & R);pose proof(return_state _ _ _ _ R)as ->.
assert(D:eval s YbRy=Some(ValWord buf))by(unfold YbRy;cbn[eval OPT_MMAP loc];rewrite S;change(Some(ValWord((buf+n2w 1)-n2w 1)%w)=Some(ValWord buf));rewrite WORD_ADD_SUB;reflexivity).
destruct(YDQ _ _ _ _ buf(w2n buf)1 D ltac:(lia)Put)as(_ & Gl & W);split;[exact Gl|intros a Low;apply W;left;exact Low].
- destruct(Ya3 _ _ _ _ Body)as(u & _ & Bad);rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;destruct(eval u yes);[destruct(_<=?_)|];discriminate Bad.
Qed.
Definition YeXt:=YLT(strlit "rlp_encode_bytes")[loc "p";loc "bloom";Const(n2w 256)].
Definition Yc4r:=YLT(strlit "encode_logs")[loc "p";loc "logs"].
Lemma YkyD {F}(s t:state 64 F)p:
mapped s ->Ya s(strlit "p")p ->w2n p<=heapEnd+40 ->evaluate(Yc4r,s)=(None,t) ->
exists size,Ya t(strlit "w")(n2w size) /\1<=size /\w2n p+size<=heapEnd+49 /\globals t=globals s /\older_words s t(w2n p) /\
forall k,k<>strlit "w" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof.
intros M P Fit Call;destruct(YapK _ _ _ _ Call)as(vs & pc & ls & sh & val & z & Args & Look & Run & ->).
change(OPT_MMAP(eval s)[loc "p";loc "logs"]=Some vs)in Args;cbn[OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args;destruct(eval s(loc "logs"))as[v|]in Args;[|discriminate Args];injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "encode_logs")=Some([(strlit "dst",One);(strlit "logs",One)],(Yh guestFn_encode_logs,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(D:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YiA7 entry z p val M D Fit Run)as(k & Lo & End & -> & G & W).
exists k;split;[at_words|split;[exact Lo|split;[exact End|split;[exact G|split;[exact W|]]]]].
intros key K;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qbq0.

Module QaU9.
Import QaO3.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qee Qa0 Qayh Qdl Qik Qav QcJ QfZ Qfk.
Import QMr Q2I.
Import Parameters.

Import Qagp QaKx Qaeb QaY QMr Q2I.
Import QaKa QaLF Qex.
Import QaC QaD4 QaLG QaIG Qvy.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaMO Qdf QaP Qav QaX Qak.
Import Qb2g QdB Qpi.
Import Qbq0.
Definition Ydvr(g yes no:exp 64):prog 64:=
Seq YeXt(Seq(Yau2 "p" "p")(Seq Yc4r(Seq(Yau2 "p" "p")
(Seq(YcQj "start" "p")(Seq(If g(Seq(StoreByte YbRy(loc "tx_type"))(panLang.Return yes))Skip)(panLang.Return no)))))).
Theorem YiLS {F}(s t:state 64 F)buf p g yes no ret:
mapped s ->Ya s(strlit "start")(buf+n2w 1)%w ->Ya s(strlit "p")p ->
w2n buf+10<=w2n p ->w2n p<=heapEnd+31 ->
evaluate(Ydvr g yes no,s)=(Some(panSem.Return ret),t) ->
YdP5 buf yes no ret /\
(globals t=globals s /\older_words s t(w2n buf)).
Proof.
intros M S P Low Fit Run;assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(YaB YeXt _ _ _ _ eq_refl Run)as(a & Bloom & Rest).
destruct(YaB(Yau2 "p" "p")_ _ _ _ eq_refl Rest)as(b & Inc & Tail).
destruct(YgOs s a(loc "p")(loc "bloom")(Const(n2w 256))p M P ltac:(lia)Bloom)as(n & Wa & N & End & Ga & A & La).
unfold YabJ in End.
assert(Pa:Ya a(strlit "p")p)by(unfold Ya;rewrite La by discriminate;exact P).
pose proof(YaqC "p" "p" a b p n Pa Wa Inc)as ->;set(pb:=(p+n2w n)%w);set(b:=set_var(strlit "p")(ValWord pb)a)in *.
assert(B:Ya b(strlit "p")pb)by(unfold b;at_words).
assert(Pb:w2n pb=w2n p+n)by(unfold pb;apply Yq;lia).
assert(Sb:Ya b(strlit "start")(buf+n2w 1)%w)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,La by discriminate;exact S).
destruct(YaB Yc4r _ _ _ _ eq_refl Tail)as(c & Logs & Rest2).
destruct(YaB(Yau2 "p" "p")_ _ _ _ eq_refl Rest2)as(d & Inc2 & Tail2).
assert(Ma:mapped a)by exact(YP _ _ _ _ Bloom M).
destruct(YkyD b c pb Ma B ltac:(lia)Logs)as(k & Wc & K & Bound & Gc & C & Lc).
assert(Pc:Ya c(strlit "p")pb)by(unfold Ya;rewrite Lc by discriminate;exact B).
pose proof(YaqC "p" "p" c d pb k Pc Wc Inc2)as ->;set(pd:=(pb+n2w k)%w);set(d:=set_var(strlit "p")(ValWord pd)c)in *.
assert(Pd:w2n pd=w2n pb+k)by(unfold pd;apply Yq;lia).
assert(D:Ya d(strlit "p")pd)by(unfold d;at_words).
assert(Sd:Ya d(strlit "start")(buf+n2w 1)%w)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lc by discriminate;exact Sb).
assert(Start:w2n(buf+n2w 1)%w=w2n buf+1)by(apply Yq;lia).
destruct(YaB(YcQj "start" "p")_ _ _ _ eq_refl Tail2)as(e & Compact & Tag).
destruct(YeXz d e(loc "start")(loc "p")(buf+n2w 1)%w pd(YP _ _ _ _ Logs Ma)Sd D ltac:(lia)ltac:(lia)Compact)as(h & We & H & Ce & Ge & Keep & Le).
assert(Se:Ya e(strlit "start")(buf+n2w 1)%w)by(unfold Ya;rewrite Le by discriminate;exact Sd).
split.
{ intros -> -> Floor.
destruct(Ykzk g(loc "tx_type")e t buf(n2w h)ret Se We Tag)as[Yes|No].
- exists buf,(h+1);split;[left;reflexivity|split;[lia|now rewrite word_add_n2w in Yes]].
- exists(buf+n2w 1)%w,h;split;[right;reflexivity|split;[lia|exact No]]. }
destruct(YjSK _ _ _ _ e t buf ret Se Tag)as(Gt & W).
split;[exact(eq_trans Gt(eq_trans Ge(eq_trans Gc Ga)))|intros addr Old;rewrite W,Keep by lia;change(memory c addr=memory s addr);rewrite C by lia;apply A;lia].
Qed.
End QaU9.

Module QaWF.
Import QaO3.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qee Qa0 Qayh Qdl Qik Qav QcJ QfZ Qfk.
Import QMr Q2I.
Import Parameters.

Import Qagp QaKx Qaeb QaY QMr Q2I.
Import QaKa QaLF Qex.
Import QaC QaD4 QaLG QaIG Qvy.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaMO Qdf QaP Qav QaX Qak.
Import ast.
Import Qad QaWE QawG QaGs Qae Qavp Qw3 Qff QbY QaL Qa0 Qag Qpi.
Import QaYE QlM Qah Qjr.
Import QaZP Qne.
Import Qavt QaU9.
Definition Yad0:=discard "logs_bloom"[loc "logs";loc "bloom"].
Definition Ycx3 g y no:=DecCall(strlit "bloom")One(strlit "alloc")[Const(n2w 256)]
(Seq Yad0(Ydvr g y no)).
Lemma Ykyg {F}(s t:state 64 F)hp buf p st pad front g y no ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->YbY s st pad front ->
Ya s(strlit "start")(buf+n2w 1)%w ->Ya s(strlit "p")p ->
w2n buf<=w2n hp ->w2n buf+10<=w2n p ->w2n p<=heapEnd+31 ->
evaluate(Ycx3 g y no,s)=(Some(panSem.Return ret),t) ->
YdP5 buf y no ret /\
(forall addr,w2n front<=w2n addr ->w2n addr+8<=w2n buf ->memory t addr=memory s addr).
Proof.
intros M H Fit S Start P Older Lo Bound Run.
destruct(Yber s t(strlit "bloom")(Const(n2w 256))_ 256 hp ret M H Fit ltac:(vm_compute;reflexivity)eq_refl Run)as(b & fin & Mb & L & Mem & Hb & Room & Top & Body & Last & _ & G).
destruct(YaB Yad0 _ _ _ _ eq_refl Body)as(u & Call & Tail).
assert(Ob:Ya b(strlit "bloom")hp)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Pb:Ya b(strlit "p")p)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact P).
assert(Sb:Ya b(strlit "start")(buf+n2w 1)%w)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Start).
assert(Layout:YbY b st pad front)by(unfold YbY in *;rewrite G,!FLOOKUP_UPDATE;exact S).
assert(Mu:mapped u)by exact(YP _ _ _ _ Call Mb).
destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Bloom & _ & ->).
change(OPT_MMAP(eval b)[loc "logs";loc "bloom"]=Some vs)in Args;cbn[OPT_MMAP eval loc]in Args;rewrite Ob in Args;destruct(FLOOKUP(locals b)(strlit "logs"))as[v|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "logs_bloom")=Some([(strlit "logs",One);(strlit "out",One)],(Yh guestFn_logs_bloom,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Bloom with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(O:Ya entry(strlit "out")hp)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Cap:w2n Yy<=heapEnd)by(vm_compute;discriminate || reflexivity).
destruct(YiLS _ fin buf p g y no ret Mu Sb Pb Lo Bound Tail)as(Result & _ & W);split;[exact Result|].
intros a High Low;rewrite Last,W by exact Low;change(memory z a=memory s a).
rewrite(YeG8 entry z _ hp st pad front val Mb Hb Top Layout O ltac:(lia)Bloom a High ltac:(lia)ltac:(lia));exact(f_equal(fun m=>m a)Mem).
Qed.
End QaWF.

Module QbCA.
Import QaO3.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qee Qa0 Qayh Qdl Qik Qav QcJ QfZ Qfk.
Import QMr Q2I.
Import Parameters.

Import Qagp QaKx Qaeb QaY QMr Q2I.
Import QaKa QaLF Qex.
Import QaC QaD4 QaLG QaIG Qvy.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaMO Qdf QaP Qav QaX Qak.
Import ast.
Import Qad QaWE QawG QaGs Qae Qavp Qw3 Qff QbY QaL Qa0 Qag Qpi.
Import QaYE QlM Qah Qjr.
Import QaZP Qne.
Import Qavt QaU9.
Import QaWF QaD4 Qbq0.
Definition YdZf n:=Seq(StoreByte(loc "p")(Const(n2w n)))(Assign Local(strlit "w")(Const(n2w 1))).
Definition Ybxb g:=If g(YdZf 1)(YdZf 128).
Lemma YlkB {F}(s t:state 64 F)g p:Ya s(strlit "p")p ->
evaluate(Ybxb g,s)=(None,t) ->
locals t=locals s |+(strlit "w",ValWord(n2w 1)) /\globals t=globals s /\older_words s t(w2n p).
Proof.
intros P Run;assert(Arm:forall n,evaluate(YdZf n,s)=(None,t) ->locals t=locals s |+(strlit "w",ValWord(n2w 1)) /\globals t=globals s /\older_words s t(w2n p)).
{ intros n E;destruct(Ya3 _ _ _ _ E)as(u & Put & SetW);destruct(YcU _ _ _ _ SetW)as(v & [= <-] & ->).
destruct(YDQ(loc "p")_ _ _ p(w2n p)1 P ltac:(lia)Put)as(L & G & W).
split;[cbn[set_var set_locals locals];now rewrite L|split;[exact G|intros a Low;apply W;left;exact Low]]. }
rewrite evaluate_eqn in Run;cbn[Ybxb evaluate_body]in Run;destruct(eval s g)as[[[test]| |]|]in Run;try discriminate Run;destruct(negb _)in Run;[apply(Arm 1)|apply(Arm 128)];exact Run.
Qed.
Lemma YcU2 {F} p q(s u t:state 64 F):
evaluate(p,s)=(None,u) ->evaluate(q,u)=(None,t) ->evaluate(Seq p q,s)=(None,t).
Proof. intros A B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,A;exact B. Qed.
Definition receipt_fields guard g yes no:=Seq(Ybxb guard)(Seq(Yau2 "p" "p")
(Seq(YLT(strlit "rlp_encode_word")[loc "p";loc "cumulative_gas"])(Seq(Yau2 "p" "p")(Ycx3 g yes no)))).
Theorem Ykyu {F}(s t:state 64 F)buf hp st pad front guard g yes no ret:
mapped s ->Yo s hp ->w2n buf<=w2n hp<=w2n Yy ->YbY s st pad front ->
Ya s(strlit "start")(buf+n2w 1)%w ->Ya s(strlit "p")(buf+n2w 10)%w ->
evaluate(receipt_fields guard g yes no,s)=(Some(panSem.Return ret),t) ->
YdP5 buf yes no ret /\
(forall a,w2n front<=w2n a ->w2n a+8<=w2n buf ->memory t a=memory s a).
Proof.
intros M H Room S St P Run;assert(Phys:w2n Yy+256<=heapEnd /\heapEnd+256<dimword 64)by(vm_compute;split;discriminate || reflexivity).
set(p:=(buf+n2w 10)%w)in *;assert(Pos:w2n p=w2n buf+10)by(unfold p;apply Yq;lia).
destruct(Ydl(Ybxb guard)_ _ _ _(fun a b w E=>YfQ(Ybxb guard)eq_refl a b _ E)Run)as(u & Status & Tail).
destruct(YaB(Yau2 "p" "p")_ _ _ _ eq_refl Tail)as(v & Advance & Tail2).
destruct(YlkB s u guard p P Status)as(L & G & W).
assert(Pu:Ya u(strlit "p")p)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact P).
assert(Wu:Ya u(strlit "w")(n2w 1))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
pose proof(YaqC "p" "p" u v p 1 Pu Wu Advance)as ->;set(p1:=(p+n2w 1)%w);set(v:=set_var(strlit "p")(ValWord p1)u)in *.
assert(V:Ya v(strlit "p")p1)by(unfold v;at_words).
assert(Pos1:w2n p1=w2n p+1)by(unfold p1;apply Yq;lia).
assert(Sv:Ya v(strlit "start")(buf+n2w 1)%w)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;exact St).
destruct(YaB(YLT(strlit "rlp_encode_word")[loc "p";loc "cumulative_gas"])_ _ _ _ eq_refl Tail2)as(x & Word & Tail3).
destruct(YaB(Yau2 "p" "p")_ _ _ _ eq_refl Tail3)as(y & Inc & Scope).
assert(Both:evaluate(YXq(loc "cumulative_gas"),v)=(None,y))by(exact(YcU2 _ _ _ _ _ Word Inc)).
assert(Mv:mapped v)by exact(YP _ _ _ _ Status M).
destruct(YbmM v y p1(loc "cumulative_gas")(proj1 Mv)V ltac:(lia)Both)as(n & Size & Py & Gy & Area).
assert(Pos2:w2n(p1+n2w n)%w=w2n p1+n)by(apply Yq;lia).
assert(Sy:Ya y(strlit "start")(buf+n2w 1)%w)by(unfold Ya;rewrite(Ybl(strlit "start")(YXq(loc "cumulative_gas"))eq_refl _ _ _ Both Logic.I);exact Sv).
assert(Gy':globals y=globals s)by exact(eq_trans Gy G).
assert(Hy:Yo y hp)by(unfold Yo;rewrite Gy';exact H).
assert(Layout:YbY y st pad front)by(unfold YbY;rewrite Gy';exact S).
destruct(Ykyg y t hp buf _ st pad front g yes no ret(YP _ _ _ _ Both Mv)Hy(proj2 Room)Layout Sy Py(proj1 Room)ltac:(lia)ltac:(lia)Scope)as[Result Frame];split;[exact Result|].
intros a High Low;rewrite(Frame a High Low).
rewrite Area by(left;lia);apply W;lia.
Qed.
End QbCA.

Module QRH.
Import QaO3.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qee Qa0 Qayh Qdl Qik Qav QcJ QfZ Qfk.
Import QMr Q2I.
Import Parameters.

Import Qagp QaKx Qaeb QaY QMr Q2I.
Import QaKa QaLF Qex.
Import QaC QaD4 QaLG QaIG Qvy.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaMO Qdf QaP Qav QaX Qak.
Import ast.
Import Qad QaWE QawG QaGs Qae Qavp Qw3 Qff QbY QaL Qa0 Qag Qpi.
Import QaYE QlM Qah Qjr.
Import QaZP Qne.
Import Qavt QaU9.
Import QaWF QaD4 Qbq0.
Import QbCA Qbe QqR.
Definition YasU:=Op asm.Add[loc "bound";Const(n2w 400)].
Definition YbhE k:=Cmp asm.NotEqual(loc k)(Const(n2w 0)).
Definition YcEv:=panLang.RStruct[YbRy;Op asm.Add[loc "w";Const(n2w 1)]].
Definition YcvL:=panLang.RStruct[loc "start";loc "w"].
Theorem YeqF {F}(s t:state 64 F)hp st pad front ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->YbY s st pad front ->
evaluate(Yh guestFn_encode_receipt,s)=(Some(panSem.Return ret),t) ->
YdP5 hp YcEv YcvL ret /\
(forall addr,w2n front<=w2n addr ->w2n addr+8<=w2n hp ->memory t addr=memory s addr).
Proof.
intros M H Fit S Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & val & mid & last & _ & Look & Bound & Alloc & ->).
rewrite(proj1 M)in Look;lazymatch type of Bound with evaluate(_,?en)=_=>pose proof(YbP 8(strlit "logs_encoded_bound")ltac:(vm_compute;reflexivity)vs pc ls sh Look en mid _(proj1 M)Bound)as Data end.
injection Data as Mem G;lazymatch type of Alloc with evaluate(_,?en)=_=>set(b:=en)in * end.
assert(Mb:mapped b)by exact(YP _ _ _ _ Bound M).
assert(Hb:Yo b hp)by(unfold Yo;change(globals b)with(globals mid);rewrite G;exact H).
assert(Size:exists w,eval b YasU=Some(ValWord w)).
{ destruct(Ya8 _ _ _ _ _ _ _ _ Alloc)as(vs' & pc' & ls' & sh' & val' & mid' & last' & A & _).
change(OPT_MMAP(eval b)[YasU]=Some vs')in A;cbn[OPT_MMAP]in A;destruct(eval b YasU)as[x|]eqn:E;[|discriminate A].
destruct(Ye8f b YasU x eq_refl E)as(w & ->);exists w;reflexivity. }
destruct Size as(size & Sz).
destruct(Yber b last(strlit "buf")YasU _(w2n size)hp ret Mb Hb Fit(w2n_lt size)ltac:(rewrite n2w_w2n;exact Sz)Alloc)as(c & fin & Mc & Lc & Mcb & Hc & Room & Top & Body & Last & _ & Gc).
assert(Buf:Ya c(strlit "buf")hp)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
assert(Layout:YbY c st pad front)by(unfold YbY in *;rewrite Gc,!FLOOKUP_UPDATE;change(globals b)with(globals mid);rewrite G;exact S).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(start & z & Read & Run1 & ->).
change(eval c(increment(strlit "buf")(n2w 1))=Some start)in Read;rewrite(Ybc _ _ _ _ Buf)in Read;injection Read as <-.
set(d:=set_var(strlit "start")(ValWord(hp+n2w 1)%w)c)in *.
assert(St:Ya d(strlit "start")(hp+n2w 1)%w)by(unfold d;at_words).
destruct(returned_decl _ _ _ _ _ _ _ Run1)as(p & z1 & Read & Run2 & ->).
change(eval d(increment(strlit "start")(n2w 9))=Some p)in Read;rewrite(Ybc _ _ _ _ St),<-WORD_ADD_ASSOC,word_add_n2w in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ Run2)as(w & z2 & _ & Fields & ->).
lazymatch type of Fields with evaluate(_,?en)=_=>set(head:=en)in * end.
assert(A:Ya head(strlit "start")(hp+n2w 1)%w)by(unfold head,d;at_words).
assert(P:Ya head(strlit "p")(hp+n2w 10)%w)by(unfold head;at_words).
change(evaluate(receipt_fields(YbhE "succeeded")(YbhE "tx_type")YcEv YcvL,head)=(Some(panSem.Return ret),z2))in Fields.
destruct(Ykyu head z2 hp _ st pad front _ _ _ _ ret Mc Hc ltac:(lia)Layout A P Fields)as[Result Frame].
split;[exact Result|].
intros addr High Low;change(memory last addr=memory s addr);rewrite Last;change(memory z2 addr=memory s addr).
rewrite(Frame addr High Low).
change(memory c addr=memory s addr);rewrite Mcb;exact(f_equal(fun m=>m addr)Mem).
Qed.
Theorem Ybq2 {F}(s t:state 64 F)hp st pad front ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->YbY s st pad front ->
evaluate(Yh guestFn_encode_receipt,s)=(Some(panSem.Return ret),t) ->
forall addr,w2n front<=w2n addr ->w2n addr+8<=w2n hp ->memory t addr=memory s addr.
Proof.
intros M H Fit S Run;exact(proj2(YeqF s t hp st pad front ret M H Fit S Run)).
Qed.
End QRH.

Module QaCf.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Q4I Qg7 QfO Qcg QeZ.
Import QY QMl QdC Qana QaP QlA QjZ Qjm.
Import alignment.
Import QAc Qa8 Qfs QaM Qci Qbu Qbe Qag Qbv Qyb Qd1 Qao Qbr Qbw QbU.
Import QjH Qbt Qam QeM QiH.
Import QxU Qde Qdv Qab.
Import QJa QrA.
Import QgF Qbk Qba Qez QaU Qby Qdl Qbc Qaf.
Import Qax QcG Qct Qpw Qcu QpR QcA QbO Qd8 QcI ProtectedGlobal QaN Qdg Qlb QfC QarF.
Import QCv QRH QMN Qjr Qah QbY Qan QPQ Qiw QaL.
Definition Ybjn(p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "logs_encoded_bound")|_=>false end.
Example receipt_encoder_observed:forallb(YaE Ybjn Qct.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst.
End QaCf.

Module Q0y.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Q4I Qg7 QfO Qcg QeZ.
Import QY QMl QdC Qana QaP QlA QjZ Qjm.
Import alignment.
Import QAc Qa8 Qfs QaM Qci Qbu Qbe Qag Qbv Qyb Qd1 Qao Qbr Qbw QbU.
Import Qbt Qam QeM QiH.
Import QarF QxU Qde Qdv Qab.
Import QJa QrA.
Import QgF Qbk Qba Qez QaU Qby Qah Qdl Qbc Qaf.
Import Qaa Qch Qiw QjH QaL Qax.
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Definition Yb4R(p:prog 64):=match p with
|Seq(Call _ f _)(DecCall _ _ g[panLang.Load One(Op asm.Add[Var Global k;Const n]);_]_) =>
bool_decide(f=strlit "htab_set") &&bool_decide(g=strlit "htab_get") &&bool_decide(k=strlit "ts") &&bool_decide(n=n2w 16)
|_=>false end.
Definition YeMQ f:=bool_decide(f=strlit "get_account_optional").
Example optional_query_origin:
forallb(YqF Yb4R YeMQ)(functions guestAst)=true /\
forallb(YaE(YhI Yb4R(fun _=>false))(fun _=>true))(functions guestAst)=true /\
Yb4R query=true /\excludes_site(YhI Yb4R(fun _=>false))(fun _=>true)YbZ=true /\
Yb4R YbZ=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YgOC {F}(start caller en:state 64 F):
code start=Yi ->reached QG.entry_call start Yex caller ->
reached YbZ caller query en ->reached QG.entry_call start query en.
Proof.
intros C Root At;destruct optional_query_origin as(Decl & Parents & Mark & Good & Off).
pose proof(YN _ _ C _ _ Root)as Cc.
destruct(Ygb Yb4R(fun _=>false)YeMQ Decl Parents YbZ caller en query Cc Good Off At Mark)
as(p & u & Visit & _ & [Bad|(f & args & ls & rt & _ & Here & Enter & ->)]);[discriminate Bad|].
exact(Yn _ _ _ _ _ _ Root(Y4Z YH8 Yex caller p u f args query ls rt Visit Here Enter)).
Qed.
End Q0y.

Module QaxO.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf Qao QhG Qba Qqj Qax Qch Qss QtD QhV Qcs Qad QG QZ Qaa QQ Qdv Qbt QU Qbc QaL Qg0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qae QBn QbK QBt QvL Qai QbG Qww Qs1 QfO Qtg.
Import QCb Q0y Qxi Qawk QjH Qci Qa8 Qaw QAc Q4I QaM Qbu QcL Qab Qdg QcI Qd8 QarF QcG.
Lemma YgOt {F}(s:state 64 F)args b ls rt dst:
code s=Yi ->Ya s(strlit "a")dst ->YJ Yvd(strlit "decode_account_from_leaf")args ->
QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
Ya(set_locals ls(dec_clock s))(strlit "acct_out")dst.
Proof.
intros C A Here Enter.
cbn[YJ]in Here;destruct Here as[_ <-].
destruct Enter as(vs & Args & Lookup & Tick).
assert(Fn:FLOOKUP Yi(strlit "decode_account_from_leaf")=Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],(Yh guestFn_decode_account_from_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite C,Fn in Lookup.
cbn[decode_args extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "a")))with(FLOOKUP(locals s)(strlit "a"))in Args;rewrite A in Args.
destruct(eval s(RField 1(Var Local(strlit "leaf"))));try discriminate Args.
destruct(eval s(RField 2(Var Local(strlit "leaf"))));try discriminate Args.
injection Args as Vals.
rewrite <-Vals in Lookup.
destruct(_ && _)%bool in Lookup;[|discriminate Lookup].
change(FLOOKUP ls(strlit "acct_out")=Some(ValWord dst)).
apply(f_equal(fun opt=>match opt with Some(_, (l,_))=>FLOOKUP l(strlit "acct_out")|None=>None end))in Lookup.
symmetry;exact Lookup.
Qed.
End QaxO.

Module QcgR.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qaf QaP Qax Qbi Qbz.
Import Qbv Qd1 Qag Qao.
Section LeafPrefix.
Variables(leaf_mark:prog 64->bool)(mark:prog 64->bool)(allow:funname->bool)(leaf:prog 64->bool)(callee:funname->bool).
Fixpoint leaf_prefix_check(p:prog 64):bool:=
if excludes_site mark allow p then true else if mark p &&leaf_mark p then true else match p with
|Dec _ _ _ b=>leaf_prefix_check b
|Seq a b=>leaf_prefix_check a &&leaf_prefix_check b &&(excludes_site mark allow b ||YeM leaf callee a)
|If _ a b=>leaf_prefix_check a &&leaf_prefix_check b
|DecCall _ _ f _ b=>allow f &&callee f &&leaf_prefix_check b
|Call(Some(_,None))f _=>allow f
|_=>false end.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall s t,Yx t=Yx s ->P s ->P t.
Hypothesis leaves:forall p,leaf p=true ->YdX root start P p.
Hypothesis calls:forall p f args,callee f=true ->YJ p f args ->YcC root start P p f args.
Hypothesis closed:forallb(YaE mark allow)(functions guestAst)=true.
Hypothesis childless:forall p,leaf_mark p=true ->forall(s u:state 64 F)q,~child_run p s q u.
Theorem YjrH p:leaf_prefix_check p=true ->forall s q t,code s=Yi ->
reached root start p s ->P s ->reached p s q t ->mark q=true ->P t.
Proof.
induction p;intros Check st site fin C Root Init At Mark;cbn[leaf_prefix_check]in Check;
match type of Check with context[if ?test then _ else _]=>destruct test eqn:Safe end;
try solve[pose proof(YaT mark allow closed _ _ _ _ C Safe At);congruence];
try(match type of Check with context[if ?test then _ else _]=>destruct test eqn:Marked end;
[apply andb_true_iff in Marked as(_ & Childless);destruct(Ya5 _ _ _ _ At)as[(_ & ->)|(x & u & Edge & _)];[exact Init|exfalso;exact(childless _ Childless _ _ _ Edge)]|]);
try discriminate Check;
destruct(Ya5 _ _ _ _ At)as[(_ & ->)|(x & u & Edge & Tail)];try exact Init;
pose proof(Ye5 _ _ _ _ C Edge)as Cu;pose proof(reached_child _ _ _ _ _ _ Root Edge)as Next;
repeat rewrite andb_true_iff in Check.
- inversion Edge;subst;eapply IHp;[exact Check|exact Cu|exact Next|exact(same st(set_var m val st)eq_refl Init)|exact Tail|exact Mark].
- destruct Check as((L & R) & Prefix);inversion Edge;subst.
+ eapply IHp1;eassumption.
+ eapply IHp2;[exact R|exact Cu|exact Next| |exact Tail|exact Mark].
apply orb_true_iff in Prefix as[Bad|Good];[pose proof(YaT mark allow closed _ _ _ _ Cu Bad Tail);congruence|].
eapply(YxF root start P same leaf callee leaves calls _ Good);[eapply reached_child;[exact Root|apply seq_left_run]|exact Init|eassumption|exact Logic.I].
- destruct Check as(L & R);inversion Edge;subst;match type of Tail with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as[[dst[handler|]]|];try discriminate Check;inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(Yeh mark allow closed _ _ _ _ _ _ C E Check)as Off end.
pose proof(YaT mark allow closed _ _ _ _ Cu Off Tail);congruence.
- destruct Check as((Allowed & Paid) & Rest);inversion Edge;subst.
+ match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(Yeh mark allow closed _ _ _ _ _ _ C E Allowed)as Off end.
pose proof(YaT mark allow closed _ _ _ _ Cu Off Tail);congruence.
+ eapply IHp;[exact Rest|exact Cu|exact Next| |exact Tail|exact Mark].
lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),?z) |- _=>
lazymatch goal with |-P ?endp=>apply(same z endp eq_refl)end;eapply(calls(DecCall m(shape_of val)m0 l x)m0 l Paid(conj eq_refl eq_refl));[exact Root|exact Init|exact E|exact B|exact Logic.I]end.
Qed.
End LeafPrefix.
End QcgR.

Module Qzn.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Q4I Qg7 QfO Qcg QeZ.
Import QY QMl QdC Qana QaP QlA QjZ Qjm.
Import alignment.
Import QAc Qa8 Qfs QaM Qci Qbu Qag Qao Qbr Qbw QbU.
Import QjH Qbt Qam QeM QiH.
Import QxU Qde Qdv Qab.
Import QJa QrA.
Import QgF Qbk Qba Qez QaU Qby Qdl Qbc Qaf.
Import Qax QcG Qct Qpw Qcu QpR QcA QbO Qd8 QcI ProtectedGlobal QaN Qdg Qlb QfC QarF.
Import QCv QRH QMN Qjr Qah QbY Qan QPQ Qiw QaL.
Import QaJb QaCf QcN Qbe Qti Qabg QcgR Qbv Qd1 Qyb QaF Qak Qgk QAG.
 
Definition YamP(p:prog 64):=match p with panLang.Store _(RField i(Var Local k))=>bool_decide(k=strlit "rc") &&(N.eqb i 0 ||N.eqb i 1)|_=>false end.
Definition YeN4 f:=negb(existsb(fun n=>bool_decide(f=strlit n))
["main";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"verify_stateless_new_payload";"run_attempt";"execute_block";"process_transaction"]).
Definition counter_store(p:prog 64):=match p with
|panLang.Store(Op asm.Add[Var Global k;panLang.Const c])(Op _ _)=>bool_decide(k=strlit "bo") &&existsb(fun n=>bool_decide(c=n2w n))[0;8;16;48]
|_=>false end.
Definition YeSg p:=counter_store p ||YamP p ||arithmetic_read_only YWy p.
Definition YeSc f:=YWy f ||YQW f ||existsb(fun k=>bool_decide(f=strlit k))["create_ether";"lst_new";"encode_receipt"].
Example field_prefix_checked:
forallb(YaE YamP YeN4)(functions guestAst)=true /\
leaf_prefix_check YamP YamP YeN4 YeSg YeSc YbZ=true /\
YamP(panLang.Store(YOx false)(YTE false))=true /\
YamP(panLang.Store(YOx true)(YTE true))=true /\
keeps_key(strlit "bo")YnH YbZ=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YfIr p:counter_store p=true ->exists n o args,
p=panLang.Store(Op asm.Add[Var Global(strlit "bo");panLang.Const(n2w n)])(Op o args) /\List.In n[0;8;16;48].
Proof.
unfold counter_store;repeat match goal with |-context[match ?x with _=>_ end]=>destruct x end;try discriminate.
intro K;apply andb_true_iff in K as[Kb Kc];apply bool_decide_spec in Kb;subst.
apply existsb_exists in Kc as(n & In & Kc);apply bool_decide_spec in Kc;subst.
eexists _,_,_;split;[reflexivity|exact In].
Qed.
Example encoder_entry_marked:Ybjn(Yh guestFn_encode_receipt)=true.
Proof. vm_compute;reflexivity. Qed.
Example list_entry_marked:YdzW(Yh guestFn_lst_new)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YeqJ {G}(u:state 64 G)args ls rt err v:code u=Yi ->
QJ.entry_call u(strlit "encode_receipt")args(Yh guestFn_encode_receipt)ls rt ->
evaluate(Yh guestFn_encode_receipt,set_locals ls(dec_clock u))<>(Some(Exception(strlit "EvmErr")err),v).
Proof.
intros Cu Enter E.
destruct checked_receipt_family as(Closed & Roots).
assert(Member:Ybjo(strlit "encode_receipt")=true)by(vm_compute;reflexivity).
pose proof(Yeh _ _ Closed u _ args _ ls rt Cu Enter Member)as Good.
exact(Yciz _ _ Closed(Yh guestFn_encode_receipt,set_locals ls(dec_clock u))Cu Good err v E).
Qed.
Lemma Yes9 {G}(s u:state 64 G)a e v:code s=Yi ->reached YbZ s(panLang.Store a e)u ->
YamP(panLang.Store a e)=true ->eval u e=Some v ->exists w,v=ValWord w.
Proof.
intros C At Mark V;destruct e;try discriminate Mark;destruct e;try discriminate Mark;destruct v0;try discriminate Mark.
cbn[YamP]in Mark;apply andb_true_iff in Mark as[K I];apply bool_decide_spec in K;subst.
apply orb_true_iff in I as[I|I];apply N.eqb_eq in I;subst.
- exact(YddF s u receipt_first _ _ v C At eq_refl V).
- exact(YddF s u receipt_second _ _ v C At eq_refl V).
Qed.
Section Field.
Context {F:Type}(s:state 64 F)(bo arr out:word 64).
Definition field_word(st:state 64 F):=memory st(bo+n2w 32)%w=panSem.Word arr.
Hypothesis M:mapped s.
Hypothesis Bo:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo).
Hypothesis Old:w2n bo+88<=w2n out.
Hypothesis Fit:w2n out+96<=dimword 64.
Hypothesis Floor:YjF(Ykk(w2n out+96))s.
Hypothesis Sponge:YaxP s out.
Hypothesis Front:w2n YF<=w2n bo.
Lemma YiJz p:counter_store p=true ->YdX YbZ s field_word p.
Proof.
intros K u r v At Live W _.
destruct(YfIr p K)as(n & o0 & l0 & -> & In).
assert(Small:n<=48)by(cbn[List.In]in In;destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
assert(Diff:n<>32)by(cbn[List.In]in In;destruct In as[<-|[<-|[<-|[<-|[]]]]];discriminate).
pose proof(proj2(Yam _ _(proj1 block_output_name_checked)_ _ _ _(proj1 M) (proj2(proj2(proj2(proj2 field_prefix_checked))))At))as Name.
rewrite Bo in Name.
unfold field_word in *;rewrite <-Live.
pose proof(Ydy u(strlit "bo")bo n Name)as A;unfold Yfl in A.
set(e:=Op o0 l0:exp 64)in *.
destruct(eval u e)as[val|]eqn:V.
2:{ rewrite evaluate_eqn in W;cbn[evaluate_body]in W;rewrite A,V in W;injection W as _ <-;reflexivity. }
destruct(Yxb u _ _ _ V)as[w ->].
destruct r as[res|].
- rewrite evaluate_eqn in W;cbn[evaluate_body]in W;rewrite A,V in W;cbn[ValWord]in W.
destruct(mem_stores _ _ _ _)in W;[discriminate W|injection W as _ <-;reflexivity].
- destruct(YbE _ _ _ _ _ _ A V W)as(_ & _ & Keep);apply Keep.
intro E;apply(f_equal w2n)in E;rewrite !Yq in E by lia;lia.
Qed.

Lemma Yetc(x y:state 64 F):Yx y=Yx x ->field_word x ->field_word y.
Proof. intros Eq;unfold field_word;rewrite(f_equal fst Eq:memory y=memory x);auto. Qed.
Lemma Yhrj a:a=(bo+n2w 32)%w ->w2n a+8<=w2n out /\w2n YF<=w2n a.
Proof. intros ->;rewrite Yq by lia;lia. Qed.
Lemma YiJI p args:YJ p(strlit "lst_new")args ->YcC YbZ s field_word p(strlit "lst_new")args.
Proof.
intros Here u b ls rt r v At Live Enter E Done.
assert(Fn:FLOOKUP Yi(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new,One)))by(vm_compute;reflexivity).
pose proof(YN _ _(proj1 M)_ _ At)as Cu;pose proof Enter as(vs & A & L & _);pose proof(Yai _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
set(en:=set_locals ls(dec_clock u))in *.
assert(Re:reached YbZ s(Yh guestFn_lst_new)en).
{ eapply reached_child;[exact At|];destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];
first[eapply called_run;exact Enter|eapply bound_run;exact Enter]. }
destruct(Yo8 _ _ _ _ _ _ factory_excludes_heap_primitives(proj1 M)receipt_heap_track Floor Re list_entry_marked)as(hp & Heap & Low & Limit).
unfold field_word in *;rewrite(YavT en v hp r(bo+n2w 32)%w(path_mapped _ _ _ _ M Re)Heap Limit ltac:(pose proof(Yhrj _ eq_refl);lia)E).
exact Live.
Qed.
Lemma YiBe en:reached YbZ s(Yh guestFn_encode_receipt)en ->
FLOOKUP(globals en)(strlit "keccak_st")=FLOOKUP(globals s)(strlit "keccak_st") /\FLOOKUP(globals en)(strlit "keccak_pad")=FLOOKUP(globals s)(strlit "keccak_pad").
Proof.
intros Re;split;[destruct(fixed_receipt_sponge(strlit "keccak_st")ltac:(cbn;auto))as(_ & Q & T)|destruct(fixed_receipt_sponge(strlit "keccak_pad")ltac:(cbn;auto))as(_ & Q & T)];exact(proj2(Yam _ _ T _ s _ en(proj1 M)Q Re)).
Qed.
Lemma YaNG en:reached YbZ s(Yh guestFn_encode_receipt)en ->
YbY s Yc3 Yc2 YF ->
YbY en Yc3 Yc2 YF.
Proof.
intros Re(S & P & Rest);destruct(YiBe en Re)as(K1 & K2).
split;[rewrite K1;exact S|split;[rewrite K2;exact P|exact Rest]].
Qed.
Lemma YbGa en:reached YbZ s(Yh guestFn_encode_receipt)en ->
exists hp,Yo en hp /\w2n out+96<=w2n hp /\w2n hp<=w2n Yy.
Proof.
intros Re;destruct(Yo8 Ybjn YbZ s en(Yh guestFn_encode_receipt)_ receipt_encoder_observed(proj1 M)receipt_heap_track Floor Re encoder_entry_marked)as(hp & H & Low & Hi).
exists hp;auto.
Qed.
Lemma YiBh en v rv:reached YbZ s(Yh guestFn_encode_receipt)en ->
evaluate(Yh guestFn_encode_receipt,en)=(Some(panSem.Return rv),v) ->field_word en ->field_word v.
Proof.
intros Re E Live.
destruct(YbGa en Re)as(hp & H & Low & Hi).
pose proof(YaNG en Re(proj2 Sponge))as Actual.
destruct(Yhrj _ eq_refl)as(Top & Bottom).
assert(Room:w2n(bo+n2w 32)%w+8<=w2n hp)by lia.
pose proof(Ybq2 en v hp _ _ _ rv(path_mapped _ _ _ _ M Re)H Hi Actual E(bo+n2w 32)%w Bottom Room)as Same.
unfold field_word in *;rewrite Same;exact Live.
Qed.
Lemma YiJC p args:YJ p(strlit "encode_receipt")args ->YcC YbZ s field_word p(strlit "encode_receipt")args.
Proof.
intros Here u b ls rt r v At Live Enter E Done.
assert(Fn:FLOOKUP Yi(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(Yh guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(YN _ _(proj1 M)_ _ At)as Cu;pose proof Enter as(vs & A & L & _);pose proof(Yai _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
assert(Re:reached YbZ s(Yh guestFn_encode_receipt)(set_locals ls(dec_clock u))).
{ eapply reached_child;[exact At|];destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];
first[eapply called_run;exact Enter|eapply bound_run;exact Enter]. }
destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
- exact(YiBh _ v rv Re E Live).
- change(tag=strlit "EvmErr")in Done;subst tag.
exfalso;exact(YeqJ u args ls rt err v Cu Enter E).
Qed.
Lemma YiJA p f args:YQW f=true ->YcC YbZ s field_word p f args.
Proof.
intros Div;unfold YQW in Div;apply bool_decide_spec in Div;subst f.
intros u b ls rt r v At Live Enter E Good;pose proof(YN _ _(proj1 M)_ _ At)as Cu.
pose proof(Yeh YaCt YVQ division_has_no_guest_stores u _ _ _ _ _ Cu Enter eq_refl)as Ex.
set(entry:=set_locals ls(dec_clock u))in *.
unfold field_word in *;rewrite <-Live.
refine(YgH b entry _ Cu _(b,entry)(reached_root _ _)(checked_callee u _ _ _ _ _ Cu Enter)r v E).
split;intros;exfalso;match goal with H:reached b entry ?q ?st |- _=>pose proof(YaT _ _ division_has_no_guest_stores b entry q st Cu Ex H)as Bad;discriminate Bad end.
Qed.
Theorem YiJW:
(forall p args,YJ p(strlit "create_ether")args ->YcC YbZ s field_word p(strlit "create_ether")args) ->
(forall p,YamP p=true ->YdX YbZ s field_word p) ->
forall high u,reached YbZ s(panLang.Store(YOx high)(YTE high))u ->field_word s ->field_word u.
Proof.
intros Create Fields high u At Init.
destruct field_prefix_checked as(Closed & Check & Low & High & _).
refine(YjrH YamP YamP YeN4 YeSg YeSc YbZ s field_word Yetc _ _ Closed _ YbZ Check s _ u(proj1 M) (reached_root _ _)Init At _).
- intros p Leaf;unfold YeSg in Leaf;destruct(counter_store p)eqn:K;[exact(YiJz p K)|].
destruct(YamP p)eqn:Fm;[exact(Fields p Fm)|];change(false||false||arithmetic_read_only YWy p=true)in Leaf;cbn[orb]in Leaf.
intros w r v Aw Live Ev _.
pose proof(Ydf _ Y8M p Leaf w v r(YN _ _(proj1 M)_ _ Aw)Ev)as Data.
exact(Yetc w v Data Live).
- intros p f args Allow Here;unfold YeSc in Allow.
destruct(YWy f)eqn:R.
{ intros w b ls rt r v Aw Live(vs & A & L & Tick)Ev Good.
pose proof(YN _ _(proj1 M)_ _ Aw)as Cw;rewrite Cw in L.
pose proof(Y8M f R vs b ls rt L(set_locals ls(dec_clock w))v r Cw Ev)as Data.
exact(Yetc _ v Data Live). }
destruct(YQW f)eqn:Dv;[exact(YiJA p f args Dv)|].
change(false||(false||existsb(fun k=>bool_decide(f=strlit k))["create_ether";"lst_new";"encode_receipt"])=true)in Allow;cbn[orb]in Allow;apply existsb_exists in Allow as(k & In & Ek);apply bool_decide_spec in Ek;subst f.
cbn[List.In]in In;destruct In as[<-|[<-|[<-|[]]]].
+ exact(Create p args Here).
+ exact(YiJI p args Here).
+ exact(YiJC p args Here).
- intros p Mark0 st w q Edge.
destruct p;try discriminate Mark0;inversion Edge.
- destruct high;assumption.
Qed.

Definition Yes2:=forall a e w dst,reached YbZ s(panLang.Store a e)w ->YamP(panLang.Store a e)=true ->
field_word w ->eval w a=Some(ValWord dst) ->dst<>(bo+n2w 32)%w.
Lemma YiJR:Yes2 ->forall p,YamP p=true ->YdX YbZ s field_word p.
Proof.
intros Dest p Mark w r v At Live E _.
destruct p;try discriminate Mark.
unfold field_word in *;rewrite <-Live.
destruct(eval w e)as[[[dst]| | ]|]eqn:A;try solve[rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A in E;injection E as _ <-;reflexivity].
destruct(eval w e0)as[val|]eqn:V;[|rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E;injection E as _ <-;reflexivity].
destruct(Yes9 s w e e0 val(proj1 M)At Mark V)as[x ->].
destruct r as[res|].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E;cbn[ValWord]in E.
destruct(mem_stores _ _ _ _)in E;[discriminate E|injection E as _ <-;reflexivity].
- destruct(YbE _ _ _ _ _ _ A V E)as(_ & _ & Keep);apply Keep.
intro Eq;apply(Dest e e0 w dst At Mark Live A);symmetry;exact Eq.
Qed.
Theorem Yetd:
(forall p args,YJ p(strlit "create_ether")args ->YcC YbZ s field_word p(strlit "create_ether")args) ->
Yes2 ->
forall high u,reached YbZ s(panLang.Store(YOx high)(YTE high))u ->field_word s ->field_word u.
Proof. intros Create Dest;exact(YiJW Create(YiJR Dest)). Qed.
End Field.
End Qzn.

Module Qbv7.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.
Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Q4I Qg7 QfO Qcg QeZ.
Import QY QMl QdC Qana QaP QlA QjZ Qjm.
Import alignment.
Import Qfs Qbe Qag Qbv Qyb Qd1 Qbr Qbw QbU.
Import Qti QfC Qlb QaS Qg7.
Import QcR.
Import QOi Qkr.
Import QbbZ QbD.
Import QPw QOq QaJb QJa QcJ Qak QSo.
Import QAG QOl.
Import Qabg QPQ QaV.
Import QbmY QaS1 Qiw QbCz Qayk Qby.
Import QaCf.
Import QT QN QJ Qaf Qao QhG Qba Qqj Qax Qch Qss QtD QhV Qcs Qad QG QZ Qaa QQ Qdv QU Qbc QaL Qg0.
Import QBn QbK QBt QvL Qai QbG Qww QfO Qtg.
Import QCb Qxi Qa8 Qaw Q4I QaM Qbu QcL Qab Qd8 QarF QcG.
Import QajP QaxO QCv Qaq7 Q0y QbtJ Qawk QanT Qei Qae Qs1 Qci QbB QxU.
Import QBK QMN QAc Qbt QjH QiO Qah ProtectedGlobal QcI Qct Qdg QeM Qam.
Import words alignment.
Import QT QN QJ Qax Qch Qxk QtD Qae Qtg QCi QA8 Qa0 Qw3 Qee Qff QbY Qan Qad QG QZ QhG Qaa QQ QU QaL Qg0 QbB.
Import QBp Qawk Qjr Qdg QcI Qct.
Import QAc Qa8 Qfs QaM Qci Qbu Qbe Qag Qbv Qyb Qd1 Qao Qbr Qbw QbU.
Import QjH Qbt Qam QeM QiH.
Import QarF QxU Qde Qdv Qab.
Import QJa QrA.
Import QgF Qbk Qba Qez QaU Qby Qah Qdl Qbc Qaf.
Import alist.
Import option.

Import QaB QT Q8d QaHS QaL QQ Qab Qaf QJ Qac Qe4 Qbs QN Qad Qam Qae.
Import Qaq7 QCv QaxO Qayk QaS1.
Import Qzn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
 
Definition YeuX(frame:heap_assertion)(lo hi:N):=forall a,cells frame a ->lo<=w2n a /\w2n a+8<=hi.










 


 
End Qbv7.

Module Qsf.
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
Import QT QN Qad Qae QbY QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaJE Qa2 Qa0.
Import list.
Import QaUm QJ Qah Qjr Qax Qlb Qct Qcu Qpw QcA QaS QbO Qdw Qao Qam ProtectedGlobal QbU QaM Qav.
Import extra.
Import Parameters.
Import QiO Qjv Ql9 Qs0 QG Qa0 QkY Qam.
Import Qdj Qcs Qde Qbt Qaf.
Import QhV Qez Qba Qbk QaU Qqz QcG Qby QgF Qdg QcI QcL Qai QjZ Qjm Qd8 Qan Qaw QbR Qas7 Qae QQ Qa8 QaW Qab Qbz QaN Qbi QbP Qaa.
Local Opaque guestAst.
 
Theorem YTw {F} mark site(start en:state 64 F)lower :
(forallb(cut_entry Yid mark Yvo)(functions guestAst)=true /\
Ye0 Yid mark Yvo QG.entry_call=true /\
Ye0 Yid mark Yvo site=false /\
forallb(YaE mark Qct.writer_family)(functions guestAst)=true /\
excludes_site mark Qct.writer_family YtI=true /\
forallb(YaE mark YMV)(functions guestAst)=true /\excludes_site mark YMV YpV=true /\
mark Yaq=false /\mark(Seq YpV YrY)=false /\mark site=true) ->
mapped start -> base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
reached QG.entry_call start site en -> lower<=clock en ->
exists bo initial,FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) /\
reached QG.entry_call start Yaq initial /\Yo initial bo /\reached Yaq initial site en.
Proof.
intros(Closed & Root & Bad & Writers & Xa & T & Ex & NoInit & NoClear & Mark)M Base Prior Saved Visit Time.
destruct block_output_dominates_messages as(_ & _ & _ & Only & _ & Checked & _).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Root Bad Visit)as(q & s & K & At & Path).
pose proof(Yc9 _ _ _ _ _(proj1 M)At K)as Member.
rewrite Only in Member;destruct Member as[<-|[]].
assert(Ms:mapped s)by(exact(path_mapped _ _ _ _ M At)).
assert(A:Y7 s).
{ eapply(YkX Yid start s Yaq lower);try eassumption;try reflexivity;
try solve[intros;reflexivity|vm_compute;reflexivity|pose proof(YaH _ _ _ _ Path);lia]. }
destruct A as(bo & fp & sp & Ps & Os).
exists bo,s;split;[|exact(conj At(conj(proj1 Ps)Path))].
destruct block_output_name_checked as(Gtable & Gtail & _).
change(reached(Seq YtI(Seq YpV YrY))s site en)in Path.
change(mark(Seq YtI(Seq YpV YrY))=false)in NoInit.
destruct(Ya5 _ _ _ _ Path)as[(E & _)|(p & a & Edge & R)];[subst site;congruence|];inversion Edge;subst.
{ pose proof(YaT _ _ Writers _ _ _ _(proj1 Ms)Xa R)as X;congruence. }
destruct(Ya5 _ _ _ _ R)as[(E & _)|(p & t & Edge2 & Tail)];[subst site;congruence|];inversion Edge2;subst.
{ pose proof(YaT _ _ T _ _ _ _(Ye5 _ _ _ _(proj1 Ms)Edge)Ex Tail)as X;congruence. }
match goal with Run:evaluate(YtI,_)=(None,_) |- _ =>
destruct(allocated_block_frontier _ _ _ _ _ Ms Ps Os Run)as(B & Pa & Oa & Space)end.
match goal with Run:evaluate(YpV,_)=(None,_) |- _ =>
pose proof(Ybpg _ _ bo(Ye5 _ _ _ _(proj1 Ms)Edge)B
(proj1(proj2(proj2(proj2(proj2(proj2 Os))))))ltac:(pose proof(w2n_lt(Yaa bo(n2w 88)));lia)Run)as G end.
pose proof(Ye5 _ _ _ _(Ye5 _ _ _ _(proj1 Ms)Edge)Edge2)as Ct.
rewrite(proj2(Yam _ _ Gtable _ _ _ _ Ct Gtail Tail)),G;exact B.
Qed.
End Qsf.

Module QaUu.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Q4I Qg7 QfO Qcg QeZ.
Import QY QMl QdC Qana QaP QlA QjZ Qjm.
Import alignment.
Import QAc Qa8 Qfs QaM Qci Qbu Qbe Qag Qbv Qyb Qd1 Qao Qbr Qbw QbU.
Import QjH Qbt Qam QeM QiH.
Import QarF QxU Qde Qdv Qab.
Import QJa QrA.
Import QgF Qbk Qba Qez QaU Qby Qah Qdl Qbc Qaf.
Import Qayk Qdg QcI QaD QeH.
Definition receipt_journal {F}(s:state 64 F)(out:word 64):=exists log,
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) /\w2n log+YH<=w2n out.
End QaUu.

Module QbJj.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.
Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Q4I Qg7 QfO Qcg QeZ.
Import QY QMl QdC Qana QaP QlA QjZ Qjm.
Import alignment.
Import Qfs Qbe Qag Qbv Qyb Qd1 Qbr Qbw QbU.
Import Qti QfC Qlb QaS Qg7.
Import QcR.
Import QOi Qkr.
Import QbbZ QbD.
Import QPw QOq QaJb QJa QcJ Qak QSo.
Import QAG QOl.
Import Qabg QPQ QaV.
Import QbmY QaS1 Qiw QbCz Qayk Qby.
Import QaCf.
Import QT QN QJ Qaf Qao QhG Qba Qqj Qax Qch Qss QtD QhV Qcs Qad QG QZ Qaa QQ Qdv QU Qbc QaL Qg0.
Import QBn QbK QBt QvL Qai QbG Qww QfO Qtg.
Import QCb Qxi Qa8 Qaw Q4I QaM Qbu QcL Qab Qd8 QarF QcG.
Import QajP QaxO QCv Qaq7 Q0y QbtJ Qawk QanT Qei Qae Qs1 Qci QbB QxU.
Import QBK QMN QAc Qbt QjH QiO Qah ProtectedGlobal QcI Qct Qdg QeM Qam.
Import words alignment.
Import QT QN QJ Qax Qch Qxk QtD Qae Qtg QCi QA8 Qa0 Qw3 Qee Qff QbY Qan Qad QG QZ QhG Qaa QQ QU QaL Qg0 QbB.
Import QBp Qawk Qjr Qdg QcI Qct.
Import QAc Qa8 Qfs QaM Qci Qbu Qbe Qag Qbv Qyb Qd1 Qao Qbr Qbw QbU.
Import QjH Qbt Qam QeM QiH.
Import QarF QxU Qde Qdv Qab.
Import QJa QrA.
Import QgF Qbk Qba Qez QaU Qby Qah Qdl Qbc Qaf.
Import alist.
Import option.

Import QaB QT Q8d QaHS QaL QQ Qab Qaf QJ Qac Qe4 Qbs QN Qad Qam Qae.
Import Qaq7 QCv QaxO Qayk QaS1.
Import Qzn Qbv7 QCG QhV Qba QgF QbR Qde QJa Qaa Qah.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst Ybe.
 
Import Qsf QeH QaUu.
Import SourceSemantics.
Import QcF Qmv Qym Qba Qbk.
Theorem YdAV input ctxt s0 k s bo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start Yaq s ->Yo s bo ->
exists bs,w2n bs+80<=w2n bo /\forall p u,reached Yaq s p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs).
Proof.
intros D start M At H;destruct output_init_after_tail as(Closed & Good & Bad).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Good Bad At)as(q & st & K & Reach & Sub).
pose proof(Yc9 Yd6 _ _ _ _(proj1 M)Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(YN _ _(proj1 M)_ _ Reach)as C.
destruct(YaBQ input ctxt s0 k st D Reach)as(hp & Heap & Hi & bs & tab & Bs & Slot & Low & Gap & End & Rep).
assert(Floor:YjF(Ykk(w2n bs+80))st)by(exists hp;split;[exact Heap|lia]).
destruct(Yo8 Yid Yec st s Yaq(w2n bs+80)
output_init_observer C(proj1(proj2 initialized_tail_checked))Floor Sub eq_refl)as(old & Ptr & Bound & _).
unfold Yo in H;rewrite H in Ptr;injection Ptr as <-.
exists bs;split;[exact Bound|intros p u Path].
exact(eq_trans(proj2(Yam _ _(proj1 Qmv.block_pointer_after_init)_ _ _ _ C
(proj2 Qmv.block_pointer_after_init) (Yn _ _ _ _ _ _ Sub Path)))Bs).
Qed.
End QbJj.

Module QRo.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.
Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Q4I Qg7 QfO Qcg QeZ.
Import QY QMl QdC Qana QaP QlA QjZ Qjm.
Import alignment.
Import Qfs Qbe Qag Qbv Qyb Qd1 Qbr Qbw QbU.
Import Qti QfC Qlb QaS Qg7.
Import QcR.
Import QOi Qkr.
Import QbbZ QbD.
Import QPw QOq QaJb QJa QcJ Qak QSo.
Import QAG QOl.
Import Qabg QPQ QaV.
Import QbmY QaS1 Qiw QbCz Qayk Qby.
Import QaCf.
Import QT QN QJ Qaf Qao QhG Qba Qqj Qax Qch Qss QtD QhV Qcs Qad QG QZ Qaa QQ Qdv QU Qbc QaL Qg0.
Import QBn QbK QBt QvL Qai QbG Qww QfO Qtg.
Import QCb Qxi Qa8 Qaw Q4I QaM Qbu QcL Qab Qd8 QarF QcG.
Import QajP QaxO QCv Qaq7 Q0y QbtJ Qawk QanT Qei Qae Qs1 Qci QbB QxU.
Import QBK QMN QAc Qbt QjH QiO Qah ProtectedGlobal QcI Qct Qdg QeM Qam.
Import words alignment.
Import QT QN QJ Qax Qch Qxk QtD Qae Qtg QCi QA8 Qa0 Qw3 Qee Qff QbY Qan Qad QG QZ QhG Qaa QQ QU QaL Qg0 QbB.
Import QBp Qawk Qjr Qdg QcI Qct.
Import QAc Qa8 Qfs QaM Qci Qbu Qbe Qag Qbv Qyb Qd1 Qao Qbr Qbw QbU.
Import QjH Qbt Qam QeM QiH.
Import QarF QxU Qde Qdv Qab.
Import QJa QrA.
Import QgF Qbk Qba Qez QaU Qby Qah Qdl Qbc Qaf.
Import alist.
Import option.

Import QaB QT Q8d QaHS QaL QQ Qab Qaf QJ Qac Qe4 Qbs QN Qad Qam Qae.
Import Qaq7 QCv QaxO Qayk QaS1.
Import Qzn Qbv7 QCG QhV Qba QgF QbR Qde QJa Qaa Qah.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst Ybe.
 
Import Qsf QeH QaUu.
Import SourceSemantics.
Import QcF Qmv Qym Qba Qbk.
Import QbJj QHc QN8.
Theorem YgaY input ctxt s0 k s bo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start Yaq s ->Yo s bo ->Y0q start bo.
Proof.
intros D start M At H;destruct output_init_after_tail as(Closed & Good & Bad).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Good Bad At)as(q & st & K & Reach & Sub).
pose proof(Yc9 Yd6 _ _ _ _(proj1 M)Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YcI9 input ctxt s0 k st Yaq s D Reach Sub)as(key & bs & Key & B & Low).
destruct(YdAV input ctxt s0 k s bo D M At H)as(bs' & Fit & Glob).
rewrite(Glob _ _(reached_root _ _))in B;injection B as <-.
intros other G;fold start in Key;rewrite Key in G;injection G as <-;lia.
Qed.
End QRo.

Module QRC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QA4 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Example receipt_tail_slots:
forallb(fun k=>keeps_local k YiN &&nobind k YiN)
[strlit "txs";strlit "rcs";strlit "ntx"]=true.
Proof. vm_compute;reflexivity. Qed.

Import QbR8.
Theorem Yksm input ctxt s0 k en site caller args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->
(forall u w,reached QG.entry_call start Yth u ->Ya u(strlit "ntx")w ->exists n,n<=2^32 /\n2w n=w) ->
reached QG.entry_call start(Yh guestFn_execute_block)en ->
lreach(Yh guestFn_execute_block)en site caller ->YJ site(strlit "build_mpt_indexed")args ->
exists source rows tx rc n top,
reached QG.entry_call start Yth source /\reached QG.entry_call start YiN rows /\lreach YiN rows site caller /\
Ya caller(strlit "txs")tx /\Ya caller(strlit "rcs")rc /\Ya caller(strlit "ntx")(n2w n) /\
Y0q start tx /\Y0q start rc /\n<=2^32 /\w2n tx+16*n+16<=w2n rc /\w2n rc+16*n+16<=w2n top /\w2n top<=w2n Yy /\Yo rows top.
Proof.
intros D start Sites Counts En Path Here.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yad _ _ _ D)as B.
destruct(YgE8 _ _ _ _ en caller _ _ receipt_binding_before_builders Path Here)as(u & At & To).
pose proof(Yn _ _ _ _ _ _ En At)as Pub.
destruct(Yc3K start u M B Sites Pub)
as(bo & tx & w & rc & (init & Begin & BoHeap) & Tx & N & Bo & Dom & Slot & Gap & Fit & Hp & Cap).
pose proof(YgaY input ctxt s0 k init bo D M Begin BoHeap)as Scratch.
destruct(Counts u w Pub N)as(n & Bound & <-).
destruct(Ynb _ _ _ _ _ _ _ _ To)as[(-> & _)|(body & ls & rt & val & z & Enter & Run & Sh & Rest)];
[destruct Here as[Bad _];discriminate Bad|].
pose proof Enter as(vs & Args & Look & Tick).
assert(Ret:rt=One)by exact(proj2(proj2(YbJX u _ _ _ _ _ _ _ _(YN _ _(proj1 M)_ _ Pub)Yet Look))).
assert(Edge:reached QG.entry_call start YiN(set_var(strlit "rcs")val(set_locals(locals u)z)))by(eapply reached_child;[exact Pub|eapply continuation_run;[exact Enter|exact Run|exact Sh|rewrite Ret;exact Sh]]).
destruct(YaUe u vs Args)as(arg & A & ->).
unfold Ya in A;rewrite N in A;injection A as <-.
destruct(YpR u _ _ _ _ _ _ _ _ _(YN _ _(proj1 M)_ _ Pub)
Yet Enter Args)as(-> & ->).
lazymatch type of Run with evaluate(_,?st)=_=>destruct(YdK st z(YFE(n2w n))val
(YN _ _(proj1 M)_ _ Pub)eq_refl Run)as(ptr & P0 & Space & Limit & -> & Mem & G)end.
change(Yo u ptr)in P0;unfold Yo in Hp,P0;rewrite Hp in P0;injection P0 as <-.
specialize(Space Cap).
assert(Bytes:w2n(YFE(n2w n))=16*n+16).
{ unfold YFE,word_mul,word_add;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616;
change(n<=4294967296)in Bound;rewrite !N.mod_small by lia;lia. }
lazymatch type of Rest with lreach _ ?st _ _=>set(rows:=st)in * end.
assert(Local:forall key,In key[strlit "txs";strlit "rcs";strlit "ntx"] ->FLOOKUP(locals caller)key=FLOOKUP(locals rows)key).
{ intros key In;apply(YiQ key YiN rows site caller);[|exact Rest].
exact(proj1(forallb_forall _ _)receipt_tail_slots key In). }
exists u,rows,tx,rc,n,(Yaa rc(YFE(n2w n)));split;[exact Pub|split;[exact Edge|split;[exact Rest|]]].
unfold Ya;rewrite !Local by(cbv;tauto);unfold rows;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
split;[exact Tx|split;[reflexivity|split;[exact N|]]];rewrite Bytes in Fit,Space.
split;[intros key K;specialize(Scratch key K);lia|split;[intros key K;specialize(Scratch key K);lia|]].
split;[exact Bound|split;[lia|split;[lia|split;[exact Limit|]]]].
unfold Yo;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
End QRC.

Module Qbv8.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qa36 QRC QN8 Ql7 Qao QJ Qaf Qa3 QG Qaj QQ QcB QdC Qai QU Qau Qak Qad QT QN Qav QY Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Theorem YgaE input ctxt s0 k en site caller args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->reached QG.entry_call start(Yh guestFn_execute_block)en ->
lreach(Yh guestFn_execute_block)en site caller ->YJ site(strlit "build_mpt_indexed")args ->
exists source rows tx rc n top,
reached QG.entry_call start Yth source /\reached QG.entry_call start YiN rows /\lreach YiN rows site caller /\
Ya caller(strlit "txs")tx /\Ya caller(strlit "rcs")rc /\Ya caller(strlit "ntx")(n2w n) /\
Y0q start tx /\Y0q start rc /\n<=2^32 /\w2n tx+16*n+16<=w2n rc /\
w2n rc+16*n+16<=w2n top /\w2n top<=w2n Yy /\Yo rows top.
Proof.
intros D start Sites En Path Here.
refine(Yksm input ctxt s0 k en site caller args D Sites _ En Path Here).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YhG start M(Yad _ _ _ D)(YhK _(proj1 M)Sites))as[Pr Sv].
intros u w Pub N;destruct(Yhh6 start u w M Pub N)as(s & si & AtS & Late & Si & Transfer).
destruct(Ygbg input ctxt s0 k 0 D Pr Sv s si AtS(N.le_0_l _)Si)
as(hp & fp & sp & pl & P & O & SiFit & Obj & PlFit & n & Bound & Word).
pose proof(Transfer _ _ _ _ P O SiFit Obj PlFit)as Stored;unfold Yj in Stored;rewrite Word in Stored;injection Stored as <-.
exists n;auto.
Qed.
Theorem YgaF input ctxt s0 k en site caller args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->reached QG.entry_call start(Yh guestFn_execute_block)en ->
lreach(Yh guestFn_execute_block)en site caller ->YJ site(strlit "build_mpt_indexed")args ->
exists source rows tx rc n top,
reached QG.entry_call start Yth source /\lreach YiN rows site caller /\
Ya caller(strlit "txs")tx /\Ya caller(strlit "rcs")rc /\Ya caller(strlit "ntx")(n2w n) /\
Y0q start tx /\Y0q start rc /\n<=2^32 /\w2n tx+16*n+16<=w2n rc /\
w2n rc+16*n+16<=w2n top /\w2n top<=w2n Yy /\Yo rows top.
Proof.
intros D start Sites En Path Here.
destruct(YgaE input ctxt s0 k en site caller args D Sites En Path Here)
as(u & rows & tx & rc & n & top & Pub & _ & Rest & All).
exists u,rows,tx,rc,n,top;exact(conj Pub(conj Rest All)).
Qed.
End Qbv8.

Module QQh.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG Qax Qba QbJ QaU.
Import words.
Import QcG Qd8 Qct.
Import Qbt QbR Qbk QaU.
Import QgF QcL Qai QjZ Qjm Qas7 Qaw Qae QQ Qdg QcI Qa8 Qax Qao QaW Qab Qbz QaN Qbi Qiq Qf9 QwR QfB Qat QU Qad.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Definition YbbM(receipt:bool):=if receipt then strlit "rls" else strlit "logs".
Definition Ya2s:list(exp 64):=[Const(n2w 8);Const(n2w 16)].
Definition YaFO receipt(p:prog 64):=match p with
|DecCall k One f[Const w;Const n]_=>bool_decide(k=YbbM receipt) &&
bool_decide(f=strlit "lst_new") && bool_decide(w=n2w 8) &&bool_decide(n=n2w 16)
|_=>false end.
Definition YjuF(p:prog 64):=match p with DecCall _ _ _ _ q=>YBT q|_=>false end.
Definition Ydy8:=fun f=>existsb(fun k=>bool_decide(f=k))(map strlit["lst_new";"alloc";"trap_with"]).
Example block_list_cuts:forall receipt,
forallb(cut_entry(YaFO receipt)Y52 Yvo)(functions guestAst)=true /\
Ye0(YaFO receipt)Y52 Yvo QG.entry_call=true /\
Ye0(YaFO receipt)Y52 Yvo Ybe=false /\
forallb YjuF(YeS(YaFO receipt)QG.entry_call)=true /\
forallb(YaE Y52 Ydy8)(functions guestAst)=true /\
forallb(YaE(YaFO receipt)YlE)(functions guestAst)=true /\
forallb(YaE(YaFO receipt)Yjl)(functions guestAst)=true.
Proof. destruct receipt;vm_compute;repeat split;reflexivity. Qed.
Lemma YhLE receipt p:YaFO receipt p=true ->exists tail,
p=DecCall(YbbM receipt)One(strlit "lst_new")Ya2s tail.
Proof. destruct p;try discriminate;unfold YaFO;repeat match goal with
|-context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro B;repeat rewrite andb_true_iff in B;destruct B as(((K & N) & W) & Cap).
apply bool_decide_spec in K,N,W,Cap;subst;eauto.
Qed.
Definition YbsU {F}(s:state 64 F):=set_locals
((FEMPTY |+ (strlit "esz",ValWord(n2w 8))) |+ (strlit "cap",ValWord(n2w 16)))(dec_clock s).
Lemma YedB {F}(s:state 64 F)b ls rt:
code s=Yi ->QJ.entry_call s(strlit "lst_new")Ya2s b ls rt ->
b=Yh guestFn_lst_new /\set_locals ls(dec_clock s)=YbsU s.
Proof.
intros C(vs & A & L & _);injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-;split;reflexivity|discriminate L].
Qed.

Local Opaque guestAst Yi YeS Ybe.
Theorem Yjbf {F} receipt(start en:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Ybe en ->lower<=clock en ->
exists tail s ret l data hp,
reached QG.entry_call start(DecCall(YbbM receipt)One(strlit "lst_new")Ya2s tail)s /\
evaluate(Yh guestFn_lst_new,YbsU s)=(Some(panSem.Return(ValWord l)),ret) /\
Yo s l /\
reached QG.entry_call start tail(set_var(YbbM receipt)(ValWord l)(set_locals(locals s)ret)) /\
YfF ret l data 0 16 /\ w2n l+24<=w2n data /\w2n data+128<=w2n hp<=w2n Yy /\Yo en hp /\
reached tail(set_var(YbbM receipt)(ValWord l)(set_locals(locals s)ret))Ybe en.
Proof.
intros M Base Prior Saved Visit Time.
destruct(block_list_cuts receipt)as(Closed & Root & Bad & Tails & Ex & NoArena & NoInit).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Root Bad Visit)as(cmd & s & Mark & Seen & Path).
pose proof(Yc9 _ _ _ _ _(proj1 M)Seen Mark)as Member.
apply forallb_forall with(x:=cmd)in Tails;[|exact Member].
destruct(YhLE _ _ Mark)as(tail & ->).
pose proof(YN _ _(proj1 M)_ _ Seen)as C.
assert(A:Y7 s).
{ eapply(YkX(YaFO receipt)start s _ lower);try eassumption;try reflexivity;
try solve[intros;reflexivity|destruct receipt;vm_compute;reflexivity|pose proof(YaH _ _ _ _ Path);lia]. }
destruct A as(l & fp & sp & Ptr & Ord).
destruct(Ya5 _ _ _ _ Path)as[(E & _)|(q & caller & Edge & Rest)];[discriminate E|];inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _ |- _ =>
pose proof(Yeh _ _ Ex _ _ _ _ _ _ C H(eq_refl:Ydy8(strlit "lst_new")=true))as No end.
pose proof(YaT _ _ Ex _ _ _ _(Ye5 _ _ _ _ C Edge)No Rest)as X;
destruct block_output_dominates_messages as(_ & _ & _ & _ & _ & _ & Yes);congruence.
- match goal with H:QJ.entry_call _ _ _ _ _ _ |- _ =>
destruct(YedB _ _ _ _ C H)as(Body & State);subst;rewrite State in * end.
match goal with Run:evaluate(Yh guestFn_lst_new,YbsU s)=(Some(panSem.Return ?rv),?ret) |- _ =>
destruct(YaV0(YbsU s)ret l rv C(proj1 Ptr)(proj1(proj2 Ord))Run)
as(esz & cap & Esz & Cap & Next & Room & -> & Header & Words);
change(Some(ValWord(n2w 8:word 64))=Some(ValWord esz))in Esz;
change(Some(ValWord(n2w 16:word 64))=Some(ValWord cap))in Cap;
injection Esz as <-;injection Cap as <-;
set(data:=Yaa l(n2w 24))in *;set(next:=Yaa data(n2w 128))in *;
change(Yo ret next)in Next;change(w2n data+128<=w2n next<=w2n Yy)in Room end.
lazymatch type of Rest with reached ?tail0 ?st _ _=>set(caller:=st)in * end.
assert(Floor:YjF(Ykk(w2n data+128))caller)by(exists next;exact(conj Next Room)).
destruct block_output_dominates_messages as(_ & _ & _ & _ & Writers & _ & Yes).
destruct(Yo8 _ _ _ _ _ _ Writers(Ye5 _ _ _ _ C Edge)Tails Floor Rest Yes)as(hp & Heap & Lo).
lazymatch type of Rest with reached ?tail0 _ _ _=>eexists tail0,s,_,l,data,hp end;split;[exact Seen|split;[eassumption|split;[exact(proj1 Ptr)|split;[eapply reached_child;eassumption|split;[exact Words|]]]]].
exact(conj(proj1 Header)(conj Lo(conj Heap Rest))).
Qed.
End QQh.

Module QFT.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG Qax Qba QbJ QaU.
Import words.
Import QcG Qd8 Qct.
Import Qbt QbR Qbk QaU.
Import QgF QcL Qai QjZ Qjm Qas7 Qaw Qae QQ Qdg QcI Qa8 Qax Qao QaW Qab Qbz QaN Qbi Qiq Qf9 QwR QfB Qat QU Qad.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import QQh Ql7 QA4 QcN QaF QY Qak QaP QaC Qah Qbd.
Definition YbNj(p:prog 64):=match p with DecCall k One f _ _=>bool_decide(k=strlit "rcs") &&bool_decide(f=strlit "alloc")|_=>false end.
Definition Ykkl:=Store(Yfl(strlit "bo")32)(Var Local(strlit "rcs")).
Definition Y0F:=match YiN with Seq _ q=>q|_=>Skip end.
Example receipt_array_cuts:
forallb(cut_entry YbNj Y52 Yvo)(functions guestAst)=true /\
Ye0 YbNj Y52 Yvo QG.entry_call=true /\
Ye0 YbNj Y52 Yvo Ybe=false /\
YeS YbNj QG.entry_call=[Yth] /\
forallb(YaE YbNj YlE)(functions guestAst)=true /\
forallb(YaE YbNj Yjl)(functions guestAst)=true /\
YBT YiN=true /\
YiN=Seq Ykkl Y0F.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QFT.

Module Qbv9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QcG Qct QcI QFT Ql7 Qax QG Qa3 Qao QJ Qa8 Qad Qae QN.
Open Scope N_scope.
Local Definition YeeU(p:prog 64):=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "build_mpt_indexed")|_=>false end.
Local Example outside_writers:forallb(YaE YeeU writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YerL {F}(rows caller:state 64 F)site args top:
code caller=Yi ->lreach YiN rows site caller ->YJ site(strlit "build_mpt_indexed")args ->
Yo rows top ->w2n top<=w2n Yy ->
exists mark,Yo caller mark /\w2n top<=w2n mark<=w2n Yy.
Proof.
intros C Path Here Hp Fit.
assert(P:=Yac _ _ _ _ Path).
assert(C0:code rows=Yi)by(rewrite <-(YlG _ _ _ _ P);exact C).
assert(On:YeeU site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity).
refine(Yo8 YeeU YiN rows caller site(w2n top)outside_writers C0
ltac:(pose proof receipt_array_cuts;tauto)_ P On).
exists top;split;[exact Hp|lia].
Qed.
End Qbv9.

Module QaWG.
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
Import Qbv8 Qbv9 QN8 QaMN Ql7 QNm Qgc QeF Qad Qae Qaf Qao Qa3 Qd9 QU QG QcB QJ QT Qam QN Qaj QcJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Lemma YgmY {A B}(f:A->option B)x y z a b vs:
f x=Some a ->f y=Some b ->OPT_MMAP f[x;y;z]=Some vs ->
exists c,OPT_MMAP f[x;y;z]=Some[a;b;c].
Proof. intros X Y;cbn[OPT_MMAP];rewrite X,Y;destruct(f z);[intros _;eexists;reflexivity|discriminate]. Qed.

Definition Ycmq {F}(start:state 64 F):=forall en site caller key root arr n mark,
reached QG.entry_call start(Yh guestFn_execute_block)en ->
lreach(Yh guestFn_execute_block)en site caller ->
((key=strlit "txs" /\root=strlit "txroot") \/(key=strlit "rcs" /\root=strlit "rroot")) ->
YJ site(strlit "build_mpt_indexed")[Var Local key;Var Local(strlit "ntx");Var Local root] ->
Ya caller key arr ->Ya caller(strlit "ntx")(n2w n) ->n<=2^32 ->
Yo caller mark ->w2n arr+16*n<=w2n mark ->Yod caller arr mark n.

Definition YiFQ {F}(start:state 64 F):=forall en site caller args ls,
reached QG.entry_call start(Yh guestFn_execute_block)en ->
lreach(Yh guestFn_execute_block)en site caller ->YJ site(strlit "build_mpt_indexed")args ->
QJ.entry_call caller(strlit "build_mpt_indexed")args(Yh guestFn_build_mpt_indexed)ls One ->
Some args=List.nth_error YZl 2 ->YaNN start(set_locals ls(dec_clock caller)).

Theorem YeR4 input ctxt s0 k en site caller args ls:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->Ycmq start ->
reached QG.entry_call start(Yh guestFn_execute_block)en ->
lreach(Yh guestFn_execute_block)en site caller ->YJ site(strlit "build_mpt_indexed")args ->
QJ.entry_call caller(strlit "build_mpt_indexed")args(Yh guestFn_build_mpt_indexed)ls One ->
(Some args=List.nth_error YZl 0 \/Some args=List.nth_error YZl 1) ->
YaNN start(set_locals ls(dec_clock caller)).
Proof.
intros D start Sites Values En Path Here Enter Which.
destruct(YgaF input ctxt s0 k en site caller args D Sites En Path Here)
as(source & rows & tx & rc & n & top & _ & Tail & Tx & Rc & N & TxOrder & RcOrder & Bound & TxRoom & RcRoom & Fit & Hp).
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code caller=Yi)by exact(YcV _ _ _ _(YN _ _ Cs _ _ En)Path).
destruct(YerL rows caller site args top C Tail Here Hp Fit)as(mark & Mark & High & Cap).
assert(Build:forall key root arr,((key=strlit "txs" /\root=strlit "txroot" /\arr=tx) \/(key=strlit "rcs" /\root=strlit "rroot" /\arr=rc)) ->
args=[Var Local key;Var Local(strlit "ntx");Var Local root] ->YaNN start(set_locals ls(dec_clock caller))).
{ intros key root arr Ch ->.
assert(Ar:Ya caller key arr)by(destruct Ch as[(-> & -> & ->)|(-> & -> & ->)];assumption).
assert(Order:Y0q start arr)by(destruct Ch as[(_ & _ & ->)|(_ & _ & ->)];assumption).
assert(Room:w2n arr+16*n<=w2n mark)by(destruct Ch as[(_ & _ & ->)|(_ & _ & ->)];lia).
assert(V:Yod caller arr mark n)by(eapply(Values en site caller key root arr n mark En Path);try eassumption;tauto).
pose proof Enter as(vs & Args & Lookup & Tick).
destruct(YgmY(eval caller) (Var Local key) (Var Local(strlit "ntx")) (Var Local root)
_ _ _ Ar N Args)as(out & A).
destruct(YpR caller _ _ _ _ _ _ _ _ _ C builder_decl Enter A)as(_ & ->).
exists mark,arr,n;split;[|split;[intros _;exact Order|exact Cap]].
unfold Y7W;split;[exact Mark|split;[reflexivity|split;[reflexivity|exact(conj Bound(conj Room V))]]]. }
destruct Which as[Which|Which];injection Which as ->.
- apply(Build(strlit "txs")(strlit "txroot")tx);[left;auto|reflexivity].
- apply(Build(strlit "rcs")(strlit "rroot")rc);[right;auto|reflexivity].
Qed.
Theorem YiFw input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->Ycmq start ->YiFQ start ->Yajx start.
Proof.
intros D start Sites Values Withdraw en site caller args ls En Path Here Enter Which.
destruct Which as[<-|[<-|[<-|[]]]].
- apply(YeR4 input ctxt s0 k en site caller _ ls D Sites Values En Path Here Enter);left;reflexivity.
- apply(YeR4 input ctxt s0 k en site caller _ ls D Sites Values En Path Here Enter);right;reflexivity.
- exact(Withdraw en site caller _ ls En Path Here Enter eq_refl).
Qed.
End QaWG.

Module Qbq1.
Import Qaa.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaD3 QbWW Qbeh QbWX QaWG Qb0 QNm QN8 QaL Qad Qaf QN QT QJ Qa3 Qao Qae QU QdP Qd9 QG QcB QQ Qau Qam Qaj Qan.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YiFz input ctxt s0 k block s site caller args hp frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->Ycmq start ->
reached QG.entry_call start Yjd block ->lreach Yjd block tx_root_allocation s ->
lreach tx_root_allocation s site caller ->YJ site(strlit "build_mpt_indexed")args ->
Some args=List.nth_error YZl 2 ->Yo s hp ->w2n hp<=w2n Yy ->
(forall a,cells frame a ->w2n YF<=w2n a /\Y0q start a /\w2n a+8<=w2n hp) ->
holds frame(memory s) ->holds frame(memory caller).
Proof.
intros D start Sites Values At Start Trail Here Which H0 Limit Cells Held.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YiFL block s caller site args hp frame C Start Trail Here Which H0 Limit Held)
as(b & top & AtB & R & Hb & Before & Cap & Fb).
{ intros u z key x y dst mark actual Earlier L Out Hp Low Fit Bound F0 Run.
pose proof(Yn _ _ _ _ _ _ At(Yac _ _ _ _ L))as Call.
eapply(Ydup input ctxt s0 k u z x y(strlit key)dst mark frame D Sites Call).
- intros ls En;eapply(YeR4 input ctxt s0 k block _ u _ ls D Sites Values At L);[split;reflexivity|exact En|exact Earlier].
- exact Out.
- exact Hp.
- pose proof(w2n_lt mark);lia.
- intros a Own;destruct(Cells a Own)as(Front & Key & Old);repeat first[assumption|split|left;lia|lia].
- exact F0.
- exact Run. }
eapply(YhMk start b caller site args top frame M(Yad _ _ _ D)
(Yn _ _ _ _ _ _ At(Yac _ _ _ _ AtB))R Here Hb Cap);[|exact Fb].
intros a Own;destruct(Cells a Own)as(Front & _ & Old);split;[exact Front|lia].
Qed.
End Qbq1.

Module Qbq2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbFY QaYD Qch Qaf Qao QG Qa3 QJ Qax QN QT QdP.
Open Scope N_scope.
Local Definition builder_shape(p:prog 64):bool:=
match p with DecCall _ One f[] (DecCall _ One g _ _)=>
bool_decide(f=strlit "heap_mark") && bool_decide(g=strlit "mpt_new")|_=>false end.
Local Definition builder_named(f:funname):bool:=bool_decide(f=strlit "build_mpt_indexed").
Local Example origin_checks:
forallb(YqF builder_shape builder_named)(functions guestAst)=true /\
forallb(YaE(YhI builder_shape(fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(YhI builder_shape(fun _=>false))(fun _=>true)QG.entry_call=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Import Qd9 Qa35 Qgc QeF Qad QcF Qf6 Qae QU.
Import QNm QaD3 Qb0.
Local Transparent Yi.
Local Opaque guestAst.
Theorem YktV {F}(start s caller:state 64 F)site args:
code start=Yi ->reached QG.entry_call start tx_root_allocation s ->
lreach tx_root_allocation s site caller ->YJ site(strlit "build_mpt_indexed")args ->
Some args=List.nth_error YZl 2 ->
exists block,reached QG.entry_call start Yjd block /\lreach Yjd block tx_root_allocation s.
Proof.
intros C Path Trail Here Which.
destruct(YNI _ _ _ _ Path)as[Local|(p & initial & name & xs & body & bindings & rt & Earlier & Call & Act & Local)].
{ exact(False_rect _(Yfo _ _ _ _ _ _(YbtT _ _ _ _ _ _ Local Trail)Here)). }
pose proof Act as(av & _ & Look & _);unfold lookup_code in Look;rewrite(YN _ _ C _ _ Earlier)in Look.
destruct(FLOOKUP Yi name)as[[params[pc r]]|]eqn:Decl;[|discriminate].
destruct(_ && _)%bool in Look;[injection Look as <- _ <-|discriminate].
assert(Visited:reached QG.entry_call start pc(set_locals bindings(dec_clock initial))).
{ refine(reached_child _ _ _ _ _ _ Earlier _);destruct p;cbn[YJ]in Call;try contradiction;
destruct Call as[-> ->];first[eapply called_run;exact Act|eapply bound_run;exact Act]. }
pose proof(Yfo _ _ _ _ _ _(YbtT _ _ _ _ _ _ Local Trail)Here)as A.
pose proof Decl as DF;unfold Yi in DF.
pose proof(YbVq(functions guestAst)name params pc r(strlit "build_mpt_indexed")args DF A)as M.
change(In name(YaBu(strlit "build_mpt_indexed")))in M;rewrite(proj1 ProofBatch0059.QNm.lists_checked)in M.
destruct ProofBatch0059.QNm.declarations as(B & S);destruct ProofBatch0059.QNm.lists_checked as(_ & BA & _).
destruct M as[<-|[<-|[]]].
- rewrite B in Decl;assert(T:pc=Yh guestFn_payload_header)by congruence;subst pc.
rewrite BA in A;injection Which as ->;destruct A as[Bad|[Bad|[]]];discriminate Bad.
- rewrite S in Decl;assert(T:pc=Yjd)by(unfold Yjd;congruence);subst pc;eauto.
Qed.
End Qbq2.

Module Qbq3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QeY QaYA QaAc QgX Qbk Qba Qfz Qaa QJ Qaf Qao Qax QaU QG Qfl QaP Qcv Qag QT QN QU QcJ Qbi Qol QY QcN Qc8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaZ QaVV.
Import SourceSemantics.
Import Qa1N Qdo QcF Qan Qad Qae QeF Qf6 Qgc QbCl Qaj QgI.
Import QbCp Qa33 QZ QbaK.
Import Qih Qdj.
Import Qbv6 QcB Qd9 Qb0.
Import QbWU Qa2T Qbv2 Qfl QQ Qau Qam Qav QU QdB Qbju Qbc6 QN8 Qa3.
Import extra.
Lemma Yj6X input ctxt s0 k en si0 pl0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YfU en ->Ya en(strlit "si")si0 ->memory en si0=Word pl0 ->
w2n YF<=w2n(pl0+n2w 56)%w /\ Y0q start(pl0+n2w 56)%w.
Proof.
intros D start At Input Payload.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YaJe start en(proj1 M)At)as(h & bindings & rt & To & Act & Eq).
destruct(Ybf4 input ctxt s0 k h D To)
as(hdr & si & pl & tx & n & Ptr & Cap & Table & Si & Obj & Low & Room & _).

assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(YfU,One)))by(vm_compute;reflexivity).
assert(A:OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[OPT_MMAP eval];rewrite Si;reflexivity).
destruct(YpR h _ _ _ _ _ _ _ _ _(YN _ _(proj1 M)_ _ To)Fn Act A)as(_ & B);subst en;subst bindings.
change(Some(ValWord si)=Some(ValWord si0))in Input;injection Input as <-.
change(memory h si=Word pl0)in Payload;rewrite Obj in Payload;injection Payload as <-.
destruct(YdyL input ctxt s0 k h si pl D To Si Obj)as(Front & Gap & _ & Keys).
assert(Cap64:w2n Yy+56<dimword 64)by(vm_compute;reflexivity).
unfold Y0q;rewrite Yq by lia;split;[lia|intros key K;specialize(Keys key K);lia].
Qed.
Theorem YhQN input ctxt s0 k block site caller args pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->reached QG.entry_call start Yjd block ->
lreach Yjd block site caller ->YJ site(strlit "build_mpt_indexed")args ->Ya caller(strlit "pl")pl ->
w2n YF<=w2n(pl+n2w 56)%w /\Y0q start(pl+n2w 56)%w.
Proof.
intros D start Sites At Path Here Pl.
destruct(YfVv input ctxt s0 k block site caller D Sites At(Yac _ _ _ _ Path))
as(rows & arr & n & hdr & mark & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & en & si & p & Header & Si & Obj & _ & _ & InSi & InObj & _).
pose proof(YeeS block caller site args si p InSi InObj Path Here)as Pc.
unfold Ya in Pc;rewrite Pl in Pc;injection Pc as <-.
exact(Yj6X input ctxt s0 k en si pl D Header Si Obj).
Qed.
Import QPU QaL QeF Qfr.
Lemma YlNJ {F}(start:state 64 F)pl arr mark n:
w2n YF<=w2n(pl+n2w 56)%w ->Y0q start(pl+n2w 56)%w ->
w2n(pl+n2w 56)%w+8<=w2n arr ->w2n arr+16*n<=w2n mark ->
forall a,cells(Yaaf pl arr mark n)a ->
w2n YF<=w2n a /\ Y0q start a /\w2n a+8<=w2n mark.
Proof.
intros Front Keys Gap Room a Cell.
assert(Order:w2n(pl+n2w 56)%w<=w2n a /\ w2n a+8<=w2n mark).
{ destruct Cell as[Eq|(j & J & [->| ->])].
- change(a=(pl+n2w 56)%w)in Eq;subst a;lia.
- rewrite(Yq arr(16*j))by(pose proof(w2n_lt mark);lia);lia.
- unfold YpN;rewrite(Yq arr(16*j+8))by(pose proof(w2n_lt mark);lia);lia. }
split;[lia|split;[intros key K;specialize(Keys key K);lia|lia]].
Qed.
End Qbq3.

Module Qtr.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD3 Ql7 Qb2 QQc QaM Qbu Qci Qag Qa3 Qd9 QdP Qao QJ.
Open Scope N_scope.
Fixpoint first_mark_before_call(mark:prog 64->bool)name p:option(prog 64):=
if mark p then Some p else match p with
|Dec _ _ _ q=>first_mark_before_call mark name q
|DecCall _ _ f _ q=>if bool_decide(f=name)then None else first_mark_before_call mark name q
|Seq a b=>match allcalls name a with[]=>first_mark_before_call mark name b|_=>None end
|_=>None end.
Lemma YBI {F} mark name p q(s u:state 64 F)target args:
first_mark_before_call mark name p=Some q ->lreach p s target u ->YJ target name args ->
exists mid,caller_path mark q mid p s /\lreach q mid target u.
Proof.
revert s;induction p;intros entry Check Path Here;cbn[first_mark_before_call]in Check;
lazymatch type of Check with context[if mark ?p then _ else _]=>destruct(mark p)eqn:On in Check end;
try solve[injection Check as <-;exists entry;split;[apply at_mark;exact On|exact Path]];try discriminate Check.
- destruct(lreach_first _ _ _ _ Path)as[(-> & _)|(q0 & t & Edge & Rest)];[contradiction|].
inversion Edge;subst;destruct(IHp _ Check Rest Here)as(mid & Cut & Tail);exists mid;split;[eapply after_dec;first[eassumption|reflexivity]|exact Tail].
- destruct(allcalls name p1)eqn:No in Check;[|discriminate].
destruct(lreach_seq _ _ _ _ _ Path)as[(-> & _)|[Left|(v & Run & Rest)]];[contradiction| |].
+ pose proof(Yfo _ _ _ _ _ _ Left Here)as Bad;rewrite No in Bad;contradiction.
+ destruct(IHp2 _ Check Rest Here)as(mid & Cut & Tail);exists mid;split;[eapply after_seq;eassumption|exact Tail].
- destruct(bool_decide _)eqn:N in Check;[discriminate|].
destruct(lreach_first _ _ _ _ Path)as[(-> & _)|(q0 & st & Edge & Rest)].
+ destruct Here as[Same _];subst;rewrite(proj2(bool_decide_spec _)eq_refl)in N;discriminate.
+ inversion Edge;subst;destruct(IHp _ Check Rest Here)as(mid & Cut & Tail);exists mid;split;[eapply after_bind;first[eassumption|reflexivity]|exact Tail].
Qed.
Lemma YEt {F} mark q(t:state 64 F)p s:caller_path mark q t p s ->lreach p s q t.
Proof.
induction 1;[apply lr0| | |];eapply YbtT;[eapply lrs;[apply lr0|eapply l_dec;eassumption]|exact IHcaller_path|
eapply lrs;[apply lr0|apply l_seqr;eassumption]|exact IHcaller_path|
eapply lrs;[apply lr0|eapply l_cont;eassumption]|exact IHcaller_path].
Qed.
End Qtr.

Module Qa2V.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaD3 Ql7 Qb2 QcG Qct QcI Qd8 Qax QJ Qad Qae QN QaS.
Open Scope N_scope.
Local Example txroot_outside_heap_writers:
forallb(YaE(YuD(strlit "txroot"))writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example beacon_tracks_floor:YBT YaW=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YlEt {F}(s t:state 64 F)low:
code s=Yi ->YaG low(globals s) ->reached YaW s tx_root_allocation t ->
exists hp,Yo t hp /\low<=w2n hp<=w2n Yy.
Proof.
intros C Floor Path;exact(Yo8(YuD(strlit "txroot"))YaW s t tx_root_allocation low
txroot_outside_heap_writers C beacon_tracks_floor Floor Path eq_refl).
Qed.
End Qa2V.

Module Qbq4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbju Qblb Qblc Qb2 QPU QaL Qf6 Qad QZ Qfr QeF Qg3 Qa2U QaNP Qan Qdj Qaa QJ Qao Qa3 Qb0 QcB QQ QG QaS Qaj Qau Qam QU Qae QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import extra.
Import QcG Qct QcI Qd8 Qax QPi QNm Qgc Qfh Qaf Qaa Qd9 Qa8 QT Qau Qam.
Import Qbc6 Qbjv QN8 QY Qak QcJ QdB QaL.
Local Lemma YjB2 {A B}(f:A->option B)x y z vs:
OPT_MMAP f[x;y;z]=Some vs ->exists value,f y=Some value.
Proof. cbn[OPT_MMAP];destruct(f x), (f y)eqn:Y;try discriminate;eauto. Qed.

Theorem YiFR input ctxt s0 k block site caller args ls:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->reached QG.entry_call start Yjd block ->
lreach Yjd block site caller ->YJ site(strlit "build_mpt_indexed")args ->
Some args=List.nth_error YZl 2 ->
QJ.entry_call caller(strlit "build_mpt_indexed")args(Yh guestFn_build_mpt_indexed)ls One ->
(forall t bo pl arr n mark,reached Yjd block YaW t ->lreach YaW t site caller ->
Ya caller(strlit "pl")pl ->FLOOKUP(globals caller)YU0=Some(ValWord arr) ->
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) ->YaG(w2n bo+88)(globals t) ->
w2n(pl+n2w 56)%w+8<=w2n arr ->w2n arr+16*n<=w2n mark ->w2n mark<=w2n bo ->owned_below(Yaaf pl arr mark n)mark ->
holds(Yaaf pl arr mark n)(memory t) ->holds(Yaaf pl arr mark n)(memory caller)) ->
YaNN start(set_locals ls(dec_clock caller)).
Proof.
intros D start Sites At Path Here Which Enter Preserve.
destruct(Yice input ctxt s0 k block site caller args D Sites At Path Here)
as(t & bo & pl & arr & n & mark & Reach & Tail & Pl & Ptr & Bound & Fits & Room & Gap & Order & Bo & Floor & Below & Held).
destruct(Preserve t bo pl arr n mark Reach Tail Pl Ptr Bo Floor Fits Room Gap Below Held)as(_ & CountWord & Values).
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Ct:code t=Yi)by exact(YN _ _ Cs _ _(Yn _ _ _ _ _ _ At Reach)).
pose proof(Yac _ _ _ _ Tail)as Rest.
assert(On:Qbjv.Yfrv site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity).
destruct Qbjv.frontier_checks as[Outside Flow].
destruct(Yo8 _ YaW t caller site(w2n bo+88)Outside Ct Flow Floor Rest On)as(top & Hp & High).
change(Some args=Some[Var Global YU0;YkL(strlit "pl")56;Var Local(strlit "wroot")])in Which;injection Which as ->.
pose proof Enter as(vs & A & Look & Tick).
destruct(YjB2 _ _ _ _ _ A)as(value & Read).
destruct(Yhm _ _ _ Read)as(w & ->).
destruct(YJV _ _ _ _ Read)as(x & X & W).
unfold Ya in X;rewrite Pl in X;injection X as <-.
change(memory caller(pl+n2w 56)%w=Word(n2w n))in CountWord;unfold Yj in W;rewrite CountWord in W;injection W as <-.
destruct(Qbjv.YlxC(eval caller) (Var Global YU0) (YkL(strlit "pl")56) (Var Local(strlit "wroot"))_ _ _ Ptr Read A)as(out & Args).
destruct(YpR caller _ _ _ _ _ _ _ _ _(YN _ _ Ct _ _ Rest)builder_decl Enter Args)as(_ & ->).
exists top,arr,n;split;[|split;[intros _;exact Order|lia]].
split;[exact Hp|split;[reflexivity|split;[reflexivity|split;[exact Bound|split;[lia|]]]]].
apply(YfOS caller caller arr mark mark top n Values Room ltac:(lia));auto.
Qed.
End Qbq4.

Module QOM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q9l Qei Qfo Qac QaL Qkp QN QJ QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YaPq(p:prog 64):=match p with Assign Global _ _=>true|_=>YM1 p end.
Lemma YbuA {F} root(start:state 64 F)frame p:
YaPq p=true ->YEH root start(fun s=>holds frame(memory s))p.
Proof.
destruct p;try solve[apply Yaoq];try discriminate.
destruct v;[discriminate|];intros _ s t r R E Good Held;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[val|]in E;[destruct(is_valid_value _ _ _ _)in E|];injection E as <- <-;exact Held.
Qed.
Fixpoint returning_memory_reader(depth:nat)f:bool:=
if bool_decide(f=strlit "trap_with")then true else match depth with
|O=>false|S d=>match FLOOKUP Yi f with
|Some(_, (p,_))=>checked_frame_control YaPq(returning_memory_reader d)p|None=>false end end.
Lemma YaRl {F} root(start:state 64 F)frame depth:
code start=Yi ->YwI root start(fun s=>holds frame(memory s))(returning_memory_reader depth).
Proof.
intros C;induction depth as[|d IH];intros f vs p ls rt Safe L;cbn[returning_memory_reader]in Safe;
destruct(bool_decide(f=strlit "trap_with"))eqn:Leaf.
1,3:apply bool_decide_spec in Leaf;subst f;unfold lookup_code in L;rewrite YLJ in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];intros s t ret R Run;exact(False_rect _(YNE _ _ _ Run)).
- discriminate Safe.
- destruct(FLOOKUP Yi f)as[[args[b sh]]|]eqn:D;[|discriminate Safe].
unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
intros s t ret R Run;exact(YKw root start _ C YaPq(returning_memory_reader d)IH
(YbuA root start frame)b Safe s t _ R Run Logic.I).
Qed.
End QOM.

Module Qbei.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QOM Qei Qfo QaM QJ QN Qaf Qac QaL Qao Qtr Ql7 Qb2 QaD3.
Open Scope N_scope.
Local Opaque evaluate Yi.
Fixpoint prefix_frame_check(mark:prog 64->bool) (allow:mlstring->bool) (p:prog 64):=
if mark p then true else match p with
|Dec _ _ _ q=>prefix_frame_check mark allow q
|Seq a b=>checked_frame_control YaPq allow a &&prefix_frame_check mark allow b
|DecCall _ _ f _ q=>allow f &&prefix_frame_check mark allow q
|_=>false end.


Definition YhIK:=List.map strlit
["process_unchecked_system_transaction";"state_fresh_tx";"track_ancestor_access";
"decode_transaction";"process_transaction";"process_withdrawals";"process_general_purpose_requests";
"build_block_access_list_rlp";"compute_state_root"].
Definition Yfus f:=existsb(fun k=>bool_decide(f=k))YhIK.
End Qbei.

Module QbFZ.
Import Qaa.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbei Qa2V Qb2 QG QN QT QJ Qaf Qao Qa3 Qab QQ QcB QdC Qai QcL QkP QaS QaL Qad Qct QcI Qd8 Qax Qei Qac Qan Qc1 Qam Qau Qaj QbG Qiq Qf9 Qaw Qae QcG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Definition YcnG(p:prog 64):=match p with
|Seq(panLang.Call(Some(Some(Global,k),None))f[Const _])_=>bool_decide(k=strlit "ts" /\f=strlit "alloc")
|_=>false end.
Local Example fresh_tx_exclusions:
forallb(YaE YcnG YlE)(functions guestAst)=true /\
forallb(YaE YcnG Yjl)(functions guestAst)=true /\
forallb(YaE YcnG Qct.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YhHW input ctxt s0 k b s t low frame ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->reached QG.entry_call start YaW b ->
YaG low(globals b) ->reached YaW b(Yh guestFn_state_fresh_tx)s ->
(forall a,cells frame a ->w2n a+8<=low) ->holds frame(memory s) ->
evaluate(Yh guestFn_state_fresh_tx,s)=(Some(panSem.Return ret),t) ->holds frame(memory t).
Proof.
intros D start Sites At Floor Site Cells Held Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yad _ _ _ D)as Base.
destruct(YhG _ M Base(YhK _(proj1 M)Sites))as(Prior & Saved).
pose proof(Yn _ _ _ _ _ _ At Site)as R.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct fresh_tx_exclusions as(A & I & W).
assert(Arenas:Y7 s).
{ refine(YkX YcnG start s(Yh guestFn_state_fresh_tx)0 A I eq_refl eq_refl _ _ _ M Base Prior Saved eq_refl R(N.le_0_l _)).
- vm_compute;reflexivity.
- intros tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Arenas as(hp & fp & sp & Ptr & O).
destruct(Yo8 YcnG YaW b s(Yh guestFn_state_fresh_tx)low W C
Qa2V.beacon_tracks_floor Floor Site eq_refl)as(mark & Hp & Bound).
pose proof(proj1 Ptr)as H;change(Yo s hp)in H;unfold Yo in H;rewrite Hp in H;injection H as <-.
apply(holds_local frame(memory s)(memory t));[|exact Held];intros a Own;specialize(Cells a Own).
destruct(YbHh s t ret a(path_mapped _ _ _ _ M R)Run mark fp sp Ptr O ltac:(lia))as(next & _ & _ & _ & Same);exact Same.
Qed.
End QbFZ.

Module Qb8X.
Import finite_map.
Import Qaa.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbei Qa2V Qb2 QG QN QT QJ Qaf Qao Qa3 Qab QQ QcB QdC Qai QcL QkP QaS QaL Qad Qct QcI Qd8 Qax Qei Qac Qan Qc1 Qam Qau Qaj QbG Qiq Qf9 Qaw Qae QcG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbFZ QaM Ql7 QaD3.
Definition Ygwf f:=Yfus f && negb(bool_decide(f=strlit "state_fresh_tx")).
End Qb8X.

Module QNy.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QOM Qei Qfo QaM QJ QN Qaf Qac QaL Qao Qtr Ql7 Qb2 QaD3.
Open Scope N_scope.
Local Opaque evaluate Yi.
Fixpoint contextual_prefix_check(special mark:prog 64->bool) (allow:mlstring->bool) (p:prog 64):=
if mark p then true else match p with
|Dec _ _ _ q=>contextual_prefix_check special mark allow q
|Seq a b=>checked_frame_control special allow a &&contextual_prefix_check special mark allow b
|DecCall _ _ f _ q=>allow f &&contextual_prefix_check special mark allow q
|_=>false end.
Theorem Yh8y {F} root(start:state 64 F)frame special mark allow q u p s:
code start=Yi ->(forall p,special p=true ->YEH root start(fun st=>holds frame(memory st))p) ->YwI root start(fun st=>holds frame(memory st))allow ->
caller_path mark q u p s ->contextual_prefix_check special mark allow p=true ->
reached root start p s ->holds frame(memory s) ->holds frame(memory u).
Proof.
intros C Special Calls Trail;induction Trail;intros Check At Held;[exact Held| | |];cbn[contextual_prefix_check]in Check;rewrite H in Check.
- apply(IHTrail Check);[eapply reached_child;[exact At|apply dec_run;assumption]|exact Held].
- apply Bool.andb_true_iff in Check as(Head & Rest);apply(IHTrail Rest);[eapply reached_child;[exact At|apply seq_right_run;assumption]|].
exact(YKw root start _ C special allow Calls Special
a Head s mid None(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))H0 Logic.I Held).
- apply Bool.andb_true_iff in Check as[Allowed Rest];apply(IHTrail Rest).
+ eapply reached_child;[exact At|eapply continuation_run;eassumption].
+ pose proof H0 as(vs & Args & Look & Tick);rewrite(YN _ _ C _ _ At)in Look.
assert(Body:reached root start pc(set_locals ls(dec_clock s)))by(eapply reached_child;[exact At|eapply bound_run;exact H0]).
exact(Calls f vs pc ls rt Allowed Look _ mid v Body H1 Held).
Qed.
Import Qbei Qb8X QmI.
Definition YeF1(p:prog 64):=match p with
|panLang.Call(Some(None,None))f[Const w]=>bool_decide(f=strlit "track_ancestor_access" /\w=n2w 1)
|_=>false end.
Lemma Yju0 p:YeF1 p=true ->p=YvQ.
Proof.
destruct p;try discriminate;destruct o as[[[x|][y|]]|];try discriminate.
destruct l as[|e[|t l]];try discriminate;destruct e;try discriminate.
cbn[YeF1];intros P;apply bool_decide_spec in P as[-> ->];reflexivity.
Qed.
Definition YfGG p:=YeF1 p ||YaPq p.
Definition Ye7g f:=Ygwf f && negb(bool_decide(f=strlit "track_ancestor_access")).
Definition YfGF f:=Ye7g f || bool_decide(f=strlit "state_fresh_tx") ||returning_memory_reader 8 f.
Example contextual_prefix_checked:contextual_prefix_check YfGG(YuD(strlit "txroot"))YfGF YaW=true.
Proof. vm_compute;reflexivity. Qed.
End QNy.

Module QcVF.
Import QaNP.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QeY QaYA QaAc QgX Qbk Qba Qfz Qaa QJ Qaf Qao Qax QaU QG Qfl QaP Qcv Qag QT QN QU QcJ Qbi Qol QY QcN Qc8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaZ QaVV.
Import SourceSemantics.
Import Qa1N Qdo QcF Qan Qad Qae QeF Qf6 Qgc QbCl Qaj QgI.
Import QbCp Qa33 QZ QbaK.
Import Qih Qdj.
Import QeY Qah Qbv2 Qa2T Qbv6 QdB Qav Qau Qam QbWU Qd9 QcDJ Qab QQ.
Import extra.
Lemma YimR input ctxt s0 k h si pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yyk h ->Ya h(strlit "si")si ->memory h si=Word pl ->
exists bs,FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\w2n pl+136<=w2n bs.
Proof.
intros D start Site Si Obj;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Ye9 _ _ _ _ _ _(proj1 header_scan_checked)C Site)as(st & Reach & Route).
destruct(YaOH input ctxt s0 k st D Reach)
as(si0 & p & fin & key & Si0 & Pl & Obj0 & Gap & Key & Front & Room & _ & _ & arr & n & Arr & Num & Bound & _).
destruct(YaBw st h p arr n(YN _ _ C _ _ Reach)Pl Arr Num ltac:(lia)Route)
as(_ & Mem & G & _ & _ & Loc).
unfold Ya in Si,Si0;rewrite Loc,Si0 in Si;injection Si as <-.
rewrite Mem,Obj0 in Obj;injection Obj as <-.
destruct(YbsZ input ctxt s0 k st D Reach)
as(si' & p' & fin' & bs & Digit & S & P & O & Bot & W & Top & (hp & Hp & Floor & Limit) & (rows & cnt & R & N & _ & Small) & Bs & Before).
unfold Ya in S,P;rewrite Si0 in S;injection S as <-;rewrite Obj0 in O;injection O as <-.
exists bs;split;[rewrite G;exact Bs|lia].
Qed.
Import Qaz.
Theorem YkO3 input ctxt s0 k en fin ret rows si0 pl0 arr0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YfU en ->Ya en(strlit "si")si0 ->memory en si0=Word pl0 ->
evaluate(YfU,en)=(Some(panSem.Return ret),fin) ->reached YfU en YKl rows ->
FLOOKUP(globals rows)(strlit "wd_rlp_slices")=Some(ValWord arr0) ->
exists bs,FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs) /\w2n(pl0+n2w 56)%w+8<=w2n bs /\w2n bs+80<=w2n arr0 /\w2n(YE bs)+64<=w2n arr0.
Proof.
intros D start At Input Payload Run Hit Array.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(YaJe start en(proj1 M)At)as(h & bindings & rt & To & Act & Eq).
destruct(Ybf4 input ctxt s0 k h D To)
as(hdr & si & pl & tx & n & Ptr & Cap & Table & Si & Obj & Low & Room & _).

assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(YfU,One)))by(vm_compute;reflexivity).
assert(A:OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[OPT_MMAP eval];rewrite Si;reflexivity).
destruct(YpR h _ _ _ _ _ _ _ _ _(YN _ _(proj1 M)_ _ To)Fn Act A)as(_ & B);subst en;subst bindings.
change(Some(ValWord si)=Some(ValWord si0))in Input;injection Input as <-.
change(memory h si=Word pl0)in Payload;rewrite Obj in Payload;injection Payload as <-.
destruct(YimR input ctxt s0 k h si pl D To Si Obj)as(bs & Block & RecordLow).
destruct(YdCO true _ fin rows hdr ret Me Ptr Cap Run Hit)as(dst & arr & R & W & Hd & Up & _).
rewrite Array in W;injection W as <-.
destruct Table as(bs1 & tab & B & _ & _ & Gap & Fit & _);rewrite Block in B;injection B as <-.
destruct(YdO3 input ctxt s0 k h D To)as(bs2 & hp & Name & Heap & KeyEnd & _).
rewrite Block in Name;injection Name as <-.
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
exists bs;split;[|rewrite Yq by(pose proof(w2n_lt bs);lia);lia].
rewrite(Yao _ _(proj1 QeY.block_pointer_after_init)(YfU,_) (proj1 Me)eq_refl _ _ Run);exact Block.
Qed.
End QcVF.
