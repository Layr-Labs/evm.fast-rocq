From Candidate Require Import ProofBatch0050 ProofBatch0044 ProofBatch0012 ProofBatch0000 ProofBatch0007 ProofBatch0036 ProofBatch0035 ProofBatch0003 ProofBatch0001 ProofBatch0029 ProofBatch0010 ProofBatch0026 ProofBatch0028 ProofBatch0039 ProofBatch0005 ProofBatch0024 ProofBatch0004 ProofBatch0025 ProofBatch0034 ProofBatch0032 ProofBatch0002 ProofBatch0030 ProofBatch0006 ProofBatch0040 ProofBatch0023 ProofBatch0013 ProofBatch0021 ProofBatch0041 ProofBatch0045 ProofBatch0049 ProofBatch0175 ProofBatch0037 ProofBatch0042 ProofBatch0047 ProofBatch0048 ProofBatch0043 ProofBatch0033 ProofBatch0011 ProofBatch0009 ProofBatch0014 ProofBatch0017 ProofBatch0059 ProofBatch0060 ProofBatch0008 ProofBatch0018 ProofBatch0031 ProofBatch0027 ProofBatch0019 ProofBatch0119 ProofBatch0154 ProofBatch0120 ProofBatch0155 ProofBatch0161 ProofBatch0022 ProofBatch0172 ProofBatch0020 ProofBatch0163 ProofBatch0058 ProofBatch0093 ProofBatch0165 ProofBatch0083 ProofBatch0086 ProofBatch0164 ProofBatch0051 ProofBatch0071 ProofBatch0055 ProofBatch0068 ProofBatch0156 ProofBatch0076 ProofBatch0159 ProofBatch0052 ProofBatch0070 ProofBatch0173 ProofBatch0015 ProofBatch0063 ProofBatch0065 ProofBatch0152 ProofBatch0153 ProofBatch0151 ProofBatch0157 ProofBatch0046 ProofBatch0038 ProofBatch0140 ProofBatch0075 ProofBatch0053 ProofBatch0061 ProofBatch0067 ProofBatch0087 ProofBatch0118 ProofBatch0174 ProofBatch0162 ProofBatch0077 ProofBatch0160 ProofBatch0158 ProofBatch0082 ProofBatch0073 ProofBatch0056 ProofBatch0069 ProofBatch0081 ProofBatch0146 ProofBatch0057 ProofBatch0089 ProofBatch0085 ProofBatch0090 ProofBatch0094 ProofBatch0098 ProofBatch0080 ProofBatch0092 ProofBatch0062 ProofBatch0054 ProofBatch0126 ProofBatch0128 ProofBatch0137 ProofBatch0095 ProofBatch0102 ProofBatch0096 ProofBatch0131 ProofBatch0139 ProofBatch0134 ProofBatch0129 ProofBatch0130 ProofBatch0103 ProofBatch0104 ProofBatch0141 ProofBatch0078 ProofBatch0132 ProofBatch0114 ProofBatch0072 ProofBatch0105 ProofBatch0112 ProofBatch0079 ProofBatch0133 ProofBatch0115 ProofBatch0125 ProofBatch0113 ProofBatch0074 ProofBatch0111 ProofBatch0135 ProofBatch0138 ProofBatch0091 ProofBatch0142 ProofBatch0147 ProofBatch0149 ProofBatch0088 ProofBatch0123 ProofBatch0097 ProofBatch0116 ProofBatch0106 ProofBatch0127 ProofBatch0064 ProofBatch0066 ProofBatch0084 ProofBatch0150 ProofBatch0136 ProofBatch0143 ProofBatch0145 ProofBatch0124 ProofBatch0144 ProofBatch0148 ProofBatch0101 ProofBatch0121 ProofBatch0100 ProofBatch0099 ProofBatch0122 ProofBatch0117.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast GasLimit HostMemory Basic.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations SourceAllocation.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require Logic.FunctionalExtensionality Lia List Bool FunctionalExtensionality Classical ZArith Relations PropExtensionality.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.
Module Qdxd.
Import QaTo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaO QaB QjU QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qgn QaB QaO Qf1.
Import QaX QAd QaM QbJ Qf1 QaFd Qa6G Qgn QmA Qmu QdP Qnt QbB Qaj QcY QaM0 QaM1 QaU5 QaTx QaTt QaSr Qdxc QdxY QdxV QaU6.
Lemma returned_field_snapshot {F}(s:state 64 F)h r:typed_returned_node s h r ->returned_node_fields s h r.
Proof.
intros(hp&live&kinds& (_&_&_&_&_&_&_&_&_&_&_&_&G&_) &Data&Ch).
exists live,kinds;auto.
Qed.
Lemma returned_fields_memory {F}(s t:state 64 F)h r:memory t=memory s ->returned_node_fields s h r ->returned_node_fields t h r.
Proof.
intros W(nodes&tags&Child&Graph&V&Cache&E);exists nodes,tags;split;[exact Child|split;[rewrite W;exact Graph|]].
split;[rewrite W;exact V|split;[rewrite W;exact Cache|unfold YceN in*;rewrite W;exact E]].
Qed.
Definition tracked_typed_null_row_result `{pair_check:DescriptorPairCheck} {F}(t:state 64 F)h arr count:=exists r,Ya t(strlit "result")r/\(returned_node_fields t h r/\Yg5 t arr h count) /\inactive(strlit "go")t.
Lemma tracked_typed_null_relink `{pair_check:DescriptorPairCheck} {F}(s t:state 64 F)h arr count r:code s=Yi ->Ya s(strlit "slot")(n2w 0) ->Ya s(strlit "r")r -> (returned_node_fields s h r/\Yg5 s arr h count) ->inactive(strlit "go")s ->evaluate(YT2,s)=(None,t) ->tracked_typed_null_row_result t h arr count.
Proof.
intros C Slot R Ready Z E;rewrite insertion_tail_shape in E;destruct(Ya1 _ _ _ _ E)as(u&Write&Rotate).
unfold Y4G in Write;pose proof(branch_guard s _(n2w 0)(n2w 0)Slot)as G.
rewrite(Yrb _ _ _ _ G)in Write;rewrite(YMc _ _ _ _ _ R Write)in Rotate.
lazymatch type of Rotate with evaluate(_,?entry)=_=>set(en:=entry)in*end.
pose proof(Ygj no_reads(@YhD F)Y6h eq_refl en t None C Rotate)as Obs.
exists r;split;[unfold Ya;rewrite(Ybf(strlit "result")Y6h eq_refl _ _ _ Rotate I);unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split.
{ destruct Ready as(Fields&V);split;[exact(returned_fields_memory en t h r(f_equal fst Obs)Fields)|].
unfold Yg5 in*;assert(W:memory t=memory en)by exact(f_equal fst Obs);rewrite W;exact V. }
unfold inactive,Ya;rewrite(Ybf(strlit "go")Y6h eq_refl _ _ _ Rotate I);unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Z.
Qed.
Definition tracked_typed_null_row_step `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)h arr count p:=forall s t,reached QG.entry_call start p s ->Ya s(strlit "node")(n2w 0) ->Ya s(strlit "slot")(n2w 0) ->YcK7 s h ->Ycg4 s h arr count ->evaluate(p,s)=(None,t) ->tracked_typed_null_row_result t h arr count.
Lemma tracked_typed_null_row_decl `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)h arr count k sh e p:k<>strlit "node" ->k<>strlit "slot" ->k<>strlit "go" ->k<>strlit "result" ->k<>strlit "key" ->k<>strlit "klen" ->k<>strlit "level" ->k<>strlit "vptr" ->k<>strlit "vlen" ->tracked_typed_null_row_step start h arr count p ->tracked_typed_null_row_step start h arr count(Dec k sh e p).
Proof.
intros N S G R K L V A B Next s t At Node Slot Own Source E;destruct(YvJ _ _ _ _ _ _ _ _ At E)as(v&z&_&Site&Run& ->).
destruct(Next _ _ Site ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence)ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence) (YcKA _ _ _ v K L V Own) (Ycg5 _ _ _ _ _ v A B Source)Run)as(r&Res&Ready&Off).
exists r;split;[now apply Ycw|split;[exact Ready|apply Ycw;assumption]].
Qed.
Theorem tracked_typed_null_indexed_row `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)h arr count:mapped start ->base_addr start=n2w sourceBase ->tracked_typed_null_row_step start h arr count Ydw.
Proof.
intros M B;unfold Ydw,outer_step;cbn[first_loop Yh guestFn__mpt_insert_node body].
do 4(apply tracked_typed_null_row_decl;[discriminate|discriminate|discriminate|discriminate|discriminate|discriminate|discriminate|discriminate|discriminate|]).
intros s t Site Node Slot Own Source E;destruct(Ya1 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya1 _ _ _ _ Rest)as(last&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as ChoSite.
destruct(YcZ _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Nd:Ya en(strlit "node")(n2w 0))by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
pose proof(branch_guard en _(n2w 0)(n2w 0)Nd)as Test;rewrite(Yrb _ _ _ _ Test)in Choice.
pose proof(reached_child _ _ _ _ _ _ ChoSite(branch_run _ _ _ en _ Test))as Leaf.
assert(Ref:YcK7 en h)by(eapply YcKA;[discriminate|discriminate|discriminate|exact Own]).
assert(Src:Ycg4 en h arr count)by(unfold en;apply Ycg5;[discriminate|discriminate|exact Source]).
destruct Src as(ptr&len&Ptr&Len&Good&V&Room).
destruct(tracked_assigning_typed_path_leaf start en last h(strlit "r")ptr len arr count M B Leaf Ref Ptr Len Good V Room Choice)as(r&R&Typed&Vlast).
pose proof(conj(returned_field_snapshot last h r Typed)Vlast)as Ready.
pose proof(evaluate_code_invariant _ _ _ _ Choice)as Code.
apply(tracked_typed_null_relink last t h arr count r);[rewrite Code;exact(YJ _ _(proj1 M)_ _ Leaf)| |exact R|exact Ready| |exact Tail].
- unfold Ya;lazymatch type of Choice with evaluate(?p,_)=_=>rewrite(Ybf(strlit "slot")p eq_refl _ _ _ Choice I)end;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Slot.
- unfold inactive,Ya;lazymatch type of Choice with evaluate(?p,_)=_=>rewrite(Ybf(strlit "go")p eq_refl _ _ _ Choice I)end;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qdxd.
Module Qdxe.
Import QaTo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QdM QmQ Qiz.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ Qf1 QmA QdP Qnt Qa6R QdM Qa1 QfB QaM0 QaM1 QaU6 QaTx Qdxd QdxY QaU7.
Lemma tracked_one_typed_insertion_row `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(While Yev Ydw)s ->Ya s(strlit "node")(n2w 0) ->Ya s(strlit "slot")(n2w 0) ->Ya s(strlit "go")(n2w 1) ->YcK7 s h ->Ycg4 s h arr count ->evaluate(While Yev Ydw,s)=(None,t) ->tracked_typed_null_row_result t h arr count.
Proof.
intros M B At Nd Slot Go Own Source E;assert(G:eval s Yev=Some(ValWord(n2w 1)))by(cbn[Yev Yv8 eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(Ydw,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(YfQ Ydw eq_refl _ _ _ Row)as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start Ydw(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(tracked_typed_null_indexed_row start h arr count M B(dec_clock s)u Site Nd Slot Own Source Row)as(r&R&Ready&Off).
assert(Stop:eval u Yev=Some(ValWord(n2w 0)))by(unfold inactive,Ya in Off;cbn[Yev Yv8 eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as<-;exists r;auto.
Qed.
Theorem tracked_typed_empty_insertion `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h arr count ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn__mpt_insert_node)s ->Ya s(strlit "node")(n2w 0) ->YcK7 s h ->Ycg4 s h arr count ->evaluate(Yh guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\returned_node_fields t h r/\Yg5 t arr h count.
Proof.
intros M B At Nd Own Source Run;rewrite insertion_prologue_checked in Run,At;unfold Yb1e,Yb1d in Run,At.
do 3(lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_=>let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&Read&BodyRun& ->);injection Read as<-;pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl))as Next;clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
unfold Yb1c in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While Yev Ydw,entry))as[[o|]u]eqn:Loop.
- injection Run as ->_;exact(False_rect _(YfQ(While Yev Ydw)eq_refl _ _ _ Loop)).
- pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Site.
assert(N:Ya entry(strlit "node")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd).
assert(Buf:YcK7 entry h)by(unfold entry;apply YcKA;[discriminate|discriminate|discriminate|];apply YcKA;[discriminate|discriminate|discriminate|];apply YcKA;[discriminate|discriminate|discriminate|exact Own]).
assert(Src:Ycg4 entry h arr count)by(unfold entry;repeat(apply Ycg5;[discriminate|discriminate|]);exact Source).
destruct(tracked_one_typed_insertion_row start entry u h arr count M B Site N ltac:(reflexivity)ltac:(reflexivity)Buf Src Loop)as(r&R&Ready&Off).
destruct(Ymd u _(Var Local(strlit "result"))r ret R Run)as(-> & ->);exists r;auto.
Qed.
End Qdxe.
Module Qdxf.
Import QaTo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ Qm5.
Import Parameters.
Import QmQ Qtu Qm5 QaP.
Import Parameters.
Import Qm5 QmQ Qf1.
Import QaX QAd QbJ Qtu QRu Qf1 QdP QZe QaL0.
Import QaLs QaLx QaM0 QaLv QaM4 QaU7 QaU6 QaTx QaTt Qdxe QdxY QdxV QaU8.
Lemma tracked_typed_empty_insert_update `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yso s ->Ya s(strlit "m")h ->Ya s(strlit "root")(n2w 0) ->YKC s h ->Ycg4 s h arr count ->evaluate(Yso,s)=(None,t) ->exists r,Ya t(strlit "m")h/\Ya t(strlit "root")r/\returned_node_fields t h r/\Yg5 t arr h count.
Proof.
intros M B At H Old Own(vp&vl&P&L&Good&V&Room)E;destruct(Yqi _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YAW;exact E]]]. }
assert(D:FLOOKUP Yi(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn__mpt_insert_node,One)))by(vm_compute;reflexivity).
destruct(YcK1 s h Own)as(key&len&Pair&Buffer).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;rewrite Old,Pair in Args.
rewrite P,L in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")(n2w 0))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Key:YcK7 entry h).
{ exists key,len,(n2w 0);unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST.
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[apply N.le_0_l|exact Buffer]]]]. }
assert(Src:Ycg4 entry h arr count).
{ exists vp,vl;split;[|split;[|exact(conj Good(conj V Room))]];unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
destruct(tracked_typed_empty_insertion start entry z h arr count v M B Visit N Key Src Run)as(r& -> &Fields&Keep).
exists r;split;[|split;[|exact(conj Fields Keep)]];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact H|reflexivity].
Qed.
Lemma tracked_typed_empty_delete_update `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YyD s ->Ya s(strlit "m")h ->Ya s(strlit "root")(n2w 0) ->Yg5 s arr h count ->evaluate(YyD,s)=(None,t) ->exists r,Ya t(strlit "m")h/\Ya t(strlit "root")r/\returned_node_fields t h r/\Yg5 t arr h count.
Proof.
intros M B At H Old Own E;destruct(Yqi _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YAW;exact E]]]. }
change(OPT_MMAP(eval s)Y22=Some vs)in Args;unfold Y22 in Args.
lazymatch type of Args with OPT_MMAP _[?r;?a;?b;?c]=_=>cbn[OPT_MMAP]in Args;change(eval s r)with(FLOOKUP(locals s)(strlit "root"))in Args;rewrite Old in Args;destruct(eval s a),(eval s b),(eval s c);try discriminate Args;injection Args as<- end.
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),delete_wrapper_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")(n2w 0))by(unfold entry,Ya;cbn[YN4 set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcJx entry z v(YJ _ _(proj1 M)_ _ Visit)N Run)as(-> &Mem&G).
exists(n2w 0);split;[|split];try solve[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact H|reflexivity] ||assumption||reflexivity].
split;[apply null_returned_node_fields|change(Yg5 z arr h count);unfold Yg5;rewrite Mem;exact Own].
Qed.
Lemma tracked_typed_empty_path_arm `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YwN s ->Ya s(strlit "m")h ->Ya s(strlit "root")(n2w 0) ->YKC s h ->Ycg4 s h arr count ->evaluate(YwN,s)=(None,t) ->exists r,Ya t(strlit "m")h/\Ya t(strlit "root")r/\typed_returned_node t h r/\Yg5 t arr h count.
Proof.
intros M B Site Handle Root Forest Src E.
pose proof(YcKK start s t h M B Site Handle Root Forest E)as(q&Hw&Q&Tree).
let g:=eval hnf in YwN in lazymatch g with If ?guard _ _=>change(evaluate(If guard YyD Yso,s)=(None,t))in E end.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of E with context[eval s ?g]=>set(guard:=g)in*end.
destruct(eval s guard)as[[[w]| |]|]eqn:G;try discriminate E.
assert(Parent:reached QG.entry_call start(If guard YyD Yso)s)by(exact Site).
pose proof(reached_child _ _ _ _ _ _ Parent(branch_run guard YyD Yso s w G))as At.
assert(Fields:exists r,Ya t(strlit "m")h/\Ya t(strlit "root")r/\returned_node_fields t h r/\Yg5 t arr h count).
{ destruct(negb _)eqn:Side.
- destruct Src as(ptr&len&_&_&_&V&_);exact(tracked_typed_empty_delete_update start s t h arr count M B At Handle Root V E).
- exact(tracked_typed_empty_insert_update start s t h arr count M B At Handle Root Forest Src E). }
destruct Fields as(r&_&R&Data&V);unfold Ya in R,Q;rewrite Q in R;injection R as<-.
exists q;exact(conj Hw(conj Q(conj(join_returned_node_fields t h q Tree Data)V))).
Qed.
End Qdxf.
Module Qdxg.
Import QaTo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP Qp9.
Import Parameters.
Import Qp9 QmQ Qf1.
Import QaX QAd QbJ QXt Qax QyZ QPO Qgq.
Import QaLS QaQ8 QaU3 QaSo QaSr Qac Qdxa Qdx0 QaU9.
Definition tracked_retained_typed_root `{pair_check:DescriptorPairCheck} {F}(s t:state 64 F)h hp live kinds r kind arr count:=exists next more ks,Ydo t h next more ks/\indexed_node_data t h more ks/\Yg5 t arr h count/\more r/\ks r=kind/\ (forall n,live n ->more n/\ks n=kinds n) /\(forall key len,Yeb s h hp live kinds key len ->Yeb t h next more ks key len).
Theorem tracked_tail_typed_extension `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds x y z nib len child arr count ret:let args:=[x;y;z]in let call:=panLang.Call None(strlit "node_new_ext")args in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start call s ->Ydo s h hp live kinds ->Yeb s h hp live kinds nib len ->YfG live child ->eval s x=Some(ValWord nib) ->eval s y=Some(ValWord len) ->eval s z=Some(ValWord child) ->indexed_node_data s h live kinds ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(call,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\tracked_retained_typed_root s t h hp live kinds hp extension_block arr count.
Proof.
intros args call M B At Pool Buf Valid X Y Z Data Descs RoomD E.
destruct(YcJ7 s t _ args ret E)as(vs&pc&ls&rt&u&A&L&Run&MG).
assert(Tick:clock s<>0).
{ intro Zero;unfold call in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L,Zero in E;discriminate. }
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;tauto]. }
assert(End:t=set_locals(locals t)u).
{ unfold call in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L,(proj2(N.eqb_neq _ _)Tick),fix_clock_evaluate,Run in E.
destruct(negb _)in E;[discriminate|];injection E as<-;reflexivity. }
unfold args in A;cbn[extra.OPT_MMAP]in A;rewrite X,Y,Z in A;injection A as<-.
assert(D:FLOOKUP Yi(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(Yh guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YJ _ _(proj1 M)_ _ At),D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(N:Ya entry(strlit "nib")nib/\Ya entry(strlit "nlen")len/\Ya entry(strlit "child")child).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct N as(N&Len&Ch).
pose proof Pool as(_&_&_&Heap&_&_&Room&_&_&_&_&Blocks&_).
destruct(YMy start entry(Yh guestFn_node_new_ext)M B eq_refl Site)as(base&PH&Lo&Cap&Al).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in PH;rewrite Heap in PH;injection PH as<-.
pose proof(path_mapped _ _ _ _ M Site)as Me.
assert(Ne:child<>hp).
{ intro Eq;subst child;destruct Valid as[Zero|In];[subst hp;change(2701131776<=0)in Lo;lia|pose proof(proj1 Blocks hp In);pose proof(YkH(kinds hp));lia]. }
destruct(fresh_indexed_extension_data entry u h hp live kinds nib len child ret Me Heap(conj Lo Cap)Al Blocks Data Ne N Len Ch Run)as(_&More).
assert(Sc:Yzs(List.map strlit["nib";"nlen";"child"])entry)by(intros k[<-|[<-|[<-|[]]]];eexists;eassumption).
pose proof(YaAR entry u hp ret(proj1 Me)Heap Cap Sc Run)as Fresh.
pose proof(Ycg3 entry u h hp arr count 56 ret Fresh Descs RoomD ltac:(lia))as Ds.
destruct(YcYK start entry u h hp live kinds nib len child ret M B Site Pool Buf N Len Ch Valid Run)as(R&P&Buf1).
rewrite End;split;[exact R|exists(Yac hp(n2w 56)),(fun x=>live x \/x=hp),(Yf4 kinds hp extension_block)].
split;[exact P|split;[exact More|split;[exact Ds|split;[right;reflexivity|split]]]].
- unfold Yf4;destruct(decide _);congruence.
- split;[|exact Buf1];intros n In;split;[left;exact In|unfold Yf4;destruct(decide _)as[->|_];[pose proof(proj1 Blocks hp In);pose proof(YkH(kinds hp));lia|reflexivity]].
Qed.
End Qdxg.
Module Qdxh.
Import QaTo.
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
Import QN QT Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIo.
Import QaSr QaSo QyZ QaP QwY Qqd Qdx0.
Import Parameters SourceSemantics.
Import alignment.
Import QaUA QgJ QaUB.
Theorem tracked_write_indexed_child `{pair_check:DescriptorPairCheck} {F}(s t:state 64 F)h(hp:word64)live kinds owner off child arr count:Yjl(w2n hp)live kinds ->live owner ->32<=off ->off+8<=YcX(kinds owner) ->Y2A kinds live(owner+n2w off)%w ->child<>owner -> (forall a,memory t a=if decide(a=(owner+n2w off)%w)then Word child else memory s a) ->indexed_node_data s h live kinds ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->w2n h<=w2n owner ->indexed_node_data t h live kinds/\Yg5 t arr h count.
Proof.
intros Blocks I Lo B Link Ne W(V&Cache&E)Descs Size Low.
pose proof(w2n_lt hp)as Dim;pose proof(proj1 Blocks owner I)as Fo.
assert(Other:forall a,a<>(owner+n2w off)%w ->memory t a=memory s a)by(intros;rewrite W;destruct(decide _);congruence).
assert(Same:forall n k,live n ->k+8<=YcX(kinds n) ->(n+n2w k)%w=(owner+n2w off)%w ->n=owner/\k=off).
{ intros n k J Bound Eq;pose proof(proj1 Blocks n J);apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia.
destruct(decide(n=owner))as[->|Away];[split;[reflexivity|lia]|destruct(proj2 Blocks n owner J I Away);lia]. }
split.
- split;[exact(Ycg7 s t hp h(owner+n2w off)%w live kinds Blocks Link Other V)|split].
+intros n J;destruct(Cache n J)as(A&D&Bound);split;[exact A|split;[exact D|]];rewrite Other;[exact Bound|].
intro Eq;destruct(Same n 16 J ltac:(pose proof(YkH(kinds n));lia)Eq);lia.
+intros n J;specialize(E n J);destruct(kinds n)eqn:K;try exact E.
*rewrite W;destruct(decide _)as[Eq|_];[destruct(Same n 48 J ltac:(rewrite K;cbn;lia)Eq)as[->_];exact Ne|exact E].
*intros i Small;unfold YkV,QwY.slot_address;rewrite W;destruct(decide _)as[Eq|_];[|exact(E i Small)].
destruct(Same n(32+i*8)J ltac:(rewrite K;change(32+i*8+8<=176);lia)Eq)as[->_];exact Ne.
- assert(Older:forall a,w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Bound;apply Other;intro Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by lia;lia. }
intros j J;destruct(Descs j J)as(p&l&P&L&R);exists p,l;unfold Ypl in*.
rewrite !Older by(rewrite Yo;pose proof(w2n_lt h);lia);auto.
Qed.
End Qdxh.
Module Qdxi.
Import QaTo.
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
Import QN QT QU Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIo.
Import QaSr Qf8 QaSs QyZ QaP Qqd Qdx0.
Import Parameters SourceSemantics.
Import alignment.
Import QaUC Qk7 QgJ QaUD.
Theorem tracked_replace_indexed_node_data `{pair_check:DescriptorPairCheck} {F}(s u t:state 64 F)h(hp:word64)live kinds node off key vk lk ptr len arr count:Yjl(w2n hp)live kinds ->live node ->YTk(kinds node)=Some off ->indexed_node_data s h live kinds ->YmE h ptr len ->Ya s key node ->Ya s vk ptr ->Ya s lk len ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->w2n h<=w2n node ->evaluate(panLang.Store(increment key(n2w off))(Var Local vk),s)=(None,u) ->evaluate(panLang.Store(increment key(n2w(off+8)))(Var Local lk),u)=(None,t) ->indexed_node_data t h live kinds/\Yg5 t arr h count.
Proof.
intros Blocks I Kind(V&Cache&E)Range Node P L Descs Size Low A B.
pose proof(Ycg9 s u t h hp live kinds node off key vk lk ptr len Blocks I Kind V Range Node P L A B)as New.
destruct(header_store s u key node off(Var Local vk)ptr Node P A)as(Lu&_&W1).
assert(Nu:Ya u key node)by(unfold Ya;rewrite Lu;exact Node).
assert(Lu':Ya u lk len)by(unfold Ya;rewrite Lu;exact L).
destruct(header_store u t key node(off+8)(Var Local lk)len Nu Lu' B)as(_&_&W2).
assert(W:forall a,~YcdU kinds live a ->memory t a=memory s a).
{ intros a No;rewrite W2;destruct(decide _)as[->|_];[exfalso;apply No;exists node,off;auto|].
rewrite W1;destruct(decide _)as[->|_];[exfalso;apply No;exists node,off;auto|reflexivity]. }
assert(G:forall a,Y2A kinds live a ->memory t a=memory s a)by(intros a Cell;apply W;exact(YceQ hp live kinds h Blocks a Cell)).
split.
- split;[exact New|split].
+intros n In;destruct(Cache n In)as(Al&D&Sz);rewrite W;[auto|exact(YcgA hp live kinds Blocks n In)].
+intros n In;specialize(E n In);destruct(kinds n)eqn:K;try exact E.
*rewrite G;[exact E|exists n;split;[exact In|right;rewrite K;reflexivity]].
*intros i Lim;unfold YkV;rewrite G;[exact(E i Lim)|exists n;split;[exact In|right;rewrite K;exists i;auto]].
- assert(Older:forall a,w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Hi;pose proof(proj1 Blocks node I);pose proof(Ycg8 _ _ Kind);pose proof(w2n_lt hp).
rewrite W2;destruct(decide _)as[Eq|_];[apply(f_equal w2n)in Eq;rewrite Yo in Eq by lia;lia|].
rewrite W1;destruct(decide _)as[Eq|_];[apply(f_equal w2n)in Eq;rewrite Yo in Eq by lia;lia|reflexivity]. }
intros j J;destruct(Descs j J)as(p&l&Pj&Lj&Good);exists p,l;unfold Ypl in*.
rewrite !Older by(rewrite Yo;pose proof(w2n_lt h);lia);auto.
Qed.
End Qdxi.
Module Qdxj.
Import QaTo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaB QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP QwY.
Import Parameters.
Import QmQ Qgn QaB QaH Qf1.
Import QaX QAd QaM QbJ QXt Qax QyZ Q4t QPO QaMB QaMC QaLV QaKO QaKP QaKN QaKM QaMD QEv QVo QVc QaU3 QaUB QaUD QaH Qf8 QaSr Qac Qdxa Qdxh Qdxi Qdx0 QaUE.
Definition tracked_typed_attachment_post `{pair_check:DescriptorPairCheck} {F}(s t:state 64 F)h hp live kinds br arr count:=exists next more ks,Ydo t h next more ks/\indexed_node_data t h more ks/\Yg5 t arr h count/\more br/\ks br=branch_block/\locals t=locals s/\ (forall n,live n ->more n/\ks n=kinds n) /\ forall k l,Yeb s h hp live kinds k l ->Yeb t h next more ks k l.
Theorem tracked_typed_terminal_post `{pair_check:DescriptorPairCheck} {F}(s t:state 64 F)h hp live kinds br v vl ptr size arr count:Ydo s h hp live kinds ->live br ->kinds br=branch_block ->Ya s(strlit "br")br ->Ya s v ptr ->Ya s vl size ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YcDW(strlit "br")v vl,s)=(None,t) ->tracked_typed_attachment_post s t h hp live kinds br arr count.
Proof.
intros Pool In Kind Br V L Data Range Descs Size Run;pose proof Pool as(out&dst&sec&_&_&_&_&_&_&Above&_&Blocks&Graph&_).
destruct(Ya1 _ _ _ _ Run)as(u&A&B).
destruct(YcJB s u t(w2n hp)kinds live br(strlit "br")v vl ptr size ltac:(pose proof(w2n_lt hp);lia)Blocks In Kind Graph Br V L A B)as(Post&G&Loc&Away).
assert(W:QaP.YvP(QaM8.YcKT br[160;168])(memory s)(memory t)).
{ intros a No;apply Away;intro Eq;apply No;[exists 160|exists 168];split;try exact Eq;cbn;tauto. }
assert(Off:forall off,List.In off[160;168] ->off+8<=YcX(kinds br) /\(Yua(kinds br)->off<>32/\off<>40)).
{ intros off[<-|[<-|[]]];rewrite Kind;split;[cbn;lia|intros;split;discriminate|cbn;lia|intros;split;discriminate]. }
destruct(YcKZ s t h hp live kinds br[160;168]_ Pool In Off Run G Post W)as(End&Keep).
destruct(tracked_replace_indexed_node_data s u t h hp live kinds br 160(strlit "br")v vl ptr size arr count Blocks In ltac:(rewrite Kind;reflexivity)Data Range Br V L Descs Size ltac:(specialize(Above br In);lia)A B)as(New&KeepD).
exists hp,live,kinds;split;[exact End|split;[exact New|split;[exact KeepD|]]];split;[exact In|split;[exact Kind|split;[exact Loc|split;[auto|exact Keep]]]].
Qed.
Theorem tracked_typed_attached_paths `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds br lf k l v vl key len ptr size arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(YcDV lf k l v vl)s ->Ydo s h hp live kinds ->live br ->kinds br=branch_block ->Ya s(strlit "br")br ->Ya s k key ->Ya s l len ->Ya s v ptr ->Ya s vl size ->lf<>strlit "br" ->lf<>k ->len<>n2w 0 ->Yeb s h hp live kinds key len ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YcDV lf k l v vl,s)=(None,t) ->tracked_typed_attachment_post s t h hp live kinds br arr count.
Proof.
intros M B At Pool In Kind Br K L V VL FB FK Nz Buf Data Range Descs Size Run.
destruct(YBo _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&ret&z&u&Args&Look&Enter&Alloc&_&Site&Write& ->).
cbn[YcDU extra.OPT_MMAP eval]in Args;rewrite K,L,V,VL in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some(List.map(fun k=>(strlit k,One))["nib";"nlen";"vptr";"vlen"],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(A:Ya en(strlit "nib")(key+n2w 1)%w/\Ya en(strlit "nlen")(len-n2w 1)%w/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;f_equal;try word_ring. }
destruct A as(Ni&Ln&Pt&Sz).
pose proof Pool as(_&_&_&H&_&_&Room&_&_&Above&_&Blocks&_).
destruct(YMy start en(Yh guestFn_node_new_leaf)M B eq_refl Enter)as(base&H0&Lo&Cap&Al).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in H0;rewrite H in H0;injection H0 as<-.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(fresh_indexed_leaf_data en z h hp live kinds _ _ ptr size ret Me H(conj Lo Cap)Al ltac:(lia)Blocks Data Range Ni Ln Pt Sz Alloc)as(_&More).
assert(Sc:Yzs(List.map strlit["nib";"nlen";"vptr";"vlen"])en)by(intros name[<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
pose proof(Y3C en z hp ret(proj1 Me)H Cap Sc Alloc)as Fresh.
pose proof(Ycg3 en z h hp arr count 64 ret Fresh Descs Size ltac:(lia))as Dz.
destruct(YcKY start en z h hp live kinds _ _ ptr size ret M B Enter Pool(YcKd s h hp live kinds key len Nz Buf)Ni Ln Pt Sz Alloc)as(-> &New&Keep).
lazymatch type of Write with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Keys:Ya after lf hp/\Ya after(strlit "br")br/\Ya after k key).
{ unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence. }
destruct Keys as(Leaf&N&Key).
destruct(Keep key len Buf)as((Alt&_) &_);destruct Alt as[Bad|(Fit&Bytes)];[contradiction|].
assert(Pos:0<w2n len)by(destruct(N.eq_dec(w2n len)0)as[Z|];[exfalso;apply Nz;rewrite<-(n2w_w2n len),Z;reflexivity|lia]).
specialize(Bytes 0 Pos);rewrite(proj1 WORD_ADD_0)in Bytes.
destruct(YboF after key Bytes)as(i&I&Byte).
pose proof(YcDS after _ _ br key i N Key Byte)as Addr.
pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_& (FitOld&_) &_).
assert(Old:forall n,live n ->Yf4 kinds hp leaf_block n=kinds n).
{ intros n Hn;unfold Yf4;destruct(decide _)as[->|];[|reflexivity];specialize(FitOld _ Hn);destruct(kinds hp);cbn in FitOld;lia. }
destruct(YcKa after u h(Yac hp(n2w 64))(fun x=>live x \/x=hp)(Yf4 kinds hp leaf_block)br i hp _(Var Local lf)New(or_introl In) (eq_trans(Old br In)Kind)I(or_intror(or_intror eq_refl))Addr Leaf Write)as(Post&Frame).
pose proof New as(_&_&_&_&_&_&_&_&_&_&_&Blocks' &_).
pose proof(YbS after u _(Var Local lf)_ hp Addr Leaf Write)as(_&Stored&Else).
assert(Cells:forall a,memory u a=if decide(a=QwY.slot_address br i)then Word hp else memory after a)by(intros;destruct(decide _)as[->|Ne];[exact Stored|apply Else;exact Ne]).
pose proof(Old br In)as BrKind;rewrite Kind in BrKind.
destruct(tracked_write_indexed_child after u h(Yac hp(n2w 64))(fun x=>live x \/x=hp)(Yf4 kinds hp leaf_block)br(32+i*8)hp arr count Blocks' (or_introl In)ltac:(lia)ltac:(rewrite BrKind;change(32+i*8+8<=176);lia)ltac:(exists br;split;[left;exact In|right;rewrite BrKind;exists i;auto])ltac:(intro Eq;subst br;specialize(FitOld hp In);rewrite Kind in FitOld;change(w2n hp+176<=w2n hp)in FitOld;lia)Cells More Dz Size ltac:(specialize(Above br In);lia))as(Final&Dend).
exists(Yac hp(n2w 64)),(fun x=>live x \/x=hp),(Yf4 kinds hp leaf_block).
split;[exact Post|split;[exact Final|split;[exact Dend|]]];split;[left;exact In|split;[rewrite Old by exact In;exact Kind|split]].
- destruct(Ybl _ _ _ _ Write)as(Loc&_);unfold YcU;cbn[locals set_locals];rewrite Loc;unfold after;cbn[set_var set_locals locals];apply YbUL.
- split;[intros n Hn;split;[left|apply Old];exact Hn|intros k' l' Buffer;exact(Frame k' l'(Keep k' l' Buffer))].
Qed.
Theorem tracked_typed_split_step `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds br lf k l v vl key len ptr size arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(YXj lf k l v vl)s ->Ydo s h hp live kinds ->live br ->kinds br=branch_block ->Ya s(strlit "br")br ->Ya s k key ->Ya s l len ->Ya s v ptr ->Ya s vl size ->lf<>strlit "br" ->lf<>k ->Yeb s h hp live kinds key len ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YXj lf k l v vl,s)=(None,t) ->tracked_typed_attachment_post s t h hp live kinds br arr count.
Proof.
intros M B At Pool In Kind Br K L V VL FB FK Buf Data Range Descs Size Run.
pose proof(branch_guard s l len(n2w 0)L)as G;unfold YXj in At,Run.
destruct(bool_decide(len=n2w 0))eqn:Z.
- rewrite(Yrb _ _ _ _ G)in Run;exact(tracked_typed_terminal_post s t h hp live kinds br v vl ptr size arr count Pool In Kind Br V VL Data Range Descs Size Run).
- rewrite(Ym2 _ _ _ _ G)in Run;pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Side.
eapply(tracked_typed_attached_paths start s t h hp live kinds br lf k l v vl key len ptr size arr count);try eassumption.
intro E;assert(T:bool_decide(len=n2w 0)=true)by(apply bool_decide_spec;exact E);congruence.
Qed.
End Qdxj.
Module Qdxk.
Import QaTo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ QXt QyZ QPO QdA QaMB QaKP QMc QaD QaKS QaUE QaSr QaU3 QaU0 Qac Qdxj Qdx0 QdxZ QaUF.
Lemma tracked_typed_named_step `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds br lf k l v vl arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(YXj lf k l v vl)s ->Ydo s h hp live kinds ->live br ->kinds br=branch_block ->Ya s(strlit "br")br ->lf<>strlit "br" ->lf<>k ->YcgB s h hp live kinds k l v vl ->indexed_node_data s h live kinds ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YXj lf k l v vl,s)=(None,t) ->tracked_typed_attachment_post s t h hp live kinds br arr count.
Proof.
intros M B Site P In Kind Br FB FK(key&len&ptr&size&K&L&V&VL&Buf&Range)Data Desc Size Run.
exact(tracked_typed_split_step start s t h hp live kinds br lf k l v vl key len ptr size arr count M B Site P In Kind Br K L V VL FB FK Buf Data Range Desc Size Run).
Qed.
Theorem tracked_two_leaf_typed_paths `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds arr count ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start split_body s ->Ydo s h hp live kinds ->YcgB s h hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1") ->YcgB s h hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2") ->indexed_node_data s h live kinds ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(split_body,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\exists next more ks,Ydo t h next more ks/\indexed_node_data t h more ks/\Yg5 t arr h count/\more hp/\ks hp=branch_block/\ (forall n,live n ->more n/\ks n=kinds n) /\forall key len,Yeb s h hp live kinds key len ->Yeb t h next more ks key len.
Proof.
intros M B At Pool First Second Data Descs Size Run.
destruct(Yr9 _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&val&z&u&Args&Look&Enter&Alloc&_&Site&Tail& ->).
assert(D:FLOOKUP Yi(strlit "node_new_branch")=Some([],(Yh guestFn_node_new_branch,One)))by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "node_new_branch")vs=Some(pc,(ls,rt)))in Look.
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof Pool as(_&_&_&Heap&_&_&Room&_&_&_&_&Blocks&_).
destruct(YMy start en(Yh guestFn_node_new_branch)M B eq_refl Enter)as(base&PH&Lo&Cap&Al).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in PH;rewrite Heap in PH;injection PH as<-.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(fresh_indexed_branch_data en z h hp live kinds val Me Heap(conj Lo Cap)Al Blocks Data Alloc)as(_&NewData).
pose proof(YaGo en z hp val(proj1 Me)Heap Cap Al Alloc)as Fresh.
pose proof(Ycg3 en z h hp arr count 176 val Fresh Descs Size ltac:(lia))as Dz.
destruct(YcKX start en z h hp live kinds val M B Enter Pool Alloc)as(-> &New&Keep).
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Loc:forall name w,name<>strlit "br" ->Ya s name w ->Ya entry name w).
{ intros name w Ne W;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Br:Ya entry(strlit "br")hp)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(one:=YXj(strlit "lf1")(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
set(two:=YXj(strlit "lf2")(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
change(evaluate(Seq one(Seq two(panLang.Return(Var Local(strlit "br")))),entry)=(Some(panSem.Return ret),u))in Tail.
change(reached QG.entry_call start(Seq one(Seq two(panLang.Return(Var Local(strlit "br")))))entry)in Site.
destruct(YaE one _ entry u ret eq_refl Tail)as(x&A&T1).
destruct(YaE two _ x u ret eq_refl T1)as(y&B2&End).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as At1.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ A))as Rest.
pose proof(reached_child _ _ _ _ _ _ Rest(seq_left_run _ _ _))as At2.
set(h0:=Yac hp(n2w 176));set(live0:=fun n=>live n \/n=hp);set(ks0:=Yf4 kinds hp branch_block).
assert(R:live0 hp)by(right;reflexivity).
assert(T:ks0 hp=branch_block)by(unfold ks0,Yf4;destruct(decide _);congruence).
assert(F1:YcgB entry h h0 live0 ks0(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
{ eapply YcgC;[exact First| |exact Keep];intros name w[<-|[<-|[<-|[<-|[]]]]];apply Loc;discriminate. }
assert(F2:YcgB entry h h0 live0 ks0(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ eapply YcgC;[exact Second| |exact Keep];intros name w[<-|[<-|[<-|[<-|[]]]]];apply Loc;discriminate. }
destruct(tracked_typed_named_step start entry x h h0 live0 ks0 hp _ _ _ _ _ arr count M B At1 New R T Br ltac:(discriminate)ltac:(discriminate)F1 NewData Dz Size A)as(h1&live1&ks1&P1&Data1&Desc1&R1&T1' &L1&Old1&Keep1).
assert(Bx:Ya x(strlit "br")hp)by(unfold Ya;rewrite L1;exact Br).
assert(X2:YcgB x h h1 live1 ks1(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ eapply YcgC;[exact F2| |exact Keep1];intros name w _ W;unfold Ya;rewrite L1;exact W. }
destruct(tracked_typed_named_step start x y h h1 live1 ks1 hp _ _ _ _ _ arr count M B At2 P1 R1 T1' Bx ltac:(discriminate)ltac:(discriminate)X2 Data1 Desc1 Size B2)as(h2&live2&ks2&P2&Data2&Desc2&R2&T2&L2&Old2&Keep2).
assert(By:Ya y(strlit "br")hp)by(unfold Ya;rewrite L2;exact Bx).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite By in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate].
split;[reflexivity|exists h2,live2,ks2;split;[exact P2|split;[exact Data2|split;[exact Desc2|]]];split;[exact R2|split;[exact T2|split]]].
- intros n H;destruct(Old1 n(or_introl H))as(I&K);destruct(Old2 n I)as(J&L);split;[exact J|rewrite L,K].
unfold ks0,Yf4;destruct(decide _)as[->|];[|reflexivity].
destruct Pool as(out&dst&sec&_&_&_&_&_&_&_&_& (Fit&_) &_);specialize(Fit _ H);destruct(kinds hp);cbn in Fit;lia.
- intros key len Buf;exact(Keep2 key len(Keep1 key len(Keep key len Buf))).
Qed.
End Qdxk.
Module Qdxl.
Import QaTo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import lemmas.
Import Qsy QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ QyZ QPO QMc QaKS QaLU QaLT Qc8 QaMH Qa7S QfB QaU9 QaUF Qf8 QaSr Qdxg Qdxk Qdx0 QaUG.
Theorem tracked_typed_leaf_split_end `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds nib pl child arr count ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YYp s ->Ydo s h hp live kinds ->Yeb s h hp live kinds nib pl ->live child ->Ya s(strlit "ek")nib ->Ya s(strlit "pl")pl ->Ya s(strlit "br")child ->indexed_node_data s h live kinds ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YYp,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r/\(r=child \/r=hp) /\tracked_retained_typed_root s t h hp live kinds r k arr count.
Proof.
intros M B At Pool Buf Valid X Y Z Data Descs Room E.
let p:=eval hnf in YYp in lazymatch p with Seq(If ?g ?c panLang.Skip)?k=>set(guard:=g);set(call:=c);set(last:=k)end.
change(evaluate(Seq(If guard call panLang.Skip)last,s)=(Some(panSem.Return ret),t))in E.
assert(Direct:evaluate(last,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r/\(r=child \/r=hp) /\tracked_retained_typed_root s t h hp live kinds r k arr count).
{ intro R;destruct(Ymd s t(Var Local(strlit "br"))child ret Z R)as(-> & ->);exists child,(kinds child);split;[reflexivity|split;[left;reflexivity|]];exists hp,live,kinds;split;[exact Pool|split;[exact Data|split;[exact Descs|split;[exact Valid|auto 6]]]]. }
pose proof E as Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Choice;cbn[evaluate_body]in Choice.
destruct(eval s guard)as[[[w]| |]|]eqn:G;try discriminate Choice.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run(If guard call panLang.Skip)last s))as AtIf.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run guard call panLang.Skip s w G))as Side.
destruct(negb _)eqn:Sel in Choice,Side.
- destruct(Yb8n s t guard(strlit "node_new_ext")_ last ret E)as[Tail|R];[|now apply Direct].
destruct(tracked_tail_typed_extension start s t h hp live kinds _ _ _ nib pl child arr count ret M B Side Pool Buf(or_intror Valid)X Y Z Data Descs Room Tail)as(R&P);exists hp,extension_block;exact(conj R(conj(or_intror eq_refl)P)).
- rewrite(evaluate_eqn panLang.Skip)in Choice;exact(Direct Choice).
Qed.
Theorem tracked_typed_leaf_split_binding `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds ek el rk rl pl ptr size node arr count ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJ9 s ->Ydo s h hp live kinds ->Yeb s h hp live kinds ek el ->Yeb s h hp live kinds rk rl ->Ya s(strlit "ek")ek ->Ya s(strlit "el")el ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "pl")pl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->w2n pl<=w2n el ->w2n pl<=w2n rl ->live node ->kinds node=leaf_block ->Ya s(strlit "node")node ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YcJ9,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r/\w2n hp<=w2n r/\tracked_retained_typed_root s t h hp live kinds r k arr count.
Proof.
intros M B At Pool Old Incoming Ek El Rk Rl Pl V VL B1 B2 In Kind Node Data Range Desc Room E.
let p:=eval hnf in YcJ9 in lazymatch p with DecCall _ _ _ ?args _=>set(es:=args)end.
change(evaluate(DecCall(strlit "br")One(strlit "_create_branch_from_two_leaves")es YYp,s)=(Some(panSem.Return ret),t))in E.
destruct(Yr9 _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&u&Args&Look&Enter&Run&_&Site&End& ->).
let a:=eval hnf in es in lazymatch a with[?k;?l;?v;?vl;?k2;?l2;?v2;?vl2]=>change(extra.OPT_MMAP(eval s)[k;l;v;vl;k2;l2;v2;vl2]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;destruct(eval s v)as[vp|]eqn:P;[|repeat destruct(eval s _)in Args;discriminate Args];destruct(eval s vl)as[vn|]eqn:Sz;[|repeat destruct(eval s _)in Args;discriminate Args]end.
destruct(Yhi _ _ _ P)as(oldp& ->);destruct(Yhi _ _ _ Sz)as(oldsz& ->).
assert(LoadedValue:forall off val,eval s(panLang.Load One(increment(strlit "node")(n2w off)))=Some(ValWord val) ->val=theWord(memory s(node+n2w off)%w)).
{ intros off word Read;destruct(memory s(node+n2w off)%w)as[w]eqn:Cell;pose proof(Yw2 s node off w(ValWord word)Node Cell Read)as Eq;injection Eq as<-;reflexivity. }
pose proof(LoadedValue 48 oldp P)as OldP;pose proof(LoadedValue 56 oldsz Sz)as OldL.
assert(OldRange:YmE h oldp oldsz).
{ rewrite OldP,OldL;exact(proj2(proj2(proj1 Data node 48 In ltac:(rewrite Kind;reflexivity)))). }
cbn[eval extra.OPT_MMAP]in Args;rewrite Ek,El,Rk,Rl,Pl,V,VL in Args.
change(Some[ValWord(ek+(pl+n2w 0))%w;ValWord(el-pl)%w;ValWord oldp;ValWord oldsz;ValWord(rk+(pl+n2w 0))%w;ValWord(rl-pl)%w;ValWord ptr;ValWord size]=Some vs)in Args;rewrite(proj1 WORD_ADD_0)in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "_create_branch_from_two_leaves")=Some(List.map(fun k=>(strlit k,One))["k1";"l1";"v1";"vl1";"k2";"l2";"v2";"vl2"],(split_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(F1:YcgB en h hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
{ exists(ek+pl)%w,(el-pl)%w,oldp,oldsz;unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exact(conj(Y8I s h hp live kinds ek el pl Old B1)OldRange)]]]]. }
assert(F2:YcgB en h hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ exists(rk+pl)%w,(rl-pl)%w,ptr,size;unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exact(conj(Y8I s h hp live kinds rk rl pl Incoming B2)Range)]]]]. }
destruct(tracked_two_leaf_typed_paths start en z h hp live kinds arr count val M B Enter Pool F1 F2 Data Desc Room Run)as(-> &next&more&ks&Post&MoreData&MoreDesc&Live&ChildKind&Grow&Keep).
lazymatch type of End with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Loc:Ya after(strlit "ek")ek/\Ya after(strlit "pl")pl/\Ya after(strlit "br")hp).
{ unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Loc as(X&Y&Z).
destruct(tracked_typed_leaf_split_end start after u h next more ks ek pl hp arr count ret M B Site Post(Keep ek pl(YcKn s h hp live kinds ek el pl Old B1))Live X Y Z MoreData MoreDesc Room End)as(r&k&R&Age&nh&final&tags&Pf&Df&Vf&Member&Kr&Grow2&Keep2).
assert(Bound:w2n hp<=w2n r)by(destruct Age as[->| ->];[lia|destruct Post as(_&_&_&_&_&_&_&_&_&_&_&Blocks&_);pose proof(proj1 Blocks hp Live);lia]).
exists r,k;split;[exact R|split;[exact Bound|]];exists nh,final,tags;split;[exact Pf|split;[exact Df|split;[exact Vf|]]];split;[exact Member|split;[exact Kr|split]].
- intros n Member0;destruct(Grow n Member0)as(V1&K1);destruct(Grow2 n V1)as(V2&K2);split;[exact V2|congruence].
- intros a l Buf;exact(Keep2 _ _(Keep _ _ Buf)).
Qed.
End Qdxl.
Module Qdxm.
Import QaTo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque guestAst evaluate Yi.
Import QaZ.
Import lemmas.
Import Qrn QmQ.
Import Parameters.
Import QmQ Qt7 QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ QyZ QaD QaL1 Qrn Qax QaL4 Qvj QaM8 QaRB QPO QaUD QaU9 QaSr Qf8 Qdxi Qdxg Qdx0 QaUH.
Lemma tracked_indexed_memory_frame `{pair_check:DescriptorPairCheck} {F}(s t:state 64 F)h live kinds arr count:memory t=memory s ->indexed_node_data s h live kinds ->Yg5 s arr h count ->indexed_node_data t h live kinds/\Yg5 t arr h count.
Proof.
intros W(V&Cache&E)D;split;[split;[rewrite W;exact V|split;[rewrite W;exact Cache|unfold YceN in*;rewrite W;exact E]]|unfold Yg5;rewrite W;exact D].
Qed.
Theorem tracked_returning_leaf_types `{pair_check:DescriptorPairCheck} {F}(s t:state 64 F)h(hp:word64)live kinds n ptr len arr count ret:code s=Yi ->Ya s(strlit "node")n ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->Yjl(w2n hp)live kinds ->live n ->kinds n=leaf_block ->indexed_node_data s h live kinds ->YmE h ptr len ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->w2n h<=w2n n ->evaluate(YPr,s)=(Some(panSem.Return ret),t) ->indexed_node_data t h live kinds/\Yg5 t arr h count.
Proof.
intros C Nd P L Blocks In Kind Data Range Descs Room Low Run;apply YcIB in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&v&z&u&Args&Look&Compare&Tail& ->).
apply YcIB in Tail;rewrite C in Look.
pose proof(YPi(strlit "memeq")eq_refl vs pc ls rt Look(set_locals ls(dec_clock s))z _ C Compare)as Obs.
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Gz:memory entry=memory s)by(exact(f_equal fst Obs)).
assert(V:forall k w,k<>strlit "eq" ->Ya s k w ->Ya entry k w).
{ intros k w Ne W;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(tracked_indexed_memory_frame s entry h live kinds arr count Gz Data Descs)as(De&Ve).
unfold YcI5 in Tail.
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(YaE p q entry u ret eq_refl Tail)as(m&A&Rest)end.
lazymatch type of Rest with evaluate(Seq ?p ?q,_)=_=>destruct(YaE p q m u ret eq_refl Rest)as(fin&B&End)end.
apply return_state in End;subst u.
exact(tracked_replace_indexed_node_data entry m fin h hp live kinds n 48(strlit "node")(strlit "vptr")(strlit "vlen")ptr len arr count Blocks In ltac:(rewrite Kind;reflexivity)De Range(V(strlit "node")n ltac:(discriminate)Nd)(V(strlit "vptr")ptr ltac:(discriminate)P)(V(strlit "vlen")len ltac:(discriminate)L)Ve Room Low A B).
Qed.
Theorem tracked_typed_matched_leaf `{pair_check:DescriptorPairCheck} {F}(s t:state 64 F)h hp live kinds n ptr len arr count ret:code s=Yi ->Ydo s h hp live kinds ->live n ->kinds n=leaf_block ->Ya s(strlit "node")n ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->indexed_node_data s h live kinds ->YmE h ptr len ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YPr,s)=(Some(panSem.Return ret),t) ->ret=ValWord n/\tracked_retained_typed_root s t h hp live kinds n leaf_block arr count.
Proof.
intros C Pool In K Nd P L Data Range Descs Room E;pose proof Pool as(_&_&_&_&_&_&_&_&_&Above&_&Blocks&Graph&_).
pose proof(w2n_lt hp)as Limit;pose proof(proj1 Blocks n In)as Fit;rewrite K in Fit;cbn[YcX]in Fit.
destruct(YcIC s t(w2n hp)kinds live n ptr len ret C ltac:(lia)Blocks In K Graph Nd P L E)as(R&G&Post).
destruct(YcID s t n ptr len ret C Nd P L E)as(_&_&Frame).
assert(Offs:forall off,List.In off[48;56] ->off+8<=YcX(kinds n) /\(Q4t.Yua(kinds n) ->off<>32/\off<>40)).
{ intros off[<-|[<-|[]]];rewrite K;split;[cbn;lia|intros;split;discriminate|cbn;lia|intros;split;discriminate]. }
assert(W:QaP.YvP(YcKT n[48;56])(memory s)(memory t)).
{ intros a No;apply Frame;intro Eq;apply No;[exists 48|exists 56];split;[cbn;tauto|exact Eq|cbn;tauto|exact Eq]. }
destruct(Yca9 s t h hp live kinds n[48;56]YPr _ Pool In Offs E G Post W)as(Pt&Keep).
destruct(tracked_returning_leaf_types s t h hp live kinds n ptr len arr count ret C Nd P L Blocks In K Data Range Descs Room ltac:(specialize(Above n In);lia)E)as(New&Ds).
split;[exact R|exists hp,live,kinds;split;[exact Pt|split;[exact New|split;[exact Ds|]]];split;[exact In|split;[exact K|auto]]].
Qed.
End Qdxm.
Module Qdxn.
Import QaTo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qsy Qrn QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ QyZ Q4t QaLp QPO QMc QaMI Qa6I Qa6H QaMJ QBh QaMP Qvj QaUG QaU9 QaUH QaSr Qf8 Qdxl Qdxg Qdxm Qdx0 QaUI.
Theorem tracked_typed_leaf_prefix `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds ek el rk rl ptr size node arr count ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y1v s ->Ydo s h hp live kinds ->Yeb s h hp live kinds ek el ->Yeb s h hp live kinds rk rl ->Ya s(strlit "ek")ek ->Ya s(strlit "el")el ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->live node ->kinds node=leaf_block ->Ya s(strlit "node")node ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Y1v,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r/\w2n hp<=w2n r/\tracked_retained_typed_root s t h hp live kinds r k arr count.
Proof.
intros M B At Pool Old Incoming Ek El Rk Rl V VL Live Knd Node Data Range Descs Room E.
destruct(Yr9 _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&u&Args&Look&Enter&Run&_&Site&End& ->).
pose proof(YJ _ _(proj1 M)_ _ At)as C;rewrite C in Look.
pose proof(YPi(strlit "common_prefix_length")eq_refl vs pc ls rt Look(set_locals ls(dec_clock s))z _ C Run)as Obs.
change(extra.OPT_MMAP(eval s)[Var Local(strlit "ek");Var Local(strlit "el");Var Local(strlit "rk");Var Local(strlit "rl")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Ek,El,Rk,Rl in Args;injection Args as<-.
unfold lookup_code in Look;rewrite Qa6I.prefix_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Al:Ya en(strlit "al")el/\Ya en(strlit "bl")rl)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct(Yb0r en z el rl val C(proj1 Al)(proj2 Al)Run)as(pl& -> &B1&B2).
lazymatch type of End with evaluate(_,?st)=_=>set(after:=st)in*end.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&BE&_).
destruct(YQU s after h hp live kinds(f_equal fst Obs)(f_equal snd Obs)D BE)as(P&K).
assert(Params:Ya after(strlit "ek")ek/\Ya after(strlit "el")el/\Ya after(strlit "rk")rk/\Ya after(strlit "rl")rl/\Ya after(strlit "pl")pl/\Ya after(strlit "vptr")ptr/\Ya after(strlit "vlen")size)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8).
destruct Params as(X&Y&U&V0&Z&P0&L0).
assert(Nd:Ya after(strlit "node")node)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
destruct(tracked_indexed_memory_frame s after h live kinds arr count(f_equal fst Obs)Data Descs)as(Da&Va).
destruct(tracked_typed_leaf_split_binding start after u h hp live kinds ek el rk rl pl ptr size node arr count ret M B Site(P Pool)(K _ _ Old)(K _ _ Incoming)X Y U V0 Z P0 L0 B1 B2 Live Knd Nd Da Range Va Room End)as(r&kind&R&Age&nh&more&ks&Pf&Df&Vf&In&Kind&Grow&Keep).
exists r,kind;split;[exact R|split;[exact Age|]];exists nh,more,ks;split;[exact Pf|split;[exact Df|split;[exact Vf|]]];split;[exact In|split;[exact Kind|split;[exact Grow|intros a l Buf;exact(Keep _ _(K _ _ Buf))]]].
Qed.
Theorem tracked_insert_typed_leaf `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds node rk rl ptr size arr count ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn__insert_into_leaf)s ->Ydo s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Yeb s h hp live kinds rk rl ->Ya s(strlit "node")node ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Yh guestFn__insert_into_leaf,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r/\(r=node \/w2n hp<=w2n r) /\tracked_retained_typed_root s t h hp live kinds r k arr count.
Proof.
intros M B At Pool In Kind Nz Incoming N Rk Rl V VL Data Range Descs Room E.
pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&Paths&High).
pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag.
destruct(memory s(node+n2w 32)%w)as[ek]eqn:K;destruct(memory s(node+n2w 40)%w)as[el]eqn:L.
assert(Path:Yua(kinds node))by(left;exact Kind).
assert(Old:Yeb s h hp live kinds ek el)by(split;[eapply YcJk;eassumption|exact(High node In Path ek el K L)]).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v&u&A&_&At1&E1& ->).
pose proof(Yw2 s node 32 ek v N K A)as ->.
set(a:=set_var(strlit "ek")(ValWord ek)s)in*.
assert(Na:Ya a(strlit "node")node)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 E1)as(v&z&A2&_&Site&Run& ->).
pose proof(Yw2 a node 40 el v Na L A2)as ->.
lazymatch type of Run with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Ls:Ya en(strlit "node")node/\Ya en(strlit "ek")ek/\Ya en(strlit "el")el/\Ya en(strlit "rk")rk/\Ya en(strlit "rl")rl/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size).
{ unfold en,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 9. }
destruct Ls as(Nd&Ek&El&X&Y&P&Ln).
change(evaluate(Seq YPr Y1v,en)=(Some(panSem.Return ret),z))in Run.
change(reached QG.entry_call start(Seq YPr Y1v)en)in Site.
pose proof(YJ _ _(proj1 M)_ _ Site)as C.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YPr,en))as[[r|]mid]eqn:Probe.
- injection Run as -> <-;exists node,leaf_block;destruct(tracked_typed_matched_leaf en mid h hp live kinds node ptr size arr count ret C Pool In Kind Nd P Ln Data Range Descs Room Probe)as(R&New);exact(conj R(conj(or_introl eq_refl)New)).
- destruct(YcL6 en mid C Probe)as(Mem&G&Loc).
pose proof(evaluate_invariants _ _ _ _ Probe)as(D&_&BE&_).
destruct(YQU en mid h hp live kinds Mem G D BE)as(PoolAfter&KeyAfter).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Probe))as Next.
assert(Args:Ya mid(strlit "ek")ek/\Ya mid(strlit "el")el/\Ya mid(strlit "rk")rk/\Ya mid(strlit "rl")rl/\Ya mid(strlit "vptr")ptr/\Ya mid(strlit "vlen")size)by(unfold Ya;rewrite Loc;auto 7).
destruct Args as(X1&Y1&X2&Y2&V1&V2).
assert(Nm:Ya mid(strlit "node")node)by(unfold Ya;rewrite Loc;exact Nd).
destruct(tracked_indexed_memory_frame en mid h live kinds arr count Mem Data Descs)as(Dm&Vm).
destruct(tracked_typed_leaf_prefix start mid z h hp live kinds ek el rk rl ptr size node arr count ret M B Next(PoolAfter Pool)(KeyAfter _ _ Old)(KeyAfter _ _ Incoming)X1 Y1 X2 Y2 V1 V2 In Kind Nm Dm Range Vm Room Run)as(r&tag&R&Age&nh&more&ks&Pf&Df&Vf&Member&Kr&Grow&Keep).
exists r,tag;split;[exact R|split;[right;exact Age|]];exists nh,more,ks;split;[exact Pf|split;[exact Df|split;[exact Vf|]]];split;[exact Member|split;[exact Kr|split;[exact Grow|intros a0 l Buf;exact(Keep _ _(KeyAfter _ _ Buf))]]].
Qed.
End Qdxn.
Module Qdxo.
Import QaTo.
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
Import QN QT QU Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIo.
Import QaSr QaSo QyZ QaP QwY Qqd Qdx0.
Import Parameters SourceSemantics.
Import alignment.
Import QaUA QaKI QKL QFT QaCj QaUJ.
Theorem invalidate_indexed_node {F}(s t:state 64 F)h(hp:word64)live kinds node:code s=Yi ->Yjl(w2n hp)live kinds ->live node ->Ya s(strlit "node")node ->indexed_node_data s h live kinds ->evaluate(YYj,s)=(None,t) ->indexed_node_data t h live kinds.
Proof.
intros C Blocks In N(Val&Cache&Edges)Run;split;[exact(Ycg6 s t hp h node live kinds C Blocks In N Val Run)|].
split.
- intros n I;destruct(Cache n I)as(A&D&Len);split;[exact A|split;[exact D|]].
rewrite(proj2(Ybi6 s t node C N Run));destruct(decide _);[vm_compute;discriminate|exact Len].
- assert(W:forall n off,live n ->32<=off ->off+8<=YcX(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I Lo Hi;pose proof(proj1 Blocks node In);pose proof(proj1 Blocks n I);pose proof(YkH(kinds node));pose proof(w2n_lt hp).
apply(YcDK s t node n(YcX(kinds n))off C N Run);try lia.
destruct(decide(node=n))as[Eq|Ne];[left;exact Eq|right;unfold YbeB;destruct(proj2 Blocks node n In I Ne);lia]. }
intros n I;specialize(Edges n I);destruct(kinds n)eqn:K;try exact Edges.
+rewrite W;[exact Edges|exact I|lia|rewrite K;cbn;lia].
+intros i B;unfold YkV,QwY.slot_address;rewrite W;[exact(Edges i B)|exact I|lia|rewrite K;change(32+i*8+8<=176);lia].
Qed.
End Qdxo.
Module Qdxp.
Import QaTo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaB QjU QQ.
Import lemmas.
Import Qsy QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qgn QaB Qf1.
Import QaX QAd QbJ QyZ QPO QRu Qf1 Qa6F QP6 Qsy QaMR QaUI QaUJ QaU9 QaSr Qf8 QaSo Qdxn Qdxo Qdxg Qdx0 QaUK.
Lemma tracked_assign_typed_leaf `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds node dst x y vp vl rk rl ptr size arr count:let args:=[Var Local(strlit "node");x;y;vp;vl]in let call:=panLang.Call(Some(Some(Local,dst),None))(strlit "_insert_into_leaf")args in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start call s ->Ydo s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Yeb s h hp live kinds rk rl ->eval s x=Some(ValWord rk) ->eval s y=Some(ValWord rl) ->eval s vp=Some(ValWord ptr) ->eval s vl=Some(ValWord size) ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(call,s)=(None,t) ->exists r tag,Ya t dst r/\(r=node \/w2n hp<=w2n r) /\tracked_retained_typed_root s t h hp live kinds r tag arr count.
Proof.
intros args call M B At Pool In Kind Nz N Buf X Y V VL Data Range Descs Room E.
destruct(Yqi _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&L&Run& ->).
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact L|eapply YAW;exact E]]]. }
unfold args in Args;cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "node")))with(FLOOKUP(locals s)(strlit "node"))in Args;rewrite N in Args.
rewrite X,Y,V,VL in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "_insert_into_leaf")=Some(List.map(fun k=>(strlit k,One))["node";"rk";"rl";"vptr";"vlen"],(Yh guestFn__insert_into_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YJ _ _(proj1 M)_ _ At),D in L;destruct(_&&_)%bool eqn:Sh in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Params:Ya en(strlit "node")node/\Ya en(strlit "rk")rk/\Ya en(strlit "rl")rl/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct Params as(Nd&K&Ln&P&Sz).
destruct(tracked_insert_typed_leaf start en z h hp live kinds node rk rl ptr size arr count v M B Site Pool In Kind Nz Buf Nd K Ln P Sz Data Range Descs Room Run)as(r&tag& -> &Age&Post).
exists r,tag;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact(conj Age Post)].
Qed.
Theorem tracked_typed_leaf_dispatch `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds node key len level ptr size arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yq5 s ->Ydo s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Yeb s h hp live kinds(key+level)%w(len-level)%w ->YkA s key len level ptr size ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Yq5,s)=(None,t) ->exists r tag,Ya t(strlit "r")r/\(r=node \/w2n hp<=w2n r) /\tracked_retained_typed_root s t h hp live kinds r tag arr count/\ (forall k w,k<>strlit "r" ->k<>strlit "k" ->Ya s k w ->Ya t k w).
Proof.
intros M B At Pool In Kind Nz N Buf(Ky&Ln&Le&V&VL)Data Range Descs Room E;pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&_);pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag;change(theWord(memory s node)=n2w 1)in Tag;pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof(branch_guard s _ node(n2w 0)N)as G;destruct(bool_decide(node=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
let p:=eval hnf in Yq5 in lazymatch p with If ?g ?yes ?no=>change(evaluate(If g yes no,s)=(None,t))in E;pose proof(reached_child _ _ _ _ _ _ At(branch_run g yes no s _ G))as AtK end.
rewrite(Ym2 _ _ _ _ G)in E;destruct(YvJ _ _ _ _ _ _ _ _ AtK E)as(val&z&Read&Inner&Run& ->).
assert(Cell:memory s(node+n2w 0)%w=Word(n2w 1)).
{ rewrite(proj1 WORD_ADD_0),<-Tag;destruct(memory s node);reflexivity. }
pose proof(Yw2 s node 0(n2w 1)val N Cell Read)as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ya1 _ _ _ _ Run)as(x&Reject&Rest).
assert(K:Ya en(strlit "k")(n2w 1))by reflexivity.
destruct(YcGN en x(n2w 1)C K Reject)as(_& ->).
pose proof(reached_child _ _ _ _ _ _ Inner(seq_right_run _ _ _ _ Reject))as AtSeq.
destruct(Ya1 _ _ _ _ Rest)as(u&W&Choice).
pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ W))as AtIf.
assert(Ne:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(YcL8 en u h hp live kinds node C Pool In Ne W)as(Post&Loc&KeepBuf).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Loc;exact Ne).
assert(Ku:Ya u(strlit "k")(n2w 1))by(unfold Ya;rewrite Loc;exact K).
pose proof(branch_guard u _(n2w 1)(n2w 1)Ku)as Test;rewrite(Yrb _ _ _ _ Test)in Choice.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run _ _ _ u _ Test))as Call.
assert(Args:YkA u key len level ptr size).
{ unfold YkA,Ya;rewrite Loc;unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(Uk&Ul&Ue&Uv&Uvl).
assert(X:eval u(Op asm.Add[Var Local(strlit "key");Var Local(strlit "level")])=Some(ValWord(key+level)%w))by(cbn[eval extra.OPT_MMAP];rewrite Uk,Ue;cbn;rewrite(proj1 WORD_ADD_0);reflexivity).
assert(Y:eval u(Op asm.Sub[Var Local(strlit "klen");Var Local(strlit "level")])=Some(ValWord(len-level)%w))by(cbn[eval extra.OPT_MMAP];rewrite Ul,Ue;reflexivity).
pose proof Pool as(_&_&_&_&_&_&_&_&_&Above&_&Blocks&_).
pose proof(invalidate_indexed_node en u h hp live kinds node C Blocks In Ne Data W)as Du.
pose proof(proj1 Blocks node In)as Fit;pose proof(YkH(kinds node))as Minimum;pose proof(w2n_lt hp)as Limit.
pose proof(YcgD en u h arr count node C Ne Descs Room ltac:(specialize(Above node In);lia)ltac:(lia)W)as Vu.
destruct(tracked_assign_typed_leaf start u z h hp live kinds node(strlit "r")_ _ _ _ _ _ ptr size arr count M B Call Post In Kind Nz Nu(KeepBuf _ _ Buf)X Y Uv Uvl Du Range Vu Room Choice)as(r&tag&R&Age&nh&more&ks&Pf&Df&Vf&Member&KindR&Grow&Bf).
exists r,tag;split;[apply Ycw;[discriminate|exact R]|split;[exact Age|split]].
{ exists nh,more,ks;split;[exact Pf|split;[exact Df|split;[exact Vf|]]];split;[exact Member|split;[exact KindR|split;[exact Grow|intros a l H;exact(Bf _ _(KeepBuf _ _ H))]]]. }
intros k w Kr Kk H;apply Ycw;[congruence|].
destruct(Yqi _ _ _ _ _ Choice)as(vs&pc&ls&rt&v&fin&_&_&_& ->).
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
End Qdxp.
Module Qdxq.
Import QaTo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaB QjU QQ.
Import lemmas.
Import QdM QmQ Qiz.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ QaB Qf1.
Import QaX QAd QbJ QyZ QPO Qf1 QaMR QmA Qmu QdP Qnt QbB Qa6R QdM Qa1 QfB QaUK QaU6 QaTx QaSr Qf8 Qdxp Qdxd QdxY Qdx0 QaUL.
Theorem tracked_typed_leaf_root_row `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds node key len level ptr size arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ydw s ->Ya s(strlit "node")node ->Ya s(strlit "slot")(n2w 0) ->Ydo s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Yeb s h hp live kinds(key+level)%w(len-level)%w ->YkA s key len level ptr size ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Ydw,s)=(None,t) ->tracked_typed_null_row_result t h arr count.
Proof.
intros M B At N Sl Pool In Kind Nz Buf(K&L&Lv&V&VL)Data Range Descs Room E.
unfold Ydw,outer_step in At,E;cbn[first_loop Yh guestFn__mpt_insert_node body]in At,E.
do 4(let v:=fresh "v" in let u:=fresh "u" in let Next:=fresh "Next" in let Body:=fresh "Body" in destruct(YvJ _ _ _ _ _ _ _ _ At E)as(v&u&_&Next&Body& ->);clear At E;rename Next into At;rename Body into E).
destruct(Ya1 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya1 _ _ _ _ Rest)as(last&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as ChoSite.
destruct(YcZ _ _ _ _ Reset)as(vr& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Params:Ya en(strlit "node")node/\Ya en(strlit "slot")(n2w 0) /\YkA en key len level ptr size).
{ unfold en,YkA,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Params as(Nd&Slot&Keys).
destruct(tracked_typed_leaf_dispatch start en last h hp live kinds node key len level ptr size arr count M B ChoSite Pool In Kind Nz Nd Buf Keys Data Range Descs Room Choice)as(r&tag&R&_& (next&more&ks&Pnew&Dnew&Vnew&Member&_) &Keep).
pose proof(evaluate_code_invariant _ _ _ _ Choice)as Code.
assert(Ready:returned_node_fields last h r/\Yg5 last arr h count)by(split;[apply returned_field_snapshot;exists next,more,ks;exact(conj Pnew(conj Dnew(or_intror Member)))|exact Vnew]).
destruct(tracked_typed_null_relink last _ h arr count r ltac:(rewrite Code;exact(YJ _ _(proj1 M)_ _ ChoSite)) (Keep(strlit "slot") (n2w 0)ltac:(discriminate)ltac:(discriminate)Slot)R Ready(Keep(strlit "go") (n2w 0)ltac:(discriminate)ltac:(discriminate)eq_refl)Tail)as(root&Res&Post&Off).
exists root;split;[repeat apply Ycw;try discriminate;exact Res|split;[exact Post|unfold inactive in*;repeat apply Ycw;try discriminate;exact Off]].
Qed.
Lemma tracked_one_typed_leaf_row `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds node key len level ptr size arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(While Yev Ydw)s ->Ya s(strlit "node")node ->Ya s(strlit "slot")(n2w 0) ->Ya s(strlit "go")(n2w 1) ->Ydo s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Yeb s h hp live kinds(key+level)%w(len-level)%w ->YkA s key len level ptr size ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(While Yev Ydw,s)=(None,t) ->tracked_typed_null_row_result t h arr count.
Proof.
intros M B At Nd Slot Go Pool In Kind Nz Buf Keys Data Range Descs Room E;assert(G:eval s Yev=Some(ValWord(n2w 1)))by(cbn[Yev Yv8 eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(Ydw,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(YfQ Ydw eq_refl _ _ _ Row)as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start Ydw(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(tracked_typed_leaf_root_row start(dec_clock s)u h hp live kinds node key len level ptr size arr count M B Site Nd Slot Pool In Kind Nz Buf Keys Data Range Descs Room Row)as(r&R&Ready&Off).
assert(Stop:eval u Yev=Some(ValWord(n2w 0)))by(unfold inactive,Ya in Off;cbn[Yev Yv8 eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as<-;exists r;auto.
Qed.
Theorem tracked_typed_leaf_root_insertion `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds node key len level ptr size arr count ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn__mpt_insert_node)s ->Ya s(strlit "node")node ->Ydo s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Yeb s h hp live kinds(key+level)%w(len-level)%w ->YkA s key len level ptr size ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Yh guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\returned_node_fields t h r/\Yg5 t arr h count.
Proof.
intros M B At Nd Pool In Kind Nz Buf Keys Data Range Descs Room Run;rewrite insertion_prologue_checked in Run,At;unfold Yb1e,Yb1d in Run,At.
do 3(lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_=>let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&Read&BodyRun& ->);injection Read as<-;pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl))as Next;clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
unfold Yb1c in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While Yev Ydw,entry))as[[o|]u]eqn:Loop.
- injection Run as ->_;exact(False_rect _(YfQ(While Yev Ydw)eq_refl _ _ _ Loop)).
- pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Site.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd).
assert(Args:YkA entry key len level ptr size)by(unfold entry,YkA,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
destruct(tracked_one_typed_leaf_row start entry u h hp live kinds node key len level ptr size arr count M B Site N ltac:(reflexivity)ltac:(reflexivity)Pool In Kind Nz Buf Args Data Range Descs Room Loop)as(r&R&Ready&Off).
destruct(Ymd u _(Var Local(strlit "result"))r ret R Run)as(-> & ->);exists r;auto.
Qed.
End Qdxq.
Module Qdxr.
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
Import QN QT Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIo.
Import QaTc QyZ Qp9 QaP QdxM QaLx QaLs QPO QaSr QaTd Qdx0 QaUM.
Theorem buffered_typed_root {F}(s:state 64 F)h root:YKC s h ->typed_root_handle s h ->memory s h=Word root ->exists key len hp live kinds,FLOOKUP(locals s)(strlit "nk")=Some(RStruct[ValWord key;ValWord len]) /\ Ydo s h hp live kinds/\(indexed_node_data s h live kinds/\YfG live root) /\Yeb s h hp live kinds key len.
Proof.
intros Enc(hp1&r1&nodes&tags& (_&_&_&_&_&_&_&_&_&_&_&_&TypedGraph&_) & (Value&Cache&Edges) &Cell1&Vr)Cell.
destruct(YcK1 s h Enc)as(key&len&Pair&hp&out&dst&r&sec&live&kinds& (Hp&Out&Dst&Room&Low&Dlow&High& (Cr&Sec) &Blocks&Graph&Valid&Paths&Height) & (Slice&Away) &Upper).
rewrite Cell in Cr,Cell1;injection Cr as<-;injection Cell1 as<-;clear Cell.
set(both:=fun n=>live n/\nodes n).
assert(K:forall n,both n ->kinds n=tags n).
{ intros n(A&B);pose proof(proj1(Graph n A))as T;pose proof(proj1(TypedGraph n B))as U;rewrite T in U.
destruct(kinds n), (tags n);try reflexivity;discriminate. }
assert(G:holds(Yk8 kinds both)(memory s)).
{ intros n I;destruct I as(A&B);destruct(Graph n A)as(Tag&L);destruct(TypedGraph n B)as(_&R).
split;[exact Tag|];rewrite<-(K n(conj A B))in R;unfold YDD in*;destruct(kinds n);try exact Logic.I.
- apply YcfO;assumption.
- intros i LT;apply YcfO;auto. }
exists key,len,hp,both,kinds;split;[exact Pair|split;[|split]].
- exists out,dst,sec;split;[exact Hp|split;[exact Out|split;[exact Dst|split;[exact Room|split;[exact Low|split;[exact Dlow|split]]]]]].
+intros n I;apply High,I.
+split;[exact Sec|split].
*split;[intros n I;exact(proj1 Blocks n(proj1 I))|intros a b A B;exact(proj2 Blocks a b(proj1 A)(proj1 B))].
*split;[exact G|split].
-- intros n I P;destruct(Paths n(proj1 I)P)as(pk&pl&Ptr&Len&V&Apart).
exists pk,pl;split;[exact Ptr|split;[exact Len|split;[exact V|]]].
intros a Cell(c&C&Bound);apply(Apart a Cell);exists c;exact(conj(proj1 C)Bound).
-- intros n I;exact(Height n(proj1 I)).
- split.
+split;[intros n off I Eq;rewrite(K n I)in Eq;exact(Value n off(proj2 I)Eq)|split].
*intros n I;exact(Cache n(proj2 I)).
*intros n I;rewrite(K n I);exact(Edges n(proj2 I)).
+exact(YcfO live nodes root Valid Vr).
- split;[split;[exact Slice|]|exact Upper].
intros a Cell(n&I&Bound);apply(Away a Cell);exists n;exact(conj(proj1 I)Bound).
Qed.
End Qdxr.
Module Qdxs.
Import QaOG QaTo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QjU QQ.
Import lemmas.
Import Qsy QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qgn Qf1.
Import QaX QAd QbJ QyZ Q6A QPO Qaj Qf1 Qa6F QP6 Qsy QaOv QaMR Qa6J QaLX QcY QbB QaUH QaUD QaUJ QaSr QaSo Qf8 Qdxm Qdxi Qdxo Qdx0 QaUO.
Lemma tracked_typed_branch_choice `{pair_check:DescriptorPairCheck} {F}(s t:state 64 F)h hp live kinds node key len level ptr size arr count:code s=Yi ->Ydo s h hp live kinds ->live node ->kinds node=branch_block ->Ya s(strlit "node")node ->YkA s key len level ptr size ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Yb0w,s)=(None,t) ->indexed_node_data t h live kinds/\Yg5 t arr h count.
Proof.
intros C Pool In Kind N(K&Len&Lv&P&V)Data Range Desc Room E.
let p:=eval hnf in Yb0w in change(evaluate(p,s)=(None,t))in E.
pose proof(Yb11 s _ _ level len Lv Len)as G;destruct(bool_decide(level=len))eqn:Side.
- rewrite(Yrb _ _ _ _ G)in E;destruct(Ya1 _ _ _ _ E)as(u&A&Tail);destruct(Ya1 _ _ _ _ Tail)as(z&B&Save).
destruct Pool as(_&_&_&_&_&_&_&_&_&Above&_&Blocks&_).
destruct(YcZ _ _ _ _ Save)as(x&_& ->).
exact(tracked_replace_indexed_node_data s u z h hp live kinds node 160(strlit "node")(strlit "vptr")(strlit "vlen")ptr size arr count Blocks In ltac:(rewrite Kind;reflexivity)Data Range N P V Desc Room ltac:(specialize(Above node In);lia)A B).
- rewrite(Ym2 _ _ _ _ G)in E;change(evaluate(YcJE,s)=(None,t))in E.
pose proof(Ygj no_reads(@YhD F)YcJE eq_refl s t None C E)as Obs.
exact(tracked_indexed_memory_frame s t h live kinds arr count(f_equal fst Obs)Data Desc).
Qed.
Theorem framed_tracked_typed_branch_dispatch(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds node key len level ptr size hdr arr count:mapped start ->reached QG.entry_call start Yq5 s ->Ydo s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Yeb s h hp live kinds key len ->YkA s key len level ptr size ->w2n level<=w2n len ->Ya s(strlit "go")(n2w 0) ->w2n hdr<=w2n h ->(Yj2 track)s hdr ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Yq5,s)=(None,t) ->indexed_node_data t h live kinds/\Yg5 t arr h count.
Proof.
intros M At Pool In Kind Nz N Buf(Ky&Ln&Le&V&VL)Bound Go Low Table Data Range Descs Room E;pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&_);pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag;change(theWord(memory s node)=n2w 3)in Tag;pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof(branch_guard s _ node(n2w 0)N)as G;destruct(bool_decide(node=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
let p:=eval hnf in Yq5 in lazymatch p with If ?g ?yes ?no=>change(evaluate(If g yes no,s)=(None,t))in E;pose proof(reached_child _ _ _ _ _ _ At(branch_run g yes no s _ G))as AtK end.
rewrite(Ym2 _ _ _ _ G)in E;destruct(YvJ _ _ _ _ _ _ _ _ AtK E)as(val&z&Read&Inner&Run& ->).
assert(Cell:memory s(node+n2w 0)%w=Word(n2w 3)).
{ rewrite(proj1 WORD_ADD_0),<-Tag;destruct(memory s node);reflexivity. }
pose proof(Yw2 s node 0(n2w 3)val N Cell Read)as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ya1 _ _ _ _ Run)as(x&Reject&Rest).
assert(K:Ya en(strlit "k")(n2w 3))by reflexivity.
destruct(YcGN en x(n2w 3)C K Reject)as(_& ->).
pose proof(reached_child _ _ _ _ _ _ Inner(seq_right_run _ _ _ _ Reject))as AtSeq.
destruct(Ya1 _ _ _ _ Rest)as(u&W&Choice).
pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ W))as AtIf.
assert(Ne:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
assert(Own:path_returned_root en h node)by(apply Y1U;exists hp,live,kinds;exact(conj Pool(or_intror In))).
pose proof((YcWD track)en u hdr h node C Own Nz Ne Low Table W)as Tu.
destruct(YcL8 en u h hp live kinds node C Pool In Ne W)as(Post&Loc&KeepBuf).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Loc;exact Ne).
assert(Ku:Ya u(strlit "k")(n2w 3))by(unfold Ya;rewrite Loc;exact K).
pose proof(branch_guard u _(n2w 3)(n2w 1)Ku)as T1;pose proof(branch_guard u _(n2w 3)(n2w 2)Ku)as T2.
rewrite(Ym2 _ _ _ _ T1),(Ym2 _ _ _ _ T2)in Choice.
assert(Args:YkA u key len level ptr size)by(unfold YkA,Ya;rewrite Loc;unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(Off:Ya u(strlit "go")(n2w 0))by(unfold Ya;rewrite Loc;exact Go).
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ W);exact C).
pose proof Pool as(_&_&_&_&_&_&_&_&_&Above&_&Blocks&_).
pose proof(invalidate_indexed_node en u h hp live kinds node C Blocks In Ne Data W)as Du.
pose proof(proj1 Blocks node In)as Fit;pose proof(YkH(kinds node))as Min;pose proof(w2n_lt hp)as Lim.
pose proof(YcgD en u h arr count node C Ne Descs Room ltac:(specialize(Above node In);lia)ltac:(lia)W)as Vu.
exact(tracked_typed_branch_choice u z h hp live kinds node key len level ptr size arr count Cu Post In Kind Nu Args Du Range Vu Room Choice).
Qed.
End Qdxs.
Module Qdxt.
Import QaOG QaTo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaO QjU QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ QaO Qf1.
Import QaX QAd QbJ Qf1 Qa6F QmA QdP QbB QaQp QaQq QaMR QPO QyZ QaUO QaUH Qf8 QaSr Qdxs Qdxm Qdx0 QaUP.
Theorem framed_tracked_typed_root_branch_row(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr node key len level ptr size arr count:mapped start ->reached QG.entry_call start Ydw s ->Ydo s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Ya s(strlit "slot")(n2w 0) ->Yeb s h hp live kinds key len ->YkA s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(Yj2 track)s hdr ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Ydw,s)=(None,t) ->indexed_node_data t h live kinds/\Yg5 t arr h count.
Proof.
intros M At Pool In Kind Nz Node Slot Buf Keys Bound Low Table Data Range Descs Room E.
do 4(let val:=fresh "value" in let fin:=fresh "after" in destruct(YvJ _ _ _ _ _ _ _ _ At E)as(val&fin&_&Next&Inner& ->);clear E At;rename Inner into E;rename Next into At).
destruct(Ya1 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya1 _ _ _ _ Rest)as(z&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as Site.
destruct(YcZ _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:YkA en key len level ptr size)by(unfold en,YkA,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
destruct((YcZB track)start en z h hp live kinds node key len level ptr size hdr M Site Pool In Kind Nz Nd Buf Args Bound eq_refl Low Table Choice)as(Pz&Tz&Bz&R&Action).
assert(Zero:Ya z(strlit "slot")(n2w 0)).
{ unfold Ya;rewrite(Ybf(strlit "slot")Yq5 eq_refl _ _ _ Choice I);unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Slot. }
assert(C:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(YJ _ _(proj1 M)_ _ Site)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in*end.
destruct(YcZC z fin node C Zero R Tail)as(Res&Mem&Gl&Select).
destruct((framed_tracked_typed_branch_dispatch track)start en z h hp live kinds node key len level ptr size hdr arr count M Site Pool In Kind Nz Nd Buf Args Bound eq_refl Low Table Data Range Descs Room Choice)as(Dz&Vz).
exact(tracked_indexed_memory_frame z fin h live kinds arr count Mem Dz Vz).
Qed.
End Qdxt.
Module Qdxu.
Import QaOG QaTo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP Qp9.
Import Parameters.
Import Qp9 QmQ Qf1.
Import QaX QAd QbJ QyZ QPO Qgq.
Import QaPe QaPf QaQs Qa6G QaUB QaSr QaR2 Qdxh Qdx0 QaUQ.
Theorem framed_tracked_typed_interior_tail(track:bool) `{pair_check:DescriptorPairCheck} {F}(s t:state 64 F)h hp live kinds hdr parent slot r arr count:code s=Yi ->Ydo s h hp live kinds ->(Yj2 track)s hdr ->w2n hdr<=w2n h ->live parent ->YcgE(kinds parent)parent slot ->YfG live r ->r<>parent ->Ya s(strlit "slot")slot ->Ya s(strlit "r")r ->indexed_node_data s h live kinds ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YT2,s)=(None,t) ->Ydo t h hp live kinds/\indexed_node_data t h live kinds/\Yg5 t arr h count/\(Yj2 track)t hdr/\ (forall k l,Yeb s h hp live kinds k l ->Yeb t h hp live kinds k l) /\ (forall root,Ya s(strlit "result")root ->Ya t(strlit "result")root) /\memory t slot=Word r/\ forall next child,Ya s(strlit "next_slot")next ->Ya s(strlit "next_node")child ->Ya t(strlit "slot")next/\Ya t(strlit "node")child.
Proof.
intros C P T Low In Link Child Ne Sl R Data Descs Size E.
assert(Slot:YYe live kinds slot)by(exists parent;exact(conj In Link)).
destruct((YcZv track)s t h hp live kinds hdr slot r C P T Low Slot Child Sl R E)as(Pt&Tt&Buf&Res&Cell&Away&Next).
assert(W:forall a,memory t a=if decide(a=slot)then Word r else memory s a)by(intros;destruct(decide _)as[->|D];[exact Cell|exact(Away _ D)]).
destruct P as(_&_&_&_&_&_&_&_&_&Above&_&Blocks&_).
assert(Off:exists off,slot=(parent+n2w off)%w/\32<=off/\off+8<=YcX(kinds parent)).
{ destruct Link as[(K& ->)|(K&i&L& ->)];[exists 48;split;[reflexivity|rewrite K;change(32<=48/\48+8<=56);lia]|exists(32+i*8);split;[reflexivity|rewrite K;change(32<=32+i*8/\32+i*8+8<=176);lia]]. }
destruct Off as(off&Eq&Lo&Hi);assert(S:Y2A kinds live slot).
{ exists parent;split;[exact In|right];destruct Link as[(K&L)|(K&i&Lim&L)];rewrite K;[exact L|exists i;auto]. }
rewrite Eq in S,W.
destruct(tracked_write_indexed_child s t h hp live kinds parent off r arr count Blocks In Lo Hi S Ne W Data Descs Size ltac:(specialize(Above parent In);lia))as(Dt&Vt).
exact(conj Pt(conj Dt(conj Vt(conj Tt(conj Buf(conj Res(conj Cell Next))))))).
Qed.
End Qdxu.
Module Qdxv.
Import QaOG QaTo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaO QjU QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ QaO Qf1.
Import QaX QAd QbJ Qf1 Qa6F QmA QdP QbB QaQp QaMR QPO QyZ QaQs Qqd QaUQ QaUO QaSr Qf8 Qdxu Qdxs Qdx0 QaUR.
Lemma loaded_child_apart {F}(s:state 64 F)h live kinds parent slot child:indexed_node_data s h live kinds ->live parent ->YcgE(kinds parent)parent slot ->memory s slot=Word child ->child<>parent.
Proof.
intros(_&_&E)In[(K& ->)|(K&i&B& ->)]Cell;specialize(E parent In);rewrite K in E.
- rewrite Cell in E;exact E.
- specialize(E i B);unfold YkV in E;rewrite Cell in E;exact E.
Qed.
Theorem framed_tracked_typed_interior_branch_row(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr root oldslot node key len level ptr size arr count:mapped start ->reached QG.entry_call start Ydw s ->Ydo s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Ya s(strlit "slot")oldslot ->Ya s(strlit "result")root ->YYe live kinds oldslot ->memory s oldslot=Word node ->Yeb s h hp live kinds key len ->YkA s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(Yj2 track)s hdr ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Ydw,s)=(None,t) ->indexed_node_data t h live kinds/\Yg5 t arr h count.
Proof.
intros M At Pool In Kind Nz Node Slot Root Parent Old Buf Keys Bound Low Table Data Range Desc Room E.
do 4(let val:=fresh "value" in let fin:=fresh "after" in destruct(YvJ _ _ _ _ _ _ _ _ At E)as(val&fin&_&Next&Inner& ->);clear E At;rename Inner into E;rename Next into At).
destruct(Ya1 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya1 _ _ _ _ Rest)as(z&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as Site.
destruct(YcZ _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:YkA en key len level ptr size)by(unfold en,YkA,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
destruct((YcZB track)start en z h hp live kinds node key len level ptr size hdr M Site Pool In Kind Nz Nd Buf Args Bound eq_refl Low Table Choice)as(Pz&Tz&Bz&R&Action).
destruct((framed_tracked_typed_branch_dispatch track)start en z h hp live kinds node key len level ptr size hdr arr count M Site Pool In Kind Nz Nd Buf Args Bound eq_refl Low Table Data Range Desc Room Choice)as(Dz&Vz).
assert(Sz:Ya z(strlit "slot")oldslot/\Ya z(strlit "result")root).
{ split;unfold Ya;[rewrite(Ybf(strlit "slot")Yq5 eq_refl _ _ _ Choice I)|rewrite(Ybf(strlit "result")Yq5 eq_refl _ _ _ Choice I)];unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption. }
assert(C:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(YJ _ _(proj1 M)_ _ Site)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in*end.
destruct Parent as(parent&Ip&Link).
pose proof(loaded_child_apart s h live kinds parent oldslot node Data Ip Link Old)as Ne.
destruct((framed_tracked_typed_interior_tail track)z fin h hp live kinds hdr parent oldslot node arr count C Pz Tz Low Ip Link(or_intror In)Ne(proj1 Sz)R Dz Vz Room Tail)as(_&Df&Vf&_).
exact(conj Df Vf).
Qed.
End Qdxv.
Module Qdxw.
Import QaOG QaTo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ QXt Qax QRu Qf1.
Import asm.
Import QaM0 QyZ QaPV QaMH QaMB QPO QaU3 QaSr Qf8 QaU9 Qac Qdxa Qdx0 Qdxg QaUS.
Theorem framed_tracked_assigning_typed_index_leaf(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr key len level dst p l arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")YcK8)s ->Ydo s h hp live kinds ->Yeb s h hp live kinds key len ->w2n hdr<=w2n h ->(Yj2 track)s hdr ->Ya s(strlit "key")key ->Ya s(strlit "klen")len ->Ya s(strlit "level")level ->w2n level<=w2n len ->Ya s(strlit "vptr")p ->Ya s(strlit "vlen")l ->YmE h p l ->indexed_node_data s h live kinds ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")YcK8,s)=(None,t) ->Ya t dst hp/\tracked_retained_typed_root s t h hp live kinds hp leaf_block arr count/\(Yj2 track)t hdr.
Proof.
intros M B Site Pool Buffer Low Table K L Lv Bound Pt0 Vl0 Range Data Descs Room E;destruct(Yqi _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Leaf& ->).
assert(At:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Site|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YAW;exact E]]]. }
unfold YcK8 in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite K,Lv,L in Args.
rewrite Pt0,Vl0 in Args.
change(Some[ValWord(key+(level+n2w 0))%w;ValWord(len-level)%w;ValWord p;ValWord l]=Some vs)in Args.
rewrite(proj1 WORD_ADD_0)in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ Site),D in Look.
destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Leaf with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Sc:forall k,List.In k(List.map strlit["nib";"nlen";"vptr";"vlen"]) ->exists w,Ya entry k w).
{ intros k[<-|[<-|[<-|[<-|[]]]]];unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;eexists;reflexivity. }
assert(Ni:Ya entry(strlit "nib")(key+level)%w/\Ya entry(strlit "nlen")(len-level)%w)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
assert(P2:Ya entry(strlit "vptr")p/\Ya entry(strlit "vlen")l)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct P2 as(Pt&Vl).
pose proof(Y8I s h hp live kinds key len level Buffer Bound)as Suffix.
destruct((YcXB track)start entry z h hp live kinds hdr(key+level)%w(len-level)%w p l v M B At Pool Suffix Low Table(proj1 Ni)(proj2 Ni)Pt Vl Leaf)as(R&_&Tab&_).
destruct(YcKY start entry z h hp live kinds(key+level)%w(len-level)%w p l v M B At Pool Suffix(proj1 Ni)(proj2 Ni)Pt Vl Leaf)as(_&Pz&Bz).
pose proof Pool as(_&_&_&Heap&_&_&Fit&_&_&_&_&Blocks&_).
destruct(YMy start entry(Yh guestFn_node_new_leaf)M B eq_refl At)as(base&PH&Lo&Cap&Al).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in PH;rewrite Heap in PH;injection PH as<-.
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(fresh_indexed_leaf_data entry z h hp live kinds _ _ p l v Me Heap(conj Lo Cap)Al ltac:(lia)Blocks Data Range(proj1 Ni)(proj2 Ni)Pt Vl Leaf)as(_&New).
assert(SC:Yzs(List.map strlit["nib";"nlen";"vptr";"vlen"])entry)by(intros name Hit;destruct(Sc name Hit)as(w&Val);eexists;exact Val).
pose proof(Y3C entry z hp v(proj1 Me)Heap Cap SC Leaf)as Fresh.
pose proof(Ycg3 entry z h hp arr count 64 v Fresh Descs Room ltac:(lia))as Dz.
subst v;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|split;[|exact Tab]].
exists(Yac hp(n2w 64)),(fun x=>live x \/x=hp),(Yf4 kinds hp leaf_block).
split;[exact Pz|split;[exact New|split;[exact Dz|split;[right;reflexivity|split]]]].
- unfold Yf4;destruct(decide _);congruence.
- split;[|exact Bz];intros n In;split;[left;exact In|unfold Yf4;destruct(decide _)as[->|_];[pose proof(proj1 Blocks hp In);destruct(kinds hp);cbn[YcX]in*;lia|reflexivity]].
Qed.
End Qdxw.
Module Qdxx.
Import QaOG QaTo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaO QaB QjU QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qgn QaB QaO Qf1.
Import QaX QAd QbJ Qf1 Qa6G Qgn QmA QdP QbB QaMR QPO QyZ QaQs QaM0 QaTt QaUQ QaUS QaSr Qf8 QaSo QdxV Qdxu Qdxw Qdx0 QaUT.
Theorem framed_tracked_typed_interior_null_row(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr root slot key len level ptr size arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ydw s ->Ydo s h hp live kinds ->live root ->Ya s(strlit "node")(n2w 0) ->Ya s(strlit "slot")slot ->Ya s(strlit "result")root ->YYe live kinds slot ->Yeb s h hp live kinds key len ->YkA s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(Yj2 track)s hdr ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Ydw,s)=(None,t) ->Ya t(strlit "go")(n2w 0) /\Ya t(strlit "result")root/\typed_returned_node t h root/\Yg5 t arr h count/\(Yj2 track)t hdr.
Proof.
intros M Base At Pool In Node Slot Root Parent Buf Keys Bound Low Table Data Range Descs Room E.
do 4(let val:=fresh "value" in let fin:=fresh "after" in destruct(YvJ _ _ _ _ _ _ _ _ At E)as(val&fin&_&Next&Inner& ->);clear E At;rename Inner into E;rename Next into At).
destruct(Ya1 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya1 _ _ _ _ Rest)as(z&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as Site.
destruct(YcZ _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Nd:Ya en(strlit "node")(n2w 0))by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:YkA en key len level ptr size)by(unfold en,YkA,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
pose proof(branch_guard en _(n2w 0)(n2w 0)Nd)as Test;rewrite(Yrb _ _ _ _ Test)in Choice.
pose proof(reached_child _ _ _ _ _ _ Site(branch_run _ _ _ en _ Test))as Leaf.
destruct Args as(K&Len&Lv&V&VL).
destruct((framed_tracked_assigning_typed_index_leaf track)start en z h hp live kinds hdr key len level(strlit "r")ptr size arr count M Base Leaf Pool Buf Low Table K Len Lv Bound V VL Range Data Descs Room Choice)as(R& (nh&more&ks&Pz&Dz&Vz&Fresh&_&Grow&_) &Tz).
assert(Kept:forall k w,framed k(panLang.Call(Some(Some(Local,strlit "r"),None))(strlit "node_new_leaf")YcK8)=true ->Ya en k w ->Ya z k w).
{ intros k w Fr H;unfold Ya;rewrite(Ybf k _ Fr _ _ _ Choice I);exact H. }
assert(Sz:Ya z(strlit "slot")slot/\Ya z(strlit "result")root/\Ya z(strlit "go")(n2w 0)).
{ split;[apply Kept;[reflexivity|]|split;apply Kept;[reflexivity| |reflexivity|]];unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Sz as(Sl&Rs&Off).
assert(C:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(YJ _ _(proj1 M)_ _ Leaf)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in*end.
destruct Parent as(parent&ParentIn&Cases).
assert(Link:YcgE(ks parent)parent slot)by(unfold YcgE;rewrite(proj2(Grow parent ParentIn));exact Cases).
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&Blocks&_).
assert(Ne:hp<>parent)by(intro Eq;subst parent;pose proof(proj1 Blocks hp ParentIn);pose proof(YkH(kinds hp));lia).
destruct((framed_tracked_typed_interior_tail track)z fin h nh more ks hdr parent slot hp arr count C Pz Tz Low(proj1(Grow parent ParentIn))Link(or_intror Fresh)Ne Sl R Dz Vz Room Tail)as(Pf&Df&Vf&Tf&_&Result&_).
assert(Done:Ya fin(strlit "go")(n2w 0))by(unfold Ya;rewrite(Ybf(strlit "go")YT2 eq_refl _ _ _ Tail I);exact Off).
split;[repeat(apply Ycw;[discriminate|]);exact Done|split;[repeat(apply Ycw;[discriminate|]);exact(Result _ Rs)|split;[exists nh,more,ks;exact(conj Pf(conj Df(or_intror(proj1(Grow root In)))))|exact(conj Vf Tf)]]].
Qed.
End Qdxx.
Module Qdxy.
Import QaOG QaTo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaO QaB QjU QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ QaB QaO Qf1.
Import QaX QAd QbJ Qf1 Qa6G QmA QdP QbB QaMR QPO QyZ QaQs QaPE QaMH QaUQ QaUK QaSr Qf8 QaSo QaTt Qdxu Qdxp Qdx0 QdxV QaUU.
Theorem framed_tracked_typed_interior_leaf_row(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr root slot node key len level ptr size arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ydw s ->Ydo s h hp live kinds ->live root ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Ya s(strlit "slot")slot ->Ya s(strlit "result")root ->YYe live kinds slot ->Yeb s h hp live kinds key len ->YkA s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(Yj2 track)s hdr ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Ydw,s)=(None,t) ->Ya t(strlit "go")(n2w 0) /\Ya t(strlit "result")root/\typed_returned_node t h root/\Yg5 t arr h count/\(Yj2 track)t hdr.
Proof.
intros M Base At Pool In Member Kind Nz Node Slot Root Parent Buf Keys Bound Low Table Data Range Desc Room E.
do 4(let val:=fresh "value" in let fin:=fresh "after" in destruct(YvJ _ _ _ _ _ _ _ _ At E)as(val&fin&_&Next&Inner& ->);clear E At;rename Inner into E;rename Next into At).
destruct(Ya1 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya1 _ _ _ _ Rest)as(z&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as Site.
destruct(YcZ _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:YkA en key len level ptr size)by(unfold en,YkA,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
pose proof(Y8I s h hp live kinds key len level Buf Bound)as Suffix.
destruct(tracked_typed_leaf_dispatch start en z h hp live kinds node key len level ptr size arr count M Base Site Pool Member Kind Nz Nd Suffix Args Data Range Desc Room Choice)as(r&tag&R&Age& (nh&more&ks&Pz&Dz&Vz&Fresh&_&Grow&_) &Loc).
pose proof((YcWj track)start en z h hp live kinds node key len level ptr size hdr M Base Site Pool Member Kind Nz Nd Suffix Args Low Table Choice)as Tz.
assert(Sz:Ya z(strlit "slot")slot/\Ya z(strlit "result")root/\Ya z(strlit "go")(n2w 0)).
{ split;[apply Loc;[discriminate|discriminate|]|split;apply Loc;[discriminate|discriminate| |discriminate|discriminate|]];unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Sz as(Sl&Rs&Off).
assert(C:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(YJ _ _(proj1 M)_ _ Site)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in*end.
destruct Parent as(parent&ParentIn&Cases).
assert(Link:YcgE(ks parent)parent slot)by(unfold YcgE;rewrite(proj2(Grow parent ParentIn));exact Cases).
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&Blocks&_).
assert(Ne:r<>parent).
{ intro Eq;subst parent;destruct Age as[->|Age].
- destruct Cases as[(Bad&_)|(Bad&_)];congruence.
- pose proof(proj1 Blocks r ParentIn);pose proof(YkH(kinds r));lia. }
destruct((framed_tracked_typed_interior_tail track)z fin h nh more ks hdr parent slot r arr count C Pz Tz Low(proj1(Grow parent ParentIn))Link(or_intror Fresh)Ne Sl R Dz Vz Room Tail)as(Pf&Df&Vf&Tf&_&Result&_).
assert(Done:Ya fin(strlit "go")(n2w 0))by(unfold Ya;rewrite(Ybf(strlit "go")YT2 eq_refl _ _ _ Tail I);exact Off).
split;[repeat(apply Ycw;[discriminate|]);exact Done|split;[repeat(apply Ycw;[discriminate|]);exact(Result _ Rs)|split;[exists nh,more,ks;exact(conj Pf(conj Df(or_intror(proj1(Grow root In)))))|exact(conj Vf Tf)]]].
Qed.
End Qdxy.
Module Qdxz.
Import QaOG QaTo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP Qp9 QwY.
Import Parameters.
Import Qp9 QmQ Qf1.
Import QaX QAd QbJ Qf1 QmA QdP QaMR QPO QyZ QwY QaQs QaR4 QaUP QaUR QaRu QaQr QaRG QaTt QaSr Qf8 Qdxt Qdxv QdxV Qdx0 QaUV.
Definition framed_tracked_typed_insert_exit(track:bool) `{pair_check:DescriptorPairCheck} {F}(s:state 64 F)h hdr arr count:=exists r,Ya s(strlit "go")(n2w 0) /\Ya s(strlit "result")r/\typed_returned_node s h r/\Yg5 s arr h count/\(Yj2 track)s hdr.
Definition framed_tracked_typed_row_outcome(track:bool) `{pair_check:DescriptorPairCheck} {F}(s:state 64 F)h hp live kinds hdr key len arr count:= (framed_tracked_typed_insert_exit track)s h hdr arr count \/((Ycc2 track)s h hp live kinds hdr key len/\indexed_node_data s h live kinds/\Yg5 s arr h count).
Definition framed_tracked_typed_extension_row(track:bool) `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)h hdr arr count:=forall s t hp live kinds root slot node key len level ptr size,reached QG.entry_call start Ydw s ->Ydo s h hp live kinds ->live node ->kinds node=extension_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Ya s(strlit "slot")slot ->Ya s(strlit "result")root ->insertion_parent live kinds root slot ->(slot=n2w 0 \/memory s slot=Word node) ->Yeb s h hp live kinds key len ->YkA s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(Yj2 track)s hdr ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Ydw,s)=(None,t) ->(framed_tracked_typed_row_outcome track)t h hp live kinds hdr key len arr count.
Theorem framed_tracked_typed_branch_outcome(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr root slot node key len level ptr size arr count:mapped start ->reached QG.entry_call start Ydw s ->Ydo s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Ya s(strlit "slot")slot ->Ya s(strlit "result")root -> (slot=n2w 0 \/(live root/\YYe live kinds slot/\memory s slot=Word node)) ->Yeb s h hp live kinds key len ->YkA s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(Yj2 track)s hdr ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Ydw,s)=(None,t) ->(framed_tracked_typed_row_outcome track)t h hp live kinds hdr key len arr count.
Proof.
intros M At Pool In Kind Nz N Sl R Parent Buf Keys Bound Low T Data Range V Room E.
assert(Result:exists pub,live pub/\Ydo t h hp live kinds/\(Yj2 track)t hdr/\Yeb t h hp live kinds key len/\Ya t(strlit "result")pub/\ (Ya t(strlit "go")(n2w 0) \/exists i,i<16/\let slot:=slot_address node i in let child:=theWord(memory t slot)in Ya t(strlit "go")(n2w 1) /\Ya t(strlit "slot")slot/\Ya t(strlit "node")child/\YfG live child) /\indexed_node_data t h live kinds/\Yg5 t arr h count).
{ destruct Parent as[->|(Live&Par&Cell)].
- destruct((YcZD track)start s t h hp live kinds hdr node key len level ptr size M At Pool In Kind Nz N Sl Buf Keys Bound Low T E)as(Pf&Tf&Bf&Rf&Act).
pose proof((framed_tracked_typed_root_branch_row track)start s t h hp live kinds hdr node key len level ptr size arr count M At Pool In Kind Nz N Sl Buf Keys Bound Low T Data Range V Room E)as(Df&Vf).
exists node;auto 9.
- destruct((YcZz track)start s t h hp live kinds hdr root slot node key len level ptr size M At Pool In Kind Nz N Sl R Par Cell Buf Keys Bound Low T E)as(Pf&Tf&Bf&Rf&Act).
pose proof((framed_tracked_typed_interior_branch_row track)start s t h hp live kinds hdr root slot node key len level ptr size arr count M At Pool In Kind Nz N Sl R Par Cell Buf Keys Bound Low T Data Range V Room E)as(Df&Vf).
exists root;auto 9. }
destruct Result as(pub&Live&Pf&Tf&Bf&Rf& [Off|(i&I&On&Slot&Nd&Ch)] &Dt&Vt).
- left;exists pub;split;[exact Off|split;[exact Rf|split;[exists hp,live,kinds;exact(conj Pf(conj Dt(or_intror Live)))|auto]]].
- right;split;[|auto];set(next:=slot_address node i)in*;set(child:=theWord(memory t next))in*;exists pub,next,child.
split;[exact Live|split;[exact Rf|split;[exists node;split;[exact In|right;split;[exact Kind|exists i;auto]]|split;[exact Slot|split;[exact Ch|split;[exact Nd|split;[unfold child;destruct(memory t next);reflexivity|exact(conj On(conj Pf(conj Tf Bf)))]]]]]]].
Qed.
End Qdxz.
Module Qdy0.
Import QaOG QaTo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbJ QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP Qp9 QwY.
Import Parameters.
Import Qp9 QmQ QaH Qf1.
Import QaX QAd QbJ QXt Qax QyZ QPO Qgq.
Import QaMB QaQ8 QaU3 QaSo QaSr Qac Qdxa Qdx0 QaLh QaU9 QaUB Qf8 Qdxg Qdxh QaUW.
Theorem tracked_allocating_typed_leaf `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds nib len vp vl arr count ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_node_new_leaf)s ->Ydo s h hp live kinds ->Yeb s h hp live kinds nib len ->YmE h vp vl ->indexed_node_data s h live kinds ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")len ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vl ->evaluate(Yh guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\tracked_retained_typed_root s t h hp live kinds hp leaf_block arr count.
Proof.
intros M B Site Pool Buf Range Data Descs RoomD N Len Ptr Size Run.
pose proof Pool as(_&_&_&Heap&_&_&Room&_&_&_&_&Blocks&_).
destruct(YMy start s(Yh guestFn_node_new_leaf)M B eq_refl Site)as(base&PH&Lo&Cap&Al).
rewrite Heap in PH;injection PH as<-.
pose proof(path_mapped _ _ _ _ M Site)as Me.
destruct(fresh_indexed_leaf_data s t h hp live kinds nib len vp vl ret Me Heap(conj Lo Cap)Al ltac:(lia)Blocks Data Range N Len Ptr Size Run)as(_&More).
assert(Sc:Yzs(List.map strlit["nib";"nlen";"vptr";"vlen"])s)by(intros k[<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
pose proof(Y3C s t hp ret(proj1 Me)Heap Cap Sc Run)as Fresh.
pose proof(Ycg3 s t h hp arr count 64 ret Fresh Descs RoomD ltac:(lia))as Ds.
destruct(YcKY start s t h hp live kinds nib len vp vl ret M B Site Pool Buf N Len Ptr Size Run)as(R&P&Buf1).
split;[exact R|exists(Yac hp(n2w 64)),(fun x=>live x \/x=hp),(Yf4 kinds hp leaf_block)].
split;[exact P|split;[exact More|split;[exact Ds|split;[right;reflexivity|split]]]].
- unfold Yf4;destruct(decide _);congruence.
- split;[|exact Buf1];intros n In;split;[left;exact In|unfold Yf4;destruct(decide _)as[->|_];[pose proof(proj1 Blocks hp In);pose proof(YkH(kinds hp));lia|reflexivity]].
Qed.
Theorem tracked_allocating_typed_extension `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds nib len child arr count ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_node_new_ext)s ->Ydo s h hp live kinds ->Yeb s h hp live kinds nib len ->YfG live child ->indexed_node_data s h live kinds ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")len ->Ya s(strlit "child")child ->evaluate(Yh guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\tracked_retained_typed_root s t h hp live kinds hp extension_block arr count.
Proof.
intros M B Site Pool Buf Valid Data Descs RoomD N Len Ch Run.
pose proof Pool as(_&_&_&Heap&_&_&Room&_&_&_&_&Blocks&_).
destruct(YMy start s(Yh guestFn_node_new_ext)M B eq_refl Site)as(base&PH&Lo&Cap&Al).
rewrite Heap in PH;injection PH as<-.
pose proof(path_mapped _ _ _ _ M Site)as Me.
assert(Ne:child<>hp).
{ intro Eq;subst child;destruct Valid as[Zero|In];[subst hp;change(2701131776<=0)in Lo;lia|pose proof(proj1 Blocks hp In);pose proof(YkH(kinds hp));lia]. }
destruct(fresh_indexed_extension_data s t h hp live kinds nib len child ret Me Heap(conj Lo Cap)Al Blocks Data Ne N Len Ch Run)as(_&More).
assert(Sc:Yzs(List.map strlit["nib";"nlen";"child"])s)by(intros k[<-|[<-|[<-|[]]]];eexists;eassumption).
pose proof(YaAR s t hp ret(proj1 Me)Heap Cap Sc Run)as Fresh.
pose proof(Ycg3 s t h hp arr count 56 ret Fresh Descs RoomD ltac:(lia))as Ds.
destruct(YcYK start s t h hp live kinds nib len child ret M B Site Pool Buf N Len Ch Valid Run)as(R&P&Buf1).
split;[exact R|exists(Yac hp(n2w 56)),(fun x=>live x \/x=hp),(Yf4 kinds hp extension_block)].
split;[exact P|split;[exact More|split;[exact Ds|split;[right;reflexivity|split]]]].
- unfold Yf4;destruct(decide _);congruence.
- split;[|exact Buf1];intros n In;split;[left;exact In|unfold Yf4;destruct(decide _)as[->|_];[pose proof(proj1 Blocks hp In);pose proof(YkH(kinds hp));lia|reflexivity]].
Qed.
Theorem framed_tracked_typed_split_edge(track:bool) `{pair_check:DescriptorPairCheck} {F}(s t:state 64 F)h hp live kinds hdr br child i idx name arr count:Ydo s h hp live kinds ->live br ->kinds br=branch_block ->YfG live child ->(Yj2 track)s hdr ->w2n hdr<=w2n h ->i<16 ->eval s idx=Some(ValWord(n2w i)) ->Ya s(strlit "br")br ->Ya s name child ->child<>br ->indexed_node_data s h live kinds ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Ybbo idx name,s)=(None,t) ->indexed_node_data t h live kinds/\Yg5 t arr h count.
Proof.
intros P In Kind V T Low Small I Br Ch Ne Data Desc Room E.
set(addr:=Op asm.Add[Var Local(strlit "br");panLang.Const(n2w 32);Panop Mul[idx;panLang.Const(n2w 8)]]).
assert(A:eval s addr=Some(ValWord(slot_address br i))).
{ unfold addr;cbn[eval extra.OPT_MMAP];rewrite Br,I;change(Some(ValWord(br+(n2w 32+((n2w i*n2w 8)+n2w 0)))%w)=Some(ValWord(slot_address br i)));rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. }
destruct(YbS s t addr(Var Local name)(slot_address br i)child A Ch E)as(_&Cell&Away).
destruct P as(_&_&_&_&_&_&_&_&_&Above&_&Blocks&_).
assert(W:forall a,memory t a=if decide(a=slot_address br i)then Word child else memory s a)by(intros;destruct(decide _)as[->|N];[exact Cell|exact(Away _ N)]).
exact(tracked_write_indexed_child s t h hp live kinds br(32+i*8)child arr count Blocks In ltac:(lia)ltac:(rewrite Kind;change(32+i*8+8<=176);lia)ltac:(exists br;split;[exact In|right;rewrite Kind;exists i;auto])Ne W Data Desc Room ltac:(specialize(Above br In);lia)).
Qed.
End Qdy0.
Module Qdy1.
Import QaOG QaTo QfB Qgn QaRn Q0y QaD.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaO QjU QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP Qp9 Qaa.
Import Parameters.
Import Qp9 QmQ Qgn QaO Qf1.
Import QaX QAd QbJ Qf1.
Import asm.
Import QBh QAd QaLh QEv QaRn QaOL QaMH QyZ QPO QaPV QaUW QaUE QaU9 Qf8 QaSr QaSo QaOI Qdy0 Qdxj Qdxg Qdx0 QaUX.
Theorem framed_tracked_typed_old_suffix_wrap(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr br child seg sl pl arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJV s ->Ydo s h hp live kinds ->live br ->kinds br=branch_block ->YfG live child ->Yeb s h hp live kinds seg sl ->w2n pl<w2n sl ->w2n hdr<=w2n h ->(Yj2 track)s hdr ->Ya s(strlit "br")br ->Ya s(strlit "child")child ->Ya s(strlit "seg")seg ->Ya s(strlit "sal")(sl-pl)%w ->Ya s(strlit "pl")pl ->indexed_node_data s h live kinds ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YcJV,s)=(None,t) ->tracked_retained_typed_root s t h hp live kinds br branch_block arr count/\(Yj2 track)t hdr.
Proof.
intros M B At Pool Live Kind Valid Buf Fit Low Tab Br Ch Seg Sal Pl Data Desc Room Run.
let q:=eval hnf in YcJV in lazymatch q with DecCall _ _ _ ?es _=>set(args:=es)end.
change(evaluate(DecCall(strlit "ex")One(strlit "node_new_ext")args(Ybbo(YcJT(strlit "seg"))(strlit "ex")),s)=(None,t))in Run.
destruct(YBo _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&val&u&fin&Args&Look&Enter&Alloc&_&Site&Store& ->).
unfold args in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Seg,Pl,Sal,Ch in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "node_new_ext")=Some(List.map(fun k=>(strlit k,One))["nib";"nlen";"child"],(Yh guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in*end.
set(off:=(pl+n2w 1)%w).
assert(Suf:Yeb s h hp live kinds(seg+off)%w(sl-off)%w).
{ apply(Y8I _ _ _ _ _ _ _ _ Buf);unfold off;rewrite Yo by(pose proof(w2n_lt sl);lia);lia. }
assert(Args':Ya en(strlit "nib")(seg+off)%w/\Ya en(strlit "nlen")(sl-off)%w/\Ya en(strlit "child")child).
{ unfold en,off,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;rewrite ?(proj1 WORD_ADD_0);replace(sl-(pl+n2w 1))%w with((sl-pl)-n2w 1)%w by word_ring;repeat split. }
destruct Args' as(N&L&C).
pose proof((YcVM track)start en u h hp live kinds(seg+off)%w(sl-off)%w child val hdr M B Enter Pool Suf N L C Valid Low Tab Alloc)as Tu.
destruct(tracked_allocating_typed_extension start en u h hp live kinds(seg+off)%w(sl-off)%w child arr count val M B Enter Pool Suf Valid Data Desc Room N L C Alloc)as(-> &nh&more&ks&P2&Du&Vu&Fresh&_&Grow&Keep).
lazymatch type of Store with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Loc:Ya after(strlit "br")br/\Ya after(strlit "ex")hp/\Ya after(strlit "seg")seg/\Ya after(strlit "pl")pl)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Loc as(Br2&Ex&Seg2&Pl2);destruct(Grow br Live)as(B2&K2);rewrite Kind in K2.
destruct(Ycbs after h nh more ks seg sl pl(strlit "seg")(Keep _ _ Buf)Fit Seg2 Pl2)as(i&Small&Idx).
destruct((Ycbt track)after fin h nh more ks hdr br hp i(YcJT(strlit "seg"))(strlit "ex")P2 B2 K2(or_intror Fresh)Tu Low Small Idx Br2 Ex Store)as(Pf&Tf&Last&_).
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&Blocks&_).
assert(Ne:hp<>br)by(intro Eq;subst br;pose proof(proj1 Blocks hp Live);pose proof(YkH(kinds hp));lia).
destruct((framed_tracked_typed_split_edge track)after fin h nh more ks hdr br hp i(YcJT(strlit "seg"))(strlit "ex")arr count P2 B2 K2(or_intror Fresh)Tu Low Small Idx Br2 Ex Ne Du Vu Room Store)as(Df&Vf).
split;[exists nh,more,ks;split;[exact Pf|split;[exact Df|split;[exact Vf|]]];split;[exact B2|split;[exact K2|split;[exact Grow|intros a l W;exact(Last _ _(Keep _ _ W))]]]|exact Tf].
Qed.
Theorem framed_tracked_typed_new_suffix_leaf(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr br rk rl pl i ptr size arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJW s ->Ydo s h hp live kinds ->live br ->kinds br=branch_block ->Yeb s h hp live kinds rk rl ->w2n pl<w2n rl ->i<16 ->w2n hdr<=w2n h ->(Yj2 track)s hdr ->Ya s(strlit "br")br ->Ya s(strlit "idx")(n2w i) ->Ya s(strlit "rk")rk ->Ya s(strlit "kal")(rl-pl)%w ->Ya s(strlit "pl")pl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YcJW,s)=(None,t) ->tracked_retained_typed_root s t h hp live kinds br branch_block arr count/\(Yj2 track)t hdr.
Proof.
intros M B At Pool Live Kind Buf Fit Small Low Tab Br Idx RK Kal Pl V Sz Data Range Desc Room Run.
let q:=eval hnf in YcJW in lazymatch q with DecCall _ _ _ ?es _=>set(args:=es)end.
change(evaluate(DecCall(strlit "lf")One(strlit "node_new_leaf")args(Ybbo(Var Local(strlit "idx"))(strlit "lf")),s)=(None,t))in Run.
destruct(YBo _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&val&u&fin&Args&Look&Enter&Alloc&_&Site&Store& ->).
unfold args in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite RK,Pl,Kal,V,Sz in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some(List.map(fun k=>(strlit k,One))["nib";"nlen";"vptr";"vlen"],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in*end.
set(off:=(pl+n2w 1)%w).
assert(Suf:Yeb s h hp live kinds(rk+off)%w(rl-off)%w)by(apply(Y8I _ _ _ _ _ _ _ _ Buf);unfold off;rewrite Yo by(pose proof(w2n_lt rl);lia);lia).
assert(Args':Ya en(strlit "nib")(rk+off)%w/\Ya en(strlit "nlen")(rl-off)%w/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size).
{ unfold en,off,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;rewrite ?(proj1 WORD_ADD_0);replace(rl-(pl+n2w 1))%w with((rl-pl)-n2w 1)%w by word_ring;repeat split. }
destruct Args' as(N&L&P&Len).
destruct((YcXB track)start en u h hp live kinds hdr(rk+off)%w(rl-off)%w ptr size val M B Enter Pool Suf Low Tab N L P Len Alloc)as(_&_&Tu&_).
destruct(tracked_allocating_typed_leaf start en u h hp live kinds(rk+off)%w(rl-off)%w ptr size arr count val M B Enter Pool Suf Range Data Desc Room N L P Len Alloc)as(-> &nh&more&ks&P2&Du&Vu&Fresh&_&Grow&Keep).
lazymatch type of Store with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Loc:Ya after(strlit "br")br/\Ya after(strlit "lf")hp/\Ya after(strlit "idx")(n2w i))by(unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Loc as(Br2&Lf&Id);destruct(Grow br Live)as(B2&K2);rewrite Kind in K2.
destruct((Ycbt track)after fin h nh more ks hdr br hp i(Var Local(strlit "idx"))(strlit "lf")P2 B2 K2(or_intror Fresh)Tu Low Small Id Br2 Lf Store)as(Pf&Tf&Last&_).
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&Blocks&_).
assert(Ne:hp<>br)by(intro Eq;subst br;pose proof(proj1 Blocks hp Live);pose proof(YkH(kinds hp));lia).
destruct((framed_tracked_typed_split_edge track)after fin h nh more ks hdr br hp i(Var Local(strlit "idx"))(strlit "lf")arr count P2 B2 K2(or_intror Fresh)Tu Low Small Id Br2 Lf Ne Du Vu Room Store)as(Df&Vf).
split;[exists nh,more,ks;split;[exact Pf|split;[exact Df|split;[exact Vf|]]];split;[exact B2|split;[exact K2|split;[exact Grow|intros a l W;exact(Last _ _(Keep _ _ W))]]]|exact Tf].
Qed.
Theorem framed_tracked_typed_new_split_side(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr br rk rl pl ptr size arr count ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJU s ->Ydo s h hp live kinds ->live br ->kinds br=branch_block ->Yeb s h hp live kinds rk rl ->w2n pl<=w2n rl ->w2n hdr<=w2n h ->(Yj2 track)s hdr ->Ya s(strlit "br")br ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "pl")pl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YcJU,s)=(Some(panSem.Return ret),t) ->ret=ValWord br/\tracked_retained_typed_root s t h hp live kinds br branch_block arr count/\(Yj2 track)t hdr.
Proof.
intros M B At Pool In Kind Buf Fit Low Tab Br RK RL Pl P V Data Range Descs Room E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(kal&fin&Read&Sh&SeqAt&Body& ->).
change(eval s(Op asm.Sub[Var Local(strlit "rl");Var Local(strlit "pl")])=Some kal)in Read;cbn[eval extra.OPT_MMAP]in Read;rewrite RL,Pl in Read;injection Read as<-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Body with evaluate(Seq ?p ?q,_)=_=>destruct(YaE p q _ _ _ eq_refl Body)as(u&Choice&Return)end.
pose proof(reached_child _ _ _ _ _ _ SeqAt(seq_left_run _ _ _))as Site.
assert(L:Ya en(strlit "br")br/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct L as(BrE&Pe&Ve).
assert(BrU:Ya u(strlit "br")br).
{ unfold Ya;lazymatch type of Choice with evaluate(?p,_)=_=>rewrite(Ybf(strlit "br")p eq_refl _ _ _ Choice I)end;exact BrE. }
destruct(Ymd u _(Var Local(strlit "br"))br ret BrU Return)as(-> & ->);split;[reflexivity|].
assert(Args:Ya en(strlit "rk")rk/\Ya en(strlit "pl")pl/\Ya en(strlit "kal")(rl-pl)%w)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Args as(K&PlE&Kal);pose proof(branch_guard en _(rl-pl)%w(n2w 0)Kal)as G;destruct(bool_decide((rl-pl)%w=n2w 0))eqn:Side.
- rewrite(Yrb _ _ _ _ G)in Choice.
destruct(tracked_typed_terminal_post en u h hp live kinds br(strlit "vptr")(strlit "vlen")ptr size arr count Pool In Kind BrE Pe Ve Data Range Descs Room Choice)as(nh&more&ks&Pf&Du&Vu&Member&Kbr&_&Grow&Keep).
split;[exists nh,more,ks;auto 9|exact((YcVH track)en u h hp live kinds br _ _ ptr size hdr Pool In Kind BrE Pe Ve Low Tab Choice)].
- lazymatch type of Choice with evaluate(If ?g ?p ?q,_)=_=>pose proof(reached_child _ _ _ _ _ _ Site(branch_run g p q en _ G))as AtDec end.
rewrite(Ym2 _ _ _ _ G)in Choice.
assert(Less:w2n pl<w2n rl).
{ assert(Ne:(rl-pl)%w<>n2w 0)by(intro Eq;rewrite Eq in Side;discriminate).
assert(w2n(rl-pl)%w<>0)by(intro Eq;apply Ne;rewrite<-(n2w_w2n(rl-pl)%w),Eq;reflexivity).
rewrite word_sub_w2n in H by(apply WORD_LS;exact Fit);lia. }
destruct(YvJ _ _ _ _ _ _ _ _ AtDec Choice)as(iw&last&ReadI&AtSeq&Run& ->).
destruct(Ycbs en h hp live kinds rk rl pl(strlit "rk")Buf Less K PlE)as(i&Small&I);change(eval en(YcJT(strlit "rk"))=Some iw)in ReadI;rewrite I in ReadI;injection ReadI as<-.
destruct(Ya1 _ _ _ _ Run)as(z&Check&Alloc);pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ Check))as AllocAt.
lazymatch type of Check with evaluate(_,?st)=_=>set(inner:=st)in*end.
pose proof(YIu _ _ inner z(YJ _ _(proj1 M)_ _ AtSeq)Check)as ->.
assert(Ops:Ya inner(strlit "br")br/\Ya inner(strlit "idx")(n2w i) /\Ya inner(strlit "rk")rk/\Ya inner(strlit "kal")(rl-pl)%w/\Ya inner(strlit "pl")pl/\Ya inner(strlit "vptr")ptr/\Ya inner(strlit "vlen")size)by(unfold inner,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8).
destruct Ops as(BrI&Id&Ki&Ka&PlI&Pi&Vi);exact((framed_tracked_typed_new_suffix_leaf track)start inner last h hp live kinds hdr br rk rl pl i ptr size arr count M B AllocAt Pool In Kind Buf Less Small Low Tab BrI Id Ki Ka PlI Pi Vi Data Range Descs Room Alloc).
Qed.
End Qdy1.
Module Qdy2.
Import QaOG QaTo QaPY QaMB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaO QQ.
Import lemmas.
Import Qsy QmQ.
Import Parameters.
Import QmQ QaP Qp9.
Import Parameters.
Import Qp9 QmQ QaO Qf1.
Import QaX QAd QbJ QXt Qf1.
Import asm.
Import QaLf QMc QBh QXt QdA QAd QaLg QaLh Q0y QaD QaLj QaRn QyZ QPO QaUW QaUX QaU9 QaSr Qf8 QaSo QaU3 QaU0 Qac Qdy0 Qdy1 Qdxg Qdx0 QdxZ QaUY.
Definition framed_tracked_typed_suffix_update(track:bool) `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)h hdr arr count:=forall s t hp live kinds br child rk rl seg sl pl ptr size ret,reached QG.entry_call start YcJS s ->Ydo s h hp live kinds ->live br ->kinds br=branch_block ->YfG live child ->Yeb s h hp live kinds seg sl ->Yeb s h hp live kinds rk rl ->(Yj2 track)s hdr ->Ya s(strlit "br")br ->Ya s(strlit "child")child ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "pl")pl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->w2n pl<w2n sl ->w2n pl<=w2n rl ->child<>br ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YcJS,s)=(Some(panSem.Return ret),t) ->ret=ValWord br/\tracked_retained_typed_root s t h hp live kinds br branch_block arr count/\(Yj2 track)t hdr.
Theorem framed_tracked_typed_suffix_update_closed(track:bool) `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)h hdr arr count:mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->(framed_tracked_typed_suffix_update track)start h hdr arr count.
Proof.
intros M B Low s t hp live kinds br child rk rl seg sl pl ptr size ret At Pool Live Kind Valid Old Buf Tab Br Ch Se Sl Rk Rl Pl P V Short Rem Ne Data Range Desc Room E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(sal&fin&Read&Sh&SeqAt&Body& ->).
change(eval s(Op asm.Sub[Var Local(strlit "sl");Var Local(strlit "pl")])=Some sal)in Read;cbn[eval extra.OPT_MMAP]in Read;rewrite Sl,Pl in Read;injection Read as<-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Body with evaluate(Seq ?p ?q,_)=_=>destruct(YaE p q _ _ _ eq_refl Body)as(u&Direct&Rest)end.
lazymatch type of Rest with evaluate(Seq ?p ?q,_)=_=>destruct(YaE p q _ _ _ eq_refl Rest)as(z&Wrap&Last)end.
pose proof(reached_child _ _ _ _ _ _ SeqAt(seq_left_run _ _ _))as DirAt.
pose proof(reached_child _ _ _ _ _ _ SeqAt(seq_right_run _ _ _ _ Direct))as RestAt.
pose proof(reached_child _ _ _ _ _ _ RestAt(seq_left_run _ _ _))as WrapAt.
pose proof(reached_child _ _ _ _ _ _ RestAt(seq_right_run _ _ _ _ Wrap))as LastAt.
assert(L:Ya en(strlit "br")br/\Ya en(strlit "child")child/\Ya en(strlit "seg")seg/\Ya en(strlit "pl")pl/\Ya en(strlit "sal")(sl-pl)%w)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 6).
destruct L as(Be&Ce&Seg&PlE&Sal).
assert(First:Ydo u h hp live kinds/\indexed_node_data u h live kinds/\Yg5 u arr h count/\(Yj2 track)u hdr/\forall k l,Yeb s h hp live kinds k l ->Yeb u h hp live kinds k l).
{ destruct(YcJZ start en u _ _ _ DirAt Direct)as[(_&Put)|(_&Skip)].
- destruct(Ycbs en h hp live kinds seg sl pl(strlit "seg")Old Short Seg PlE)as(i&Small&Id).
destruct((Ycbt track)en u h hp live kinds hdr br child i(YcJT(strlit "seg"))(strlit "child")Pool Live Kind Valid Tab Low Small Id Be Ce Put)as(Pu&Tu&Keep&_).
destruct((framed_tracked_typed_split_edge track)en u h hp live kinds hdr br child i(YcJT(strlit "seg"))(strlit "child")arr count Pool Live Kind Valid Tab Low Small Id Be Ce Ne Data Desc Room Put)as(Du&Vu);auto 6.
- rewrite evaluate_eqn in Skip;injection Skip as<-;auto 6. }
destruct First as(Pu&Du&Vu&Tu&KeepU).
lazymatch type of Direct with evaluate(?p,_)=_=>set(direct:=p)in*end.
lazymatch type of Wrap with evaluate(?p,_)=_=>set(wrap:=p)in*end.
assert(Ku:forall k w,framed k direct=true ->Ya en k w ->Ya u k w)by(intros k w Fd H;unfold Ya;rewrite(Ybf k direct Fd _ _ _ Direct I);exact H).
assert(Second:tracked_retained_typed_root u z h hp live kinds br branch_block arr count/\(Yj2 track)z hdr).
{ destruct(YcJZ start u z _ _ _ WrapAt Wrap)as[(Act&Alloc)|(_&Skip)].
- exact((framed_tracked_typed_old_suffix_wrap track)start u z h hp live kinds hdr br child seg sl pl arr count M B Act Pu Live Kind Valid(KeepU _ _ Old)Short Low Tu(Ku(strlit "br")_ eq_refl Be)(Ku(strlit "child")_ eq_refl Ce)(Ku(strlit "seg")_ eq_refl Seg)(Ku(strlit "sal")_ eq_refl Sal)(Ku(strlit "pl")_ eq_refl PlE)Du Vu Room Alloc).
- rewrite evaluate_eqn in Skip;injection Skip as<-;split;[exists hp,live,kinds;auto 9|exact Tu]. }
destruct Second as((nh&more&ks&Pz&Dz&Vz&Bz&Kz&Grow&KeepZ) &Tz).
assert(K:forall k w,framed k direct=true ->framed k wrap=true ->k<>strlit "sal" ->Ya s k w ->Ya z k w).
{ intros k w Fd Fw Different H;unfold Ya;rewrite(Ybf k wrap Fw _ _ _ Wrap I),(Ybf k direct Fd _ _ _ Direct I);unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct((framed_tracked_typed_new_split_side track)start z fin h nh more ks hdr br rk rl pl ptr size arr count ret M B LastAt Pz Bz Kz(KeepZ _ _(KeepU _ _ Buf))Rem Low Tz(K(strlit "br")_ eq_refl eq_refl ltac:(discriminate)Br)(K(strlit "rk")_ eq_refl eq_refl ltac:(discriminate)Rk)(K(strlit "rl")_ eq_refl eq_refl ltac:(discriminate)Rl)(K(strlit "pl")_ eq_refl eq_refl ltac:(discriminate)Pl)(K(strlit "vptr")_ eq_refl eq_refl ltac:(discriminate)P)(K(strlit "vlen")_ eq_refl eq_refl ltac:(discriminate)V)Dz Range Vz Room Last)as(R& (nh2&final&tags&Pf&Df&Vf&Bf&Kf&Grow2&KeepF) &Tf).
split;[exact R|split;[exists nh2,final,tags;split;[exact Pf|split;[exact Df|split;[exact Vf|]]];split;[exact Bf|split;[exact Kf|split]]|exact Tf]].
- intros n H;destruct(Grow n H)as(H1&X);destruct(Grow2 n H1)as(H2&Y);split;[exact H2|congruence].
- intros a l H;exact(KeepF _ _(KeepZ _ _(KeepU _ _ H))).
Qed.
Theorem framed_tracked_typed_extension_split_body(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr node rk rl seg sl pl ptr size arr count ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJR s ->Ydo s h hp live kinds ->live node ->kinds node=extension_block ->Yeb s h hp live kinds rk rl ->(Yj2 track)s hdr ->w2n hdr<=w2n h ->Ya s(strlit "node")node ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->Ya s(strlit "pl")pl ->memory s(node+n2w 32)%w=Word seg ->memory s(node+n2w 40)%w=Word sl ->w2n pl<w2n sl ->w2n pl<=w2n rl ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YcJR,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\tracked_retained_typed_root s t h hp live kinds hp branch_block arr count/\(Yj2 track)t hdr.
Proof.
intros M B At Pool In Kind Buf Table Low N Rk Rl P V Pl Seg Size Short Rem Data Range Desc RoomD E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(x&last&Read&_&At1&Run1& ->).
pose proof(Yw2 s node 32 seg x N Seg Read)as ->.
set(a:=set_var(strlit "seg")(ValWord seg)s)in*.
assert(Na:Ya a(strlit "node")node)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 Run1)as(y&end2&Read2&_&At2&Run2& ->).
pose proof(Yw2 a node 40 sl y Na Size Read2)as ->.
set(b:=set_var(strlit "sl")(ValWord sl)a)in*.
assert(Nb:Ya b(strlit "node")node)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Na).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At2 Run2)as(z&end3&Read3&_&At3&Run3& ->).
destruct(memory s(node+n2w 48)%w)as[child]eqn:Cell;pose proof(Yw2 b node 48 child z Nb Cell Read3)as ->.
set(c:=set_var(strlit "child")(ValWord child)b)in*.
destruct(Yr9 _ _ _ _ _ _ _ _ _ _ At3 Run3)as(vs&pc&ls&rt&val&u&fin&Args&Look&Enter&Alloc&Shape&Site&Tail& ->).
assert(D:FLOOKUP Yi(strlit "node_new_branch")=Some([],(Yh guestFn_node_new_branch,One)))by(vm_compute;reflexivity).
change(lookup_code(code c)(strlit "node_new_branch")vs=Some(pc,(ls,rt)))in Look.
pose proof(YJ _ _(proj1 M)_ _ At3)as Code;unfold lookup_code in Look;rewrite Code,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof Pool as(_&_&_&H0&_&_&Room&_&_&_&_&Blocks&Graph&_).
destruct(YMy start en(Yh guestFn_node_new_branch)M B eq_refl Enter)as(base&Ptr&Lo&Cap&Al);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Ptr;rewrite H0 in Ptr;injection Ptr as<-.
destruct(fresh_indexed_branch_data en u h hp live kinds val(path_mapped _ _ _ _ M Enter)H0(conj Lo Cap)Al Blocks Data Alloc)as(_&Du).
pose proof(YaGo en u hp val Code H0 Cap Al Alloc)as Fresh0.
pose proof(Ycg3 en u h hp arr count 176 val Fresh0 Desc RoomD ltac:(lia))as Vu.
destruct(YaGo en u hp val Code H0 Cap Al Alloc)as(_&_&_&Gl&Away).
assert(Tu:(Yj2 track)u hdr)by(apply((Y6A track)en u hdr hdr Table(N.le_refl _));[rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Alloc))|intros addr _ H;apply Away;left;lia]).
destruct(YcKX start en u h hp live kinds val M B Enter Pool Alloc)as(-> &New&Keep).
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Loc:Ya after(strlit "br")hp/\Ya after(strlit "child")child/\Ya after(strlit "seg")seg/\Ya after(strlit "sl")sl/\Ya after(strlit "rk")rk/\Ya after(strlit "rl")rl/\Ya after(strlit "pl")pl/\Ya after(strlit "vptr")ptr/\Ya after(strlit "vlen")size).
{ unfold after,c,b,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 10. }
destruct Loc as(Br&Ch&Se&Sl&K&L&Pf&Pt&Sz).
pose proof(YcXH s h hp live kinds node seg sl Pool In(or_intror Kind)Seg Size)as SegB.
pose proof(proj2(Graph node In))as Edge;rewrite Kind in Edge;change(YfG live(theWord(memory s(node+n2w 48)%w)))in Edge;rewrite Cell in Edge;change(YfG live child)in Edge.
set(nh:=Yac hp(n2w 176));set(more:=fun x=>live x \/x=hp);set(ks:=Yf4 kinds hp branch_block).
assert(Pu:Ydo after h nh more ks)by exact New.
assert(BrLive:more hp)by(right;reflexivity).
assert(BrKind:ks hp=branch_block)by(unfold ks,Yf4;destruct(decide _);congruence).
assert(Grow:forall x,live x ->more x/\ks x=kinds x).
{ intros x X;split;[left;exact X|unfold ks,Yf4;destruct(decide _)as[->|_];[pose proof(proj1 Blocks hp X);pose proof(YkH(kinds hp));lia|reflexivity]]. }
pose proof Keep as Preserve.
assert(Ne:child<>hp)by(intro Eq;subst child;destruct Edge as[Z0|I0];[subst hp;change(2701131776<=0)in Lo;lia|pose proof(proj1 Blocks hp I0);pose proof(YkH(kinds hp));lia]).
assert(NewChild:YfG more child)by(destruct Edge as[Z|V1];[left;exact Z|right;exact(proj1(Grow child V1))]).
destruct((framed_tracked_typed_suffix_update_closed track)start h hdr arr count M B Low after fin nh more ks hp child rk rl seg sl pl ptr size ret Site Pu BrLive BrKind NewChild(Preserve _ _ SegB)(Preserve _ _ Buf)Tu Br Ch Se Sl K L Pf Pt Sz Short Rem Ne Du Range Vu RoomD Tail)as(R& (endhp&finlive&finks&Pfin&Dfin&Vfin&Mem&Rkind&Grow2&Last) &Tab).
split;[exact R|split;[exists endhp,finlive,finks;split;[exact Pfin|split;[exact Dfin|split;[exact Vfin|]]];split;[exact Mem|split;[exact Rkind|split]]|exact Tab]].
- intros n V1;destruct(Grow n V1)as(V2&K2);destruct(Grow2 n V2)as(V3&K3);split;[exact V3|congruence].
- intros k l Buffer;exact(Last _ _(Preserve _ _ Buffer)).
Qed.
End Qdy2.
Module Qdy3.
Import QaOG QaTo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QaM QbJ QRu Qf1.
Import QaLd QaOL QyZ QPO QaUW QaU9 QaSr Qdy0 Qdxg Qdx0 QaUZ.
Theorem framed_tracked_typed_split_wrap(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr seg pl br arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJP s ->Ydo s h hp live kinds ->Yeb s h hp live kinds seg pl ->live br ->(Yj2 track)s hdr ->w2n hdr<=w2n h ->Ya s(strlit "seg")seg ->Ya s(strlit "pl")pl ->Ya s(strlit "br")br ->indexed_node_data s h live kinds ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YcJP,s)=(None,t) ->exists r k,Ya t(strlit "r")r/\(r=br \/r=hp) /\tracked_retained_typed_root s t h hp live kinds r k arr count/\(Yj2 track)t hdr.
Proof.
intros M B At Pool Buf In Tab Low Se Pl Br Data Desc Room E.
let p:=eval hnf in YcJP in lazymatch p with If ?g ?yes ?no=>set(test:=g);set(alloc:=yes);set(direct:=no)end.
change(evaluate(If test alloc direct,s)=(None,t))in E.
pose proof E as Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice.
destruct(eval s test)as[[[w]| |]|]eqn:G;try discriminate Choice.
pose proof(reached_child _ _ _ _ _ _ At(branch_run test alloc direct s w G))as Side.
destruct(negb _)eqn:T in Choice,Side.
- destruct(Yqi _ _ _ _ _ Choice)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Enter:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Side|eapply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YAW;exact Choice]]]. }
change(extra.OPT_MMAP(eval s)[Var Local(strlit "seg");Var Local(strlit "pl");Var Local(strlit "br")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Se,Pl,Br in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(Yh guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(A:Ya en(strlit "nib")seg/\Ya en(strlit "nlen")pl/\Ya en(strlit "child")br).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct A as(N&L&C).
pose proof((YcVM track)start en z h hp live kinds seg pl br v hdr M B Enter Pool Buf N L C(or_intror In)Low Tab Run)as Tz.
destruct(tracked_allocating_typed_extension start en z h hp live kinds seg pl br arr count v M B Enter Pool Buf(or_intror In)Data Desc Room N L C Run)as(-> &Post).
exists hp,extension_block;split;[reflexivity|split;[right;reflexivity|exact(conj Post Tz)]].
- change(evaluate(Assign Local(strlit "r")(Var Local(strlit "br")),s)=(None,t))in Choice.
rewrite(YMc _ _ _ _ _ Br Choice);exists br,(kinds br);split;[reflexivity|split;[left;reflexivity|split;[exists hp,live,kinds;auto 9|exact Tab]]].
Qed.
End Qdy3.
Module Qdy4.
Import QaOG QaTo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaB QQ.
Import lemmas.
Import Qsy QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ QaB Qf1.
Import QaX QAd QbJ Qf1.
Import QaLc QaLd.
Import asm.
Import QaLf QaMH QaPY QPO QyZ QaUY QaUZ QaU9 QaSr Qf8 Qdy2 Qdy3 Qdxg Qdx0 QaUa.
Theorem framed_tracked_typed_extension_mismatch(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr node key len level seg sl pl ptr size arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJL s ->Ydo s h hp live kinds ->live node ->kinds node=extension_block ->Yeb s h hp live kinds key len ->(Yj2 track)s hdr ->w2n hdr<=w2n h ->Ya s(strlit "node")node ->Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")len ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->Ya s(strlit "pl")pl ->memory s(node+n2w 32)%w=Word seg ->memory s(node+n2w 40)%w=Word sl ->w2n level<=w2n len ->w2n pl<w2n sl ->w2n pl<=w2n len-w2n level ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YcJL,s)=(None,t) ->exists r tag,Ya t(strlit "r")r/\w2n hp<=w2n r/\tracked_retained_typed_root s t h hp live kinds r tag arr count/\(Yj2 track)t hdr.
Proof.
intros M B At Pool In Kind Buf Tab Low N K L Kl P V Se Sl Pl Seg Size Bound Prefix Remaining Data Range Desc Room E.
let p:=eval hnf in YcJL in lazymatch p with DecCall _ _ _ ?args _=>set(es:=args)end.
change(evaluate(DecCall(strlit "br")One(strlit "_split_extension")es YcJP,s)=(None,t))in E.
pose proof(YHV _ _ _ _ _ s t E)as Tick.
destruct(Yhl _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&fin&Args&Look&Run&Wrap& ->).
assert(Call:QJ.entry_call s(strlit "_split_extension")es pc ls rt)by(exists vs;auto).
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s)))by(eapply reached_child;[exact At|apply bound_run with(rt:=rt);exact Call]).
unfold es in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite N,K,L,Kl,P,V,Pl in Args.
change(Some[ValWord node;ValWord(key+(level+n2w 0))%w;ValWord(len-level)%w;ValWord ptr;ValWord size;ValWord pl]=Some vs)in Args.
rewrite(proj1 WORD_ADD_0)in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "_split_extension")=Some(List.map(fun k=>(strlit k,One))["node";"rk";"rl";"vptr";"vlen";"pl"],(YcJR,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(A:Ya en(strlit "node")node/\Ya en(strlit "rk")(key+level)%w/\Ya en(strlit "rl")(len-level)%w/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size/\Ya en(strlit "pl")pl).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct A as(Nd&Rk&Rl&Pt&Sz&Pf).
assert(Fit:w2n pl<=w2n(len-level)%w)by(rewrite word_sub_w2n by(apply WORD_LS;exact Bound);exact Remaining).
destruct((framed_tracked_typed_extension_split_body track)start en z h hp live kinds hdr node(key+level)%w(len-level)%w seg sl pl ptr size arr count v M B Site Pool In Kind(Y8I s h hp live kinds key len level Buf Bound)Tab Low Nd Rk Rl Pt Sz Pf Seg Size Prefix Fit Data Range Desc Room Run)as(-> & (nh&more&ks&Pz&Dz&Vz&BrIn&BrK&Grow&Keep) &Tz).
lazymatch type of Wrap with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(End:reached QG.entry_call start YcJP after)by(eapply reached_child;[exact At|eapply continuation_run;[exact Call|exact Run|reflexivity|reflexivity]]).
assert(Loc:Ya after(strlit "seg")seg/\Ya after(strlit "pl")pl/\Ya after(strlit "br")hp).
{ unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Loc as(SegW&PlW&BrW);pose proof(YcXH s h hp live kinds node seg sl Pool In(or_intror Kind)Seg Size)as Old.
destruct((framed_tracked_typed_split_wrap track)start after fin h nh more ks hdr seg pl hp arr count M B End Pz(Keep _ _(YcKn s h hp live kinds seg sl pl Old ltac:(lia)))BrIn Tz Low SegW PlW BrW Dz Vz Room Wrap)as(r&tag&R&Age& (endhp&final&tags&Pfin&Dfin&Vfin&Mem&Kr&G2&K2) &Tfin).
exists r,tag;split;[apply Ycw;[discriminate|exact R]|split;[destruct Age as[->| ->];[lia|pose proof Pz as(_&_&_&_&_&_&_&_&_&_&_&Blocks&_);pose proof(proj1 Blocks hp BrIn);lia]|split;[exists endhp,final,tags;split;[exact Pfin|split;[exact Dfin|split;[exact Vfin|split;[exact Mem|split;[exact Kr|split]]]]]|exact Tfin]]].
- intros n Hit;destruct(Grow n Hit)as(A1&Eq);destruct(G2 n A1)as(A2&Eq2);split;[exact A2|congruence].
- intros a l Buf0;exact(K2 _ _(Keep _ _ Buf0)).
Qed.
End Qdy4.
Module Qdy5.
Import QaOG QaTo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaO QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP Qp9.
Import Parameters.
Import Qp9 QmQ QaO Qf1.
Import QaX QAd QbJ QyZ QPO Qgq.
Import QaMJ QaPe QaPf QaRH QaMR QaLc Qyj Qba Qa6J QaUa QaU9 QaUH Qf8 QaSr Qdy4 Qdxg Qdxm Qdx0 QaUb.
Theorem framed_tracked_typed_insert_extension(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr node key len level ptr size arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yb0v s ->Ydo s h hp live kinds ->live node ->kinds node=extension_block ->Yeb s h hp live kinds key len ->Ya s(strlit "node")node ->YkA s key len level ptr size ->Ya s(strlit "go")(n2w 0) ->w2n level<=w2n len ->w2n hdr<=w2n h ->(Yj2 track)s hdr ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Yb0v,s)=(None,t) -> (exists r tag,Ya t(strlit "r")r/\Ya t(strlit "go")(n2w 0) /\w2n hp<=w2n r/\tracked_retained_typed_root s t h hp live kinds r tag arr count/\(Yj2 track)t hdr) \/ (let slot:=(node+n2w 48)%w in let child:=theWord(memory s slot)in Ya t(strlit "r")node/\Ya t(strlit "go")(n2w 1) /\Ya t(strlit "next_slot")slot/\Ya t(strlit "next_node")child/\YfG live child/\memory t=memory s/\globals t=globals s).
Proof.
intros M B At Pool In Kind Buf N(K&Len&Lv&P&V)Off Bound Low T Data Range Desc Room E.
destruct(YcJO start s t node key level len M At N K Lv Len Bound E)as(en&fin&seg&sl&pl&Site&Run&_&Mem&Gl&RetMem&RetGl&Keep&Exit&Se&Sl&Pl&Seg&Size&A&Blen).
assert(D:memaddrs en=memaddrs s)by(rewrite(YbJ _ _ _ _ Site),(YbJ _ _ _ _ At);reflexivity).
assert(BE:be en=be s)by(rewrite(Qyj.reached_byte_order _ _ _ _ Site),(Qyj.reached_byte_order _ _ _ _ At);reflexivity).
destruct(YQU s en h hp live kinds Mem Gl D BE)as(Pen&Ben).
assert(Te:(Yj2 track)en hdr)by(apply((Y6A track)s en hdr hdr T(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]).
assert(Ne:Ya en(strlit "node")node)by(apply Keep;[repeat split;discriminate|exact N]).
pose proof(evaluate_invariants _ _ _ _ E)as(Dt&_&Bt&_);pose proof(evaluate_invariants _ _ _ _ Run)as(Df&_&Bf&_).
assert(D2:memaddrs t=memaddrs fin)by(congruence);assert(B2:be t=be fin)by(congruence).
destruct(bool_decide(pl=sl))eqn:Choice in Site,Run.
- destruct((YcaI track)en fin h hp live kinds hdr node(YJ _ _(proj1 M)_ _ Site)(Pen Pool)Te In Kind Ne Run)as(_&_&_&R&On&Ns&Nc&Valid&_&M1&G1).
rewrite Mem in Nc,Valid;right;cbv zeta;split;[apply Exit;[repeat split;discriminate|exact R]|split;[apply Exit;[repeat split;discriminate|exact On]|split;[apply Exit;[repeat split;discriminate|exact Ns]|split;[apply Exit;[repeat split;discriminate|exact Nc]|split;[exact Valid|split;congruence]]]]].
- assert(Short:w2n pl<w2n sl)by(destruct(N.eq_dec(w2n pl)(w2n sl))as[Eq|Diff];[assert(pl=sl)by(rewrite<-(n2w_w2n pl),<-(n2w_w2n sl),Eq;reflexivity);subst pl;assert(bool_decide(sl=sl)=true)by(apply bool_decide_spec;reflexivity);congruence|lia]).
destruct(tracked_indexed_memory_frame s en h live kinds arr count Mem Data Desc)as(De&Ve).
destruct((framed_tracked_typed_extension_mismatch track)start en fin h hp live kinds hdr node key len level seg sl pl ptr size arr count M B Site(Pen Pool)In Kind(Ben _ _ Buf)Te Low Ne(Keep(strlit "key")_ ltac:(repeat split;discriminate)K)(Keep(strlit "level")_ ltac:(repeat split;discriminate)Lv)(Keep(strlit "klen")_ ltac:(repeat split;discriminate)Len) (Keep(strlit "vptr")_ ltac:(repeat split;discriminate)P)(Keep(strlit "vlen")_ ltac:(repeat split;discriminate)V)Se Sl Pl ltac:(rewrite Mem;exact Seg)ltac:(rewrite Mem;exact Size)Bound Short Blen De Range Ve Room Run)as(r&tag&R&Age& (nh&more&ks&Pf&Dfin&Vfin&Hit&Kr&Grow&Buff) &Tf).
destruct(YQU fin t h nh more ks RetMem RetGl D2 B2)as(Pt&Bt2).
left;exists r,tag;split;[apply Exit;[repeat split;discriminate|exact R]|split;[apply Exit;[repeat split;discriminate|unfold Ya;rewrite(Ybf(strlit "go")YcJL eq_refl _ _ _ Run I);apply Keep;[repeat split;discriminate|exact Off]]|split;[exact Age|split]]].
+destruct(tracked_indexed_memory_frame fin t h more ks arr count RetMem Dfin Vfin)as(Dend&Vend).
exists nh,more,ks;split;[exact(Pt Pf)|split;[exact Dend|split;[exact Vend|split;[exact Hit|split;[exact Kr|split;[exact Grow|intros a l H;exact(Bt2 _ _(Buff _ _(Ben _ _ H)))]]]]]].
+apply((Y6A track)fin t hdr hdr Tf(N.le_refl _));[rewrite RetGl;reflexivity|exact D2|intros;rewrite RetMem;reflexivity].
Qed.
End Qdy5.
Module Qdy6.
Import QaOG QaTo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaB QjU QQ.
Import lemmas.
Import Qsy QmQ.
Import Parameters.
Import QmQ QaP Qp9.
Import Parameters.
Import Qp9 QmQ Qgn QaB QFT Qf1.
Import QaX QAd QbJ Q6A QPO QaMJ Qf1 Qa6F QP6 Qsy QaOv QaMR QFT QaR3 QaQs QaLb QaFh QaUb QaU9 QaUH Qf8 QaSr QaUJ QyZ Qdy5 Qdxg Qdxm Qdx0 Qdxo QaUc.
Theorem framed_tracked_typed_extension_dispatch(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds node key len level ptr size hdr arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yq5 s ->Ydo s h hp live kinds ->live node ->kinds node=extension_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Yeb s h hp live kinds key len ->YkA s key len level ptr size ->w2n level<=w2n len ->Ya s(strlit "go")(n2w 0) ->w2n hdr<=w2n h ->(Yj2 track)s hdr ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Yq5,s)=(None,t) -> (exists r tag,Ya t(strlit "r")r/\Ya t(strlit "go")(n2w 0) /\w2n hp<=w2n r/\tracked_retained_typed_root s t h hp live kinds r tag arr count/\(Yj2 track)t hdr) \/ (let slot:=(node+n2w 48)%w in let child:=theWord(memory t slot)in Ydo t h hp live kinds/\(Yj2 track)t hdr/\Yeb t h hp live kinds key len/\Ya t(strlit "r")node/\Ya t(strlit "go")(n2w 1) /\Ya t(strlit "next_slot")slot/\Ya t(strlit "next_node")child/\YfG live child/\ indexed_node_data t h live kinds/\Yg5 t arr h count/\forall a,YYe live kinds a ->memory t a=memory s a).
Proof.
intros M B At Pool In Kind Nz N Buf(Ky&Ln&Le&V&VL)Bound Go Low Table Data Range Desc Room E;pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&_);pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag;change(theWord(memory s node)=n2w 2)in Tag;pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof(branch_guard s _ node(n2w 0)N)as G;destruct(bool_decide(node=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
let p:=eval hnf in Yq5 in lazymatch p with If ?g ?yes ?no=>change(evaluate(If g yes no,s)=(None,t))in E;pose proof(reached_child _ _ _ _ _ _ At(branch_run g yes no s _ G))as AtK end.
rewrite(Ym2 _ _ _ _ G)in E;destruct(YvJ _ _ _ _ _ _ _ _ AtK E)as(val&z&Read&Inner&Run& ->).
assert(Cell:memory s(node+n2w 0)%w=Word(n2w 2)).
{ rewrite(proj1 WORD_ADD_0),<-Tag;destruct(memory s node);reflexivity. }
pose proof(Yw2 s node 0(n2w 2)val N Cell Read)as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ya1 _ _ _ _ Run)as(x&Reject&Rest).
assert(K:Ya en(strlit "k")(n2w 2))by reflexivity.
destruct(YcGN en x(n2w 2)C K Reject)as(_& ->).
pose proof(reached_child _ _ _ _ _ _ Inner(seq_right_run _ _ _ _ Reject))as AtSeq.
destruct(Ya1 _ _ _ _ Rest)as(u&W&Choice).
pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ W))as AtIf.
assert(Ne:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
assert(Own:path_returned_root en h node)by(apply Y1U;exists hp,live,kinds;exact(conj Pool(or_intror In))).
pose proof((YcWD track)en u hdr h node C Own Nz Ne Low Table W)as Tu.
destruct(YcL8 en u h hp live kinds node C Pool In Ne W)as(Post&Loc&KeepBuf).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Loc;exact Ne).
assert(Ku:Ya u(strlit "k")(n2w 2))by(unfold Ya;rewrite Loc;exact K).
pose proof(branch_guard u _(n2w 2)(n2w 1)Ku)as T1;pose proof(branch_guard u _(n2w 2)(n2w 2)Ku)as T2.
rewrite(Ym2 _ _ _ _ T1),(Yrb _ _ _ _ T2)in Choice.
assert(Args:YkA u key len level ptr size)by(unfold YkA,Ya;rewrite Loc;unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(Off:Ya u(strlit "go")(n2w 0))by(unfold Ya;rewrite Loc;exact Go).
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ W);exact C).
lazymatch type of AtIf with reached _ _(If ?g ?yes(If ?f ?m ?n))_=>pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run g yes(If f m n)u _ T1))as Second;pose proof(reached_child _ _ _ _ _ _ Second(branch_run f m n u _ T2))as Ext end.
pose proof Pool as(_&_&_&_&_&_&_&_&_&Above&_&Blocks&_).
pose proof(invalidate_indexed_node en u h hp live kinds node C Blocks In Ne Data W)as Du.
pose proof(proj1 Blocks node In)as Hi;pose proof(w2n_lt hp)as Cap.
pose proof(YcgD en u h arr count node C Ne Desc Room ltac:(specialize(Above node In);lia)ltac:(rewrite Kind in Hi;change(w2n node+56<=w2n hp)in Hi;lia)W)as Vu.
destruct((framed_tracked_typed_insert_extension track)start u z h hp live kinds hdr node key len level ptr size arr count M B Ext Post In Kind(KeepBuf _ _ Buf)Nu Args Off Bound Low Tu Du Range Vu Room Choice)as[(r&tag&R&Done&Age& (nh&more&ks&Pf&Dz&Vz&Hit&Kr&Grow&Bf) &Tf)|(R&On&Ns&Nc&Valid&Mem&Gl)].
- left;exists r,tag;split;[apply Ycw;[discriminate|exact R]|split;[apply Ycw;[discriminate|exact Done]|split;[exact Age|split;[exists nh,more,ks;split;[exact Pf|split;[exact Dz|split;[exact Vz|split;[exact Hit|split;[exact Kr|split;[exact Grow|intros a l H;exact(Bf _ _(KeepBuf _ _ H))]]]]]]|exact Tf]]]].
- pose proof(evaluate_invariants _ _ _ _ Choice)as(D&_&BE&_);destruct(YQU u z h hp live kinds Mem Gl D BE)as(Pz&Bz).
assert(Tz:(Yj2 track)z hdr)by(apply((Y6A track)u z hdr hdr Tu(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]).
destruct(tracked_indexed_memory_frame u z h live kinds arr count Mem Du Vu)as(Dz&Vz).
right;cbv zeta;change(memory(YcU s z(strlit "k")))with(memory z);rewrite Mem.
split;[exact(Pz Post)|split;[exact Tz|split;[exact(Bz _ _(KeepBuf _ _ Buf))|split;[apply Ycw;[discriminate|exact R]|split;[apply Ycw;[discriminate|exact On]|split;[apply Ycw;[discriminate|exact Ns]|split;[apply Ycw;[discriminate|exact Nc]|split;[exact Valid|split;[exact Dz|split;[exact Vz|]]]]]]]]]].
intros a Hit;destruct(Ybi4 en u node C Ne W)as(_&Away).
pose proof(YcJK(w2n hp)kinds live node a ltac:(pose proof(w2n_lt hp);lia)Blocks In(YcZx _ _ _ Hit))as Out;apply Away;unfold Ybu5 in Out;tauto.
Qed.
End Qdy6.
Module Qdy7.
Import QaOG QaTo QaSo QyZ.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaO QaB QjU QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ QaB QaO Qf1.
Import QaX QAd QbJ Qf1 Qa6F Qa6G QdP QbB QaQq QaMR QyZ QaRG.
Import Logic.FunctionalExtensionality.
Import QaUV QaUc QaUQ QaUH QaQq QaSr Qdxz Qdy6 Qdxu Qdxm Qdx0 QaUd.
Theorem framed_tracked_typed_extension_rows_closed(track:bool) `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)h hdr arr count:mapped start ->base_addr start=n2w sourceBase ->(framed_tracked_typed_extension_row track)start h hdr arr count.
Proof.
intros M Base s t hp live kinds root oldslot node key len level ptr size At Pool In Kind Nz Node Slot Root Parent Old Buf Keys Bound Low Table Data Range Desc Room E.
do 4(let val:=fresh "value" in let fin:=fresh "after" in destruct(YvJ _ _ _ _ _ _ _ _ At E)as(val&fin&_&Next&Inner& ->);clear E At;rename Inner into E;rename Next into At).
destruct(Ya1 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya1 _ _ _ _ Rest)as(z&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as Site.
destruct(YcZ _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:YkA en key len level ptr size)by(unfold en,YkA,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
pose proof((framed_tracked_typed_extension_dispatch track)start en z h hp live kinds node key len level ptr size hdr arr count M Base Site Pool In Kind Nz Nd Buf Args Bound eq_refl Low Table Data Range Desc Room Choice)as Act.
assert(Sz:Ya z(strlit "slot")oldslot/\Ya z(strlit "result")root).
{ split;unfold Ya;[rewrite(Ybf(strlit "slot")Yq5 eq_refl _ _ _ Choice I)|rewrite(Ybf(strlit "result")Yq5 eq_refl _ _ _ Choice I)];unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption. }
assert(C:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(YJ _ _(proj1 M)_ _ Site)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in*end.
assert(Go:forall w,Ya z(strlit "go")w ->Ya fin(strlit "go")w)by(intros w H;unfold Ya;rewrite(Ybf(strlit "go")YT2 eq_refl _ _ _ Tail I);exact H).
destruct Act as[(r&tag&R&Off&Age& (nh&more&ks&Pz&Dz&Vz&Hit&Kr&Grow&Bz) &Tz)|(Pz&Tz&Bz&R&On&Ns&Nc&Valid&Dz&Vz&OldCells)].
- destruct((YcaG track)z fin h nh more ks hdr root oldslot r C Pz Tz Low(YcaF _ _ _ _ _ _ Grow Parent)Hit(proj1 Sz)(proj2 Sz)R Tail)as(pub&Live&Res&Pf&Tf&_).
assert(EndData:indexed_node_data fin h more ks/\ Yg5 fin arr h count).
{ destruct Parent as[Zero|(_&parent&Pin&Link)].
- subst oldslot;destruct(YcZC z fin r C(proj1 Sz)R Tail)as(_&Mem&_);exact(tracked_indexed_memory_frame z fin h more ks arr count Mem Dz Vz).
- destruct(Grow parent Pin)as(LiveP&Kp);assert(Apart:r<>parent).
{ intro Eq;subst r;pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&Blocks&_);pose proof(proj1 Blocks parent Pin);pose proof(YkH(kinds parent));lia. }
assert(Link2:YcgE(ks parent)parent oldslot)by(rewrite Kp;exact Link).
destruct((framed_tracked_typed_interior_tail track)z fin h nh more ks hdr parent oldslot r arr count C Pz Tz Low LiveP Link2(or_intror Hit)Apart(proj1 Sz)R Dz Vz Room Tail)as(_&Df&Vf&_);exact(conj Df Vf). }
destruct EndData as(Df&Vf).
left;exists pub;split;[repeat(apply Ycw;[discriminate|]);exact(Go _ Off)|split;[repeat(apply Ycw;[discriminate|]);exact Res|split;[exists nh,more,ks;exact(conj Pf(conj Df(or_intror Live)))|exact(conj Vf Tf)]]].
- destruct((YcaG track)z fin h hp live kinds hdr root oldslot node C Pz Tz Low Parent In(proj1 Sz)(proj2 Sz)R Tail)as(pub&Live&Res&Pf&Tf&Bf&Mem&Select).
assert(Same:forall a,memory fin a=memory z a).
{ apply Mem;destruct Parent as[Zero|(_&Par)];[right;exact Zero|destruct Old as[Zero|Cell];[right;exact Zero|left;rewrite(OldCells oldslot Par);exact Cell]]. }
destruct(Select _ _ Ns Nc)as(Sf&Cf).
assert(EqMem:memory fin=memory z)by(apply functional_extensionality;exact Same).
destruct(tracked_indexed_memory_frame z fin h live kinds arr count EqMem Dz Vz)as(Df&Vf).
right;split;[|exact(conj Df Vf)];set(next:=(node+n2w 48)%w)in*;set(child:=theWord(memory z next))in*.
exists pub,next,child;split;[exact Live|split;[repeat(apply Ycw;[discriminate|]);exact Res|split;[exists node;split;[exact In|left;auto]|split;[repeat(apply Ycw;[discriminate|]);exact Sf|split;[exact Valid|split;[repeat(apply Ycw;[discriminate|]);exact Cf|split]]]]]].
+change(memory fin next=Word child);rewrite Same;unfold child;destruct(memory z next);reflexivity.
+split;[repeat(apply Ycw;[discriminate|]);exact(Go _ On)|exact(conj Pf(conj Tf(Bf _ _ Bz)))].
Qed.
Definition tracked_typed_extension_rows_closed `{pair_check:DescriptorPairCheck} {F} := @framed_tracked_typed_extension_rows_closed true pair_check F.
End Qdy7.
Module Qdy8.
Import QaTo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ QyZ QPO QaMR QRu Qf1 QdP QaL0 QaLs QaUL QaUM QaMU Qf8 QaTc QaTx QaTt Qdxq Qdxr QdxM QdxY QdxV.
Local Opaque guestAst Yi evaluate.
Import QaUe.
Theorem tracked_typed_leaf_insert_update `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h node vp vl arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yso s ->Ya s(strlit "m")h ->Ya s(strlit "root")node ->YKC s h ->memory s h=Word node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->typed_root_handle s h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vl ->YmE h vp vl ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Yso,s)=(None,t) ->exists r,Ya t(strlit "m")h/\Ya t(strlit "root")r/\typed_returned_node t h r/\Yg5 t arr h count.
Proof.
intros M B At H Old Own Cell Nz Tag Typed P0 L0 Range Descs Room E.
pose proof(YcLE start s t h node M B At H Old Own Cell Nz Tag E)as(q&Hq&Q&Tree).
destruct(Yqi _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YAW;exact E]]]. }
assert(D:FLOOKUP Yi(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn__mpt_insert_node,One)))by(vm_compute;reflexivity).
destruct(buffered_typed_root s h node Own Typed Cell)as(key&len&hp&live&kinds&Pair&Pool& (Data& [Z|In]) &Buf);[contradiction|].
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&_&Graph&_).
assert(Kind:kinds node=leaf_block)by(pose proof(proj1(Graph node In))as T;rewrite Tag in T;destruct(kinds node);first[reflexivity|discriminate T]).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;rewrite Old,Pair in Args.
rewrite P0,L0 in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Keys:YkA entry key len(n2w 0)vp vl)by(unfold entry,YkA,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
assert(Buf0:Yeb entry h hp live kinds(key+n2w 0)%w(len-n2w 0)%w)by(rewrite(proj1 WORD_ADD_0);replace(len-n2w 0)%w with len by word_ring;exact Buf).
destruct(tracked_typed_leaf_root_insertion start entry z h hp live kinds node key len(n2w 0)vp vl arr count v M B Visit N Pool In Kind Nz Buf0 Keys Data Range Descs Room Run)as(r& -> &Flds&Vz).
assert(R:Ya(set_var(strlit "root")(ValWord r)(set_locals(locals s)z))(strlit "root")r)by reflexivity.
unfold Ya in Q,R;rewrite R in Q;injection Q as<-.
exists r;exact(conj Hq(conj R(conj(join_returned_node_fields _ h r Tree Flds)Vz))).
Qed.
End Qdy8.
Module Qdy9.
Import QaOG QaTo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaO QQ.
Import lemmas.
Import QdM QmQ Qiz.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ QaO Qf1.
Import QaX QAd QbJ Qf1 QmA QdP QdM.
Import QaQs QaMR QPO QaR0 QyZ QaUV QaUT QaUU QaTt QaSr Qf8 QaRG Qdxz Qdxx Qdxy QdxV Qdx0 QaUf.
Theorem framed_tracked_typed_cursor_row(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr root slot node key len level ptr size arr count:mapped start ->base_addr start=n2w sourceBase ->(framed_tracked_typed_extension_row track)start h hdr arr count ->reached QG.entry_call start Ydw s ->Ydo s h hp live kinds ->YcgF s live kinds root slot node ->Ya s(strlit "node")node ->Ya s(strlit "slot")slot ->Ya s(strlit "result")root ->Yeb s h hp live kinds key len ->YkA s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(Yj2 track)s hdr ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Ydw,s)=(None,t) ->(framed_tracked_typed_row_outcome track)t h hp live kinds hdr key len arr count.
Proof.
intros M B Ext At Pool Cursor N Sl R Buf Keys Bound Low T Data Range V Room E.
assert(Par:slot=n2w 0 \/(live root/\YYe live kinds slot/\memory s slot=Word node))by(destruct Cursor as[(Z&_)|(Live&P&Cell&_)];auto).
assert(ExtPar:insertion_parent live kinds root slot/\(slot=n2w 0 \/memory s slot=Word node))by(unfold insertion_parent;tauto).
assert(Non:live node ->node<>n2w 0 ->(kinds node=extension_block \/kinds node=branch_block) ->(framed_tracked_typed_row_outcome track)t h hp live kinds hdr key len arr count).
{ intros I Nz[K|K].
- exact(Ext s t hp live kinds root slot node key len level ptr size At Pool I K Nz N Sl R(proj1 ExtPar)(proj2 ExtPar)Buf Keys Bound Low T Data Range V Room E).
- exact((framed_tracked_typed_branch_outcome track)start s t h hp live kinds hdr root slot node key len level ptr size arr count M At Pool I K Nz N Sl R Par Buf Keys Bound Low T Data Range V Room E). }
destruct Cursor as[(_&I&Nz&K)|(Live&Parent&Cell&Ch)];[exact(Non I Nz K)|].
destruct(decide(node=n2w 0))as[->|Nz].
- left;exists root;exact((framed_tracked_typed_interior_null_row track)start s t h hp live kinds hdr root slot key len level ptr size arr count M B At Pool Live N Sl R Parent Buf Keys Bound Low T Data Range V Room E).
- destruct Ch as[Z|I];[contradiction|];destruct(kinds node)eqn:Kind.
+destruct Data as(_&_&Edges);specialize(Edges node I);rewrite Kind in Edges;contradiction.
+left;exists root;exact((framed_tracked_typed_interior_leaf_row track)start s t h hp live kinds hdr root slot node key len level ptr size arr count M B At Pool Live I Kind Nz N Sl R Parent Buf Keys Bound Low T Data Range V Room E).
+apply Non;auto.
+apply Non;auto.
Qed.
Theorem framed_tracked_typed_insert_loop(track:bool) `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)h hdr arr count:mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->(framed_tracked_typed_extension_row track)start h hdr arr count ->forall s t hp live kinds root slot node key len level ptr size,reached QG.entry_call start(While Yev Ydw)s ->Ya s(strlit "go")(n2w 1) ->Ya s(strlit "result")root ->Ya s(strlit "slot")slot ->Ya s(strlit "node")node ->Ydo s h hp live kinds ->(Yj2 track)s hdr ->YcgF s live kinds root slot node ->Yeb s h hp live kinds key len ->YkA s key len level ptr size ->w2n level<=w2n len ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(While Yev Ydw,s)=(None,t) ->exists r,Ya t(strlit "result")r/\typed_returned_node t h r/\Yg5 t arr h count/\(Yj2 track)t hdr.
Proof.
intros M B Low Ext s;remember(clock s)as fuel eqn:Clock;revert s Clock;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t hp live kinds root slot node key len level ptr size At Go Res Sl N Pool Table Cursor Buf Keys Bound Data Range Desc Room E.
assert(G:eval s Yev=Some(ValWord(n2w 1)))by(cbn[Yev Yv8 eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(Ydw,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(YfQ Ydw eq_refl _ _ _ Row)as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start Ydw(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct((framed_tracked_typed_cursor_row track)start(dec_clock s)u h hp live kinds hdr root slot node key len level ptr size arr count M B Ext Site Pool Cursor N Sl Res Buf Keys Bound Low Table Data Range Desc Room Row)as[(r&Off&R&Pr&Du&Tt)|((pub&next&child&Vpub&Result&Slot&Sl0&Ch&Nd&Link&On&P&T&KeyB) &Du&Vu)].
+assert(Stop:eval u Yev=Some(ValWord(n2w 0)))by(cbn[Yev Yv8 eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as<-;exists r;auto.
+assert(Next:reached QG.entry_call start(While Yev Ydw)u)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact C|exact Row|auto]]).
destruct(YcZs start u M B Next On)as(k&l&lev&floor&v&n&K&Lv&L&V&Size&Slice&Fit).
assert(Keep:forall name w,framed name Ydw=true ->Ya s name w ->Ya u name w)by(intros name w Fr H;unfold Ya;rewrite(Ybf name Ydw Fr _ _ _ Row I);exact H).
destruct Keys as(K0&L0&_&V0&S0).
assert(KU:=Keep(strlit "key")key eq_refl K0);assert(LU:=Keep(strlit "klen")len eq_refl L0).
unfold Ya in KU,K,LU,L;rewrite K in KU;injection KU as<-;rewrite L in LU;injection LU as<-.
pose proof(evaluate_clock _ _ _ _ Row)as Drop;change(clock u<=clock s-1)in Drop.
assert(PU:=Keep(strlit "vptr")ptr eq_refl V0);assert(SU:=Keep(strlit "vlen")size eq_refl S0).
unfold Ya in PU,V,SU,Size;rewrite V in PU;injection PU as<-;rewrite Size in SU;injection SU as<-.
exact(IH(clock u)ltac:(lia)u eq_refl t hp live kinds pub next child k l lev v n Next On Result Sl0 Nd P T(or_intror(conj Vpub(conj Slot(conj Link Ch))))KeyB(conj K(conj L(conj Lv(conj V Size))))Fit Du Range Vu Room E).
Qed.
End Qdy9.
Module QdyA.
Import QaOG QaTo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QdM QmQ Qiz.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ QyZ QaLs QPO QRu Qf1 QaMR QmA QdP Qa6R QdM Qa1 QfB QaUf QaUV QaTt QaSr Qf8 QaUM QaTc Qdy9 Qdxz QdxV Qdx0 Qdxr QdxM QaUg.
Theorem framed_tracked_typed_internal_insert_body(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds node key len ptr size arr count ret hdr:mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->(framed_tracked_typed_extension_row track)start h hdr arr count ->reached QG.entry_call start(Yh guestFn__mpt_insert_node)s ->Ya s(strlit "node")node ->Ydo s h hp live kinds ->live node ->node<>n2w 0 ->(kinds node=extension_block \/kinds node=branch_block) ->Yeb s h hp live kinds key len ->YkA s key len(n2w 0)ptr size ->(Yj2 track)s hdr ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Yh guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\typed_returned_node t h r/\Yg5 t arr h count/\(Yj2 track)t hdr.
Proof.
intros M B Low Ext At Nd Pool In Nz Kind Buf Keys Table Data Range Desc Room Run;rewrite insertion_prologue_checked in Run,At;unfold Yb1e,Yb1d in Run,At.
do 3(lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_=>let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&Read&BodyRun& ->);injection Read as<-;pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl))as Next;clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
unfold Yb1c in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While Yev Ydw,entry))as[[o|]u]eqn:Loop.
- injection Run as ->_;exact(False_rect _(YfQ(While Yev Ydw)eq_refl _ _ _ Loop)).
- pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Site.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd).
assert(Args:YkA entry key len(n2w 0)ptr size)by(unfold entry,YkA,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
destruct((framed_tracked_typed_insert_loop track)start h hdr arr count M B Low Ext entry u hp live kinds(n2w 0)(n2w 0)node key len(n2w 0)ptr size Site eq_refl eq_refl eq_refl N Pool Table(or_introl(conj eq_refl(conj In(conj Nz Kind))))Buf Args(N.le_0_l _)Data Range Desc Room Loop)as(r&R&Ready&Vz&Tab).
destruct(Ymd u _(Var Local(strlit "result"))r ret R Run)as(-> & ->);exists r;auto.
Qed.
Import QaL0 QaLs.
Local Opaque guestAst Yi evaluate.
Theorem framed_tracked_typed_internal_insert_update(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h node vp vl arr count hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yso s ->Ya s(strlit "m")h ->Ya s(strlit "root")node ->YKC s h ->memory s h=Word node ->node<>n2w 0 ->(theWord(memory s node)=n2w 2 \/theWord(memory s node)=n2w 3) ->typed_root_handle s h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vl ->YmE h vp vl ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->w2n hdr<=w2n h ->(Yj2 track)s hdr ->(framed_tracked_typed_extension_row track)start h hdr arr count ->evaluate(Yso,s)=(None,t) ->exists r,Ya t(strlit "m")h/\Ya t(strlit "root")r/\typed_returned_node t h r/\Yg5 t arr h count.
Proof.
intros M B At H Old Own Cell Nz Tag Typed P0 L0 Range Descs Room Low Table Ext E.
destruct(Yqi _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YAW;exact E]]]. }
assert(D:FLOOKUP Yi(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn__mpt_insert_node,One)))by(vm_compute;reflexivity).
destruct(buffered_typed_root s h node Own Typed Cell)as(key&len&hp&live&kinds&Pair&Pool& (Data& [Z|In]) &Buf);[contradiction|].
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&_&Graph&_).
assert(Kind:kinds node=extension_block \/kinds node=branch_block)by(pose proof(proj1(Graph node In))as T;destruct Tag as[Z|Z];rewrite Z in T;destruct(kinds node);try discriminate T;auto).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;rewrite Old,Pair in Args.
rewrite P0,L0 in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Keys:YkA entry key len(n2w 0)vp vl)by(unfold entry,YkA,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
assert(Buf0:Yeb entry h hp live kinds(key+n2w 0)%w(len-n2w 0)%w)by(rewrite(proj1 WORD_ADD_0);replace(len-n2w 0)%w with len by word_ring;exact Buf).
destruct((framed_tracked_typed_internal_insert_body track)start entry z h hp live kinds node key len vp vl arr count v hdr M B Low Ext Visit N Pool In Nz Kind Buf Keys Table Data Range Descs Room Run)as(r& -> &TypedR&Vz&_).
exists r;split;[|split;[|exact(conj TypedR Vz)]];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact H|reflexivity].
Qed.
Definition tracked_typed_internal_insert_update `{pair_check:DescriptorPairCheck} {F} := @framed_tracked_typed_internal_insert_update true pair_check F.
End QdyA.
Module QdyB.
Import QaTo QaU8 Qdxf.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ Qtu Qan QaP.
Import Parameters.
Import QmQ Qgn Qf1.
Import QaX QAd QbJ Qtu QyZ Qf1 Qgn QdP QZe QaL0 QaLs QcG Qf8 QaTc QaTt QdxM QdxV.
Local Opaque guestAst Yi evaluate.
Import QaUd QaUg QaUe Qdy7 QdyA Qdy8 QaUh.
Theorem tracked_positive_typed_setter_arm `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hdr arr n old ptr len:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YwN s ->Ya s(strlit "m")h ->Ya s(strlit "root")old ->memory s h=Word old ->YKC s h ->typed_root_handle s h ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->YmE h ptr len ->len<>n2w 0 ->Yg5 s arr h n ->w2n arr+16*n<=w2n h ->w2n hdr<=w2n h ->Ycz s hdr ->evaluate(YwN,s)=(None,t) ->exists r,Ya t(strlit "m")h/\Ya t(strlit "root")r/\typed_returned_node t h r/\Yg5 t arr h n.
Proof.
intros M B At H R Cell Paths Typed P L Range Nonzero V Room Low Table Run.
destruct(decide(old=n2w 0))as[->|Nz].
{ apply(tracked_typed_empty_path_arm start s t h arr n M B At H R Paths);[exists ptr,len;auto|exact Run]. }
assert(Pos:(n2w 0<+len)%w=true).
{ apply WORD_LO;change(0<w2n len);destruct(N.eq_dec(w2n len)0)as[Eq|Ne];[exfalso;apply Nonzero;rewrite<-(n2w_w2n len),Eq;reflexivity|lia]. }
assert(Ptr:ptr<>n2w 0).
{ intro Eq;subst ptr;destruct(proj2 Range Pos)as(_&Lo&_);change(w2n YG<=0)in Lo;vm_compute in Lo;lia. }
let g:=eval hnf in YwN in lazymatch g with If ?guard _ _=>change(evaluate(If guard YyD Yso,s)=(None,t))in Run;assert(G:eval s guard=Some(ValWord(n2w 0)))end.
{ cbn[eval extra.OPT_MMAP asm.word_cmp];rewrite P,L;cbn[ValWord];assert(X:bool_decide(ptr=n2w 0)=false)by(destruct(bool_decide(ptr=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]);assert(Y:bool_decide(len=n2w 0)=false)by(destruct(bool_decide(len=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]);rewrite X,Y;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ G))as Visit;rewrite(Ym2 _ _ _ _ G)in Run.
destruct(decide(theWord(memory s old)=n2w 1))as[Tag|Other].
- exact(tracked_typed_leaf_insert_update start s t h old ptr len arr n M B Visit H R Paths Cell Nz Tag Typed P L Range V Room Run).
- assert(Tags:theWord(memory s old)=n2w 2 \/theWord(memory s old)=n2w 3).
{ destruct Typed as(hp&r&live&kinds& (_&_&_&_&_&_&_&_&_&_&_&_&Graph&_) & (_&_&Edges) &Stored&Member).
rewrite Cell in Stored;injection Stored as<-;destruct Member as[Z|In];[contradiction|].
pose proof(proj1(Graph old In))as Tag;specialize(Edges old In);destruct(kinds old);cbn[YmH]in Tag;intuition congruence. }
exact(tracked_typed_internal_insert_update start s t h old ptr len arr n hdr M B Visit H R Paths Cell Nz Tags Typed P L Range V Room Low Table(tracked_typed_extension_rows_closed start h hdr arr n M B)Run).
Qed.
End QdyB.
Module QdyC.
Import QaTo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QN QT QU QbJ QJ QaX QbE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ Qtu QI5 QaP QaS QHd.
Import Parameters.
Import Quf QmQ Qf1.
Import QaX QAd QbJ Quf Qtu.
Import Qa1 QaD QaN QZe QyZ QUa QaLs.
Import QaOq QaOl QaS QaTs QaTc QaTd QaTt QaTv QaTw QD9 QdxU QdxM QdxO QdxV QdxX.
Local Opaque guestAst Yi evaluate.
Import QaUi.
Lemma structural_typed_handle {F}(s:state 64 F)h:typed_root_handle s h ->Y7E s h.
Proof.
intros(hp&root&live&kinds& (out&dst&sec&Hp&O&D&Room&Low&Key&Above&Sec&Blocks&Graph&Paths&High) &_&Cell&In).
exists hp,out,dst,root,sec,live,kinds;repeat first[assumption|split].
Qed.
Import QaUh QdyB.
Theorem tracked_positive_descriptor_setter `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->tracked_descriptor_setter_effect start lower.
Proof.
intros M B s t h hdr arr n ptr len ret At H Typed Ptr Len(Valid&Nz)V Size Below(out&dst&O&D&OL&DL)Order Table E Time.
pose proof(structural_typed_handle s h Typed)as Own.
destruct(YcI0 _ _ _ _ _ _ _ _ E)as(en&last&Edge&Tail& ->).
pose proof(YcJs start s en h M B At H Own Edge)as(Hm&Data).
pose proof(Ycfs start s setter_body M B eq_refl At out O)as Sponge.
assert(WS:YgG out<=w2n arr)by(unfold YgG;apply N.max_lub;lia).
destruct(tracked_setter_binding_fields start s en h arr n out M B At H Typed V O WS Size Edge)as(Fields&Ven).
assert(Args:Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")len).
{ destruct(YlU _ _ _ _ _ _ _ _ _ _ setter_binding_path(YJ _ _(proj1 M)_ _ At)Edge)as(pc&ls&rt&val&z&_&_& ->).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct(YcEf start s M B At)as(hp&argn&P&Cap&_).
assert(Credit:YaK(w2n hdr)(globals s)).
{ destruct Own as(p&o0&d0&root&sec&live&kinds&Ptr0&_&_&Room&_);rewrite P in Ptr0;injection Ptr0 as<-;exists hp;split;[exact P|lia]. }
pose proof(YcWB start s en h hdr M B At H Order Credit Table Edge)as T.
pose proof(YcW5 start s en h hdr M B At H Credit Edge)as Floor.
pose proof(reached_child _ _ _ _ _ _ At Edge)as RootSite.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&end_&Read&Rest& ->).
destruct(YC4 _ _ _ _ _ _ _ _ _ RootSite Tail)as(v2&z&Read2&_&Parent&_).
rewrite Read in Read2;injection Read2 as<-.
destruct(YcFV en v Read)as(handle&old&Handle&Cell& ->).
unfold Ya in Handle;rewrite Hm in Handle;injection Handle as<-.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>destruct(YaE p q st end_ ret eq_refl Rest)as(before&Step&Store)end.
pose proof(reached_child _ _ _ _ _ _ Parent(seq_left_run _ _ _))as Site.
assert(Data':YKC(set_var(strlit "root")(ValWord old)en)h).
{ destruct Data as(hpv&o0&d0&root&sec&live&kinds&key&sz&Graph&Pair&More).
exists hpv,o0,d0,root,sec,live,kinds,key,sz;split;[exact Graph|split;[|exact More]].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pair. }
assert(HH:Ya(set_var(strlit "root")(ValWord old)en)(strlit "m")h)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hm).
assert(RR:Ya(set_var(strlit "root")(ValWord old)en)(strlit "root")old)by reflexivity.
assert(Bound:lower<=clock before).
{ pose proof(evaluate_clock _ _ _ _ Store)as After;change(lower<=clock end_)in Time;lia. }
destruct Args as(PtrE&LenE).
set(row:=set_var(strlit "root")(ValWord old)en)in*.
assert(Args':Ya row(strlit "vptr")ptr/\Ya row(strlit "vlen")len)by(unfold row,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct(tracked_positive_typed_setter_arm start row before h hdr arr n old ptr len M B Site HH RR Cell Data' (join_indexed_root_fields row h(YcJr row h Data')Fields) (proj1 Args') (proj2 Args')Valid Nz Ven Size Below T Step)as(r&Hafter&Rafter&Node&Vafter).
exact(tracked_publish_typed_indexed_root before end_ h r ret arr n Hafter Rafter Node Vafter Size Store).
Qed.
Definition positive_descriptor_setter {F} := @tracked_positive_descriptor_setter Ycfm F.
End QdyC.
Module QdyD.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qai.
Import Qaw Qah QaN QaTl QyZ QdxQ QaTn QaTs QaUi QdxR QdxU QdyC QaUj.
Theorem validated_descriptor_builder input ctxt s0 k hdr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->descriptor_builder_results start hdr lower.
Proof.
intros D start Prior Saved;apply(descriptor_rows_build input ctxt s0 k hdr lower D Prior Saved).
apply(descriptor_rows_via_setter input ctxt s0 k hdr lower D);apply positive_descriptor_setter.
- split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)].
- exact(Yab _ _ _ D).
Qed.
End QdyD.
Module QdyE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf7 QaS0 QaUj QhJ QhG QaTd QaTc QaOt QUa QcG QaKt Qd6 Qui QfB Qak QG QJ QeN Qaf QY Qaq SiteTracker QU QT QN Qah Qaw Qai QQ Qad.
Import QdyD QdxO QdxM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaf8.
Local Lemma binding_values {F} k sh name xs tail(s t:state 64 F):lchild(DecCall k sh name xs tail)s tail t ->exists b ls rt val z,QJ.entry_call s name xs b ls rt/\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\t=set_var k val(set_locals(locals s)z).
Proof. intro E;inversion E;subst;do 5 eexists;split;[eassumption|split;[eassumption|reflexivity]]. Qed.
Theorem indexed_root_caller_handle input ctxt s0 k entry site caller args hdr mark arr n lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry ->lreach(Yh guestFn_build_mpt_indexed)entry site caller ->YN site(strlit "mpt_root")args ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Y5n entry mark arr n ->(0<n ->YxY start hdr arr) ->w2n hdr<=w2n mark ->w2n mark<=w2n Yy ->Ycz entry hdr ->lower<=clock caller ->Ya caller(strlit "m")mark/\typed_root_handle caller mark.
Proof.
intros D start At Lex Here Prior Saved Call Order Low Fit Tab Cut.
pose proof Call as(Hp&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(YdOw entry caller site args Lex Here)as(en&init&Mark&New&Head&Loop&Tail).
assert(Init:reached QG.entry_call start YcHf init).
{ exact(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ At(Yur _ _ _ _ Mark)) (Yur _ _ _ _ New)). }
destruct(binding_values _ _ _ _ _ _ _ Mark)as(pc&ls&rt&val&z& (vs&A&Look&Tick) &Run& ->).
pose proof(Yak _ _ _ _ _ _ _ _ _ C YOe Look)as ->.
destruct(Ymd(set_locals ls(dec_clock entry))z(Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
destruct(binding_values _ _ _ _ _ _ _ New)as(b&ps&sh&v&fin&Enter&Build& ->).
assert(Fn:FLOOKUP Yi(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yh guestFn_mpt_new,One)))by(vm_compute;reflexivity).
lazymatch type of Enter with QJ.entry_call ?st ?name ?xs ?body ?ls ?rt=>destruct(Yor st name xs body ls rt _ _ _[ValWord(n2w 0);ValWord(n2w 0)]C Fn Enter eq_refl)as(-> & ->)end.
lazymatch type of Build with evaluate(_,?st)=_=>set(inside:=st)in*end.
assert(R:Ya inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:Ya inside(strlit "secured")(n2w 0))by reflexivity.
destruct(YcFR inside fin mark _ _ v C Hp Fit R S Build)as((-> &Room&Cap&G&Mem) &_).
lazymatch type of Init with reached _ _ _ ?st=>set(u:=st)in*end.
set(head:=set_var(strlit "i")(ValWord(n2w 0))u)in*.
destruct(YcHh start u M(Yab _ _ _ D)Init)as(h&Key&Owned).
assert(H:Ya u(strlit "m")mark)by reflexivity;unfold Ya in Key;rewrite H in Key;injection Key as<-.
assert(Tu:Ycz u hdr).
{ apply(Yqe entry u hdr hdr Tab(N.le_refl _)).
- change(FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals entry)(strlit "bs"));rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(proj1(evaluate_invariants _ _ _ _ Build)).
- intros a _ Small;apply Mem;left;lia. }
assert(Inv:YcWC head hdr mark).
{ split;[exact(YcJm u mark Owned)|split;[exact Tu|unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H]]. }
pose proof(reached_trans _ _ _ _ _ _ At Head)as Actual.
destruct(YccB input ctxt s0 k head caller hdr mark lower D Prior Saved Low Actual Inv Loop Cut)as(Graph&_&Handle).
split;[exact Handle|apply(join_indexed_root_fields caller mark Graph)].
apply(validated_descriptor_builder input ctxt s0 k hdr lower D Prior Saved entry mark arr n At Call Order mark head caller Hp Low Owned Inv Head);try assumption.
- intros key[<-|[<-|[]]];unfold head,u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros a Small;change(memory fin a=memory entry a);apply Mem;left;lia.
Qed.
End QdyE.
Module QdyF.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaO QQ.
Import lemmas.
Import QdM QmQ.
Import Parameters.
Import QmQ QaP QdV.
Import Parameters.
Import QmQ QaO Qf1.
Import QaX QAd QbJ QY QdV Qw2 QaKv QaKr.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QdM.
Import QaN Qfh QyZ QcZ QaTc QaKr QQ QdxM QafJ.
Definition separated_index_rows {F}(start:state 64 F):=forall row t h arr n i,reached QG.entry_call start Yhf row ->Ya row(strlit "m")h ->typed_root_handle row h ->Ya row(strlit "slice_arr")arr ->Ya row(strlit "n")(n2w n) ->Ya row(strlit "i")(n2w i) ->i<n ->n<=2^32 ->w2n arr+16*n<=w2n h ->Yod row arr h n -> (exists key,FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n key+16<=w2n arr) ->evaluate(Yhf,row)=(None,t) ->typed_root_handle t h/\Yod t arr h n.
Theorem separated_index_loop {F}(start head t:state 64 F)mark arr n:mapped start ->base_addr start=n2w sourceBase ->separated_index_rows start ->reached QG.entry_call start Ytb head ->Ya head(strlit "m")mark ->typed_root_handle head mark ->Ya head(strlit "slice_arr")arr ->Ya head(strlit "n")(n2w n) ->n<=2^32 ->w2n arr+16*n<=w2n mark ->Yod head arr mark n -> (0<n ->forall key,FLOOKUP(globals(YcG start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr) ->evaluate(Ytb,head)=(None,t) ->typed_root_handle t mark.
Proof.
intros M Base RowResult Site Hm Initial Arr Count Bound Room V Order Loop.
assert(All:forall fuel s,clock s=fuel ->reached Ytb head Ytb s ->Ya s(strlit "m")mark ->typed_root_handle s mark ->Ya s(strlit "slice_arr")arr ->Ya s(strlit "n")(n2w n) ->Yod s arr mark n ->evaluate(Ytb,s)=(None,t) ->typed_root_handle t mark).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s<- Path Tree Typed A N Values E.
change(evaluate(While(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))Yhf,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n"))))as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On in E;[|injection E as<-;exact Typed].
destruct(clock s=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
pose proof(reached_child _ _ _ _ _ _ Path(while_body_run _ _ _ _ G Nz Tick))as Visit;pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Row.
rewrite fix_clock_evaluate in E;destruct(evaluate(Yhf,dec_clock s))as[[r|]u]eqn:B in E.
- pose proof(YfQ Yhf eq_refl _ _ _ B)as Exit;destruct r;discriminate||contradiction.
- destruct(lower_true s _ _ _ G Nz)as(ix&up&Ix&U&Lt);change(FLOOKUP(locals s)(strlit "n")=Some(ValWord up))in U;rewrite N in U;injection U as<-.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
assert(Iw:Ya s(strlit "i")(n2w(w2n ix)))by(now rewrite n2w_w2n).
destruct(YcHb start(dec_clock s)Yhf M Base eq_refl Row)as(key&K&Kr&_).
destruct(RowResult(dec_clock s)u mark arr n(w2n ix)Row Tree Typed A N Iw Lt Bound Room Values(ex_intro _ key(conj Kr(Order ltac:(lia)key K)))B)as(Tu&Vu).
assert(TreeU:Ya u(strlit "m")mark)by(unfold Ya;rewrite(Ybf(strlit "m")Yhf eq_refl _ _ _ B Logic.I);exact Tree).
pose proof(evaluate_clock _ _ _ _ B)as Drop;change(clock u<=clock s-1)in Drop.
apply(IH(clock u)ltac:(lia)u eq_refl(reached_child _ _ _ _ _ _ Path(while_next_run _ _ _ _ _ _ G Nz Tick B(or_introl eq_refl)))TreeU Tu);try assumption.
+unfold Ya;rewrite(Ybf(strlit "slice_arr")Yhf eq_refl _ _ _ B Logic.I);exact A.
+unfold Ya;rewrite(Ybf(strlit "n")Yhf eq_refl _ _ _ B Logic.I);exact N. }
exact(All _ head eq_refl(reached_root _ _)Hm Initial Arr Count V Loop).
Qed.
End QdyF.
Module QdyG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf7 QhJ QaTd QaTc QUa QaKt Qd6 Qui QfB Qak QG QJ QeN Qaf QY Qaq SiteTracker QU QT QN Qah Qaw QQ QaO QaKv Qad.
Import QdxO QdxM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QR4.
Local Lemma binding_values {F} k sh name xs tail(s t:state 64 F):lchild(DecCall k sh name xs tail)s tail t ->exists b ls rt val z,QJ.entry_call s name xs b ls rt/\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\t=set_var k val(set_locals(locals s)z).
Proof. intro E;inversion E;subst;do 5 eexists;split;[eassumption|split;[eassumption|reflexivity]]. Qed.
Import QafJ QaTn QfB QdyF QdxR.
Theorem execution_root_caller_handle input ctxt s0 k entry site caller args mark arr n:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry ->lreach(Yh guestFn_build_mpt_indexed)entry site caller ->YN site(strlit "mpt_root")args ->separated_index_rows start ->Y5n entry mark arr n ->(0<n ->Y0t start arr) ->w2n mark<=w2n Yy ->Ya caller(strlit "m")mark/\typed_root_handle caller mark.
Proof.
intros D start At Lex Here Rows Call Order Fit.
pose proof Call as(Hp&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(YdOw entry caller site args Lex Here)as(en&init&Mark&New&Head&Loop&Tail).
assert(Init:reached QG.entry_call start YcHf init).
{ exact(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ At(Yur _ _ _ _ Mark)) (Yur _ _ _ _ New)). }
destruct(binding_values _ _ _ _ _ _ _ Mark)as(pc&ls&rt&val&z& (vs&A&Look&Tick) &Run& ->).
pose proof(Yak _ _ _ _ _ _ _ _ _ C YOe Look)as ->.
destruct(Ymd(set_locals ls(dec_clock entry))z(Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
destruct(binding_values _ _ _ _ _ _ _ New)as(b&ps&sh&v&fin&Enter&Build& ->).
assert(Fn:FLOOKUP Yi(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yh guestFn_mpt_new,One)))by(vm_compute;reflexivity).
lazymatch type of Enter with QJ.entry_call ?st ?name ?xs ?body ?ls ?rt=>destruct(Yor st name xs body ls rt _ _ _[ValWord(n2w 0);ValWord(n2w 0)]C Fn Enter eq_refl)as(-> & ->)end.
lazymatch type of Build with evaluate(_,?st)=_=>set(inside:=st)in*end.
assert(R:Ya inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:Ya inside(strlit "secured")(n2w 0))by reflexivity.
destruct(YcFR inside fin mark _ _ v C Hp Fit R S Build)as((-> &Room&Cap&G&Mem) &_).
lazymatch type of Init with reached _ _ _ ?st=>set(u:=st)in*end.
set(head:=set_var(strlit "i")(ValWord(n2w 0))u)in*.
destruct(YcHh start u M(Yab _ _ _ D)Init)as(h&Key&Owned).
assert(H:Ya u(strlit "m")mark)by reflexivity;unfold Ya in Key;rewrite H in Key;injection Key as<-.
assert(Handle:Ya head(strlit "m")mark)by(unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H).
assert(Typed:typed_root_handle head mark).
{ apply(join_indexed_root_fields head mark(YcJm u mark Owned));exact(empty_index_root_fields head mark Owned). }
assert(Keys:forall key,In key[strlit "slice_arr";strlit "n"] ->FLOOKUP(locals head)key=FLOOKUP(locals entry)key).
{ intros key[<-|[<-|[]]];unfold head,u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Old:forall a,w2n a+8<=w2n mark ->memory head a=memory entry a).
{ intros a Small;change(memory fin a=memory entry a);apply Mem;left;lia. }
destruct(Ycfg entry head mark arr n Call Keys Old)as(Ar&Count&V).
pose proof Call as(_&_&_&Bound&Space&_).
assert(Inv:=separated_index_loop start head caller mark arr n M(Yab _ _ _ D)Rows(reached_trans _ _ _ _ _ _ At Head)Handle Typed Ar Count Bound Space V Order Loop).
split;[unfold Ya;rewrite(Ybf(strlit "m")Ytb eq_refl _ _ _ Loop Logic.I);exact Handle|exact Inv].
Qed.
End QdyG.
Module QdyH.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf5 Qaf6 Qaf8 QaTc QaTa QG SiteTracker QJ Qaq Qaf QT QN QU Qaw Qah Qab Qaf2 QeN.
Import QdxN QdyE QdxM QdxE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qafa.
Local Lemma root_handle_argument {F}(s:state 64 F)key dst ls h:code s=Yi ->QJ.entry_call s(strlit "mpt_root")[Var Local key;Var Local dst](Yh guestFn_mpt_root)ls One ->Ya(set_locals ls(dec_clock s))(strlit "m")h ->Ya s key h.
Proof.
intros C Enter H;pose proof Enter as(vs&A&_).
cbn[extra.OPT_MMAP eval]in A.
destruct(FLOOKUP(locals s)key)as[v|]eqn:V;[|discriminate A].
destruct(FLOOKUP(locals s)dst)as[out|]eqn:O;[|discriminate A];injection A as<-.
destruct(Yor s _ _ _ _ _ _ _ _[v;out]C(proj2(proj2 wrapper_decls))Enter ltac:(cbn[extra.OPT_MMAP eval];rewrite V,O;reflexivity))as(_& ->).
unfold Ya in H;cbn[set_locals locals list.ZIP list.MAP List.map]in H;rewrite FLOOKUP_FUPDATE_LIST in H.
injection H as ->;exact V.
Qed.
Import QR4 QafJ QRQ QafZ QafU Qaf9 QcH Qb6 QQ QdyG QdyF.
Theorem reached_builder_root_handle input ctxt s0 k entry site caller args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg3 start ->separated_index_rows start ->Y7p start ->reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry ->lreach(Yh guestFn_build_mpt_indexed)entry site caller ->YN site(strlit "mpt_root")args ->exists mark,Ya caller(strlit "m")mark/\typed_root_handle caller mark.
Proof.
intros D start Sites Rows Exec At Path Call.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YdPn start entry(proj1 M)At)as(body0&u&q&c&xs&ls&To&Lex&Here&Enter&Eq&Cases).
destruct Cases as[(-> &Args)|(-> &A)].
- assert(Facts:YdPo start c xs).
{ destruct Args as[<-|[<-|[]]].
- exact(YdQI input ctxt s0 k u c q ls D To Lex Here Enter).
- exact(YdQT input ctxt s0 k u c q ls D Sites To Lex Here Enter). }
pose proof(YdPp start c xs ls(Yda _ _ _ _(YJ _ _(proj1 M)_ _ To)Lex)Enter Facts)as F.
rewrite<-Eq in F;destruct F as(hdr&mark&arr&n&Fields&Order&Low&Cap&Table).
destruct(Ygb start M(Yab _ _ _ D)(Ygc _(proj1 M)Sites))as[Prior Saved].
exists mark;exact(indexed_root_caller_handle input ctxt s0 k entry site caller args hdr mark arr n 0 D At Path Call Prior Saved Fields Order Low Cap Table(N.le_0_l _)).
- pose proof(Exec u q c xs ls To Lex Here Enter A)as F;rewrite<-Eq in F.
destruct F as(mark&arr&n&Fields&Order&Cap);exists mark.
exact(execution_root_caller_handle input ctxt s0 k entry site caller args mark arr n D At Path Call Rows Fields Order Cap).
Qed.
Theorem mixed_fill_layout_cases input ctxt s0 k fill:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg3 start ->separated_index_rows start ->Y7p start ->reached QG.entry_call start(Yh guestFn__node_rlp_fill)fill ->exists h node,Ya fill(strlit "node")node/\node<>n2w 0/\ (typed_encoding_root fill h node \/exists en site caller args,reached QG.entry_call start(Yh guestFn_compute_state_root)en/\ lreach(Yh guestFn_compute_state_root)en site caller/\YN site(strlit "mpt_root")args/\ ((args=[Var Local(strlit "mpt");Var Local(strlit "root")] /\Ya caller(strlit "mpt")h) \/(args=[Var Local(strlit "state_mpt");Var Local(strlit "out")] /\Ya caller(strlit "state_mpt")h)) /\ Yl caller=Yl fill/\memory caller h=panSem.Word node).
Proof.
intros D start Sites Rows Inputs Visit;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(fill_origin_layout start fill C Visit)as(root&h&node&Root&H&Dom&LoadNode&N&Nd&Frame&Typed).
exists h,node;split;[exact Nd|split;[exact N|]].
destruct(YdOu start root C Root)as(body&en&site&caller&args&ls&At&Path&Call&Enter& -> &Cases).
destruct Cases as[(-> & ->)|(-> &Cases)].
- left;apply Typed;destruct(reached_builder_root_handle input ctxt s0 k en site caller _ D Sites Rows Inputs At Path Call)as(mark&Mark&Handle).
pose proof(Yda _ _ _ _(YJ _ _ C _ _ At)Path)as Code.
pose proof(root_handle_argument caller _ _ ls h Code Enter H)as Bound.
unfold Ya in Bound;rewrite Mark in Bound;injection Bound as<-;exact Handle.
- right;exists en,site,caller,args;refine(conj At(conj Path(conj Call(conj _(conj(eq_sym Frame)LoadNode))))).
pose proof(Yda _ _ _ _(YJ _ _ C _ _ At)Path)as Code.
destruct Cases as[->| ->];[left|right];split;[reflexivity| |reflexivity|];exact(root_handle_argument caller _ _ ls h Code Enter H).
Qed.
End QdyH.
Module QdyI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN QU.
Import panLang.
Import QjM QQ QT Qlx QJ Qiz Qpo Qnz Qap Qbu Qaz.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import Qgn.
Import asm.
Import Qao Qbb Qlx Qa6 Qf1.
Import Parameters.
Import ProtectedGlobal QnC QfY.
Import Qqw Qaf1 QJ QaSU QqX Qoz QQ QY QaSV Qas QG Qrm QuF QaSm QaT4 QaT0 QyZ Qan.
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
Import QY QN QT QU QQ Qbb Qad QaIo QaSn QaSt QaSu QaSr Qas QnC Qqw Qrm QJ Qba QT2 QD9 QaSm Qan Qdx2 Qdx0.
Import Parameters.
Import QaT5 QaTC QaT0 QyZ QqX Qqw QaT4 QaSv QaSU Qoz QaTY QaSu QaSt QaSr Qlh QJ QG QeN QaT3 Qba Qdx2 Qdx0 Qaez Qaf0 QdxD.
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
Import QT QU QN Qbb Qaz Qas QQ QfY Qgn Qad.
Import alist.
Import QJ QU Qf1 Qaf Qiz Qbu Qpo QQ Qap Qnz QaA QmQ Qb5 QbY QbQ Qlx QG Qgr QdK8 QdKD QnC Qfc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN QU.
Import panLang.
Import QjM QQ QT Qlx QJ Qiz Qpo Qnz Qap Qbu Qaz.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import Qgn.
Import asm.
Import Qaf QaN.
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
Import QY QN QT QU Qbb Qan Qad QaIo.
Import QaTC QaT0 QaSr Qiz Qrm QnC Qas Qgn QfY QyZ QQ Qdx0.
Import ProtectedGlobal Qoz Qnz.
Import QG Qlx QJ Qaez.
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
Import QN QT QY QU QaN QJ QQ Qba.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas Qaz QtE QbJ QbX Qbb QqB.
Import alignment.
Import QaP QnV Q0y Qoz Qas QU.
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN QU.
Import panLang.
Import QjM QQ QT Qlx QJ Qiz Qpo Qnz Qap Qbu Qaz.
Import Ast.
Import lemmas.
Import alist.
Import extra.
Import option.
Import panSem panProps.
Import QN QT QY QU QaN QJ QQ Qba.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas Qaz QtE QbJ QbX Qbb QqB.
Import alignment.
Import QaP QnV Q0y Qoz Qas QU.
Import SourceSemantics.
Import QnC Qiz QfY.
Import QdqR.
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
Import QN QT QY QU QaN QJ QQ Qba.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas Qaz QtE QbJ QbX Qbb QqB.
Import alignment.
Import QaP QnV Q0y Qoz Qas QU.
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
Import QN QT QY QU QaN QJ QQ Qba.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas Qaz QtE QbJ QbX Qbb QqB.
Import alignment.
Import QaP QnV Q0y Qoz Qas QU.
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
Import QN QT QY QU QaN QJ QQ Qba.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas Qaz QtE QbJ QbX Qbb QqB.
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
Import QN QT QY QU QaN QJ QQ Qba.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas Qaz QtE QbJ QbX Qbb QqB.
Import alignment.
Import QaP QnV Q0y Qoz Qas QU.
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
Import QN QT QY QU QaN QJ QQ Qba.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas Qaz QtE QbJ QbX Qbb QqB.
Import alignment.
Import QaP QnV Q0y Qoz Qas QU.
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
Import QN QT QY QU QaN QJ QQ Qba.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas Qaz QtE QbJ QbX Qbb QqB.
Import alignment.
Import QaP QnV Q0y Qoz Qas QU.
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
Import Qbu Qap QN QT QU QQ QbQ QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import Qb5 QaR Qe3 QU QaA QbY Qap QT QN QQ QdW Qbu QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd.
Import QbQ QsF QdIn QdIo.
Import IRBackCapDecoderItems Qab QdIq.
Import Qad QaP Q87 QyZ QAd.
Import alist finite_map.
Import Qdc1 QoU Qrj Qbb.
Import Qad QbIX Qbb QAd Q87 Qdc1 QQz QQ Qdc2 Qdc3 Qau Qan Qdc4 QbJ.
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
Import Qbu Qap QN QT QU QQ QbQ Qb5 QaA.
Import List Lia Bool.
Import Q0y Qad Qdc6 Qdc5 QQz Qdc2 QdqV.
Import QdxF QdxG.
Import QdxF QdxG QdxH.
Import QdxF QdxG QdxH QdxI.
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
Import QN QT QY QU QaN QJ QQ Qba.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas Qaz QtE QbJ QbX Qbb QqB.
Import alignment.
Import QaP QnV Q0y Qoz Qas QU.
Import SourceSemantics.
Import QnC Qiz QfY.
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
Import QN QT QY QU QaN QJ QQ Qba.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas Qaz QtE QbJ QbX Qbb QqB.
Import alignment.
Import QaP QnV Q0y Qoz Qas QU.
Import SourceSemantics.
Import QnC Qiz QfY.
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
Import QN QT QY QU QaN QJ QQ Qba.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas Qaz QtE QbJ QbX Qbb QqB.
Import alignment.
Import QnC Qiz QfY QyZ Qoz Qrm Qlx Qdx0 QdxD QdxF QdxG QdxH QdxI QdxJ.
Import Qbu Qaf0 QqX QnC Qqw QdxK QdxL.
Import ListNotations.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Local Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Theorem YloF {F}(x8 zm x7 za x6 x5 x4 x3 x2:state 64 F)bm lm rm vm ba la ra va vt:QJ.entry_call x8(strlit "scratch_mark")[]bm lm rm ->evaluate(bm,set_locals lm(dec_clock x8))=(Some(panSem.Return vm),zm) ->shape_of vm=One ->shape_of vm=rm ->x7=set_var(strlit "mark")vm(set_locals(locals x8)zm) ->QJ.entry_call x7(strlit "scratch_alloc")[panLang.Const(n2w 48)]ba la ra ->evaluate(ba,set_locals la(dec_clock x7))=(Some(panSem.Return va),za) ->shape_of va=One ->shape_of va=ra ->x6=set_var(strlit "fr")va(set_locals(locals x7)za) ->evaluate(st0,x6)=(None,x5) ->evaluate(st8,x5)=(None,x4) ->evaluate(st16,x4)=(None,x3) ->evaluate(beg,x3)=(None,x2) ->eval x2(Var Local(strlit "fr"))=Some vt ->typed_fill_entry x8 ->reached FB x8 YQ0(set_var(strlit "top")vt x2) /\exists h live kinds,loop_inv(set_var(strlit "top")vt x2)h live kinds.
Proof.
intros EnM EvM ShM RtM E7e EnA EvA ShA RtA E6e E0 E8 E16 Ebeg Et Entry.
assert(E8c:child_run FB x8 fr_dec x7)by(rewrite fb_eq,E7e;exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ EnM EvM ShM RtM)).
assert(E7c:child_run fr_dec x7 YbGo x6)by(rewrite YdOR,E6e;exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ EnA EvA ShA RtA)).
assert(E6c:child_run YbGo x6 rb1 x5)by(rewrite rb_eq;apply seq_right_run;exact E0).
assert(E5c:child_run rb1 x5 rb2 x4)by(rewrite rb1_eq;apply seq_right_run;exact E8).
assert(E4c:child_run rb2 x4 rb3 x3)by(rewrite rb2_eq;apply seq_right_run;exact E16).
assert(E3c:child_run rb3 x3 YdJf x2)by(rewrite rb3_eq;apply seq_right_run;exact Ebeg).
subst x6 x7.
destruct Entry as(h&node&M&Arena&Node& (hp&live&kinds&Pool&Typed&In) &Lay).
pose proof(proj1 M)as Cx;pose proof Arena as(orig&fp&sp& (Hp&Fp&Sp) &_&Fit&Low&Order&High&Alh&_).
pose proof Pool as(out&dst&sec&HpP&_&_&_&Work&_&_&_&Blocks&Graph&_).
rewrite HpP in Hp;injection Hp as<-.
assert(Floor:w2n YG<=w2n h)by(unfold YgG in Work;pose proof(N.le_max_l(w2n YG)(w2n out+40));lia).
assert(Floor':w2n YG<=w2n hp)by(pose proof Pool as(_&_&_&_&_&_&Rm&_);lia).
pose proof(indexed_node_begin _ h hp live kinds node M Pool Typed In Floor Fit Lay)as Input.
pose proof(proj1(Graph node In))as Tag;destruct(memory x8 node)as[tg]eqn:Mem0;change(tg=YmH(kinds node))in Tag;subst tg.
  pose proof EnM as(vsm&Avm&Lm&_);cbn[extra.OPT_MMAP]in Avm;injection Avm;intros;subst.
rewrite Cx in Lm;destruct(mark_result _ _ _ x8 zm sp vm Lm Sp EvM)as[-> ->].
  pose proof EnA as(vsa&Ava&La&_);cbn[extra.OPT_MMAP eval]in Ava;injection Ava;intros;subst.
lazymatch type of La with lookup_code(code ?st)_ _=_=>assert(Cst:code st=Yi)by exact Cx end.
unfold lookup_code in La;rewrite Cst,YzO in La;destruct(_&&_)%bool in La;[injection La as<- <- RtE|discriminate La].
pose proof(evaluate_code_invariant _ _ _ _ EvA)as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ EvA))as Dom.
lazymatch type of EvA with evaluate(_,?st)=_=>assert(Az:Y7 za)by(exact(YaBk st za(n2w 48)va Arena Cx eq_refl EvA))end.
pose proof(evaluate_invariants _ _ _ _ EvA)as(_&_&Be&_).
apply(Yy4(n2w 48)_ _ _)in EvA;[|exact Cx|reflexivity].
destruct EvA as(p0&low&Gp&Gf&Above&Room& -> &MemA&Gl).
change(FLOOKUP(globals x8)(strlit "scratch_ptr")=Some(ValWord p0))in Gp;rewrite Sp in Gp;injection Gp as<-.
change(FLOOKUP(globals x8)(strlit "frame_mem_ptr")=Some(ValWord low))in Gf;rewrite Fp in Gf;injection Gf as<-.
set(q:=YqK(n2w 48)sp)in*;specialize(Room Order);change(w2n q+48<=w2n sp)in Room.
lazymatch type of E0 with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Q:Ya entry(strlit "fr")q/\Ya entry(strlit "node")node).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(Sq:FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord q)).
{ change(FLOOKUP(globals za)(strlit "scratch_ptr")=Some(ValWord q));rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(H0:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp)).
{ change(FLOOKUP(globals za)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,FLOOKUP_UPDATE;exact HpP. }
assert(Me:mapped entry)by(split;[exact(eq_trans Cz Cx)|exact(eq_trans Dom(proj2 M))]).
assert(Ie:Y4S entry node hp).
{ apply(YbKQ x8 entry node hp Input Dom Be).
- intros key[<-|[<-|[]]];change(globals entry)with(globals za);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros a _;exact(f_equal(fun m=>m a)MemA). }
assert(Ae:Y7 entry)by exact Az;pose proof Ae as(hp' &fp' &sp' & (Ap&Af&As) &Ordered).
rewrite H0 in Ap;injection Ap as<-;rewrite Sq in As;injection As as<-.
assert(TagE:memory entry node=Word(YmH(kinds node)))by(change(memory za node=Word(YmH(kinds node)));rewrite MemA;exact Mem0).
  assert(Setup:evaluate(YbGf,entry)=(None,x2)).
{ rewrite YdOS;exact(Qlh.normal_sequence _ _ _ _ _ E0(Qlh.normal_sequence _ _ _ _ _ E8(Qlh.normal_sequence _ _ _ _ _ E16 Ebeg))). }
pose proof Ordered as(_&Fit' &Low' &_).
destruct(YbGg entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)Sq H0 ltac:(change(w2n Yy)with scratchStart;exact Fit')ltac:(lia)ltac:(change scratchEnd with 2965299200 in High;change scratchEnd with 2965299200;lia)Setup)as(Stack&Child&LocalFr).
cbn[eval]in Et;rewrite LocalFr in Et;injection Et as<-.
destruct(Yceg entry x2 q node hp fp' live kinds Me(conj H0(conj Af Sq))Ordered(proj1 Q)(proj2 Q)ltac:(change scratchEnd with 2965299200 in High;change scratchEnd with 2965299200;lia)Ie Blocks In TagE Floor' Setup)as(next&Next&Grow&Data).
set(head:=set_var(strlit "top")(ValWord q)x2).
assert(Cur:memory head(q+n2w 16)%w=Word(n2w 0)).
{ exact(YceV entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)H0 ltac:(change(w2n Yy)with scratchStart;exact Fit')ltac:(change(w2n Yy)with scratchStart;lia)ltac:(change scratchEnd with 2965299200 in High;change(dimword 64)with 18446744073709551616;lia)Setup). }
assert(Old:forall a,w2n a+8<=w2n hp ->memory head a=memory x8 a).
{ intros a A;change(memory x2 a=memory x8 a).
rewrite(Ycdt entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)H0 ltac:(change(w2n Yy)with scratchStart;exact Fit')ltac:(change scratchStart with 2952790016 in*;lia)ltac:(change scratchEnd with 2965299200 in High;change(dimword 64)with 18446744073709551616;lia)Setup a A).
change(memory za a=memory x8 a);rewrite MemA;reflexivity. }
assert(Ah:Y7 head)by exact(YbGl entry x2 None Me Ae Setup Logic.I).
  assert(E2c:child_run YdJf x2 YDL head)by(rewrite top_eq;refine(dec_run(strlit "top")One(Var Local(strlit "fr"))YDL x2(ValWord q)LocalFr _);reflexivity).
assert(At:reached FB x8 fill_encoding_loop head).
{ rewrite YdOT.
eapply reached_child;[|apply seq_left_run].
change YDL with YDL.
eapply reached_child;[|exact E2c].
eapply reached_child;[|exact E3c].
eapply reached_child;[|exact E4c].
eapply reached_child;[|exact E5c].
eapply reached_child;[|exact E6c].
eapply reached_child;[|exact E7c].
eapply reached_child;[apply reached_root|exact E8c]. }
destruct(frame_indexed_pool x8 head h hp next live kinds Pool Typed Alh(proj1 Grow)Next(fun k K=>YceT x8 head _ k Cx At K) (YbJ _ _ _ _ At)(QT2.reached_byte_order _ _ _ _ At)Old)as(PH&DH).
assert(Frames:Y5p head[q]next live kinds).
{ pose proof Stack as(_&Lo&_&_&_&_&End);change(w2n q+48<=scratchEnd)in End.
split;[|intros pp I;contradiction];split;[exact Lo|split;[unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia|]].
exists node,0;split;[exact In|split;[lia|split;[exact Child|split;[exact Cur|unfold YKH in*;destruct(kinds node);exact Data]]]]. }
split;[exact At|].
exists h,live,kinds;split;[exact(YI _ _ _ _ Setup Me)|split;[exact Ah|split;[exact(YcfD x8 head _ Cx At Lay)|]]].
exists q,[q],next;exact(conj Stack(conj PH(conj DH Frames))).
Qed.
Definition YloG:N:=Eval vm_compute in 4+(4+short_row)*YbFg.
Print YloG.
Definition YloH:N:=Eval vm_compute in match QdKD.cell_body QdqQ.YNf YbGf with Some n=>n|None=>0 end.
Print YloH.
Definition YloI:N:=Eval vm_compute in YloG+4*YloH+10000.
Print YloI.
Definition YloJ:N:=Eval vm_compute in call_price(strlit "scratch_mark").
Definition slot_price:N:=Eval vm_compute in call_price(strlit "scratch_alloc").
Lemma YloK:YaN QdqQ.YNf(strlit "scratch_mark")=Some YloJ/\YaN QdqQ.YNf(strlit "scratch_alloc")=Some slot_price/\YloJ<=100/\slot_price<=1000.
Proof. vm_compute;repeat split;first[reflexivity|discriminate]. Qed.
Section Fill.
Context {F:Type}.
Local Abbreviation work:=(@Qb5.Ybr F).
Theorem YloL root(start s:state 64 F)h live kinds:YbFk root start ->reached root start YQ0 s ->loop_inv s h live kinds ->work s YQ0 YloG.
Proof.
intros(Entry&Step)Site I r t k Run Good Work;pose proof I as(M&_);destruct(Entry s Site M)as(sp&frames&Layout).
set(inv:=fun st:state 64 F=>fun j:N=>reached root start YQ0 st/\(exists h live kinds,loop_inv st h live kinds) /\ ((~Yb0L Yi4 st/\j=0) \/exists ptr chain,Yk4 st ptr chain/\j=walk_rank ptr chain)).
eapply N.le_trans with(m:=4+(4+short_row)*walk_rank sp frames).
2:{ change YloG with(4+(4+short_row)*YbFg);pose proof(YbFh _ _ _ Layout)as B.
apply N.add_le_mono_l,N.mul_le_mono_l;lia. }
eapply(YnU YF Yi4 Yiw inv short_row); [|split;[exact Site|split;[exists h,live,kinds;exact I|right;exists sp,frames;auto]]|exact Run|exact Good|exact Work].
intros st j w res u(Here& (h1&live1&kinds1&I1) &View)Guard NZ Clock Body NT.
assert(Map:mapped st)by exact(proj1 I1).
assert(On:Yb0L Yi4 st)by(exists w;auto).
destruct View as[(Off&_)|(ptr&chain&Stack& ->)];[contradiction|].
split.
{ intros q Q;destruct chain as[|fr rest].
- exfalso;pose proof Stack as(_&_&Top&_);cbn[YzJ]in Top;unfold Yi4,Yv8 in Guard;cbn[eval]in Guard;unfold Ya,Ybv in Top;rewrite Top in Guard.
vm_compute in Guard;injection Guard as<-;apply NZ;reflexivity.
- exact(row_work st h1 live1 kinds1 ptr fr rest I1 Stack res u q Body NT Q). }
pose proof(YbFh _ _ _ Stack)as B;destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(Yb1E Yiw eq_refl F _ _ Body).
- assert(Edge:child_run YQ0 st YQ0 u)by(eapply while_next_run;[exact Guard|exact NZ|lia|exact Body|auto]).
assert(Next:reached root start YQ0 u)by(eapply reached_child;[exact Here|exact Edge]).
pose proof(loop_inv_step st u h1 live1 kinds1 I1 Edge)as Iu.
destruct(classical_dec(Yb0L Yi4 u))as[Active|Off].
+destruct(Step st u ptr chain Here Map Stack On ltac:(lia)Body Active)as(next&after&Packed&Move).
exists(walk_rank next after);split;[apply YbFj;[exact(proj1(proj2 Packed))|exact Move]|].
split;[exact Next|split;[exists h1,live1,kinds1;exact Iu|right;exists next,after;auto]].
+exists 0;split;[lia|split;[exact Next|split;[exists h1,live1,kinds1;exact Iu|left;auto]]].
Qed.
Lemma reached_trans root(start x:state 64 F)p:reached root start p x ->forall q u,reached p x q u ->reached root start q u.
Proof. intros A q u B;induction B as[|a s b u _ IH Step];[exact A|exact(reached_child _ _ _ _ _ _ IH Step)]. Qed.
Theorem YloM root(start x:state 64 F):YbFk root start ->reached root start FB x ->typed_fill_entry x ->work x FB YloI.
Proof.
destruct YloK as(Pm&Pl&Bm&Bl);intros Sites At Entry;pose proof Entry as(h0&n0&M&Ar&_).
pose proof Ar as(hp&fp&sp& (Hp&Fp&Sp) &Ord).
refine(Qdc2.work_most x _(YloG+4*YloH+9000)_ _ _);[|vm_compute;discriminate].
rewrite fb_eq.
refine(Qdc2.work_most x _ _ _(QQz.flat_bind x _ _ _ _ _ 100(YloG+4*YloH+8000)_ _)_);[| |match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
{ intros b l r En;exact(Qdc2.work_most _ _ _ _(QdqV.body_at _(QdqQ.Ylc2 F)x _ _ b l r _ M Pm En)Bm). }
intros bm lm rm vm zm EnM EvM.
assert(Tm:shape_of vm=One/\shape_of vm=rm).
{ pose proof EnM as(vs&A&Lk&_);cbn[extra.OPT_MMAP]in A;injection A as<-;rewrite(proj1 M)in Lk.
destruct(mark_result _ _ _ x zm sp vm Lk Sp EvM)as[->_].
assert(K:exists b,FLOOKUP Yi(strlit "scratch_mark")=Some([],(b,One)))by(eexists;vm_compute;reflexivity).
destruct K as(b&K);unfold lookup_code in Lk;rewrite K in Lk;destruct(_&&_)%bool in Lk;[injection Lk as _ _<-;split;reflexivity|discriminate Lk]. }
destruct Tm as(ShM&RtM).
match goal with|-Qb5.Ybr ?st _ _=>remember st as x7 eqn:E7e end.
assert(M7:mapped x7)by(rewrite E7e;exact(YI _ _ _ _ EvM M)).
rewrite YdOR.
refine(Qdc2.work_most x7 _ _ _(QQz.flat_bind x7 _ _ _ _ _ 1000(YloG+4*YloH+6000)_ _)_);[| |match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
{ intros b l r En;exact(Qdc2.work_most _ _ _ _(QdqV.body_at _(QdqQ.Ylc2 F)x7 _ _ b l r _ M7 Pl En)Bl). }
intros ba la ra va za EnA EvA.
assert(Ta:shape_of va=One/\shape_of va=ra).
{ pose proof EnA as(vs&A&Lk&_);cbn[extra.OPT_MMAP eval]in A;injection A as<-;rewrite(proj1 M7)in Lk.
unfold lookup_code in Lk;rewrite YzO in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <- <-|discriminate Lk].
apply(Yy4(n2w 48)_ _ _)in EvA;[|exact(proj1 M7)|reflexivity].
destruct EvA as(p0&low&_&_&_&_& -> &_);split;reflexivity. }
destruct Ta as(ShA&RtA).
match goal with|-Qb5.Ybr ?st _ _=>remember st as x6 eqn:E6e end.
assert(M6:mapped x6)by(rewrite E6e;exact(YI _ _ _ _ EvA M7)).
rewrite rb_eq.
refine(Qdc2.work_most x6 _ _ _(QQz.flat_seq x6 _ _ YloH(YloG+3*YloH+5000)_ _)_);[apply piece;[exact M6|vm_compute;reflexivity]| |lia].
intros x5 E0;pose proof(YI _ _ _ _ E0 M6)as M5;rewrite rb1_eq.
refine(Qdc2.work_most x5 _ _ _(QQz.flat_seq x5 _ _ YloH(YloG+2*YloH+4000)_ _)_);[apply piece;[exact M5|vm_compute;reflexivity]| |lia].
intros x4 E8;pose proof(YI _ _ _ _ E8 M5)as M4;rewrite rb2_eq.
refine(Qdc2.work_most x4 _ _ _(QQz.flat_seq x4 _ _ YloH(YloG+YloH+3000)_ _)_);[apply piece;[exact M4|vm_compute;reflexivity]| |lia].
intros x3 E16;pose proof(YI _ _ _ _ E16 M4)as M3;rewrite rb3_eq.
refine(Qdc2.work_most x3 _ _ _(QQz.flat_seq x3 _ _ YloH(YloG+2000)_ _)_);[apply piece;[exact M3|vm_compute;reflexivity]| |lia].
intros x2 Ebeg;pose proof(YI _ _ _ _ Ebeg M3)as M2;rewrite top_eq.
refine(Qdc2.work_most x2 _ _ _(Qdc6.YNp x2 _ _ _ _(YloG+1000)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros vt Et.
destruct(YloF x zm x7 za x6 x5 x4 x3 x2 _ _ _ _ _ _ _ _ vt EnM EvM ShM RtM E7e EnA EvA ShA RtA E6e E0 E8 E16 Ebeg Et Entry)as(Here&h&live&kinds&I).
rewrite lt_eq.
refine(Qdc2.work_most _ _ _ _(QQz.flat_seq _ _ _ YloG 800(YloL root start _ h live kinds Sites(reached_trans root start x FB At _ _ Here)I)_)_);[|lia].
intros u U;apply piece;[exact(YI _ _ _ _ U(proj1 I))|vm_compute;reflexivity].
Qed.
End Fill.
End QdyI.
Module QdyJ.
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
Import QN QT QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh4 QaSD Qae Qad Qak QaB QaIo QaM QaZ.
Lemma YloN {F}(s t:state 64 F)hp:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(YccU,s)=(None,t) ->exists top,Yn t top/\ w2n hp+64<=w2n top/\ w2n top<=w2n Yy.
Proof.
intros M H Cap E.
destruct(Yhl _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&u&Args&Look&Call&Body& ->).
assert(Fn:FLOOKUP Yi(strlit "encode_withdrawal_rlp")=Some([(strlit "wd",One)],(Yh guestFn_encode_withdrawal_rlp,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Yccg en z hp val M H Cap Call)as(size&B& -> &Room&Limit&G&W)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
destruct(Ya1 _ _ _ _ Body)as(x&A&Rest).
destruct(Ya1 _ _ _ _ Rest)as(y&B' &Adv).
destruct(Ybl _ _ _ _ A)as(_&Gx).
destruct(Ybl _ _ _ _ B')as(_&Gy).
exists(Yac hp(n2w 64));split;[|auto].
assert(Gu:globals u=globals y).
{ rewrite evaluate_eqn in Adv;cbn[evaluate_body]in Adv.
repeat lazymatch type of Adv with context[match ?e with _=>_ end]=>destruct e eqn:?;try discriminate Adv end;injection Adv as<-;reflexivity. }
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord(Yac hp(n2w 64)))).
rewrite Gu,Gy,Gx;change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yac hp(n2w 64)))).
rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
End QdyJ.
Module QdyK.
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
Import QN QT QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh4 Qae QdM QaIo QdyJ QaS4 Qbu QaA Qap Qbe QdPi.
Definition wd_env f:=if bool_decide(f=strlit "encode_withdrawal_rlp")then Some QdPi.withdrawal_cost else None.
Definition row_fee:=Eval vm_compute in match Ydr wd_env YccU with Some n=>n|None=>0 end.
Lemma YloO F:@Yb9 F YF YccU row_fee.
Proof.
refine(YeF wd_env _ _ _ _).
- intros f args p sh n D;unfold wd_env;destruct(bool_decide _)eqn:B;[|intros Bad;discriminate Bad].
apply bool_decide_spec in B;subst f;intros[= <-];rewrite YkvX in D;injection D as _<- _;exact(YkvW F).
- vm_compute;reflexivity.
Qed.
Definition wd_extra:=(YF YccQ+row_fee)*(1+251658240/64).
Theorem wd_loop_price {F}(s t:state 64 F)hp r k:mapped s ->Yn s hp ->2701131776<=w2n hp ->w2n hp<=2952790016 ->evaluate(YccQ,s)=(r,t) ->r<>Some TimeOut ->source_work YF YccQ s=Some k ->k<=YF YccQ+wd_extra.
Proof.
intros M H Low Cap E Nt W.
set(rank:=fun w:word 64=>1+(2952790016-w2n w)/64).
set(inv:=fun(p:state 64 F)n=>mapped p/\ exists h,Yn p h/\ w2n h<=2952790016/\ n=rank h).
eapply N.le_trans.
- refine(YnU YF(Yc7o "nwd")YccU inv row_fee _(rank hp)s r t(conj M(ex_intro _ hp(conj H(conj Cap eq_refl))))E Nt k W).
intros p n v out mid(Map&h&Ph&Lim& ->)Guard Nz Cl Body GoodBody;split.
+exact(fun j=>YloO F(dec_clock p)out mid j Map Body GoodBody).
+pose proof(YfQ YccU eq_refl _ _ _ Body)as Exit.
destruct out as[o|];[destruct o;try contradiction;unfold rank;lia|].
destruct(YloN(dec_clock p)mid h Map Ph Lim Body)as(top&Pt&More&Cap').
exists(rank top);split.
*change(w2n top<=2952790016)in Cap';unfold rank;lia.
*exact(conj(YI _ _ _ _ Body Map) (ex_intro _ top(conj Pt(conj Cap' eq_refl)))).
- unfold wd_extra;apply N.add_le_mono_l,N.mul_le_mono_l;unfold rank;lia.
Qed.
Print row_fee.
End QdyK.
Module QdyL.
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
Import QN QT QQ QaP QJ QG QaT Qke QbX Qcj Qas QaEw QhS Qab Qai.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QaS4.
Definition YloP(p:prog 64):=match p with While _(DecCall _ _ f _ _)=>bool_decide(f=strlit "encode_withdrawal_rlp")|_=>false end.
Theorem YloQ {F}(start u:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock u ->reached QG.entry_call start YccQ u ->Y7 u.
Proof.
intros M B U P Time Site.
refine(Yld YloP start u YccQ lower _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End QdyL.
Module QdyM.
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
Import QaR Qe3 QaA QbY QT QN QdW QsF QBL QB1 QdJB Qkc Qp5 QdIq Qbe QbX QJ Qjf Qgr QyA QdPi QdKD QyD.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Import Qdwt QdyK.
Definition YloR(_:exp 64) (_:prog 64):=Some wd_extra.
Definition payload_price:=Eval vm_compute in match normal_quote_using YloR(over header_layers) (Yh guestFn_payload_header)with Some k=>k|None=>0 end.
Print payload_price.
Lemma payload_checked:normal_quote_using YloR(over header_layers) (Yh guestFn_payload_header)=Some payload_price.
Proof. vm_compute;reflexivity. Qed.
Print payload_price.
End QdyM.
Module QdyN.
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
Import Qg1 QaA Qap QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork QbQ Qv2 Qa3 Qe7.
Import Qgr QlF QAQ QaR QbY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QAR QBU Qyh QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QBd QB5 QBM QBR.
Import QzC Qfc FrameIterationWork Qbe.
Import QCw.
Import QiX QdW QDA Qf5 QcL.
Import words.
Import QDP Qq0 Qii QdJL.
  Import QdYC Qnx QnI QaN Qa6Y Qyh Qdw1 Qxb Qfc Qf5 QdYi.
Definition request_map:=sharp_table|+ (strlit "sha256",sha_price).
Definition five:renv:=[(strlit "n",(0,5))].
Definition req_body:=Yh guestFn_compute_requests_hash.
Definition req_cost:=QdYi.all_price trial_text(request_map,[])100 req_body five.
Definition req_limit:=Eval vm_compute in match req_cost with Some o=>rc o|None=>0 end.
Print req_limit.
Lemma request_map_sound F:@Ydp F(YaN request_map).
Proof.
apply Yy0;[exact(YkZw F)|].
intros ps p sh D;cbn[fst snd]in D|-*;rewrite Qdw1.sha_decl in D;injection D as _<- _;exact(sha_work F).
Qed.
Theorem YloS {F}(s:state 64 F):mapped s ->knows s five ->forall r t k,evaluate(req_body,s)=(r,t) ->r<>Some TimeOut ->source_work YF req_body s=Some k ->k<=req_limit.
Proof.
intros M K r t k E Nt W.
assert(Q:match req_cost with Some o=>rc o=?req_limit|None=>false end=true)by(vm_compute;reflexivity).
unfold req_cost,all_price in Q;cbn[fst snd]in Q.
destruct(cost _ _ _ _ _)as[o|]eqn:H;[|discriminate Q].
apply N.eqb_eq in Q;rewrite<-Q.
exact(proj1(cost_sound _ _ _ _ s _ o(known_ok F request_map[] (request_map_sound F) (List.Forall_nil _)) (QdYi.all_loops_ok F trial_text 100 request_map[] (trial_text_ok F) (request_map_sound F) (List.Forall_nil _))M K H r t k E Nt W)).
Qed.
End QdyN.
Module QdyO.
Import alist.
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
Import QN QT QaP QhS Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qms Qhi Qgq Qaec Qof.
Import alignment.
Import QgU QaN Qdu Qbb.
Import Qc4 ProtectedGlobal.
Import QVt QaP.
Import QcrK QcrH QcrD.
Import QWx Qav.
Import Qh1 QaSl QdyN.
Definition hash_entry(p:prog 64):=match p with|DecCall _ _ f _(DecCall k _ _ _ _)=>bool_decide(f=strlit "heap_mark") &&bool_decide(k=strlit "cat") |_=>false end.
Definition outside_hash f:=YccK f&&negb(bool_decide(f=strlit "compute_requests_hash" \/f=strlit "execute_block")).
Definition YloT(p:prog 64):=match p with|DecCall _ _ f _ _=>bool_decide(f=strlit "encode_execution_requests") |_=>false end.
Example hash_marked:hash_entry req_body=true.
Proof. reflexivity. Qed.
Lemma no_hash:forallb(YaG hash_entry outside_hash)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YloU:prog 64:=Eval vm_compute in match enclosing_on_spine YloT hash_entry outside_hash(Yh guestFn_payload_header)with|Some q=>q|None=>Skip end.
Lemma YloV:enclosing_on_spine YloT hash_entry outside_hash(Yh guestFn_payload_header)=Some YloU.
Proof. vm_compute;reflexivity. Qed.
Definition req_args:list(exp 64):=match YloU with DecCall _ _ _ a _=>a|_=>[]end.
Lemma YloW:YloU=DecCall(strlit "reqs")(Comb[One;One])(strlit "encode_execution_requests")req_args after_request_encoding.
Proof. reflexivity. Qed.
End QdyO.
Module QdyP.
Import alist.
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
Import QN QT QaP QhS Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qms QG Qhi Qgq Qaec Qof.
Import alignment.
Import QgU QaN Qdu Qak Qbb.
Import Qc4 ProtectedGlobal.
Import QVt QaP.
Import QcrK QcrH QcrD.
Import QbE Qbo Qav.
Import QaSl QdyN QdyO Qfc QaZ0.
Definition hash_rest:=match req_body with DecCall _ _ _ _ b=>b|_=>Skip end.
Lemma YloX {F}(s en:state 64 F):code s=Yi ->reached req_body s req_body en ->s=en.
Proof.
intros C At;destruct(Ya4 _ _ _ _ At)as[(_&Eq)|(q&u&Edge&Rest)];[exact Eq|].
exfalso;pose proof(YfB _ _ _ _ C Edge)as Cu.
assert(Ex:excludes_site hash_entry outside_hash q=true).
{ change(child_run(DecCall(strlit "mark")One(strlit "heap_mark")[]hash_rest)s q u)in Edge.
inversion Edge;subst.
- eapply(YeL _ _ no_hash);[exact C|eassumption|reflexivity].
- vm_compute;reflexivity. }
pose proof(YaS _ _ no_hash _ _ _ _ Cu Ex Rest)as Bad.
rewrite hash_marked in Bad;discriminate.
Qed.
Definition after_hash:=match after_request_encoding with Seq _ q=>q|_=>Skip end.
Lemma hash_seq:after_request_encoding=Seq(Call(Some(None,None))(strlit "compute_requests_hash")header_request_args)after_hash.
Proof. reflexivity. Qed.
Lemma YloY {F}(s en:state 64 F):code s=Yi ->reached after_request_encoding s req_body en ->exists ls rt,QJ.entry_call s(strlit "compute_requests_hash")header_request_args req_body ls rt/\ en=set_locals ls(dec_clock s).
Proof.
intros C At;rewrite hash_seq in At.
destruct(Ya4 _ _ _ _ At)as[(Eq&_)|(q&u&Edge&Rest)];[discriminate Eq|].
pose proof(YfB _ _ _ _ C Edge)as Cu.
inversion Edge;subst.
- destruct(Ya4 _ _ _ _ Rest)as[(Eq&_)|(p&v&Step&Tail)];[discriminate Eq|].
pose proof(YfB _ _ _ _ Cu Step)as Cv.
inversion Step;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as(vs&A&L&_)end.
assert(Fn:FLOOKUP Yi(strlit "compute_requests_hash")=Some([(strlit "arr",One);(strlit "n",One);(strlit "out",One)],(req_body,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
eexists _,_;split;[eassumption|symmetry;apply YloX;assumption].
- pose proof(YaS _ _ no_hash after_hash _ _ _ Cu ltac:(vm_compute;reflexivity)Rest)as Bad.
rewrite hash_marked in Bad;discriminate.
Qed.
End QdyP.
Module QdyQ.
Import alist.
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
Import QN QT QaP QhS Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qms QG Qhi Qgq Qaec Qof.
Import alignment.
Import QgU QaN Qdu Qbb.
Import Qc4 ProtectedGlobal.
Import QVt QaP.
Import QcrK QcrH QcrD.
Import QdyN Qfc QaZ0.
Lemma YloZ {F}(s:state 64 F)hp n ls rt:code s=Yi ->n<=5 ->FLOOKUP(locals s)(strlit "reqs")=Some(panSem.RStruct[ValWord hp;ValWord(n2w n)]) ->QJ.entry_call s(strlit "compute_requests_hash")header_request_args req_body ls rt ->knows(set_locals ls(dec_clock s))five.
Proof.
intros C Bound Req(vs&Args&Look&_).
change(OPT_MMAP(eval s)[RField 0(Var Local(strlit "reqs"));RField 1(Var Local(strlit "reqs"));Var Local(strlit "rh")]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;rewrite Req in Args.
destruct(FLOOKUP(locals s)(strlit "rh"))eqn:Rh;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "compute_requests_hash")=Some([(strlit "arr",One);(strlit "n",One);(strlit "out",One)],(req_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
intros x a u;cbn[five rassoc];destruct(QdW.YdD x(strlit "n"))as[->|D];[|discriminate].
intros[= <-]L;change(Some(ValWord(n2w n):panSem.v 64)=Some u)in L;injection L as<-.
change(0<=w2n(n2w n:word 64) /\ w2n(n2w n:word 64)<=5);rewrite w2n_n2w,N.mod_small;[lia|change(n<18446744073709551616);lia].
Qed.
End QdyQ.
Module QdyR.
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
Import QN QT QQ QaP QJ QG QaT Qke QbX Qcj Qas QaEw QhS Qab Qai.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QdyO.
Theorem Yloa {F}(start u:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock u ->reached QG.entry_call start YloU u ->Y7 u.
Proof.
intros M B U P Time Site.
refine(Yld YloT start u YloU lower _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End QdyR.
Module QdyS.
Import alist.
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
Import QN QT QQ QaP Qad QhS Qeg Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qms QG Qhi Qgq Qaec Qof.
Import alignment.
Import QgU QaN Qdu Qak Qbb.
Import Qc4 ProtectedGlobal.
Import QVt QaP.
Import QcrK QcrH QcrD.
Import QbE Qbo Qav.
Import QdyN QaSk QdyO Qfc QaZ0 QdyP QdyQ.
Lemma Ylob {F}(s en:state 64 F)hp:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->reached YloU s req_body en ->knows en five.
Proof.
intros M H Cap At;pose proof(proj1 M)as C;rewrite YloW in At.
destruct(Ya4 _ _ _ _ At)as[(Eq&_)|(q&u&Edge&Rest)];[discriminate Eq|].
pose proof(YfB _ _ _ _ C Edge)as Cu.
inversion Edge;subst.
- assert(Ex:excludes_site hash_entry outside_hash q=true).
{ eapply(YeL _ _ no_hash);[exact C|eassumption|reflexivity]. }
pose proof(YaS _ _ no_hash _ _ _ _ Cu Ex Rest)as Bad.
rewrite hash_marked in Bad;discriminate.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as(vs&A&L&_)end.
assert(Fn:FLOOKUP Yi(strlit "encode_execution_requests")=Some([(strlit "rq",One)],(Yh guestFn_encode_execution_requests,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn L)as ->.
match goal with E:evaluate(_,?st)=(Some(panSem.Return ?v),?t) |- _=>destruct(YceI st t hp v M H Cap E)as(n&top&Bound& -> &_)end.
destruct(YloY _ _ Cu Rest)as(ls' &rt' &Call& ->).
eapply YloZ;[exact Cu|exact Bound| |exact Call].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QdyS.
Module QdyT.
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
Import QN QT QQ QaP QJ QG QaT Qah Qaw Qke QbX QaEw QhS Qab.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QdsR QJ QcN QcO QzR QfP QC5 QEb QahF Qafa Qahj Qahl.
Theorem live_inputs:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall s,reached QG.entry_call start ridge s->YdXg start s).
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi YkKl)).
intros input ctxt s0 k(D&Funds&Output&Next&Steps&Writers&Arrays&Withdrawals&Layout).
unfold start_setup in D;set(start:=set_clock k s0)in*.
assert(Roots:YdXm start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n&Pot&_);exists n;exact Pot).
pose proof(YdyI input ctxt s0 k D Roots Next)as Records.
destruct(YhrV input ctxt s0 k D Output Layout Records)as(Sites&Zero).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yab _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
assert(Entries:Y7p start).
{ apply(YdVt input ctxt s0 k D Sites(Arrays Sites)).
exact(Withdrawals Sites). }
exact(YdXh input ctxt s0 k D(YdXk input ctxt s0 k D Sites Entries)).
Qed.
End QdyT.
Module QdyU.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaN QJ QN.
Import Ast.
Import QT Qa3D.
Import list.
Import QaR QaA.
Import finite_map.
Import QN QT QJ QaFh Q0y QaFm Qab QaA QaR.
Import FunctionalExtensionality.
Import QdK4 QdK6.
Import SourceSemantics.
Import Qfy QaFh.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdK7.
  Definition Yloc:N:=31457280.
Definition Ylod(w:word 64):=w2n w<2952790016.
Lemma Yloe(w:word 64)i:w=(n2w 2701131776+n2w i*n2w 8)%w ->i<3888119741 ->Ylod w ->i<Yloc.
Proof.
intros E B. unfold Ylod,Yloc.
rewrite E,word_mul_n2w,word_add_n2w,w2n_n2w.
change((2701131776+i*8)mod 18446744073709551616<2952790016 ->i<31457280).
rewrite N.mod_small by lia;lia.
Qed.
Global Opaque Yloc.
Definition triple_limit:= (Yloc+6)/3+1.
Definition cells_plus:=List.map Yka8(List.seq 0(N.to_nat(Yloc+6))).
Lemma cells_size:(List.length cells_plus<3*N.to_nat triple_limit)%nat.
Proof.
unfold cells_plus;rewrite List.length_map,List.length_seq.
unfold triple_limit;lia.
Qed.
Lemma node_triple_listed w:ordinaryDomain w ->Ylod w ->List.In w cells_plus/\List.In(w+n2w 24)%w cells_plus/\List.In(w+n2w 48)%w cells_plus.
Proof.
intros H Low;unfold ordinaryDomain in H;apply pan_globalsProof.in_addresses in H as[i[E B]].
change(i<3888119741)in B;change(w=(n2w 2701131776+n2w i*n2w 8)%w)in E.
pose proof(Yloe w i E B Low)as Hb;clear B Low.
assert(In:forall j,j<Yloc+6 ->List.In(n2w 2701131776+n2w j*n2w 8)%w cells_plus).
{ intros j Hj;unfold cells_plus;apply List.in_map_iff;exists(N.to_nat j);split.
- unfold Yka8;rewrite N2Nat.id;reflexivity.
- apply List.in_seq;split;[apply Nat.le_0_l|cbn[Nat.add];apply Nat.compare_lt_iff;rewrite<-N2Nat.inj_compare;exact Hj]. }
subst w;split;[apply In;lia|].
split.
{ specialize(In(i+3)ltac:(lia));rewrite !word_mul_n2w,!word_add_n2w in In.
rewrite !word_mul_n2w,!word_add_n2w.
assert(C:2701131776+i*8+24=2701131776+(i+3)*8)by lia;rewrite C;exact In. }
specialize(In(i+6)ltac:(lia));rewrite !word_mul_n2w,!word_add_n2w in In.
rewrite !word_mul_n2w,!word_add_n2w.
assert(C:2701131776+i*8+48=2701131776+(i+6)*8)by lia.
rewrite C. exact In.
Qed.
Lemma not_tag w:ordinaryDomain w ->w<>n2w 2.
Proof. intros H E;destruct(YCt w H)as[L _];change(2701131776<=w2n w)in L;rewrite E in L;change(2701131776<=2)in L;lia. Qed.
Definition four_limit:= (Yloc+6)/4+1.
Lemma four_size:(List.length cells_plus<4*N.to_nat four_limit)%nat.
Proof. unfold cells_plus;rewrite List.length_map,List.length_seq;unfold four_limit;lia. Qed.
Definition advance(w:word 64):word 64:=(w+n2w 8)%w.
Lemma advanced_listed w:ordinaryDomain w ->Ylod w ->forall j,(j<4)%nat ->List.In(Nat.iter j advance w)cells_plus.
Proof.
intros H Low;unfold ordinaryDomain in H;apply pan_globalsProof.in_addresses in H as[i[E B]].
change(i<3888119741)in B;change(w=(n2w 2701131776+n2w i*n2w 8)%w)in E.
pose proof(Yloe w i E B Low)as Hb;clear B Low.
intros j J;subst w;unfold cells_plus;apply List.in_map_iff;exists(N.to_nat(i+N.of_nat j));split.
- unfold Yka8;rewrite N2Nat.id.
destruct j as[|[|[|[|j]]]];try lia;cbv beta iota zeta delta[Nat.iter Nat.recursion nat_rect advance];rewrite !word_mul_n2w,!word_add_n2w;apply f_equal;try lia.
- apply List.in_seq;split;[apply Nat.le_0_l|cbn[Nat.add];apply Nat.compare_lt_iff;rewrite<-N2Nat.inj_compare;apply N.compare_lt_iff;lia].
Qed.
Lemma advance_cache(w:word 64)j:(S j<4)%nat ->Ybu5 w(advance(Nat.iter j advance w)).
Proof.
intro J;destruct j as[|[|[|j]]];try lia;cbv beta iota zeta delta[Nat.iter Nat.recursion nat_rect advance];try rewrite<-WORD_ADD_ASSOC,word_add_n2w;try rewrite<-WORD_ADD_ASSOC,word_add_n2w;first[left;reflexivity|right;left;reflexivity|right;right;reflexivity].
Qed.
Global Opaque cells_plus.
End QdyU.
Module QdyV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QmA QaN QaO QJ QU Qnt Qiz QN.
Import Ast.
Import QT QaO Qa3D.
Import list.
Import QaR Qa6K QaA.
Import finite_map.
Import QN QT QmA Qiz Qa6K QU QJ QaO Qnt QaFh Q0y QaFj QaFm QaFp Qab QaA QaR.
Import FunctionalExtensionality.
Import QaK8 QaFu QaK9 QdK4 QdK6.
Import SourceSemantics.
Import QaFh.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdK7 QdrE QdyU QdrG.
Section Count.
Context {F:Type} (entry:state 64 F) (extra:state 64 F->Prop) (top:N).
Local Abbreviation walking:=(QdK7.walking entry extra).
Hypothesis CursorLow:forall u,walking u ->Ylod(YcCK u "node").
Theorem triple_rounds f m r t:rounds Yev Ydw walking f m r t ->r<>Some TimeOut ->Yq8(f 0%nat)"level"<=top ->N.of_nat m<=(top+1)*(triple_limit+four_limit+3).
Proof.
intros Rounds NT Top.
assert(Facts:forall i,(i<m)%nat ->Y2f entry(f i) /\evaluate(Ydw,dec_clock(f i))=(None,f(S i)) /\Y2f entry(f(S i))).
{ intros i Hi;destruct Rounds as[All Next];destruct(Next i Hi)as(_&res&Run&Rep).
rewrite(YkaH _ _ _ Run Rep)in Run.
split;[exact(proj1(proj1(All i ltac:(lia))))|split;[exact Run|exact(proj1(proj1(All(S i)ltac:(lia))))]]. }
set(extra_cells:=N.to_nat four_limit).
set(cells:=N.to_nat triple_limit).
set(level:=fun i=>N.to_nat(Yq8(f i)"level")).
assert(Keep:forall i,(i<m)%nat ->Yq8(f(S i))"level"<Yq8(f i)"level" \/ (Yq8(f(S i))"level"=Yq8(f i)"level" /\FLOOKUP(locals(f(S i)))(strlit "level")=FLOOKUP(locals(f i))(strlit "level") /\ exists node,Ya(f i)(strlit "node")node/\Ya(f(S i))(strlit "slot")(node+n2w 48)%w)).
{ intros i Hi;destruct(Facts i Hi)as(R&E&R').
destruct(round_facts entry _ _ R E R')as(node&slot&lv&node' &slot' &N&S&L&N' &S' &_&_&_&_&_& [Fall|[Lv Sl]]);[left;exact Fall|right].
assert(Eq:FLOOKUP(locals(f(Datatypes.S i)))(strlit "level")=FLOOKUP(locals(f i))(strlit "level"))by(unfold Ya in*;congruence).
split;[apply remaining_frame;[exact(Ybf(strlit "klen")Ydw eq_refl _ _ _ E I)|exact Eq]|split;[exact Eq|]].
exists node;split;[exact N|subst slot';exact S']. }
assert(Bound:(m<=(N.to_nat top+1)*(cells+extra_cells+3))%nat).
{ apply(Yka1 level(cells+extra_cells+3) (N.to_nat top)0 m).
- intros i Hi;cbn[Nat.add];unfold level;destruct(Keep i Hi)as[Less|(Same&_)];lia.
- unfold level;lia.
- intros b _ Hb;cbn[Nat.add]in Hb.
destruct(Nat.lt_ge_cases(level(b+(cells+extra_cells+3))%nat)(level b))as[Good|Bad];[exact Good|exfalso].
assert(Mono:forall i d,(i+d<=m)%nat ->(level(i+d)%nat<=level i)%nat).
{ intros i d;induction d as[|d IH];intro H;[rewrite Nat.add_0_r;reflexivity|].
specialize(IH ltac:(lia));replace(i+Datatypes.S d)%nat with(Datatypes.S(i+d))by lia.
unfold level in*;destruct(Keep(i+d)%nat ltac:(lia))as[Less|(Same&_)];lia. }
assert(Flat:forall i,(i<cells+extra_cells+3)%nat ->Yq8(f(Datatypes.S(b+i)))"level"=Yq8(f(b+i)%nat)"level").
{ intros i Hi;destruct(Keep(b+i)%nat ltac:(lia))as[Less|(Same&_)];[exfalso|exact Same].
pose proof(Mono b i ltac:(lia))as A;pose proof(Mono(Datatypes.S(b+i))(cells+extra_cells+3-Datatypes.S i)%nat ltac:(lia))as B.
replace(Datatypes.S(b+i)+(cells+extra_cells+3-Datatypes.S i))%nat with(b+(cells+extra_cells+3))%nat in B by lia.
unfold level in*;lia. }
assert(Zero:forall i,(i<cells+extra_cells+3)%nat ->FLOOKUP(locals(f(Datatypes.S(b+i))))(strlit "level")=FLOOKUP(locals(f(b+i)%nat))(strlit "level") /\ exists node,Ya(f(b+i)%nat)(strlit "node")node/\Ya(f(Datatypes.S(b+i)))(strlit "slot")(node+n2w 48)%w).
{ intros i Hi;pose proof(Flat i Hi)as Eq;destruct(Keep(b+i)%nat ltac:(lia))as[Less|(_&Rest)];[lia|exact Rest]. }
set(x:=fun i=>YcCK(f i)"node");set(sl:=fun i=>YcCK(f i)"slot").
assert(Dom:forall i,(i<cells+extra_cells+3)%nat ->ordinaryDomain(x(b+i)%nat)).
{ intros i Hi;destruct(Facts(b+i)%nat ltac:(lia))as(R&E&R').
destruct(round_facts entry _ _ R E R')as(node&slot&lv&node' &slot' &N&_&_&_&_&D&_).
unfold x;rewrite(YKy _ _ _ N);exact D. }
assert(SmallNode:forall i,(i<cells+extra_cells+3)%nat ->Ylod(x(b+i)%nat)).
{ intros i Hi;apply CursorLow;exact(proj1(proj1 Rounds(b+i)%nat ltac:(lia))). }
assert(Cell:forall i,(i<cells+extra_cells+3)%nat ->sl(Datatypes.S(b+i))=(x(b+i)%nat+n2w 48)%w).
{ intros i Hi;destruct(Zero i Hi)as(_&node&N&S);unfold x,sl;rewrite(YKy _ _ _ N),(YKy _ _ _ S);reflexivity. }
assert(Mem:forall i c,(i<cells+extra_cells+3)%nat ->memory(f(Datatypes.S(b+i)))c=if bool_decide(YbuB(sl(b+i)%nat)(x(b+i)%nat)c)then panSem.Word(n2w 0)else memory(f(b+i)%nat)c).
{ intros i c Hi;destruct(Facts(b+i)%nat ltac:(lia))as(R&E&R').
destruct(round_facts entry _ _ R E R')as(node&slot&lv&node' &slot' &N&S&_&_&_&_&Data&_).
unfold x,sl;rewrite(YKy _ _ _ N),(YKy _ _ _ S);exact(Data c). }
destruct(YldG(panSem.Word(n2w 0:word 64)) (fun w:word 64=>panSem.Word w) (fun w:word 64=>(w+n2w 24)%w) (fun w:word 64=>(w+n2w 48)%w)Ybu5 x sl(fun i=>memory(f i))cells_plus b(cells+extra_cells+2)cells(panSem.Word(n2w 2))advance extra_cells)as(i&p&P&Le&Xs&Sls&Mems&One).
+intros u v Eq;injection Eq;auto.
+intros i Hi;apply node_triple_listed;[apply Dom|apply SmallNode];lia.
+exact cells_size.
+intros u v H;apply WORD_EQ_ADD_RCANCEL in H;exact H.
+intro u;rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity.
+intro u;right;right;reflexivity.
+intros u v H;apply WORD_EQ_ADD_RCANCEL in H;exact H.
+intros i Hi.
destruct(Facts(b+i)%nat ltac:(lia))as(R&E&R').
destruct R as[(Map&Link&Slots&Fr)Flag].
destruct(Slots(strlit "level")ltac:(cbn;tauto))as(level0&Lv).
assert(On:~inactive(strlit "go")(f(Datatypes.S(b+i)))).
{ destruct R' as(_&Go);unfold inactive,Ya in*;rewrite Go;intro B;injection B as B;vm_compute in B;discriminate. }
destruct(YldI(dec_clock(f(b+i)%nat))_ level0 Map Lv E On)as[[Step|[Low(node&Nm&Tag&_)]]_].
*change(Yq8(f(Datatypes.S(b+i)))"level"<Yq8(f(b+i)%nat)"level")in Step;rewrite(Flat i ltac:(lia))in Step;lia.
*change(Ya(f(b+i)%nat)(strlit "node")node)in Nm;unfold x;rewrite(YKy _ _ _ Nm);exact Tag.
+intro Ztag;injection Ztag as Zt;change(2=0)in Zt;discriminate.
+intros i Hi Nil;exact(not_tag _(Dom i ltac:(lia)) (f_equal(fun l:panSem.word_lab 64=>match l with panSem.Word w=>w end)Nil)).
+intros i Hi Nil;exact(proj1(YkaC _(Dom i ltac:(lia))) (f_equal(fun l:panSem.word_lab 64=>match l with panSem.Word w=>w end)Nil)).
+intros i Hi;rewrite Nat.add_succ_r;exact(Cell i ltac:(lia)).
+intros i Hi;rewrite Nat.add_succ_r;destruct(Facts(b+i)%nat ltac:(lia))as(R&E&R').
destruct(round_facts entry _ _ R E R')as(node&slot&lv&node' &slot' &N&S&_&N' &S' &_&_&Link&_).
pose proof(Cell i ltac:(lia))as C;pose proof(YkaC _(Dom i ltac:(lia)))as(_&Nz&_).
pose proof(YkaC _(Dom(Datatypes.S i)ltac:(lia)))as(Nx&_);rewrite Nat.add_succ_r in Nx.
unfold x,sl in*;rewrite(YKy _ _ _ N')in*;rewrite(YKy _ _ _ S')in*;apply Link;[rewrite C;exact Nz|exact Nx].
+intros i c Hi C D;rewrite Nat.add_succ_r,(Mem i c ltac:(lia)),(proj2(bool_decide_spec _));[reflexivity|split;[exact C|tauto]].
+intros i c Hi No;rewrite Nat.add_succ_r,(Mem i c ltac:(lia)).
destruct(bool_decide _)eqn:Rep;[|reflexivity];apply bool_decide_spec in Rep as[C D];exfalso;apply No;split;[exact C|].
intros ->;apply D;split;[|reflexivity];intro Z;rewrite Z in C;exact(proj2(proj2(YkaC _(Dom i ltac:(lia))))C).
+intros u v H;unfold advance in H;apply WORD_EQ_ADD_RCANCEL in H;exact H.
+intros i Hi;apply advanced_listed;[apply Dom|apply SmallNode];lia.
+exact advance_cache.
+exact four_size.
+fold cells extra_cells;lia.
+assert(Later:forall q,(i+q<=cells+extra_cells+2)%nat ->FLOOKUP(locals(f(b+(i+q))%nat))(strlit "level")=FLOOKUP(locals(f(b+i)%nat))(strlit "level") /\ FLOOKUP(locals(f(b+(i+q))%nat))(strlit "result")=FLOOKUP(locals(f(b+i)%nat))(strlit "result") /\ Ybui(f(b+(i+q))%nat)=Ybui(f(b+i)%nat)).
{ induction q as[|q IH];intro Hq;[rewrite Nat.add_0_r;auto|].
destruct(IH ltac:(lia))as(A&B&C);replace(b+(i+Datatypes.S q))%nat with(Datatypes.S(b+(i+q)))by lia.
destruct(Zero(i+q)%nat ltac:(lia))as[Lv _];destruct(Facts(b+(i+q))%nat ltac:(lia))as(R&E&R').
destruct(round_facts entry _ _ R E R')as(node&slot&lv&node' &slot' &N&S&_&_&_&_&_&_&Amb&Res&_).
split;[congruence|split;[|congruence]].
rewrite Res;[exact B|].
pose proof(Cell(i+q-1)%nat ltac:(lia))as Sl;replace(Datatypes.S(b+(i+q-1)))%nat with(b+(i+q))%nat in Sl by lia.
unfold sl in Sl;rewrite(YKy _ _ _ S)in Sl;rewrite Sl.
exact(proj1(proj2(YkaC _(Dom(i+q-1)%nat ltac:(lia))))). }
destruct(Later p ltac:(lia))as(Lv&Res&Amb).
pose proof(proj1(Facts(b+i)%nat ltac:(lia)))as R1;pose proof(proj1(Facts(b+(i+p))%nat ltac:(lia)))as R2.
refine(Yka7 Yev Ydw walking f m r t(b+i)p Rounds NT P ltac:(lia)_).
replace(b+i+p)%nat with(b+(i+p))%nat by lia.
apply(YcCV entry _ _ R1 R2).
*apply YkaG;intros k K;cbn[YcCT List.map List.In]in K.
destruct R1 as[(_&_&W1&_)_];destruct R2 as[(_&_&W2&_)_].
destruct K as[<-|[<-|[<-|[<-|[]]]]];[| |symmetry;exact Lv|symmetry;exact Res].
-- destruct(W1(strlit "node")ltac:(cbn;tauto))as(u&U);destruct(W2(strlit "node")ltac:(cbn;tauto))as(v&V).
unfold x in Xs;rewrite(YKy _ _ _ U),(YKy _ _ _ V)in Xs;unfold Ya in U,V;rewrite U,V,Xs;reflexivity.
-- destruct(W1(strlit "slot")ltac:(cbn;tauto))as(u&U);destruct(W2(strlit "slot")ltac:(cbn;tauto))as(v&V).
unfold sl in Sls;rewrite(YKy _ _ _ U),(YKy _ _ _ V)in Sls;unfold Ya in U,V;rewrite U,V,Sls;reflexivity.
*unfold YbvD;f_equal;[apply functional_extensionality;exact Mems|symmetry;exact Amb]. }
unfold cells,extra_cells in Bound;lia.
Qed.
End Count.
End QdyV.
Module QdyW.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QmA QaN QaO QJ QU Qnt Qiz QN.
Import Ast.
Import QT QaO Qa3D.
Import list.
Import QaR Qa6K Qap QaA.
Import finite_map.
Import QN QT QmA Qiz Qa6K Qa6P QU QJ Qap QaO Qnt Q0y QaFm Qab QaA QaR.
Import FunctionalExtensionality.
Import QaK8 QaK9 QdK4 QdK6.
Import SourceSemantics.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Import QdK7 Qdr5 Qdr8 Qdr9 QdyU QdyV.
Section Count.
Context {F:Type} (entry:state 64 F) (extra:state 64 F->Prop) (top last cheap:N).
Let loop:=While Yev Ydw.
Local Abbreviation walking:=(QdK7.walking entry extra).
Hypothesis CursorLow:forall u,walking u ->Ylod(YcCK u "node").
Hypothesis extra_next:forall s u,walking s ->0<clock s ->evaluate(Ydw,dec_clock s)=(None,u) ->Y2f entry u ->extra u.
Hypothesis price_last:forall s res u k,walking s ->0<clock s ->evaluate(Ydw,dec_clock s)=(res,u) ->res<>Some TimeOut ->source_work YF Ydw(dec_clock s)=Some k ->k<=last.
Hypothesis price_next:forall s u k,walking s ->0<clock s ->evaluate(Ydw,dec_clock s)=(None,u) ->walking u ->source_work YF Ydw(dec_clock s)=Some k ->k<=cheap.
Theorem priced_descent s r t k:walking s ->Yq8 s "level"<=top ->evaluate(loop,s)=(r,t) ->r<>Some TimeOut ->source_work YF loop s=Some k ->k<=4+(4+last)+(top+1)*(triple_limit+four_limit+3)*(4+268)+top*cheap.
Proof.
intros V Top E NT W.
destruct(Yld9 Yev Ydw walking last 268(fun z=>Yq8 z "level"*cheap))with(s:=s)(r:=r)(t:=t)(k:=k)as(m&f&Zero&Rounds&Cost);try assumption.
- intros a res u A Pos Run Rep;pose proof(YkaH _ _ _ Run Rep);subst res.
destruct(YkaI entry a u(proj1 A)Run)as[U|Off];[left;split;[exact U|exact(extra_next a u A Pos Run U)]|right;exact Off].
- intros a res u j A Pos Run Rep U J;pose proof(YkaH _ _ _ Run Rep);subst res;pose proof(price_next a u j A Pos Run U J)as Full.
destruct(proj1 A)as[(Map&Link&Slots&Fr)Flag].
destruct(Slots(strlit "level")ltac:(cbn;tauto))as(level&Lv).
assert(On:~inactive(strlit "go")u).
{ destruct(proj1 U)as(_&Go);unfold inactive,Ya in*;rewrite Go;intro B;injection B as B;vm_compute in B;discriminate B. }
destruct(Yld8(dec_clock a)u level Map Lv Run On)as[[Step|[Low(node&_&Future&_)]]_].
+change(Yq8 u "level"<Yq8 a "level")in Step;nia.
+rewrite(billed _ _)in J;injection J as<-.
assert(Eq:Yq8 u "level"=Yq8 a "level").
{ apply remaining_frame;[exact(Ybf(strlit "klen")Ydw eq_refl _ _ _ Run I)|].
unfold Ya in*;rewrite Future,Lv;reflexivity. }
rewrite Eq;lia.
- rewrite<-Zero in Top,Cost;pose proof(triple_rounds entry extra top CursorLow f m r t Rounds NT Top)as M.
change(YF(While Yev Ydw))with 4 in Cost;nia.
Qed.
End Count.
End QdyW.
Module QdyX.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QmA Qnz QaN QJ QcZ QU Qnt Qiz QN.
Import Ast.
Import QT Qa3D.
Import list.
Import Qgn QaR QQ Qap QaA.
Import finite_map.
Import QN QT QmA Qiz Qnz Qa6P QcZ QU Qb5 QPl QQ QJ Qap Qgn Qnt Q0y QaFj QaFm QaFn Qab QaA QaR.
Import FunctionalExtensionality.
Import QaK8 QaFu QaK5 QaK9 Qa7m QG Qbu QdK7 QdIv QdIt QaQz Qh9 QbY QaA.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Ydw.
  Import QdyW QdyU.
Definition capped_loop:=4+(4+last_row)+(64+1)*(triple_limit+four_limit+3)*(4+268)+64*next_row.
Section Insertion.
Context {F:Type} (start:state 64 F).
Let root:=QG.entry_call.
Hypothesis M0:mapped start.
Hypothesis B0:base_addr start=n2w 2701131776.
Lemma running_guard(s u:state 64 F):Y2f s u ->exists w,eval u Yev=Some(ValWord w) /\w<>n2w 0.
Proof.
intros(_&G);exists(n2w 1);unfold Ya in G;cbn[Yev Yv8 eval];rewrite G;split;[reflexivity|].
intro E;apply(f_equal w2n)in E;vm_compute in E;discriminate E.
Qed.
Definition heap_walk(s:state 64 F) :=exists I:state 64 F ->Prop,I s/\ (forall u,I u ->Ylod(YcCK u "node")) /\ forall u v,I u ->reached root start(While Yev Ydw)u ->Ya u(strlit "go") (n2w 1) ->0<clock u ->evaluate(Ydw,dec_clock u)=(None,v) ->Ya v(strlit "go") (n2w 1) ->I v.
Definition init(s:state 64 F):=set_var(strlit "go")(ValWord(n2w 1)) (set_var(strlit "slot")(ValWord(n2w 0))(set_var(strlit "result")(ValWord(n2w 0))s)).
Theorem capped_loop_work s:heap_walk s ->reached root start(While Yev Ydw)s ->mapped s ->Y2f s s ->Qb5.Ybr s(While Yev Ydw)capped_loop.
Proof.
intros(I&Seed&Under&Next)At M Run r t k E NT W.
set(extra:=fun u=>I u/\reached root start(While Yev Ydw)u/\mapped u).
assert(Row:forall u,walking s extra u ->0<clock u ->reached root start Ydw(dec_clock u) /\mapped(dec_clock u)).
{ intros u(R&_&A&Mu)Pos;destruct(running_guard s u R)as(w&G&Nz);split;[|exact Mu].
exact(reached_child _ _ _ _ _ _ A(while_body_run Yev Ydw u w G Nz ltac:(lia))). }
refine(QdyW.priced_descent s extra 64 last_row next_row _ _ _ _ s r t k _ _ E NT W).
- intros u(_&Inv&_);exact(Under u Inv).
- intros a u(R&Inv&A&Ma)Pos Rn U;split;[exact(Next a u Inv A(proj2 R)Pos Rn(proj2 U))|].
destruct(running_guard s a R)as(w&G&Nz);split.
+exact(reached_child _ _ _ _ _ _ A(while_next_run Yev Ydw a w None u G Nz ltac:(lia)Rn(or_introl eq_refl))).
+exact(YI _ _ _ _ Rn(Ma:mapped(dec_clock a))).
- intros a res u j A Pos Rn Ok J;destruct(Row a A Pos)as(Ra&Ma);exact(last_row_price start M0 B0 _ _ _ _ Ra Ma Rn Ok J).
- intros a u j A Pos Rn(U&_)J;destruct(Row a A Pos)as(Ra&Ma);refine(next_row_price start M0 B0 _ Ra Ma u j Rn _ J).
intro Off;destruct U as(_&G);unfold inactive,Ya,go_key in*;rewrite G in Off;injection Off as Off;vm_compute in Off;discriminate Off.
- split;[exact Run|split;[exact Seed|split;[exact At|exact M]]].
- destruct(YcZo start s M0 B0 At)as[Off|Rest].
+exfalso;destruct Run as(_&G);unfold inactive,Ya in*;rewrite G in Off;injection Off as Off;vm_compute in Off;discriminate Off.
+destruct(YkOG start s(proj1 M0)At)as(len&L&Small).
unfold YNv at 1 in Rest;unfold Yu0 in Rest;unfold Ya in L;rewrite L in Rest;cbn[ValWord]in Rest;lia.
Qed.
Lemma declared_step key sh e q s n:reached root start(Dec key sh e q)s -> (forall v,eval s e=Some v ->reached root start q(set_var key v s) ->Qb5.Ybr(set_var key v s)q n) ->Qb5.Ybr s(Dec key sh e q)((1+operand_steps e)+n).
Proof.
intros R Step;apply YaPd;intros v V Sh;apply(Step v V);refine(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ V _));symmetry;exact Sh.
Qed.
Theorem broken_loop_work s:reached root start(While Yev Ydw)s ->mapped s ->(~exists n,Ya s(strlit "node")n) ->Qb5.Ybr s(While Yev Ydw) (8+last_row).
Proof.
intros At M Bad r t k E NT W.
assert(B:k<=YF(While Yev Ydw)+(YF(While Yev Ydw)+last_row)*1).
{ eapply(YnU YF Yev Ydw(fun st j=>st=s/\j=1)last_row);[|split;reflexivity|exact E|exact NT|exact W].
intros st j x res u[-> ->]G NZ Pos Rn Ok;split.
- intros h H;refine(last_row_price start M0 B0(dec_clock s)_ _ _ _(M:mapped(dec_clock s))Rn Ok H).
exact(reached_child _ _ _ _ _ _ At(while_body_run Yev Ydw s x G NZ ltac:(lia))).
- destruct res as[o|];[destruct o|];try reflexivity;exfalso;first[exact(YbvH _ _ Rn)|exact(Bad(YcC9(dec_clock s)u Rn))]. }
change(YF(While Yev Ydw))with 4 in B;lia.
Qed.
Definition capped_insertion:=3*2+(1+capped_loop+(1+1)).
Lemma insertion_shape:Yh guestFn__mpt_insert_node=Dec(strlit "result")One(panLang.Const(n2w 0)) (Dec(strlit "slot")One(panLang.Const(n2w 0)) (Dec(strlit "go")One(panLang.Const(n2w 1)) (Seq(While Yev Ydw) (panLang.Return(Var Local(strlit "result")))))).
Proof. reflexivity. Qed.
Theorem capped_insert_budget s:heap_walk(init s) ->reached root start(Yh guestFn__mpt_insert_node)s ->mapped s ->Qb5.Ybr s(Yh guestFn__mpt_insert_node)capped_insertion.
Proof.
intros Seed At M.
destruct(YbGU start s(proj1 M0)At)as(len&K&Level&Bound).
rewrite insertion_shape in At|-*.
change capped_insertion with((1+1)+((1+1)+((1+1)+(1+capped_loop+(1+1))))).
apply(declared_step _ _ _ _ s _ At);intros x X R1;injection X as<-.
apply(declared_step _ _ _ _ _ _ R1);intros y Y R2;injection Y as<-.
apply(declared_step _ _ _ _ _ _ R2);intros z Z R3;injection Z as<-.
lazymatch type of R3 with reached _ _ _ ?st=>set(entry:=st)in*end.
assert(Loop:reached root start(While Yev Ydw)entry)by exact(reached_child _ _ _ _ _ _ R3(seq_left_run _ _ _)).
intros r t k E NT W;refine(YaIX(While Yev Ydw) (Var Local(strlit "result"))entry t r k capped_loop _ E NT W).
destruct(classical_dec(exists node,Ya s(strlit "node")node))as[[node Node]|Bad].
- refine(capped_loop_work entry Seed Loop M _).
assert(Scalars:YbuW YbuV entry).
{ intros key In;cbn[YbuV List.map List.In]in In;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;first[exists node;exact Node|exists(n2w 0);exact Level|eexists;reflexivity]. }
assert(Link:YbuA entry).
{ left;exists(n2w 0),node;unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[exact Node|congruence]]. }
split;[exact(conj M(conj Link(conj Scalars(fun k _=>eq_refl))))|unfold Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
- intros o u h Eo No Ho;refine(N.le_trans _ _ _(broken_loop_work entry Loop M _ o u h Eo No Ho)_);[|unfold capped_loop;lia].
intros(n&N);apply Bad;exists n;unfold Ya in*;unfold entry in N;cbn[set_var set_locals locals]in N;rewrite !FLOOKUP_UPDATE in N;exact N.
Qed.
End Insertion.
Definition insertion_literal:=Eval vm_compute in capped_insertion.
Eval vm_compute in(insertion_literal,N.log2 insertion_literal).
Print insertion_literal.
End QdyX.
Module QdyY.
Import QaOG QaTo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaO QQ.
Import lemmas.
Import QmQ Qiz.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ QaO Qf1.
Import QaX QAd QbJ Qf1 QmA QdP.
Import QaMR QPO QaR0 QyZ QaUV QaSr Qf8.
Import QaUf QdyU QdyX QaK8.
Theorem Ylof(track:bool) `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)h hdr arr count:mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->(framed_tracked_typed_extension_row track)start h hdr arr count ->forall s hp live kinds root slot node key len level ptr size,Ya s(strlit "result")root ->Ya s(strlit "slot")slot ->Ya s(strlit "node")node ->Ydo s h hp live kinds ->(Yj2 track)s hdr ->YcgF s live kinds root slot node ->Yeb s h hp live kinds key len ->YkA s key len level ptr size ->w2n level<=w2n len ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->w2n hp<=2952790016 ->heap_walk start s.
Proof.
intros M B Low Ext initial hp live kinds root0 slot0 node0 key0 len0 level0 ptr0 size0 R0 S0 N0 P0 T0 C0 K0 A0 F0 D0 V0 Desc0 Room Hi.
set(Inv:=fun s:state 64 F=>exists root slot node key len level ptr size,Ya s(strlit "result")root/\Ya s(strlit "slot")slot/\Ya s(strlit "node")node/\ Ydo s h hp live kinds/\Yj2 track s hdr/\ YcgF s live kinds root slot node/\Yeb s h hp live kinds key len/\ YkA s key len level ptr size/\w2n level<=w2n len/\indexed_node_data s h live kinds/\ YmE h ptr size/\Yg5 s arr h count).
exists Inv;split.
{ exists root0,slot0,node0,key0,len0,level0,ptr0,size0.
exact(conj R0(conj S0(conj N0(conj P0(conj T0(conj C0(conj K0(conj A0(conj F0(conj D0(conj V0 Desc0))))))))))). }
clear initial root0 slot0 node0 key0 len0 level0 ptr0 size0 R0 S0 N0 P0 T0 C0 K0 A0 F0 D0 V0 Desc0.
split.
{ intros s(root&slot&node&key&len&level&ptr&size&_&_&N&Pool&_&Cursor&_).
rewrite(YKy _ _ _ N). unfold Ylod.
assert(L:node=n2w 0 \/live node)by(destruct Cursor as[(_&L&_)|(_&_&_&Ch)];[right;exact L|exact Ch]).
destruct L as[->|L];[vm_compute;reflexivity|].
destruct Pool as(out&dst&sec&_&_&_&_&_&_&_&_& (Size&_) &_).
specialize(Size node L);unfold YcX in Size;destruct(kinds node);lia. }
intros s u(root&slot&node&key&len&level&ptr&size&Res&Sl&N&Pool&Table&Cursor&Buf&Keys&Bound&Data&Range&Desc)At Go Pos Row Active.
assert(C:clock s<>0)by lia.
assert(G:eval s Yev=Some(ValWord(n2w 1)))by(cbn[Yev Yv8 eval];rewrite Go;reflexivity).
assert(Site:reached QG.entry_call start Ydw(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct((framed_tracked_typed_cursor_row track)start(dec_clock s)u h hp live kinds hdr root slot node key len level ptr size arr count M B Ext Site Pool Cursor N Sl Res Buf Keys Bound Low Table Data Range Desc Room Row)as[(r&Off&R&Pr&Du&Tt)|((pub&next&child&Vpub&Result&Slot&Sl0&Ch&Nd&Link&On&P&T&KeyB) &Du&Vu)].
+unfold Ya in Active;rewrite Off in Active;injection Active as Bad;vm_compute in Bad;discriminate.
+assert(Next:reached QG.entry_call start(While Yev Ydw)u)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact C|exact Row|auto]]).
destruct(YcZs start u M B Next On)as(k&l&lev&floor&v&n&K&Lv&L&V&Size&Slice&Fit).
assert(Keep:forall name w,framed name Ydw=true ->Ya s name w ->Ya u name w)by(intros name w Fr H;unfold Ya;rewrite(Ybf name Ydw Fr _ _ _ Row I);exact H).
destruct Keys as(K0&L0&_&V0&S0).
assert(KU:=Keep(strlit "key")key eq_refl K0);assert(LU:=Keep(strlit "klen")len eq_refl L0).
unfold Ya in KU,K,LU,L;rewrite K in KU;injection KU as<-;rewrite L in LU;injection LU as<-.
pose proof(evaluate_clock _ _ _ _ Row)as Drop;change(clock u<=clock s-1)in Drop.
assert(PU:=Keep(strlit "vptr")ptr eq_refl V0);assert(SU:=Keep(strlit "vlen")size eq_refl S0).
unfold Ya in PU,V,SU,Size;rewrite V in PU;injection PU as<-;rewrite Size in SU;injection SU as<-.
exists pub,next,child,k,l,lev,v,n.
exact(conj Result(conj Sl0(conj Nd(conj P(conj T(conj(or_intror(conj Vpub(conj Slot(conj Link Ch)))) (conj KeyB(conj(conj K(conj L(conj Lv(conj V Size))))(conj Fit(conj Du(conj Range Vu))))))))))).
Qed.
End QdyY.
Module QdyZ.
Import Qac QaOG QaTo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ Qiz.
Import Parameters.
Import QmQ QaP Qp9.
Import Parameters.
Import Qp9 QmQ Qf1.
Import QaX QAd QbJ Qf1 QmA QdP Qnt.
Import QaMR QPO QyZ QaSr Qf8.
Import QdyU QdyX QdyY QaK8 QdK7 QaUL QaUd.
Theorem Ylog `{pair_check:DescriptorPairCheck} {F}
(start s:state 64 F)h hp live kinds node key len ptr size arr count:mapped start ->base_addr start=n2w sourceBase ->Ya s(strlit "node")node ->Ydo s h hp live kinds ->YfG live node ->Yeb s h hp live kinds key len ->YkA s key len(n2w 0)ptr size ->indexed_node_data s h live kinds ->YmE h ptr size ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->w2n hp<=2952790016 ->heap_walk start(QdyX.init s).
Proof.
intros M B Nd Pool Live Buf Keys Data Range Desc Room Hi.
set(entry:=QdyX.init s).
assert(N:Ya entry(strlit "node")node)by(unfold entry,QdyX.init,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd).
assert(Args:YkA entry key len(n2w 0)ptr size)by(unfold entry,QdyX.init,YkA,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
assert(Small:Ylod node).
{ destruct Live as[->|L];[vm_compute;reflexivity|].
destruct Pool as(out&dst&sec&_&_&_&_&_&_&_&_& (Size&_) &_).
specialize(Size node L);unfold YcX in Size;unfold Ylod;destruct(kinds node);lia. }
destruct(classical_dec(node=n2w 0 \/kinds node=leaf_block))as[Stop|Continue].
- exists(fun u=>u=entry);split;[reflexivity|split].
+intros u ->;rewrite(YKy _ _ _ N);exact Small.
+intros u v ->At Go Pos Row On.
assert(G:eval entry Yev=Some(ValWord(n2w 1)))by(cbn[Yev Yv8 eval];rewrite Go;reflexivity).
assert(Site:reached QG.entry_call start Ydw(dec_clock entry))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|lia]]).
assert(Active:~inactive(strlit "go")v).
{ intro Off;unfold inactive,Ya in*;rewrite On in Off;injection Off as Bad;vm_compute in Bad;discriminate. }
assert(Nz:node<>n2w 0)by exact(proj1(YkaC _(YkaF _ _ _(path_mapped _ _ _ _ M Site)N Row Active))).
destruct Stop as[Z|Leaf];[contradiction|]. destruct Live as[Z|In];[contradiction|].
assert(Buf0:Yeb entry h hp live kinds(key+n2w 0)%w(len-n2w 0)%w)by(rewrite(proj1 WORD_ADD_0);replace(len-n2w 0)%w with len by word_ring;exact Buf).
destruct(tracked_typed_leaf_root_row start(dec_clock entry)v h hp live kinds node key len(n2w 0)ptr size arr count M B Site N eq_refl Pool In Leaf Nz Buf0 Args Data Range Desc Room Row)as(r&_&_&Off).
contradiction.
- destruct Live as[Z|In];[exfalso;apply Continue;left;exact Z|].
assert(Nz:node<>n2w 0)by tauto.
assert(Kind:kinds node=extension_block \/kinds node=branch_block).
{ destruct Data as(_&_&Edges);specialize(Edges node In);destruct(kinds node);tauto. }
exact(Ylof false start h(n2w 0)arr count M B(N.le_0_l _) (framed_tracked_typed_extension_rows_closed false start h(n2w 0)arr count M B)entry hp live kinds(n2w 0) (n2w 0)node key len(n2w 0)ptr size eq_refl eq_refl N Pool I(or_introl(conj eq_refl(conj In(conj Nz Kind))))Buf Args(N.le_0_l _)Data Range Desc Room Hi).
Qed.
End QdyZ.
Module Qdya.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import finite_map alist.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe3 QU QaA QbY QT QN QdW QhL QbQ QsF QdIn.
Import IRBackCapDecoderItems Qab QdIq.
Import Q87 Qrj QdrQ QaX QBL QZd QJ QdIu QdIt.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Definition Yloh f:N:=match YaN Yaux f with Some n=>n|None=>0 end.
Definition clear_fee:N:=Eval vm_compute in YkQD[ValWord(n2w 0);ValWord(n2w 176)].
Print clear_fee.
Definition Yloi:N:=Eval vm_compute in Yloh(strlit "node_new_leaf").
Print Yloi.
Definition branch_fee:N:=Eval vm_compute in clear_fee+2*Yloi+1000.
Definition Yloj:N:=Eval vm_compute in Yloh(strlit "node_new_ext").
Definition Ylok:N:=Eval vm_compute in Y3J 64.
Print branch_fee.
Print Yloj.
Print Ylok.
Definition leaf_fee:N:=Eval vm_compute in Ylok+YkOg+branch_fee+Yloj+1000.
Print leaf_fee.
Lemma Ylol F f n:YaN Yaux f=Some n ->@spec_ok F f(Yfq n).
Proof.
intros L ps body sh D;refine(YuY F _ _ _ _ _ D _ _ _ _ D);exact(@Yauy F _ _ _ _ _ D L).
Qed.
Section LeafPrice.
Context(F:Type).
Definition Ylom(n:N) (size:list(panSem.v 64) ->option(word 64)):spec:=fun vs w kx kr=>match size vs with|Some c=>w2n c<=64/\(forall k,k<=n ->kx k) /\forall v w' k,k<=n ->kr v w' k|None=>False end.
Definition third(vs:list(panSem.v 64)):option(word 64):=match vs with[_;_;panSem.Val(Word c)]=>Some c|_=>None end.
Definition fourth(vs:list(panSem.v 64)):option(word 64):=match vs with[_;_;_;panSem.Val(Word c)]=>Some c|_=>None end.
Lemma Ylon:@spec_ok F(strlit "memeq") (Ylom Ylok third).
Proof.
intros ps body sh D s w vs kx kr M W L Sh H.
destruct vs as[|a[|b[|[[n]|?|? ?] [|? ?]]]];try contradiction;destruct H as(Le&Hx&Hr).
assert(B:Y3J(w2n n)<=Ylok)by(change Ylok with(Y3J 64);unfold Y3J,YhvW in*;lia).
refine(Yhvc F ps body sh D s w _ kx kr M W L Sh(conj _ _)).
- intros k K;apply Hx;exact(N.le_trans _ _ _ K B).
- intros v w' k K _;apply Hr;exact(N.le_trans _ _ _ K B).
Qed.
Definition Yloo:specs:=[(strlit "alloc",Yfq 100);(strlit "memzero",guarded fits YkQD(fun _ _=>True))].
Definition Ylop:N:=Eval vm_compute in clear_fee+300.
Lemma Yloq v:YkQD[v;panSem.Val(Word(n2w 176))]=clear_fee.
Proof. vm_compute;reflexivity. Qed.
Lemma Ylor v:fits[v;panSem.Val(Word(n2w 176))].
Proof. vm_compute;reflexivity. Qed.
Lemma Ylos:@spec_ok F(strlit "node_new_branch") (Yfq Ylop).
Proof.
assert(D:FLOOKUP Yi(strlit "node_new_branch")=Some([],(Yh guestFn_node_new_branch,One)))by(vm_compute;reflexivity).
refine(body_ok F Yloo 40 _ _ _ _ _ _ D eq_refl _).
{ apply specs_cons;[exact(QoU.YPY F)|apply specs_cons;[exact(YkQE F)|apply specs_nil]]. }
intros vs w kx kr Sh[Hx Hr];destruct vs as[|? ?];[|discriminate Sh].
unfold guestFn_node_new_branch,Yloo,Yfq,guarded,priced;open_step;walk.
all:rewrite ?Yloq in*;unfold after in*;unfold Ylop,clear_fee in*.
all:first[apply Ylor|apply Hx;lia|apply Hr;[lia|exact I]].
Qed.
Definition Ylot:specs:=[(strlit "node_new_branch",Yfq Ylop);(strlit "node_new_leaf",Yfq Yloi)].
Lemma Ylou:@spec_ok F(strlit "_create_branch_from_two_leaves") (Yfq branch_fee).
Proof.
assert(D:exists ps,FLOOKUP Yi(strlit "_create_branch_from_two_leaves")=Some(ps,(Yh guestFn__create_branch_from_two_leaves,One)) /\ps=List.map(fun k=>(strlit k,One))["k1";"l1";"v1";"vl1";"k2";"l2";"v2";"vl2"])by(eexists;split;vm_compute;reflexivity).
destruct D as(ps&D&Eq);subst ps.
refine(body_ok F Ylot 40 _ _ _ _ _ _ D eq_refl _).
{ apply specs_cons;[exact Ylos|apply specs_cons;[|apply specs_nil]].
apply Ylol;vm_compute;reflexivity. }
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[a1]|?|? ?] [|[[a2]|?|? ?] [|[[a3]|?|? ?] [|[[a4]|?|? ?] [|[[a5]|?|? ?] [|[[a6]|?|? ?] [|[[a7]|?|? ?] [|[[a8]|?|? ?] [|? ?]]]]]]]]];try discriminate Sh.
unfold guestFn__create_branch_from_two_leaves,Ylot,Yfq,priced;open_step;walk.
all:unfold after in*;unfold branch_fee,Ylop,Yloi in*.
all:first[apply Hx;lia|apply Hr;[lia|exact I]].
Qed.
Lemma Ylov:FLOOKUP Yi(strlit "common_prefix_length")=Some([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(Yh guestFn_common_prefix_length,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ylow:@spec_ok F(strlit "common_prefix_length") (Ylom YkOg fourth).
Proof.
intros ps body sh D s w vs kx kr M W L Sh H r t k E Nt K;rewrite Ylov in D;injection D as<- <- <-.
destruct vs as[|a[|[[al]|?|? ?] [|b[|[[bl]|?|? ?] [|? ?]]]]];try contradiction;try discriminate Sh;destruct H as(Le&Hx&Hr).
assert(Al:Ya s(strlit "al")al/\Ya s(strlit "bl")bl)by(split;unfold Ya;rewrite L;cbn[list.ZIP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(YkOf 64 s al bl M(proj1 Al) (proj2 Al)Le r t k E Nt K)as B;change(YkOe 64)with YkOg in B.
destruct r as[[]|];try exact(Hx k B);eexists;split;[apply YEC|exact(Hr _ _ k B)].
Qed.
Definition leaf_table:specs:=[(strlit "memeq",Ylom Ylok third);(strlit "common_prefix_length",Ylom YkOg fourth); (strlit "_create_branch_from_two_leaves",Yfq branch_fee);(strlit "node_new_ext",Yfq Yloj)].
Lemma Ylox:@specs_ok F leaf_table.
Proof.
apply specs_cons;[exact Ylon|apply specs_cons;[exact Ylow|apply specs_cons;[|apply specs_cons;[|apply specs_nil]]]].
- exact Ylou.
- apply Ylol;vm_compute;reflexivity.
Qed.
Definition Yloy:spec:=fun vs w kx kr=>match vs with[_;_;panSem.Val(Word n);_;_]=>w2n n<=64/\(forall k,k<=leaf_fee ->kx k) /\forall v w' k,k<=leaf_fee ->kr v w' k|_=>False end.
Lemma Yloz:@spec_ok F(strlit "_insert_into_leaf")Yloy.
Proof.
refine(body_ok F leaf_table 40 _ _ _ _ _ Ylox Ya6S eq_refl _).
intros vs w kx kr Sh H.
destruct vs as[|[[a]|?|? ?] [|[[b]|?|? ?] [|[[n]|?|? ?] [|[[d]|?|? ?] [|[[e]|?|? ?] [|? ?]]]]]];try discriminate Sh;try contradiction;destruct H as(Le&Hx&Hr).
let e:=eval vm_compute in YkOV in change YkOV with e.
unfold leaf_body,guestFn__insert_into_leaf,leaf_table,Ylom,Yfq,priced,third,fourth;open_step.
walk.
all:cbn[third fourth];unfold after in*.
all:unfold leaf_fee,Ylok,YkOg,branch_fee,Yloj in*.
all:try solve[apply Hx;lia].
all:try solve[apply Hr;lia].
all:try exact Le.
all:match goal with G:(if word_cmp asm.Equal ?x ?y then _ else _)<>_|- w2n ?x<=64=>apply Yt2 in G;cbn[word_cmp]in G;apply bool_decide_spec in G;rewrite G;exact Le end.
Qed.
End LeafPrice.
End Qdya.
Module Qdyb.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import finite_map alist.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe3 QaA QbY QT QN QQ QdW QhL QsF QdIn.
Import IRBackCapDecoderItems Qab QdIq.
Import Q87 Qrj QdrQ QKn QaX Qaf QBL QJ QG QdIt Qdya.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Section LeafReach.
Context(F:Type).
Theorem Ylp0(start:state 64 F):mapped start ->base_addr start=n2w 2701131776 ->Yb0 QG.entry_call start leaf_body leaf_fee.
Proof.
intros M B s r t k At Ms E Nt W.
destruct(YcEP _ _ _ leaf_body start s leaf_single_call eq_refl(proj1 M)At)as(u&args&ls&rt&Site& (_&A) & (vs&Args&Look&Tick) & ->).
destruct(YeO _ _ _ _ _ _ leaf_call_route(proj1 M)Site)as(row&Row&Path).
rest_by Path(YkOJ start row M B Row)along_rest.
change(leaf_args=args)in A;subst args.
change(OPT_MMAP(eval u)[Var Local(strlit "node");Op asm.Add[Var Local(strlit "key");Var Local(strlit "level")];YkOW;Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs)in Args.
cbn[OPT_MMAP]in Args.
destruct(eval u(Var Local(strlit "node")))as[a|];[|discriminate Args].
destruct(eval u(Op asm.Add _))as[b|];[|discriminate Args].
destruct(eval u YkOW)as[c|]eqn:Rest;[|discriminate Args].
destruct(eval u(Var Local(strlit "vptr")))as[d|];[|discriminate Args].
destruct(eval u(Var Local(strlit "vlen")))as[e|];[|discriminate Args].
injection Args as<-;destruct(YkOX u c along_rest Rest)as(w& -> &Len).
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ Site),Ya6S in Look;destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <-|discriminate Look].
apply andb_true_iff in Sh as(_&Sh);apply bool_decide_spec in Sh.
lazymatch type of E with evaluate(_,?en)=_=>set(y:=en)in*end.
assert(Shapes:List.map snd YkOV=List.map shape_of[a;b;ValWord w;d;e]).
{ let e:=eval vm_compute in YkOV in change YkOV with e in Sh|- *.
repeat match goal with H:LIST_REL _(_::_) (_::_) |- _=>inversion H;subst;clear H end.
cbn[List.map snd];cbn in*;congruence. }
assert(In:Yloy[a;b;ValWord w;d;e] {|wm:=memory y;wg:=FLOOKUP(globals y)|} (fun j=>j<=leaf_fee) (fun _ _ j=>j<=leaf_fee)).
{ cbn[map List.map]in Shapes;unfold Yloy;split;[exact Len|split;[intros j J;exact J|intros v z j J;exact J]]. }
pose proof(Yloz F _ _ _ Ya6S y _[a;b;ValWord w;d;e]_ _ Ms(YEC _ y)eq_refl Shapes In r t k E Nt W)as Run.
destruct r as[[]|];try exact Run;destruct Run as(z&_&Run);exact Run.
Qed.
End LeafReach.
End Qdyb.
Module Qdyc.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import finite_map alist.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe3 QaA QbY Qap QT QN QQ Qbu QdW QhL QbQ Qbe QsF QdIn.
Import IRBackCapDecoderItems Qab QdIq.
Import Q87 Qrj QdrQ QBL QJ QG QmA QdIt QdIv Qdya Qdyb Qq6 QQ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Theorem Ylp1 {F}:@Yb9 F YF(Yh guestFn_node_new_branch)Ylop.
Proof.
refine(YqD F Yloo 40 _[]_ _ _).
{ apply specs_cons;[exact(QoU.YPY F)|apply specs_cons;[exact(YkQE F)|apply specs_nil]]. }
intros vs w L;destruct vs as[|? ?];[|discriminate L].
unfold guestFn_node_new_branch,Yloo,Yfq,guarded,priced;open_step;walk.
all:rewrite ?Yloq in*;unfold after in*;unfold Ylop,clear_fee in*.
all:first[apply Ylor|lia].
Qed.
Definition Ylp2:=YkOo|+ (strlit "node_new_branch",Ylop).
Definition Ylp3:=YaN Ylp2.
Definition split_body:prog 64:=Yh guestFn__split_extension.
Definition Ylp4:N:=Eval vm_compute in match normal_quote_using(fun _ _=>None)Ylp3 split_body with Some n=>n|None=>0 end.
Print Ylp4.
Lemma split_checked:normal_quote_using(fun _ _=>None)Ylp3 split_body=Some Ylp4.
Proof. vm_compute;reflexivity. Qed.
Lemma Ylp5:exists ps,FLOOKUP Yi(strlit "node_new_branch")=Some(ps,(Yh guestFn_node_new_branch,One)).
Proof. eexists;vm_compute;reflexivity. Qed.
Lemma Ylp6:exists ps,FLOOKUP Yi(strlit "_split_extension")=Some(ps,(split_body,One)).
Proof. eexists;vm_compute;reflexivity. Qed.
Definition Ylp7:=Ylp2|+ (strlit "_split_extension",Ylp4) |+ (strlit "_insert_into_leaf",leaf_fee).
Definition Ylp8:=YaN Ylp7.
Definition Ylp9:=normal_quote_using(fun _ _=>None)Ylp8.
Definition last_row:=Eval vm_compute in match Ylp9 Ydw with Some n=>n|None=>0 end.
Print last_row.
Lemma last_row_checked:Ylp9 Ydw=Some last_row.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YkOo YaN.
Section Row.
Context {F:Type} (start:state 64 F).
Let root:=QG.entry_call.
Hypothesis M0:mapped start.
Hypothesis B0:base_addr start=n2w 2701131776.
Theorem YlpA:Yik root start Ylp3.
Proof.
unfold Ylp3,Ylp2;destruct Ylp5 as(ps&D).
exact(Y38 root start _ _ _ _ _ _(YkOs start M0 B0)D(YdP root start _ _ Ylp1)).
Qed.
Lemma YlpB p:reached_loops root start(fun _ _=>None)p.
Proof.
revert p;fix IH 1;intro p;destruct p;cbn[reached_loops];try exact I;try solve[apply IH|split;apply IH|intros ? Bad;discriminate Bad].
destruct o as[[dst[[tag[var h]]|]]|];try exact I;apply IH.
Qed.
Theorem YkUg:Yb0 root start split_body Ylp4.
Proof. exact(YVI root start(fun _ _=>None)Ylp3 YlpA split_body Ylp4(YlpB _)split_checked). Qed.
Theorem YlpC:Yik root start Ylp8.
Proof.
unfold Ylp8,Ylp7;destruct Ylp6 as(ps&D).
refine(Y38 root start _ _ _ _ _ _(Y38 root start _ _ _ _ _ _ YlpA D YkUg)Ya6S _).
exact(Ylp0 F start M0 B0).
Qed.
Theorem last_row_price:Yb0 root start Ydw last_row.
Proof. exact(YVI root start(fun _ _=>None)Ylp8 YlpC Ydw last_row(YlpB _)last_row_checked). Qed.
End Row.
End Qdyc.
Module Qdyd.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QmA Qnz QaN QJ QcZ QU Qnt Qiz QN.
Import Ast.
Import QT Qa3D.
Import list.
Import Qgn QaR QQ Qap QaA.
Import finite_map.
Import QN QT QmA Qiz Qnz Qa6P QcZ QU Qb5 QPl QQ QJ Qap Qgn Qnt Q0y QaFj QaFm QaFn Qab QaA QaR.
Import FunctionalExtensionality.
Import QaK8 QaFu QaK5 QaK9 Qa7m QG Qbu QdK7 QdIv QdIt QaQz Qh9 QbY QaA.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Ydw.
  Import QdyW QdyU Qdyc.
Definition capped_loop:=4+(4+last_row)+(64+1)*(triple_limit+four_limit+3)*(4+268)+64*next_row.
Section Insertion.
Context {F:Type} (start:state 64 F).
Let root:=QG.entry_call.
Hypothesis M0:mapped start.
Hypothesis B0:base_addr start=n2w 2701131776.
Lemma running_guard(s u:state 64 F):Y2f s u ->exists w,eval u Yev=Some(ValWord w) /\w<>n2w 0.
Proof.
intros(_&G);exists(n2w 1);unfold Ya in G;cbn[Yev Yv8 eval];rewrite G;split;[reflexivity|].
intro E;apply(f_equal w2n)in E;vm_compute in E;discriminate E.
Qed.
Definition heap_walk(s:state 64 F) :=exists I:state 64 F ->Prop,I s/\ (forall u,I u ->Ylod(YcCK u "node")) /\ forall u v,I u ->reached root start(While Yev Ydw)u ->Ya u(strlit "go") (n2w 1) ->0<clock u ->evaluate(Ydw,dec_clock u)=(None,v) ->Ya v(strlit "go") (n2w 1) ->I v.
Definition init(s:state 64 F):=set_var(strlit "go")(ValWord(n2w 1)) (set_var(strlit "slot")(ValWord(n2w 0))(set_var(strlit "result")(ValWord(n2w 0))s)).
Theorem capped_loop_work s:heap_walk s ->reached root start(While Yev Ydw)s ->mapped s ->Y2f s s ->Qb5.Ybr s(While Yev Ydw)capped_loop.
Proof.
intros(I&Seed&Under&Next)At M Run r t k E NT W.
set(extra:=fun u=>I u/\reached root start(While Yev Ydw)u/\mapped u).
assert(Row:forall u,walking s extra u ->0<clock u ->reached root start Ydw(dec_clock u) /\mapped(dec_clock u)).
{ intros u(R&_&A&Mu)Pos;destruct(running_guard s u R)as(w&G&Nz);split;[|exact Mu].
exact(reached_child _ _ _ _ _ _ A(while_body_run Yev Ydw u w G Nz ltac:(lia))). }
refine(QdyW.priced_descent s extra 64 last_row next_row _ _ _ _ s r t k _ _ E NT W).
- intros u(_&Inv&_);exact(Under u Inv).
- intros a u(R&Inv&A&Ma)Pos Rn U;split;[exact(Next a u Inv A(proj2 R)Pos Rn(proj2 U))|].
destruct(running_guard s a R)as(w&G&Nz);split.
+exact(reached_child _ _ _ _ _ _ A(while_next_run Yev Ydw a w None u G Nz ltac:(lia)Rn(or_introl eq_refl))).
+exact(YI _ _ _ _ Rn(Ma:mapped(dec_clock a))).
- intros a res u j A Pos Rn Ok J;destruct(Row a A Pos)as(Ra&Ma);exact(last_row_price start M0 B0 _ _ _ _ Ra Ma Rn Ok J).
- intros a u j A Pos Rn(U&_)J;destruct(Row a A Pos)as(Ra&Ma);refine(next_row_price start M0 B0 _ Ra Ma u j Rn _ J).
intro Off;destruct U as(_&G);unfold inactive,Ya,go_key in*;rewrite G in Off;injection Off as Off;vm_compute in Off;discriminate Off.
- split;[exact Run|split;[exact Seed|split;[exact At|exact M]]].
- destruct(YcZo start s M0 B0 At)as[Off|Rest].
+exfalso;destruct Run as(_&G);unfold inactive,Ya in*;rewrite G in Off;injection Off as Off;vm_compute in Off;discriminate Off.
+destruct(YkOG start s(proj1 M0)At)as(len&L&Small).
unfold YNv at 1 in Rest;unfold Yu0 in Rest;unfold Ya in L;rewrite L in Rest;cbn[ValWord]in Rest;lia.
Qed.
Lemma declared_step key sh e q s n:reached root start(Dec key sh e q)s -> (forall v,eval s e=Some v ->reached root start q(set_var key v s) ->Qb5.Ybr(set_var key v s)q n) ->Qb5.Ybr s(Dec key sh e q)((1+operand_steps e)+n).
Proof.
intros R Step;apply YaPd;intros v V Sh;apply(Step v V);refine(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ V _));symmetry;exact Sh.
Qed.
Theorem broken_loop_work s:reached root start(While Yev Ydw)s ->mapped s ->(~exists n,Ya s(strlit "node")n) ->Qb5.Ybr s(While Yev Ydw) (8+last_row).
Proof.
intros At M Bad r t k E NT W.
assert(B:k<=YF(While Yev Ydw)+(YF(While Yev Ydw)+last_row)*1).
{ eapply(YnU YF Yev Ydw(fun st j=>st=s/\j=1)last_row);[|split;reflexivity|exact E|exact NT|exact W].
intros st j x res u[-> ->]G NZ Pos Rn Ok;split.
- intros h H;refine(last_row_price start M0 B0(dec_clock s)_ _ _ _(M:mapped(dec_clock s))Rn Ok H).
exact(reached_child _ _ _ _ _ _ At(while_body_run Yev Ydw s x G NZ ltac:(lia))).
- destruct res as[o|];[destruct o|];try reflexivity;exfalso;first[exact(YbvH _ _ Rn)|exact(Bad(YcC9(dec_clock s)u Rn))]. }
change(YF(While Yev Ydw))with 4 in B;lia.
Qed.
Definition capped_insertion:=3*2+(1+capped_loop+(1+1)).
Lemma insertion_shape:Yh guestFn__mpt_insert_node=Dec(strlit "result")One(panLang.Const(n2w 0)) (Dec(strlit "slot")One(panLang.Const(n2w 0)) (Dec(strlit "go")One(panLang.Const(n2w 1)) (Seq(While Yev Ydw) (panLang.Return(Var Local(strlit "result")))))).
Proof. reflexivity. Qed.
Theorem capped_insert_budget s:heap_walk(init s) ->reached root start(Yh guestFn__mpt_insert_node)s ->mapped s ->Qb5.Ybr s(Yh guestFn__mpt_insert_node)capped_insertion.
Proof.
intros Seed At M.
destruct(YbGU start s(proj1 M0)At)as(len&K&Level&Bound).
rewrite insertion_shape in At|-*.
change capped_insertion with((1+1)+((1+1)+((1+1)+(1+capped_loop+(1+1))))).
apply(declared_step _ _ _ _ s _ At);intros x X R1;injection X as<-.
apply(declared_step _ _ _ _ _ _ R1);intros y Y R2;injection Y as<-.
apply(declared_step _ _ _ _ _ _ R2);intros z Z R3;injection Z as<-.
lazymatch type of R3 with reached _ _ _ ?st=>set(entry:=st)in*end.
assert(Loop:reached root start(While Yev Ydw)entry)by exact(reached_child _ _ _ _ _ _ R3(seq_left_run _ _ _)).
intros r t k E NT W;refine(YaIX(While Yev Ydw) (Var Local(strlit "result"))entry t r k capped_loop _ E NT W).
destruct(classical_dec(exists node,Ya s(strlit "node")node))as[[node Node]|Bad].
- refine(capped_loop_work entry Seed Loop M _).
assert(Scalars:YbuW YbuV entry).
{ intros key In;cbn[YbuV List.map List.In]in In;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;first[exists node;exact Node|exists(n2w 0);exact Level|eexists;reflexivity]. }
assert(Link:YbuA entry).
{ left;exists(n2w 0),node;unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[exact Node|congruence]]. }
split;[exact(conj M(conj Link(conj Scalars(fun k _=>eq_refl))))|unfold Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
- intros o u h Eo No Ho;refine(N.le_trans _ _ _(broken_loop_work entry Loop M _ o u h Eo No Ho)_);[|unfold capped_loop;lia].
intros(n&N);apply Bad;exists n;unfold Ya in*;unfold entry in N;cbn[set_var set_locals locals]in N;rewrite !FLOOKUP_UPDATE in N;exact N.
Qed.
End Insertion.
Definition insertion_literal:=Eval vm_compute in capped_insertion.
Eval vm_compute in(insertion_literal,N.log2 insertion_literal).
Print insertion_literal.
End Qdyd.
Module Qdye.
Import QaOG QaTo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qas Qf1.
Import QaX QAd Qap QbJ QyZ QRu Qf1 QaMR QdP Qf8 QaUM QaTc QbY QaL0 QaLs.
Local Opaque guestAst Yi evaluate.
Import Qac QdyZ Qdyd Qas QaA Qap.
Theorem insert_return_price `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h node vp vl arr count k:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yso s ->Ya s(strlit "m")h ->Ya s(strlit "root")node ->YKC s h ->memory s h=Word node ->Y7 s ->typed_root_handle s h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vl ->YmE h vp vl ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Yso,s)=(None,t) ->source_work YF Yso s=Some k ->k<=YF Yso+capped_insertion.
Proof.
intros M B At H Old Own Cell Arena Typed P0 L0 Range Descs Room E W.
destruct(Yqi _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
let p:=eval hnf in Yso in change(source_work YF p s=Some k)in W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
rewrite Args,Look,(proj2(N.eqb_neq _ _)(YAW _ _ _ _ _ E)),Run in W.
destruct(YaD YF pc(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YAW;exact E]]]. }
assert(D:FLOOKUP Yi(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn__mpt_insert_node,One)))by(vm_compute;reflexivity).
destruct(buffered_typed_root s h node Own Typed Cell)as(key&len&hp&live&kinds&Pair&Pool& (Data&Live) &Buf).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;rewrite Old,Pair in Args.
rewrite P0,L0 in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Keys:YkA entry key len(n2w 0)vp vl)by(unfold entry,YkA,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
assert(Hi:w2n hp<=2952790016).
{ destruct Arena as(hp' &fp&sp& (Hp&_) &_&Hi&_);pose proof Pool as(_&_&_&H0&_);rewrite H0 in Hp;injection Hp as<-;exact Hi. }
pose proof(Ylog start entry h hp live kinds node key len vp vl arr count M B N Pool Live Buf Keys Data Range Descs Room Hi)as Walk.
pose proof(capped_insert_budget start M B entry Walk Visit(path_mapped _ _ _ _ M Visit)_ _ _ Run ltac:(discriminate)J)as Cost.
change(Some(YF Yso+(j+0))=Some k)in W;rewrite N.add_0_r in W;assert(Eq:YF Yso+j=k)by congruence;rewrite<-Eq;exact(N.add_le_mono _ _ _ _(N.le_refl _)Cost).
Qed.
End Qdye.
Module Qdyf.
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
Import QN QU Qtu QaTo Qan QaL0 QaLs QZe Qf8 QaN QQ QJ QyZ QG QaTc Qgn.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qdye Qdyd Qas QbY QaA Qap.
Definition arm_fee:=YF YwN+(YF Yso+capped_insertion).
Theorem arm_return_price `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h arr n old ptr len k:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YwN s ->Ya s(strlit "m")h ->Ya s(strlit "root")old ->memory s h=Word old ->YKC s h ->typed_root_handle s h ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->YmE h ptr len ->len<>n2w 0 ->Yg5 s arr h n ->w2n arr+16*n<=w2n h ->Y7 s ->evaluate(YwN,s)=(None,t) ->source_work YF YwN s=Some k ->k<=arm_fee.
Proof.
intros M B At H R Cell Paths Typed P L Range Nonzero V Room Arena Run W.
assert(Pos:(n2w 0<+len)%w=true).
{ apply WORD_LO;change(0<w2n len);destruct(N.eq_dec(w2n len)0)as[Eq|Ne];[exfalso;apply Nonzero;rewrite<-(n2w_w2n len),Eq;reflexivity|lia]. }
assert(Ptr:ptr<>n2w 0).
{ intro Eq;subst ptr;destruct(proj2 Range Pos)as(_&Lo&_);change(w2n YG<=0)in Lo;vm_compute in Lo;lia. }
let g:=eval hnf in YwN in lazymatch g with If ?guard _ _=>change(evaluate(If guard YyD Yso,s)=(None,t))in Run;assert(G:eval s guard=Some(ValWord(n2w 0)))end.
{ cbn[eval extra.OPT_MMAP asm.word_cmp];rewrite P,L;cbn[ValWord];assert(X:bool_decide(ptr=n2w 0)=false)by(destruct(bool_decide(ptr=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]);assert(Y:bool_decide(len=n2w 0)=false)by(destruct(bool_decide(len=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]);rewrite X,Y;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ G))as Visit;rewrite(Ym2 _ _ _ _ G)in Run.
rewrite YaW in W.
let g:=eval hnf in YwN in lazymatch g with If ?guard _ _=>change(work_layer YF(source_work YF) (If guard YyD Yso)s=Some k)in W end.
cbn[work_layer]in W;rewrite G in W;rewrite<-?YaW in W.
destruct(YaD YF Yso s)as[j J].
pose proof(insert_return_price start s t h old ptr len arr n j M B Visit H R Paths Cell Arena Typed P L Range V Room Run J)as Cost.
change(YiW(YF YwN) (source_work YF Yso s)=Some k)in W;rewrite J in W;change(Some(YF YwN+j)=Some k)in W.
assert(Eq:YF YwN+j=k)by congruence;rewrite<-Eq;exact(N.add_le_mono _ _ _ _(N.le_refl _)Cost).
Qed.
End Qdyf.
Module Qdyg.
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
Import QN QaD QU Qtu QaTo QaLs QZe Qf8 QaTd QbE QaN QQ QaUi Qaf Quf QJ Qa1 QyZ QaTv QaTw QHd QD9 QG QaTc.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qdyd Qas QbY QaA Qap Qdyf.
Definition setter_internal_bound `{pair_check:DescriptorPairCheck} {F}(start:state 64 F):=forall s t h arr n ptr len ret,reached QG.entry_call start setter_body s ->Ya s(strlit "m")h ->typed_root_handle s h ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->(YmE h ptr len/\len<>n2w 0) ->Yg5 s arr h n ->w2n arr+16*n<=w2n h -> (exists out key,FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n arr) ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->exists en old before,child_run setter_body s YPN en/\ eval en YcFU=Some(ValWord old) /\ let row:=set_var(strlit "root")(ValWord old)en in evaluate(YwN,row)=(None,before) /\ forall j,source_work YF YwN row=Some j ->j<=arm_fee.
Theorem setter_internal_price `{pair_check:DescriptorPairCheck} {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->(forall st,reached QG.entry_call start YwN st ->Y7 st) ->setter_internal_bound start.
Proof.
intros M B Arena s t h arr n ptr len ret At H Typed Ptr Len(Valid&Nz)V Size(out&dst&O&D&OL&DL)E.
pose proof(structural_typed_handle s h Typed)as Own.
destruct(YcI0 _ _ _ _ _ _ _ _ E)as(en&last&Edge&Tail& ->).
pose proof(YcJs start s en h M B At H Own Edge)as(Hm&Data).
pose proof(Ycfs start s setter_body M B eq_refl At out O)as Sponge.
assert(WS:YgG out<=w2n arr)by(unfold YgG;apply N.max_lub;lia).
destruct(tracked_setter_binding_fields start s en h arr n out M B At H Typed V O WS Size Edge)as(Fields&Ven).
assert(Args:Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")len).
{ destruct(YlU _ _ _ _ _ _ _ _ _ _ setter_binding_path(YJ _ _(proj1 M)_ _ At)Edge)as(pc&ls&rt&val&z&_&_& ->).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
pose proof(reached_child _ _ _ _ _ _ At Edge)as RootSite.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&end_&Read&Rest& ->).
destruct(YC4 _ _ _ _ _ _ _ _ _ RootSite Tail)as(v2&z&Read2&_&Parent&_).
rewrite Read in Read2;injection Read2 as<-.
destruct(YcFV en v Read)as(handle&old&Handle&Cell& ->).
unfold Ya in Handle;rewrite Hm in Handle;injection Handle as<-.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>destruct(YaE p q st end_ ret eq_refl Rest)as(before&Step&Store)end.
pose proof(reached_child _ _ _ _ _ _ Parent(seq_left_run _ _ _))as Site.
assert(Data':YKC(set_var(strlit "root")(ValWord old)en)h).
{ destruct Data as(hpv&o0&d0&root&sec&live&kinds&key&sz&Graph&Pair&More).
exists hpv,o0,d0,root,sec,live,kinds,key,sz;split;[exact Graph|split;[|exact More]].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pair. }
assert(HH:Ya(set_var(strlit "root")(ValWord old)en)(strlit "m")h)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hm).
assert(RR:Ya(set_var(strlit "root")(ValWord old)en)(strlit "root")old)by reflexivity.
destruct Args as(PtrE&LenE).
set(row:=set_var(strlit "root")(ValWord old)en)in*.
assert(Args':Ya row(strlit "vptr")ptr/\Ya row(strlit "vlen")len)by(unfold row,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
exists en,old,before;split;[exact Edge|split;[exact Read|split;[exact Step|]]].
intros j J;exact(arm_return_price start row before h arr n old ptr len j M B Site HH RR Cell Data' (join_indexed_root_fields row h(YcJr row h Data')Fields) (proj1 Args') (proj2 Args')Valid Nz Ven Size(Arena row Site)Step J).
Qed.
End Qdyg.
Module Qdyh.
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
Import QN QU Qtu QaTo QZe Qf8 QbE QaN QQ Qaf Quf QJ QyZ QHd QG QaTc.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qdyd QbY QaA Qap Qdyf Qak QbP QT Qdyg QWU Qac.
Definition nibble_body:=Yh guestFn_mpt_nibble_key.
Definition setter_fee(a:N):=YF setter_body+(a+(YF YPN+(1+(arm_fee+32)))).
Lemma root_work {F}(en before:state 64 F)old k:eval en YcFU=Some(ValWord old) ->let row:=set_var(strlit "root")(ValWord old)en in evaluate(YwN,row)=(None,before) -> (forall j,source_work YF YwN row=Some j ->j<=arm_fee) ->source_work YF YPN en=Some k ->k<=YF YPN+(1+(arm_fee+32)).
Proof.
intros Read row Step Price W.
change(source_work YF(Dec(strlit "root")One YcFU(Seq YwN YcHw))en=Some k)in W.
rewrite YaW in W;cbn[work_layer]in W;rewrite Read in W.
lazymatch type of W with context[bool_decide ?P]=>assert(D:bool_decide P=true)by(apply bool_decide_spec;reflexivity);rewrite D in W end.
change(YiW(YF YPN)(work_layer YF(source_work YF)(Seq YwN YcHw)row)=Some k)in W.
cbn[work_layer]in W;rewrite Step in W;rewrite<-?YaW in W.
destruct(YaD YF YwN row)as[j J].
destruct(YaD YF YcHw before)as[b B].
rewrite J,B in W.
assert(Bd:b<=32).
{ let p:=eval hnf in YcHw in change(source_work YF p before=Some b)in B.
rewrite YaW in B;cbn[work_layer]in B.
lazymatch type of B with context[evaluate(?p,?st)]=>destruct(evaluate(p,st))as[[r|]u]end;cbn[work_layer YiW Yog YyJ option_map]in B;injection B as<-;vm_compute;discriminate. }
change(Some(YF YPN+(1+(j+b)))=Some k)in W.
assert(Eq:YF YPN+(1+(j+b))=k)by congruence.
rewrite<-Eq;specialize(Price j J);lia.
Qed.
Definition setter_returns_at `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)(a:N):=forall s t h arr n ptr len ret k,reached QG.entry_call start setter_body s ->Ya s(strlit "m")h ->typed_root_handle s h ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->(YmE h ptr len/\len<>n2w 0) ->Yg5 s arr h n ->w2n arr+16*n<=w2n h -> (exists out key,FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n arr) ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->source_work YF setter_body s=Some k ->k<=setter_fee a.
Lemma price_setter `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)a:mapped start ->setter_internal_bound start ->Yb0 QG.entry_call start nibble_body a ->setter_returns_at start a.
Proof.
intros M Bound Nib s t h arr n ptr len ret k At H T P L V Descs Room WS E W.
destruct(Bound s t h arr n ptr len ret At H T P L V Descs Room WS E)as(en&old&before&Edge&Read&Step&Price).
destruct(YlU _ _ _ _ _ _ _ _ _ _ setter_binding_path(YJ _ _(proj1 M)_ _ At)Edge)as(pc&ls&rt&val&z&Entry&Run& ->).
pose proof(reached_child _ _ _ _ _ _ At(bound_run _ _ _ _ _ _ _ _ _ Entry))as Visit.
destruct Entry as(vs&Args&Look&Clock).
let p:=eval hnf in setter_body in change(source_work YF p s=Some k)in W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
rewrite Args,Look,(proj2(N.eqb_neq _ _)Clock),Run in W.
assert(D:FLOOKUP Yi(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(nibble_body,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(YJ _ _(proj1 M)_ _ At)D Look)as ->.
lazymatch type of Run with evaluate(_,?u)=_=>set(y:=u)in*end.
destruct(YaD YF nibble_body y)as[j J].
pose proof(Nib y _ _ j Visit(path_mapped _ _ _ _ M Visit)Run ltac:(discriminate)J)as Cost.
rewrite J in W.
set(mid:=set_var(strlit "nk")val(set_locals(locals s)z))in*.
destruct(YaD YF YPN mid)as[b B].
pose proof(root_work mid before old b Read Step Price B)as BoundB.
destruct(_&&_)%bool in W.
- change(YiW(YF setter_body)(Yog(Some j)(source_work YF YPN mid))=Some k)in W.
rewrite B in W;change(Some(YF setter_body+(j+b))=Some k)in W.
assert(Eq:YF setter_body+(j+b)=k)by congruence;rewrite<-Eq;unfold setter_fee;lia.
- change(Some(YF setter_body+(j+0))=Some k)in W.
assert(Eq:YF setter_body+(j+0)=k)by congruence;rewrite<-Eq;unfold setter_fee;lia.
Qed.
End Qdyh.
Module Qdyi.
Import QaTo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX QbE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ Qtu QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd Qap QbJ Qtu Qw2 QaKv QaOf Qah QG Qaw QaKm.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qdk Qaz Qa6Q Qak QaOd QaKx QaZ.
Local Opaque guestAst Yi evaluate.
Import QaOs.
Import QaTp QaTr QaTd QaTc Qfh QaOo QaUi.
Local Opaque guestAst.
Import Qdyh QbY QaA.
Definition row_tail:=match Yhf with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition priced_rows {F}(start:state 64 F) (a:N):=forall row t h arr n i,reached QG.entry_call start Yhf row ->Ya row(strlit "m")h ->typed_root_handle row h ->Ya row(strlit "slice_arr")arr ->Ya row(strlit "n")(n2w n) ->Ya row(strlit "i")(n2w i) ->i<n ->n<=2^32 ->w2n arr+16*n<=w2n h ->Yod row arr h n -> (exists key,FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n key+16<=w2n arr) ->evaluate(Yhf,row)=(None,t) ->exists st done_,child_run Yhf row row_tail st/\evaluate(indexed_set_call,st)=(None,done_) /\ forall j,source_work YF indexed_set_call st=Some j ->j<=YF indexed_set_call+setter_fee a.
Theorem priced_rows_via_setter input ctxt s0 k a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in @setter_returns_at Ycfm _ start a ->priced_rows start a.
Proof.
intros D start Effect row t h arr n i Seen Hr Typed Ar Count Ix LT Bound Room Values(key&Key&Safe)Run.
pose proof(structural_typed_handle row h Typed)as Graph.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as Base.
destruct(YcHp _ _ _ _ _ _ _ Run)as(st&last&Bind&Tail& ->).
destruct(Ya1 _ _ _ _ Tail)as(done_&Step&Inc).
assert(Path:follows_route[binding_tail;seq_first]Yhf row indexed_set_call st).
{ do 2 eexists;split;[reflexivity|split;[exact Bind|]];do 2 eexists;split;[reflexivity|split;[apply seq_left_run|split;reflexivity]]. }
pose proof(YcHN _ _ _ _ _ _ _ Seen Path)as At.
destruct(YcVr start row st h(n2w i)M Base Seen Hr Ix Graph Path)as(H&Owned).
destruct(YbM _ _ _ _ _ Step Logic.I)as(vs&pc&ls&rt&v&mid&Args&Look&Call&_&EndState).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof(Yak _ _ _ _ _ _ _ _ _ C Yb1a Look)as ->.
assert(Enter:QJ.entry_call st(strlit "mpt_set")YcHj setter_body ls rt)by(exists vs;split;[exact Args|split;[exact Look|eapply Ykw;exact Step]]).
assert(Visit:reached QG.entry_call start setter_body(set_locals ls(dec_clock st)))by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
assert(ArgLocal:forall k,k<>strlit "klen" ->FLOOKUP(locals st)k=FLOOKUP(locals row)k).
{ destruct Path as(b&en& [= <-] &Bind0&b2&en2& [= <-] &Edge&_& <-);inversion Edge;subst.
destruct(YlU _ _ _ _ _ _ _ _ _ _ index_encoder_path(YJ _ _(proj1 M)_ _ Seen)Bind0)as(pc0&ls0&rt0&val&z&_&_& ->).
intros name N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Ast:Ya st(strlit "slice_arr")arr)by(unfold Ya;rewrite ArgLocal by discriminate;exact Ar).
assert(Ist:Ya st(strlit "i")(n2w i))by(unfold Ya;rewrite ArgLocal by discriminate;exact Ix).
destruct(indexed_row_descriptor_frame row st h arr key(n2w i)n(YJ _ _(proj1 M)_ _ Seen)Ix Key Safe Room Values Typed Path)as(Fst&Vst&Gl).
destruct(YcW8 start row Yhf M Base eq_refl Seen)as(out&dst&Hash&Dst&Range);rewrite Key in Dst;injection Dst as<-.
assert(Ord:exists out key,FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals st)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n arr)by(exists out,key;rewrite Gl;auto).
destruct(Ycfp st arr h n i ls rt C Ast Ist Vst LT Enter)as(ptr&len&Ptr&Len&Good).
pose proof(YcVt st h(strlit "m")_ _ _ _ ls rt C H Enter)as Hin.
exists st,done_;split;[exact Bind|split;[exact Step|]].
intros j W;let p:=eval hnf in indexed_set_call in change(source_work YF p st=Some j)in W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
rewrite Args,Look,(proj2(N.eqb_neq _ _)(Ykw _ _ _ _ Step)),Call in W.
destruct(YaD YF setter_body(set_locals ls(dec_clock st)))as[b B].
pose proof(Effect(set_locals ls(dec_clock st))mid h arr n ptr len v b Visit Hin(join_indexed_root_fields st h Owned Fst)Ptr Len Good Vst Room Ord Call B)as Cost.
change(YiW(YF indexed_set_call)(Yog(source_work YF setter_body(set_locals ls(dec_clock st)))(Some 0))=Some j)in W.
rewrite B in W;change(Some(YF indexed_set_call+(b+0))=Some j)in W;rewrite N.add_0_r in W.
assert(Eq:YF indexed_set_call+b=j)by congruence;rewrite<-Eq;exact(N.add_le_mono _ _ _ _(N.le_refl _)Cost).
Qed.
End Qdyi.
Module Qdyj.
Import QaTo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX QbE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd Qap QbJ Qw2 QD8 QaKv QG.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qak.
Local Opaque guestAst Yi evaluate.
Import QaOs.
Import QaKr.
Local Opaque guestAst.
Import Qdyh QbY QaA Qdyi Qdwx QaJE QD8 QdsR Qdwu QcZ.
Definition row_fee a:=YF Yhf+(Yc9b+(1+((YF indexed_set_call+setter_fee a)+10))).
Lemma continuing_cost {F} (start:state 64 F)a:mapped start ->base_addr start=n2w sourceBase ->priced_rows start a ->YlnW QG.entry_call start(row_fee a).
Proof.
intros M Base Prices s u v j At Map Arena(h&arr&n&H&Tree&Arr&Nn&Small&Space&Values&Order)G Nz Tick B W.
assert(Seen:reached QG.entry_call start Yhf(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;eassumption||lia]).
destruct(lower_true s(strlit "i") (Var Local(strlit "n"))v G Nz)as(i&upper&I&U&Lt).
change(Ya s(strlit "n")upper)in U;unfold Ya in U;rewrite Nn in U;injection U as<-.
change(2^32)with 4294967296 in Small.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
assert(Iw:Ya s(strlit "i")(n2w(w2n i)))by(now rewrite n2w_w2n).
destruct(YcHb start(dec_clock s)Yhf M Base eq_refl Seen)as(key&K&Kr&_).
destruct(Prices(dec_clock s)u h arr n(w2n i)Seen H Tree Arr Nn Iw Lt Small Space Values(ex_intro _ key(conj Kr(Order ltac:(lia)key K)))B)as(st&done_&Bind&Step&Pay).
destruct(YlU _ _ _ _ _ _ _ _ _ _ index_encoder_path(YJ _ _(proj1 M)_ _ Seen)Bind)as(pc&ls&rt&val&z& (vs&Args&Look&Clock) &Run& ->).
let p:=eval hnf in Yhf in change(source_work YF p(dec_clock s)=Some j)in W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
rewrite Args,Look,(proj2(N.eqb_neq _ _)Clock),Run in W.
assert(D:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(YYY,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(YJ _ _(proj1 M)_ _ Seen)D Look)as ->.
lazymatch type of Run with evaluate(_,?y)=_=>destruct(YaD YF YYY y)as[x X];pose proof(Yc9c y _ _ x Map Run ltac:(discriminate)X)as Cost end.
rewrite X in W.
lazymatch type of Step with evaluate(_,?ms)=_=>set(mid:=ms)in*end.
destruct(YaD YF indexed_set_call mid)as[b P];specialize(Pay b P).
unfold row_fee;destruct(_&&_)%bool in W.
- change(YiW(YF Yhf)(Yog(Some x)(source_work YF row_tail mid))=Some j)in W.
let p:=eval hnf in row_tail in change(YiW(YF Yhf)(Yog(Some x)(source_work YF p mid))=Some j)in W.
rewrite YaW in W;cbn[work_layer]in W.
let p:=eval hnf in indexed_set_call in change(evaluate(p,mid)=(None,done_))in Step;change(source_work YF p mid=Some b)in P.
rewrite Step in W;rewrite YaW in P;cbn[work_layer]in P;rewrite P in W.
change(Some(YF Yhf+(x+(1+(b+4))))=Some j)in W.
assert(Eq:YF Yhf+(x+(1+(b+4)))=j)by congruence;rewrite<-Eq;lia.
- change(Some(YF Yhf+(x+0))=Some j)in W.
assert(Eq:YF Yhf+(x+0)=j)by congruence;rewrite<-Eq;lia.
Qed.
End Qdyj.
Module Qdyk.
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
Import QT Qbe Qap QN QbP QbY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import list.
Import QJ Qw2 QuM QyD Qahj Qas QdsR Qdwx.
Section VariableRoom.
Let limit:N:=10485760.
Definition ridge_extra row last(g:exp 64)(body:prog 64):=Some(last+(YF(While g body)+row)*(1+limit)).
Definition ridge_work(update digest cheap:N):=(127+4*(1+limit))+(1+limit)*cheap+(340+update)+digest.
Lemma ridge_reflects update digest cheap:normal_quote_using(ridge_extra cheap(340+update))(Y2r update digest)(Yh guestFn_build_mpt_indexed)=Some(ridge_work update digest cheap).
Proof.
unfold Yh;cbn[guestFn_build_mpt_indexed body normal_quote_using].
reduce_sized_trie_calls update digest;cbn[ridge_extra YiW Yog YyJ option_map].
f_equal;repeat match goal with|-context[YF ?p]=>let n:=eval vm_compute in(YF p)in change(YF p)with n end;unfold ridge_work;nia.
Qed.
Lemma ridge_loop {F} root(start:state 64 F)b last:YlnW root start b -> (forall s,reached root start ridge s->Y7 s/\YdXg start s)->Yb0 root start Yhf last ->reached_loops root start(ridge_extra b last)(Yh guestFn_build_mpt_indexed).
Proof.
intros Cheap Lim Row;unfold Yh;cbn[guestFn_build_mpt_indexed body reached_loops];split;[|repeat split].
intros extra H;unfold ridge_extra in H;injection H as<-;rewrite N.add_assoc,(N.add_comm _ last);exact(ridge_return_budget root start b last Cheap Lim Row).
Qed.
Local Opaque Yhf Y2r ridge_extra Yamv guestFn_build_mpt_indexed.
Theorem ridge_trie_budget {F} root(start:state 64 F)update digest cheap:YlnW root start cheap -> (forall s,reached root start ridge s->Y7 s/\YdXg start s)->Yb0 root start(Yh guestFn_mpt_set)update ->Yb0 root start(Yh guestFn_mpt_root)digest ->Yb0 root start(Yh guestFn_build_mpt_indexed)(ridge_work update digest cheap).
Proof.
intros Cheap Lim U R;pose proof(Yc9d _ _ _ _ U R)as Env.
apply(YVI root start(ridge_extra cheap(340+update))(Y2r update digest)Env); [apply ridge_loop;[exact Cheap|exact Lim|];exact(YND root start _ _ Env Yhf _(YSo _) (Yc9g update digest))|exact(ridge_reflects update digest cheap)].
Qed.
End VariableRoom.
End Qdyk.
Module Qdyl.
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
Import QT Qbe Qap QN QbP QbY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import list.
Import QJ Qw2 QuM QyD Qdwv Qahj Qas QdsR.
Section VariableRoom.
Let limit:N:=10485760.
Definition ridge_extra row(g:exp 64)(body:prog 64):=Some((YF(While g body)+row)*(1+limit)).
Definition ridge_work(update digest:N):=(127+4*(1+limit))+(1+limit)*(340+update)+digest.
Lemma ridge_reflects update digest:normal_quote_using(ridge_extra(340+update))(Y2r update digest)(Yh guestFn_build_mpt_indexed)=Some(ridge_work update digest).
Proof.
unfold Yh;cbn[guestFn_build_mpt_indexed body normal_quote_using].
reduce_sized_trie_calls update digest;cbn[ridge_extra YiW Yog YyJ option_map].
f_equal;repeat match goal with|-context[YF ?p]=>let n:=eval vm_compute in(YF p)in change(YF p)with n end;unfold ridge_work;nia.
Qed.
Lemma ridge_loop {F} root(start:state 64 F)b: (forall s,reached root start ridge s->Y7 s/\YdXg start s)->Yb0 root start Yhf b ->reached_loops root start(ridge_extra b)(Yh guestFn_build_mpt_indexed).
Proof.
intros Lim Row;unfold Yh;cbn[guestFn_build_mpt_indexed body reached_loops];split;[|repeat split].
intros extra H;unfold ridge_extra in H;injection H as<-;exact(ridge_budget root start b Lim Row).
Qed.
Local Opaque Yhf Y2r ridge_extra Yamv guestFn_build_mpt_indexed.
Theorem ridge_trie_budget {F} root(start:state 64 F)update digest: (forall s,reached root start ridge s->Y7 s/\YdXg start s)->Yb0 root start(Yh guestFn_mpt_set)update ->Yb0 root start(Yh guestFn_mpt_root)digest ->Yb0 root start(Yh guestFn_build_mpt_indexed)(ridge_work update digest).
Proof.
intros Lim U R;pose proof(Yc9d _ _ _ _ U R)as Env.
apply(YVI root start(ridge_extra(340+update))(Y2r update digest)Env); [apply ridge_loop;[exact Lim|];exact(YND root start _ _ Env Yhf _(YSo _) (Yc9g update digest))|exact(ridge_reflects update digest)].
Qed.
End VariableRoom.
End Qdyl.
Module Qdym.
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
Import QT QN Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alist.
Import QJ Qf1 QmQ QbY QfV Qgr QdK8 QdKD Qfc.
Open Scope N_scope.
Import QyA.
Definition nibble_price:N:=Eval vm_compute in match YmK(over[])2(Yh guestFn_mpt_nibble_key)with Some k=>k|None=>0 end.
Print nibble_price.
Theorem nibble_budget:Yjq(Yh guestFn_mpt_nibble_key)nibble_price.
Proof. refine(Ykb4 _ _ _ Ykb3 _);vm_compute;reflexivity. Qed.
End Qdym.
Module Qdyn.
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
Import QN QT QQ QaP QJ QG QaT Qke QbX Qcj Qas QaEw QhS Qab Qai.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QZe.
Definition insert_mark(p:prog 64):=match p with If _ _(panLang.Call _ f _)=>bool_decide(f=strlit "_mpt_insert_node")|_=>false end.
Theorem YlpD {F}(start u:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock u ->reached QG.entry_call start YwN u ->Y7 u.
Proof.
intros M B U P Time Site.
refine(Yld insert_mark start u YwN lower _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End Qdyn.
Module Qdyo.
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
Import QaR Qe3 QaA QbY Qap QT QN QQ QdW QhL QsF QdIn.
Import IRBackCapDecoderItems Qab QdIq.
Import Q87 Qrj QdrQ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Section KeyPrice.
Context(F:Type).
Definition short_hash:N:=Eval vm_compute in sharp_steps 32.
Definition YlpE:spec:=fun vs w kx kr=>match vs with[_;panSem.Val(Word n);_]=>w2n n<=32/\(forall k,k<=short_hash ->kx k) /\forall v w' k,k<=short_hash ->kr v w' k|_=>False end.
Lemma YlpF:@spec_ok F(strlit "keccak256")YlpE.
Proof.
intros ps body sh D s w vs kx kr M W L Sh H.
destruct vs as[|a[|[[n]|?|? ?] [|c[|? ?]]]];try contradiction;destruct H as(Le&Hx&Hr).
assert(B:sharp_price[a;panSem.Val(Word n);c]<=short_hash).
{ change short_hash with(sharp_steps 32);unfold sharp_price,sharp_steps;apply N.add_le_mono_l,N.mul_le_mono_l,N.min_le_compat_r,N.Div0.div_le_mono,Le. }
refine(keccak_spec F ps body sh D s w _ kx kr M W L Sh(conj _ _)).
- intros k K;apply Hx;exact(N.le_trans _ _ _ K B).
- intros v w' k K _;apply Hr;exact(N.le_trans _ _ _ K B).
Qed.
Definition YlpG:specs:=[(strlit "keccak256",YlpE);(strlit "key_to_nibbles",YlEH);(strlit "alloc",Yfq 100)].
Definition key_fee:N:=Eval vm_compute in short_hash+YlEG+300.
Definition YlpH:spec:=fun vs w kx kr=>match vs with[_;_;panSem.Val(Word n)]=>w2n n<=32/\(forall k,k<=key_fee ->kx k) /\forall v w' k,k<=key_fee ->kr v w' k|_=>False end.
Lemma YlpI:FLOOKUP Yi(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(Yh guestFn_mpt_nibble_key,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma key_ok:@spec_ok F(strlit "mpt_nibble_key")YlpH.
Proof.
refine(body_ok F YlpG 40 _ _ _ _ _ _ YlpI eq_refl _).
{ apply specs_cons;[exact YlpF|apply specs_cons;[exact(nib_ok F)|apply specs_cons;[exact(QoU.YPY F)|apply specs_nil]]]. }
intros vs w kx kr Sh H.
destruct vs as[|[[a]|?|? ?] [|[[b]|?|? ?] [|[[n]|?|? ?] [|? ?]]]];try discriminate Sh;try contradiction;destruct H as(Le&Hx&Hr).
unfold guestFn_mpt_nibble_key,YlpG,YlpE,YlEH,Yfq;open_step;walk.
all:unfold after in*;try(split;[first[exact Le|vm_compute;discriminate]|]).
all:try solve[first[apply Hx|apply Hr];unfold key_fee,short_hash,YlEG in*;lia].
all:first[exact Le|vm_compute;discriminate].
Qed.
Theorem YlpJ(s t:state 64 F)r k a b n:mapped s ->locals s=FEMPTY|++list.ZIP(List.map fst[(strlit "m",One);(strlit "key",One);(strlit "klen",One)],[ValWord a;ValWord b;ValWord n]) ->w2n n<=32 ->evaluate(Yh guestFn_mpt_nibble_key,s)=(r,t) ->r<>Some TimeOut ->source_work YF(Yh guestFn_mpt_nibble_key)s=Some k ->k<=key_fee.
Proof.
intros M L Le E Nt W.
pose proof(key_ok _ _ _ YlpI s _[ValWord a;ValWord b;ValWord n](fun k=>k<=key_fee)(fun _ _ k=>k<=key_fee)M(YEC _ s)L eq_refl(conj Le(conj(fun k K=>K)(fun _ _ k K=>K)))r t k E Nt W)as R.
destruct r as[[]|];try exact R;destruct R as(? &_&R);exact R.
Qed.
End KeyPrice.
End Qdyo.
Module Qdyp.
Import QaOG QaTo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qas Qf1.
Import QaX QAd Qap QbJ QyZ QRu Qf1 QaMR QdP Qf8 QaUM QaTc QbY QaL0 QaLs.
Local Opaque guestAst Yi evaluate.
Import Qac QdyZ QdyX Qas QaA Qap.
Theorem insert_return_price `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h node vp vl arr count k:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yso s ->Ya s(strlit "m")h ->Ya s(strlit "root")node ->YKC s h ->memory s h=Word node ->Y7 s ->typed_root_handle s h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vl ->YmE h vp vl ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Yso,s)=(None,t) ->source_work YF Yso s=Some k ->k<=YF Yso+capped_insertion.
Proof.
intros M B At H Old Own Cell Arena Typed P0 L0 Range Descs Room E W.
destruct(Yqi _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
let p:=eval hnf in Yso in change(source_work YF p s=Some k)in W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
rewrite Args,Look,(proj2(N.eqb_neq _ _)(YAW _ _ _ _ _ E)),Run in W.
destruct(YaD YF pc(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YAW;exact E]]]. }
assert(D:FLOOKUP Yi(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn__mpt_insert_node,One)))by(vm_compute;reflexivity).
destruct(buffered_typed_root s h node Own Typed Cell)as(key&len&hp&live&kinds&Pair&Pool& (Data&Live) &Buf).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;rewrite Old,Pair in Args.
rewrite P0,L0 in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Keys:YkA entry key len(n2w 0)vp vl)by(unfold entry,YkA,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
assert(Hi:w2n hp<=2952790016).
{ destruct Arena as(hp' &fp&sp& (Hp&_) &_&Hi&_);pose proof Pool as(_&_&_&H0&_);rewrite H0 in Hp;injection Hp as<-;exact Hi. }
pose proof(Ylog start entry h hp live kinds node key len vp vl arr count M B N Pool Live Buf Keys Data Range Descs Room Hi)as Walk.
pose proof(capped_insert_budget start M B entry Walk Visit(path_mapped _ _ _ _ M Visit)_ _ _ Run ltac:(discriminate)J)as Cost.
change(Some(YF Yso+(j+0))=Some k)in W;rewrite N.add_0_r in W;assert(Eq:YF Yso+j=k)by congruence;rewrite<-Eq;exact(N.add_le_mono _ _ _ _(N.le_refl _)Cost).
Qed.
End Qdyp.
Module Qdyq.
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
Import QN QU Qtu QaTo Qan QaL0 QaLs QZe Qf8 QaN QQ QJ QyZ QG QaTc Qgn.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qdyp QdyX Qas QbY QaA Qap.
Definition arm_fee:=YF YwN+(YF Yso+capped_insertion).
Theorem arm_return_price `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h arr n old ptr len k:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YwN s ->Ya s(strlit "m")h ->Ya s(strlit "root")old ->memory s h=Word old ->YKC s h ->typed_root_handle s h ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->YmE h ptr len ->len<>n2w 0 ->Yg5 s arr h n ->w2n arr+16*n<=w2n h ->Y7 s ->evaluate(YwN,s)=(None,t) ->source_work YF YwN s=Some k ->k<=arm_fee.
Proof.
intros M B At H R Cell Paths Typed P L Range Nonzero V Room Arena Run W.
assert(Pos:(n2w 0<+len)%w=true).
{ apply WORD_LO;change(0<w2n len);destruct(N.eq_dec(w2n len)0)as[Eq|Ne];[exfalso;apply Nonzero;rewrite<-(n2w_w2n len),Eq;reflexivity|lia]. }
assert(Ptr:ptr<>n2w 0).
{ intro Eq;subst ptr;destruct(proj2 Range Pos)as(_&Lo&_);change(w2n YG<=0)in Lo;vm_compute in Lo;lia. }
let g:=eval hnf in YwN in lazymatch g with If ?guard _ _=>change(evaluate(If guard YyD Yso,s)=(None,t))in Run;assert(G:eval s guard=Some(ValWord(n2w 0)))end.
{ cbn[eval extra.OPT_MMAP asm.word_cmp];rewrite P,L;cbn[ValWord];assert(X:bool_decide(ptr=n2w 0)=false)by(destruct(bool_decide(ptr=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]);assert(Y:bool_decide(len=n2w 0)=false)by(destruct(bool_decide(len=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]);rewrite X,Y;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ G))as Visit;rewrite(Ym2 _ _ _ _ G)in Run.
rewrite YaW in W.
let g:=eval hnf in YwN in lazymatch g with If ?guard _ _=>change(work_layer YF(source_work YF) (If guard YyD Yso)s=Some k)in W end.
cbn[work_layer]in W;rewrite G in W;rewrite<-?YaW in W.
destruct(YaD YF Yso s)as[j J].
pose proof(insert_return_price start s t h old ptr len arr n j M B Visit H R Paths Cell Arena Typed P L Range V Room Run J)as Cost.
change(YiW(YF YwN) (source_work YF Yso s)=Some k)in W;rewrite J in W;change(Some(YF YwN+j)=Some k)in W.
assert(Eq:YF YwN+j=k)by congruence;rewrite<-Eq;exact(N.add_le_mono _ _ _ _(N.le_refl _)Cost).
Qed.
End Qdyq.
Module Qdyr.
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
Import QN QaD QU Qtu QaTo QaLs QZe Qf8 QaTd QbE QaN QQ QaUi Qaf Quf QJ Qa1 QyZ QaTv QaTw QHd QD9 QG QaTc.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QdyX Qas QbY QaA Qap Qdyq.
Definition setter_internal_bound `{pair_check:DescriptorPairCheck} {F}(start:state 64 F):=forall s t h arr n ptr len ret,reached QG.entry_call start setter_body s ->Ya s(strlit "m")h ->typed_root_handle s h ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->(YmE h ptr len/\len<>n2w 0) ->Yg5 s arr h n ->w2n arr+16*n<=w2n h -> (exists out key,FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n arr) ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->exists en old before,child_run setter_body s YPN en/\ eval en YcFU=Some(ValWord old) /\ let row:=set_var(strlit "root")(ValWord old)en in evaluate(YwN,row)=(None,before) /\ forall j,source_work YF YwN row=Some j ->j<=arm_fee.
Theorem setter_internal_price `{pair_check:DescriptorPairCheck} {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->(forall st,reached QG.entry_call start YwN st ->Y7 st) ->setter_internal_bound start.
Proof.
intros M B Arena s t h arr n ptr len ret At H Typed Ptr Len(Valid&Nz)V Size(out&dst&O&D&OL&DL)E.
pose proof(structural_typed_handle s h Typed)as Own.
destruct(YcI0 _ _ _ _ _ _ _ _ E)as(en&last&Edge&Tail& ->).
pose proof(YcJs start s en h M B At H Own Edge)as(Hm&Data).
pose proof(Ycfs start s setter_body M B eq_refl At out O)as Sponge.
assert(WS:YgG out<=w2n arr)by(unfold YgG;apply N.max_lub;lia).
destruct(tracked_setter_binding_fields start s en h arr n out M B At H Typed V O WS Size Edge)as(Fields&Ven).
assert(Args:Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")len).
{ destruct(YlU _ _ _ _ _ _ _ _ _ _ setter_binding_path(YJ _ _(proj1 M)_ _ At)Edge)as(pc&ls&rt&val&z&_&_& ->).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
pose proof(reached_child _ _ _ _ _ _ At Edge)as RootSite.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&end_&Read&Rest& ->).
destruct(YC4 _ _ _ _ _ _ _ _ _ RootSite Tail)as(v2&z&Read2&_&Parent&_).
rewrite Read in Read2;injection Read2 as<-.
destruct(YcFV en v Read)as(handle&old&Handle&Cell& ->).
unfold Ya in Handle;rewrite Hm in Handle;injection Handle as<-.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>destruct(YaE p q st end_ ret eq_refl Rest)as(before&Step&Store)end.
pose proof(reached_child _ _ _ _ _ _ Parent(seq_left_run _ _ _))as Site.
assert(Data':YKC(set_var(strlit "root")(ValWord old)en)h).
{ destruct Data as(hpv&o0&d0&root&sec&live&kinds&key&sz&Graph&Pair&More).
exists hpv,o0,d0,root,sec,live,kinds,key,sz;split;[exact Graph|split;[|exact More]].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pair. }
assert(HH:Ya(set_var(strlit "root")(ValWord old)en)(strlit "m")h)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hm).
assert(RR:Ya(set_var(strlit "root")(ValWord old)en)(strlit "root")old)by reflexivity.
destruct Args as(PtrE&LenE).
set(row:=set_var(strlit "root")(ValWord old)en)in*.
assert(Args':Ya row(strlit "vptr")ptr/\Ya row(strlit "vlen")len)by(unfold row,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
exists en,old,before;split;[exact Edge|split;[exact Read|split;[exact Step|]]].
intros j J;exact(arm_return_price start row before h arr n old ptr len j M B Site HH RR Cell Data' (join_indexed_root_fields row h(YcJr row h Data')Fields) (proj1 Args') (proj2 Args')Valid Nz Ven Size(Arena row Site)Step J).
Qed.
End Qdyr.
Module Qdys.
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
Import QN QU Qtu QaTo QZe Qf8 QbE QaN QQ Qaf Quf QJ QyZ QHd QG QaTc.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QdyX QbY QaA Qap Qdyq Qak QbP QT Qdyr QWU Qac.
Definition nibble_body:=Yh guestFn_mpt_nibble_key.
Definition setter_fee(a:N):=YF setter_body+(a+(YF YPN+(1+(arm_fee+32)))).
Lemma root_work {F}(en before:state 64 F)old k:eval en YcFU=Some(ValWord old) ->let row:=set_var(strlit "root")(ValWord old)en in evaluate(YwN,row)=(None,before) -> (forall j,source_work YF YwN row=Some j ->j<=arm_fee) ->source_work YF YPN en=Some k ->k<=YF YPN+(1+(arm_fee+32)).
Proof.
intros Read row Step Price W.
change(source_work YF(Dec(strlit "root")One YcFU(Seq YwN YcHw))en=Some k)in W.
rewrite YaW in W;cbn[work_layer]in W;rewrite Read in W.
lazymatch type of W with context[bool_decide ?P]=>assert(D:bool_decide P=true)by(apply bool_decide_spec;reflexivity);rewrite D in W end.
change(YiW(YF YPN)(work_layer YF(source_work YF)(Seq YwN YcHw)row)=Some k)in W.
cbn[work_layer]in W;rewrite Step in W;rewrite<-?YaW in W.
destruct(YaD YF YwN row)as[j J].
destruct(YaD YF YcHw before)as[b B].
rewrite J,B in W.
assert(Bd:b<=32).
{ let p:=eval hnf in YcHw in change(source_work YF p before=Some b)in B.
rewrite YaW in B;cbn[work_layer]in B.
lazymatch type of B with context[evaluate(?p,?st)]=>destruct(evaluate(p,st))as[[r|]u]end;cbn[work_layer YiW Yog YyJ option_map]in B;injection B as<-;vm_compute;discriminate. }
change(Some(YF YPN+(1+(j+b)))=Some k)in W.
assert(Eq:YF YPN+(1+(j+b))=k)by congruence.
rewrite<-Eq;specialize(Price j J);lia.
Qed.
Definition setter_returns_at `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)(a:N):=forall s t h arr n ptr len ret k,reached QG.entry_call start setter_body s ->Ya s(strlit "m")h ->typed_root_handle s h ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->(YmE h ptr len/\len<>n2w 0) ->Yg5 s arr h n ->w2n arr+16*n<=w2n h -> (exists out key,FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n arr) ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->source_work YF setter_body s=Some k ->k<=setter_fee a.
Lemma price_setter `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)a:mapped start ->setter_internal_bound start ->Yb0 QG.entry_call start nibble_body a ->setter_returns_at start a.
Proof.
intros M Bound Nib s t h arr n ptr len ret k At H T P L V Descs Room WS E W.
destruct(Bound s t h arr n ptr len ret At H T P L V Descs Room WS E)as(en&old&before&Edge&Read&Step&Price).
destruct(YlU _ _ _ _ _ _ _ _ _ _ setter_binding_path(YJ _ _(proj1 M)_ _ At)Edge)as(pc&ls&rt&val&z&Entry&Run& ->).
pose proof(reached_child _ _ _ _ _ _ At(bound_run _ _ _ _ _ _ _ _ _ Entry))as Visit.
destruct Entry as(vs&Args&Look&Clock).
let p:=eval hnf in setter_body in change(source_work YF p s=Some k)in W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
rewrite Args,Look,(proj2(N.eqb_neq _ _)Clock),Run in W.
assert(D:FLOOKUP Yi(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(nibble_body,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(YJ _ _(proj1 M)_ _ At)D Look)as ->.
lazymatch type of Run with evaluate(_,?u)=_=>set(y:=u)in*end.
destruct(YaD YF nibble_body y)as[j J].
pose proof(Nib y _ _ j Visit(path_mapped _ _ _ _ M Visit)Run ltac:(discriminate)J)as Cost.
rewrite J in W.
set(mid:=set_var(strlit "nk")val(set_locals(locals s)z))in*.
destruct(YaD YF YPN mid)as[b B].
pose proof(root_work mid before old b Read Step Price B)as BoundB.
destruct(_&&_)%bool in W.
- change(YiW(YF setter_body)(Yog(Some j)(source_work YF YPN mid))=Some k)in W.
rewrite B in W;change(Some(YF setter_body+(j+b))=Some k)in W.
assert(Eq:YF setter_body+(j+b)=k)by congruence;rewrite<-Eq;unfold setter_fee;lia.
- change(Some(YF setter_body+(j+0))=Some k)in W.
assert(Eq:YF setter_body+(j+0)=k)by congruence;rewrite<-Eq;unfold setter_fee;lia.
Qed.
End Qdys.
Module Qdyt.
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
Import QN QT.
Open Scope N_scope.
Import QU QaN QJ.
Local Opaque evaluate Yi.
Import QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6.
Import Qa0a Qap QaA QbY Qe3 QaR QdW QdZV QdZq QdZs Qdtp Qdtq QdrQ.
Import FrameIterationWork(YQv).
Import MappedSelectedCopy(normal_bind_grades).
Import QdW4 Qdqq Qdtr QiQ QdW5 Qc6 QcL Q87 QKn Qaq QJ Qgr.
Import QdWR Qc6 QcL QaKv QaX QrR QdW QdrQ QaV QcB Qc7 Qdys Qdyo QbE Qtu Qav QKn.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Local Abbreviation root:=QG.entry_call.
Definition callers(marker:prog 64 ->bool)f sites:=YAK marker Ymm(fun n=>bool_decide(n=f)) /\ excludes_site(Yij marker Ymm)(fun _=>true)root=true/\ marker root=false/\YeI(invokes_name f)root=sites.
Lemma guest_callers {F} marker f sites body(start en:state 64 F):callers marker f sites ->marker body=true ->code start=Yi ->reached root start body en ->exists site caller args ls rt,List.In site sites/\reached root start site caller/\YN site f args/\QJ.entry_call caller f args body ls rt/\en=set_locals ls(dec_clock caller).
Proof.
intros((D&Parents) &Allowed&Off&Sites)Mark C At.
destruct(Ygd _ _ _ D Parents root start en body C Allowed Off At Mark)as(p&s&Seen&_& [Bad|(n&args&ls&rt&Name&Call&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst n.
assert(Inv:invokes_name f p=true)by(destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];apply bool_decide_spec;reflexivity).
pose proof(Yc3 _ _ _ _ _ C Seen Inv)as Only;rewrite Sites in Only;eauto 12.
Qed.
Definition YlpK(p:prog 64):=match p with Seq(If _(Seq(panLang.Call _ f _)_)_)(DecCall k _ g _ _)=>bool_decide(f=strlit "keccak256")&&bool_decide(k=strlit "nb2")&&bool_decide(g=strlit "alloc")|_=>false end.
Definition get_mark(p:prog 64):=match p with DecCall k _ f _(DecCall m _ g _ _)=>bool_decide(k=strlit "mark")&&bool_decide(f=strlit "heap_mark")&&bool_decide(m=strlit "nk")&&bool_decide(g=strlit "mpt_nibble_key")|_=>false end.
Definition set_mark(p:prog 64):=match p with DecCall k _ f _(Dec r _ _ _)=>bool_decide(k=strlit "nk")&&bool_decide(f=strlit "mpt_nibble_key")&&bool_decide(r=strlit "root")|_=>false end.
Definition Yp1:=Yh guestFn_mpt_get.
Definition YlpL(p:prog 64):=match p with DecCall k _ f _(DecCall _ _ g _ _)=>bool_decide(k=strlit "nk")&&bool_decide(f=strlit "mpt_nibble_key")&&bool_decide(g=strlit "trie_walk")|_=>false end.
Definition get_site:=match Yp1 with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition set_sites:=Eval vm_compute in YeI(invokes_name(strlit "mpt_set"))root.
Definition YlpM(p:prog 64):Prop:=match p with panLang.Call _ _(_::_::Const c::_)=>w2n c<=32|_=>p=indexed_set_call end.
Example nibble_callers:callers YlpK(strlit "mpt_nibble_key")[get_site;setter_body] /\YlpK nibble_body=true.
Proof. Local Transparent Yi guestAst. vm_compute;repeat split;reflexivity. Qed.
Example get_callers:callers get_mark(strlit "mpt_get")[] /\get_mark Yp1=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example set_callers:callers set_mark(strlit "mpt_set")set_sites/\set_mark setter_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example sites_short:List.Forall YlpM set_sites.
Proof. unfold set_sites;repeat constructor;try(vm_compute;discriminate);vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Example get_route:unique_route[binding_tail]YlpL Yp1 get_site.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YlpN {F}(start s:state 64 F):code start=Yi ->~reached root start get_site s.
Proof.
intros C At;destruct(YeO _ _ _ _ _ _ get_route C At)as(en&R&_).
destruct(guest_callers _ _ _ _ _ _(proj1 get_callers)(proj2 get_callers)C R)as(? & ? & ? & ? & ? & [] &_).
Qed.
Lemma entry_facts f ps body sh vs b ls rt:FLOOKUP Yi f=Some(ps,(body,sh)) ->lookup_code Yi f vs=Some(b,(ls,rt)) ->b=body/\ls=FEMPTY|++list.ZIP(List.map fst ps,vs) /\List.map snd ps=List.map(shape_of(a:=64))vs.
Proof.
intros D L;unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool eqn:B in L;[|discriminate L];injection L as<- <- _.
apply andb_true_iff in B as(_&B);apply bool_decide_spec in B;split;[reflexivity|split;[reflexivity|]].
clear -B;induction B as[|x y l m H _ IH];[reflexivity|cbn[List.map];f_equal;[exact H|exact IH]].
Qed.
Lemma YlpO:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Yh guestFn_rlp_encode_word,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YlpP:exists ps rt,FLOOKUP Yi(strlit "mpt_set")=Some(ps,(setter_body,rt)) /\List.map fst ps=List.map strlit["m";"key";"klen";"vptr";"vlen"].
Proof. do 2 eexists;split;vm_compute;reflexivity. Qed.
Lemma YlpQ {F}(start s:state 64 F):mapped start ->reached root start indexed_set_call s ->exists n,Ya s(strlit "klen")n/\w2n n<=32.
Proof.
intros M At;destruct(YeO _ _ _ _ _ _ index_encoder_path(proj1 M)At)as(row&Seen&Path).
destruct Path as(b&en& [= <-] &Bind&b2&en2& [= <-] &Edge&_& <-);inversion Edge;subst.
pose proof(path_mapped _ _ _ _ M Seen)as Mr.
destruct(YlU _ _ _ _ _ _ _ _ _ _ index_encoder_path(proj1 Mr)Bind)as(body&ls&rt&val&z& (vs&Args&Look&Tick) &Run& ->).
rewrite(proj1 Mr)in Look;destruct(entry_facts _ _ _ _ _ _ _ _ YlpO Look)as(-> &Els&Sh).
lazymatch type of Run with evaluate(_,?en)=_=>destruct(YaD YF(Yh guestFn_rlp_encode_word)en)as[k W]end.
assert(Ret:YEB 1 9 val).
{ refine(run_paid F _ _ _ _ _ _ z vs val k(fun v _=>YEB 1 9 v)(YhwC F)YlpO _ _ _ _ Run W);[exact Mr|exact Els|exact Sh|].
intros w;split;[intros;exact Logic.I|intros v w' j _ P;exact(proj2 P)]. }
destruct val as[[c]|?|? ?];try contradiction;exists c;split;[|destruct Ret;lia].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YlpR {F}(start s:state 64 F):mapped start ->reached root start setter_body s ->exists a b n,Ya s(strlit "m")a/\Ya s(strlit "key")b/\Ya s(strlit "klen")n/\w2n n<=32.
Proof.
intros M At;destruct(guest_callers _ _ _ _ _ _(proj1 set_callers)(proj2 set_callers)(proj1 M)At)as(site&c&args&ls&rt&In&Rc&Call& (vs&Args&Look&Tick) & ->).
pose proof(path_mapped _ _ _ _ M Rc)as Mc;pose proof(proj1(List.Forall_forall _ _)sites_short _ In)as Short.
assert(Val:exists n,List.nth_error vs 2=Some(ValWord n) /\w2n n<=32).
{ unfold YlpM in Short.
assert(Fix:(exists x y e l,args=x::y::Const e::l/\w2n e<=32) \/(site=indexed_set_call/\args=YcHj)).
{ clear Short;unfold set_sites in In;cbn[List.In]in In.
repeat match type of In with _ \/_=>destruct In as[In|In]end;try contradiction;subst site;cbn[YN]in Call;destruct Call as[_<-];first[left;do 4 eexists;split;[reflexivity|vm_compute;discriminate]|right;split;vm_compute;reflexivity]. }
destruct Fix as[(x&y&e&l& -> &Le)|(-> & ->)].
- cbn[extra.OPT_MMAP]in Args;destruct(eval c x);[|discriminate Args];destruct(eval c y);[|discriminate Args];cbn[eval]in Args;destruct(extra.OPT_MMAP(eval c)l);[|discriminate Args].
injection Args as<-;exists e;split;[reflexivity|exact Le].
- destruct(YlpQ start c M Rc)as(n&Kn&Le);exists n;split;[|exact Le].
let a:=eval hnf in YcHj in change(extra.OPT_MMAP(eval c)a=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;repeat(match type of Args with context[eval c ?e]=>lazymatch e with Var Local _=>idtac|Var Global _=>idtac|_=>idtac end;destruct(eval c e)eqn:?;[|discriminate Args]end).
injection Args as<-;cbn[List.nth_error];match goal with H:eval c(Var Local(strlit "klen"))=_|-_=>cbn[eval]in H;unfold Ya in Kn;rewrite Kn in H;symmetry;exact H end. }
destruct YlpP as(ps&r0&D&Names).
rewrite(proj1 Mc)in Look;destruct(entry_facts _ _ _ _ _ _ _ _ D Look)as(_&Els&Sh).
rewrite Names in Els;destruct Val as(n&Vn&Le).
assert(Ps:List.map snd ps=[One;One;One;One;One]).
{ clear -D;assert(E:FLOOKUP Yi(strlit "mpt_set")=Some(List.map(fun k=>(strlit k,One))["m";"key";"klen";"vptr";"vlen"],(setter_body,One)))by(vm_compute;reflexivity).
rewrite E in D;injection D as<- _;reflexivity. }
rewrite Ps in Sh;destruct vs as[|v1[|v2[|v3[|v4[|v5[|? ?]]]]]];try discriminate Sh.
cbn[List.nth_error]in Vn;injection Vn as ->;cbn[List.map]in Sh;injection Sh as S1 S2 _ _.
destruct v1 as[[a]|?|? ?];try discriminate S1;destruct v2 as[[b]|?|? ?];try discriminate S2.
exists a,b,n;unfold Ya;cbn[set_locals locals];rewrite Els;split;[reflexivity|split;[reflexivity|split;[reflexivity|exact Le]]].
Qed.
Theorem YlpS {F}(start:state 64 F):mapped start ->Yb0 root start nibble_body key_fee.
Proof.
intros M en r t k At Me E Nt W.
destruct(guest_callers _ _ _ _ _ _(proj1 nibble_callers)(proj2 nibble_callers)(proj1 M)At)as(site&c&args&ls&rt&In&Rc&Call& (vs&Args&Look&Tick) & ->).
destruct In as[<-|[<-|[]]];[exfalso;exact(YlpN start c(proj1 M)Rc)|].
destruct(YlpR start c M Rc)as(a&b&n&A1&A2&A3&Le).
let p:=eval hnf in setter_body in change(YN p(strlit "mpt_nibble_key")args)in Call.
destruct Call as[_<-];unfold Ya in*;cbn[extra.OPT_MMAP eval]in Args;rewrite A1,A2,A3 in Args;injection Args as<-.
pose proof(path_mapped _ _ _ _ M Rc)as Mc;rewrite(proj1 Mc)in Look;destruct(entry_facts _ _ _ _ _ _ _ _(YlpI)Look)as(_&Els&_).
exact(YlpJ F _ t r k a b n Me Els Le E Nt W).
Qed.
End Qdyt.
Module Qdyu.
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
Import QaR Qe3 QaA QbY QT QN QdW QsF QBL QB1 QdJB Qkc Qp5 QdIq QbX QJ Qjf QcN QcO Qgr QdPi QdKD QyD.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Import Qaw QcH Qb6 Qdq Qdyl Qdym Qdyg Qdyn Qdyh QaTo.
  Definition nibble_price:N:=Eval vm_compute in Qdyo.key_fee.
Theorem nibble_budget:Yjq(Yh guestFn_mpt_nibble_key)nibble_price.
Proof.
refine(Ybn _ _ _ YcE).
intros input ctxt s0 k Facts;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&_&_).
exact(Qdyt.YlpS _ M).
Qed.
Definition indexed_fee:=Eval vm_compute in setter_fee nibble_price.
Print indexed_fee.
Theorem covered_setter_returns:covered_starts(fun _ _ s0 k=> @setter_returns_at Ycfm _(set_clock k s0)nibble_price).
Proof.
refine(Ybn _ _ _(Yae _ _(Yae _ _ Ygi YcE)nibble_budget)).
intros input ctxt s0 k((D&Facts)&Nib).
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as B.
destruct(Ygb(set_clock k s0)M B(Ygc _(proj1 M)Sites))as(Un&P).
refine(price_setter _ _ M(setter_internal_price _ M B _)Nib).
intros st At;exact(YlpD _ _ 0 M B Un P(N.le_0_l _)At).
Qed.
End Qdyu.
Module Qdyv.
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
Import QT QU QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap QaEY.
Import Parameters SourceSemantics.
Import QcZ QQ QdB Qfy Qbu QaA Qaa.
Definition row_loop:=While(fst YG5)(snd YG5).
Definition counted_database_work n:=YF row_loop+(YF row_loop+Qdvh.row_price)*N.min n(YjW 16).
Theorem counted_database_rows {F}(s t:state 64 F)total r k:mapped s ->Ya s(strlit "n")total ->evaluate(row_loop,s)=(r,t) ->r<>Some panSem.TimeOut ->source_work YF row_loop s=Some k ->k<=counted_database_work(w2n total).
Proof.
intros M Len E Nt W.
set(rank:=fun st:state 64 F=>w2n total-Yu0 w2n st(strlit "i")).
assert(P:k<=YF row_loop+(YF row_loop+Qdvh.row_price)*rank s).
{ refine(YnU YF _ _(fun st j=>mapped st/\Ya st(strlit "n")total/\j=rank st)Qdvh.row_price _ _ s r t(conj M(conj Len eq_refl))E Nt k W).
intros st j v res u(Map&Size& ->)Test NZ Fuel Run Ok;split;[intros h;apply(Qdvh.row_work F(dec_clock st)res u h Map Run Ok)|].
destruct(lower_true st(strlit "i")(Var Local(strlit "n"))v Test NZ)as(i&top&Ix&Top&Lt).
change(FLOOKUP(locals st)(strlit "n")=Some(ValWord top))in Top;rewrite Size in Top;injection Top as<-.
pose proof(YhZ(strlit "n")(snd YG5)0 eq_refl(dec_clock st)total Size)as Same.
pose proof(YhZ(strlit "i")(snd YG5)1 eq_refl(dec_clock st)i Ix)as Step.
rewrite Run,(proj1 WORD_ADD_0)in Same;rewrite Run in Step.
unfold rank;rewrite(Yw3 _ _ _ _ Ix).
destruct res as[res|];[destruct res|];try solve[lia|contradiction].
exists(w2n total-w2n(i+n2w 1)%w);split.
- rewrite Yo by(pose proof(w2n_lt total);lia);lia.
- split;[exact(YI _ _ _ _ Run Map)|];split;[exact Same|rewrite(Yw3 _ _ _ _ Step);reflexivity]. }
pose proof(Qdvh.rows_work F s r t k M E Nt W)as Window.
unfold counted_database_work;destruct(N.min_spec(w2n total)(YjW 16))as[(_& ->)|(_& ->)];[|exact Window].
eapply N.le_trans;[exact P|];apply N.add_le_mono_l,N.mul_le_mono_l;unfold rank;lia.
Qed.
End Qdyv.
Module Qdyw.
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
Import QT QU QN Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap Qbe Qa09.
Import Parameters SourceSemantics.
Import QQ QaA Qdyv QaHZ QaHa Qmz Qb5 Qyf.
Definition db_result:=panLang.Return(Var Local(strlit "t")):prog 64.
Definition db_iter:=Dec(strlit "i")One(panLang.Const(n2w 0))(Seq row_loop db_result).
Definition db_iter_price n:=2+(1+(counted_database_work n+2)).
Definition db_count_price n:=2+(1+(Yc2d+(YF Ya6E+(163065+db_iter_price n)))).
Lemma counted_database_iter {F}(s:state 64 F)total:mapped s ->Ya s(strlit "n")total ->Ybr s db_iter(db_iter_price(w2n total)).
Proof.
intros M N r t k E Nt W;unfold db_iter_price;apply(YpU(strlit "i")One(panLang.Const(n2w 0)) (Seq row_loop db_result)s t r k _);[|exact E|exact Nt|exact W].
intros v Eq;injection Eq as<-.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s).
intros fin0 out0 k0;refine(YyC row_loop db_result en _ _ _ _ out0 fin0 k0).
- intros o u h;apply(counted_database_rows en u total o h M);apply Yat;[discriminate|exact N].
- intros u Pass;intros o t0 h;apply(@YeF F Yc2g Yc2j db_result 2 eq_refl u o t0 h(YI _ en _ _ Pass M)).
Qed.
Definition returning_price:=Eval vm_compute in db_count_price 1048575.
Print returning_price.
End Qdyw.
Module Qdyx.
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
Import QaR Qe3 QaA QbY QT QN QdW QsF QBL QB1 QDW QEM QdJC QdIq QbQ QJ Qjf Qrj Qbe QoO QdJB QdJR.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import Qgr QdQh QdQi.
Definition YlpT:=Qyh.sharp_table|+ (strlit "rlp_put_u256",QcJV.Yhx4) |+ (strlit "calculate_blob_gas_price",QdQi.blob_price).
Definition recalc:=List.map strlit["encode_header";"header_hash";"calculate_excess_blob_gas";"validate_header"].
Definition enc_table:=List.fold_left YkNf recalc YlpT.
Eval vm_compute in List.map(YaN enc_table)recalc.
Lemma YlpU F:@Ydp F(YaN enc_table).
Proof.
unfold enc_table;apply YkNi;unfold YlpT.
eapply YlN;[|exact QdQi.Ykyg|exact(QdQh.sharp_blob_price F)].
refine(YlN _ _ _ _ _ _(Qyh.YkZw F)_(QcJV.YhxA F)).
unfold Yj1;vm_compute;reflexivity.
Qed.
End Qdyx.
Module Qdyy.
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
Import QaR Qe3 QU QaA QbY QT QN QQ.
Import Parameters.
Import QhI QO9 QdB.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import ListNotations.
Import Qdw3.
Definition YlpV:exp 64:=Op Add[Var Local(strlit "txs");Panop Mul[Var Local(strlit "i");Const(n2w 16)];Const(n2w 8)].
Lemma YlpW {F}(s t:state 64 F)r:mapped s->evaluate(tx_row,s)=(r,t)->(r=None \/r=Some panSem.Continue)->Ylma t YlpV<Ylma s YlpV.
Proof.
intros M E Active.
destruct(Ya9h tx_row YlpV false s t r eq_refl E Active)as(v&V).
destruct(Ya7L _ _ s _(proj2 M)V)as(w&A&_&H).
refine(Ylmb s t YlpV w 16 A _ H ltac:(lia)).
unfold YlpV in*;cbn[eval extra.OPT_MMAP]in A|-*.
destruct(FLOOKUP(locals s)(strlit "txs"))as[[[p]|fs|nm fs]|]eqn:P;destruct(FLOOKUP(locals s)(strlit "i"))as[[[i]|fs1|nm1 fs1]|]eqn:I;try discriminate A.
pose proof(YhZ(strlit "txs")tx_row 0 eq_refl s p P)as P'.
pose proof(YhZ(strlit "i")tx_row 1 eq_refl s i I)as I'.
rewrite E in P',I';destruct Active as[->| ->];[|contradiction].
unfold Ya in P',I';rewrite P',I'.
injection A as<-.
change(Some(ValWord((p+n2w 0)+(((i+n2w 1)*n2w 16)+(n2w 8+n2w 0)))%w)=Some(ValWord((p+((i*n2w 16)+(n2w 8+n2w 0)))+n2w 16)%w)).
f_equal;unfold ValWord;f_equal;f_equal;stack_removeProof.wring.
all:try discriminate A. Show. Qed.
End Qdyy.
Module Qdyz.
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
Import QaR Qe3 QU QaA QbY QT QN QQ.
Import Parameters.
Import QhI.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import ListNotations.
Lemma YkUE {F} name sh f op es tail(s t:state 64 F)ret w:memaddrs s=ordinaryDomain->Ya s(strlit "wd")w->evaluate(DecCall name sh f[Op op(LoadByte(Var Local(strlit "wd"))::es)]tail,s)=(Some(panSem.Return ret),t)->w2n w<heapEnd.
Proof.
intros M H;rewrite evaluate_eqn;cbn[evaluate_body extra.OPT_MMAP].
destruct(eval s(Op _ _))as[v|]eqn:V;[|discriminate].
intro E;cbn[eval extra.OPT_MMAP]in V.
destruct(eval s(LoadByte(Var Local(strlit "wd"))))as[x|]eqn:X.
- destruct(Ya7L true(Var Local(strlit "wd"))s x M X)as(y&A&_&Y).
change(FLOOKUP(locals s)(strlit "wd")=Some(ValWord y))in A;unfold Ya in H;rewrite H in A;injection A as ->;exact Y.
- cbn[eval]in X;rewrite X in V;discriminate.
Qed.
Lemma YlpX:FLOOKUP Yi(strlit "withdrawal_rlp_len")=Some([(strlit "wd",One)],(Yh guestFn_withdrawal_rlp_len,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YkzS {F}(s t:state 64 F)pc ls rt w ret:mapped s->lookup_code(code s)(strlit "withdrawal_rlp_len")[ValWord w]=Some(pc,(ls,rt))->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t)->w2n w<heapEnd.
Proof.
intros(C&M)L E;unfold lookup_code in L;rewrite C,YlpX in L.
destruct(_&&_)%bool;[injection L as<- <- <-|discriminate].
unfold Yh in E;cbn[guestFn_withdrawal_rlp_len body]in E.
eapply YkUE;[ | |exact E].
- exact M.
- reflexivity.
Qed.
End Qdyz.
Module Qdz0.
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
Import QaR Qe3 QU QaA QbY QT QN QQ.
Import Parameters.
Import QdB.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import ListNotations.
Import Qdw3.
Import Qbf.
Definition fld:=panLang.Load One(Op Add[Var Local(strlit "pl");Const(n2w 48)]) :exp 64.
Definition YlpY:=Op Add[fld;Panop Mul[Var Local(strlit "i");Const(n2w 44)]].
Lemma YlpZ {F}(s t:state 64 F)r p:Ya s(strlit "pl")p->mapped s->evaluate(wd_row,s)=(r,t)->(r=None \/r=Some panSem.Continue)->eval t fld=eval s fld.
Proof.
intros P M E Active.
pose proof(YdA _(Yb2 8)wd_row ltac:(vm_compute;reflexivity)s t _(proj1 M)E)as Data.
pose proof(f_equal fst Data)as Mem;change(memory t=memory s)in Mem.
pose proof(YI _ _ _ _ E M)as Mt.
unfold fld;cbn[eval extra.OPT_MMAP];unfold mem_load;cbn[mem_load_f];rewrite Mem,(proj2 Mt),(proj2 M).
unfold Ya in P;rewrite P.
pose proof(YhZ(strlit "pl")wd_row 0 eq_refl s p P)as P'.
rewrite E in P';destruct Active as[->| ->];[|contradiction].
unfold Ya in P';rewrite P',(proj1 WORD_ADD_0);reflexivity.
Qed.
End Qdz0.
Module Qdz1.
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
Import QaR Qe3 QU QaA QbY QT QN QQ.
Import Parameters.
Import QhI QO9 QdB.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import ListNotations.
Import Qdw3.
Import Qdyz Qdz0 QaB QdM.
Lemma Ylpa {F}(s:state 64 F)e v:eval s(Op Add[e;Panop Mul[Var Local(strlit "i");Const(n2w 44)]])=Some v ->exists p i,eval s e=Some(ValWord p) /\ Ya s(strlit "i")i/\ v=ValWord(YgW p i 44).
Proof.
cbn[eval extra.OPT_MMAP];destruct(eval s e)as[[[p]|fs|nm fs]|];destruct(FLOOKUP(locals s)(strlit "i"))as[[[i]|xs|nx xs]|]eqn:I;try discriminate.
intro H;change(Some(ValWord(p+((i*n2w 44)+n2w 0))%w)=Some v)in H;injection H as<-.
exists p,i;split;[reflexivity|split;[exact I|unfold YgW;rewrite(proj1 WORD_ADD_0);reflexivity]].
Qed.
Lemma Ylpb {F}(s:state 64 F)e p i:eval s e=Some(ValWord p)->Ya s(strlit "i")i->eval s(Op Add[e;Panop Mul[Var Local(strlit "i");Const(n2w 44)]])=Some(ValWord(YgW p i 44)).
Proof.
intros P I;unfold Ya in I;cbn[eval extra.OPT_MMAP];rewrite P,I.
change(Some(ValWord(p+((i*n2w 44)+n2w 0))%w)=Some(ValWord(YgW p i 44))).
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma Ylpc {F}(s t:state 64 F)r:mapped s->evaluate(wd_row,s)=(r,t)->(r=None \/r=Some panSem.Continue)->Ylma t YlpY<Ylma s YlpY.
Proof.
intros M E Active;pose proof(YfQ wd_row eq_refl _ _ _ E)as Exit.
destruct Active as[->| ->];[|contradiction].
destruct(Yhl _ _ _ _ _ s t E)as(vs&b&ls&rt&val&z&u&Args&L&Run&_).
change(extra.OPT_MMAP(eval s)[YlpY]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s YlpY)as[v|]eqn:A;[injection Args as<-|discriminate].
destruct(Ylpa s fld v A)as(p&i&P&I&->).
pose proof(YkzS s z _ _ _ _ _ M L Run)as H.
refine(Ylmb s t _ _ 44 A _ H ltac:(lia)).
pose proof(YhZ(strlit "i")wd_row 1 eq_refl s i I)as I';rewrite E in I'.
assert(Pt:eval t fld=Some(ValWord p)).
{ assert(Pl:exists a,Ya s(strlit "pl")a).
{ unfold fld in P;cbn[eval extra.OPT_MMAP]in P;destruct(FLOOKUP(locals s)(strlit "pl"))as[[[a]|fs|nm fs]|]eqn:X;try discriminate;exists a;exact X. }
destruct Pl as(a&Pa);rewrite(YlpZ s t _ a Pa M E(or_introl eq_refl));exact P. }
pose proof(Ylpb t fld _ _ Pt I')as X;rewrite Ya9i in X;exact X.
Qed.
End Qdz1.
Module Qdz2.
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
Import QaR Qe3 QaA QbY Qap QT QN Qbu.
Import Parameters.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import ListNotations.
Import Qdw3.
Import Qdyy Qdz1 QbQ Qbe.
Definition prices:=YaN Qdyx.enc_table.
Definition Ylpd(_:exp 64)(_:prog 64):=Some 100000000000000.
Definition length_price:=Eval vm_compute in match normal_quote_using Ylpd prices(Yh guestFn_block_rlp_length)with Some k=>k|None=>0 end.
Print length_price.
Definition Ylpe:=Eval vm_compute in match Ydr prices tx_row with Some k=>k|None=>0 end.
Definition Ylpf:=Eval vm_compute in match Ydr prices wd_row with Some k=>k|None=>0 end.
Print Ylpe. Print Ylpf.
Lemma Ylpg F:@Yb9 F YF(Yh guestFn_block_rlp_length)length_price.
Proof.
refine(YBz Ylpd prices(Qdyx.YlpU F)_ _ _ _).
- unfold Yh;cbn[guestFn_block_rlp_length body loop_obligations].
repeat split;intros extra Q;injection Q as<-;intros s r t k M E Nt W.
+eapply N.le_trans.
*refine(Ylmc _ tx_row _ Ylpe _ YlpW s r t k M E Nt W).
refine(YeF prices(Qdyx.YlpU F)_ _ _);vm_compute;reflexivity.
*vm_compute;discriminate.
+eapply N.le_trans.
*refine(Ylmc _ wd_row _ Ylpf _ Ylpc s r t k M E Nt W).
refine(YeF prices(Qdyx.YlpU F)_ _ _);vm_compute;reflexivity.
*vm_compute;discriminate.
- vm_compute;reflexivity.
Qed.
End Qdz2.
Module Qdz3.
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
Import QaR Qe3 QaA QbY QT QN QdW QsF QBL QB1 QdJB Qkc Qp5 QdIq Qbe QbQ QdJD QbX QJ Qjf QcO Qgr QyA QdrK QdPi QdKD QyD.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Import Qaw QcH Qb6 Qdq Qdws QdsR Qdwt QdyK QdyM QdyN QdyT Qdyi Qdyj Qdyk Qdyu.
  Definition trie_price:N:=Eval vm_compute in ridge_work set_price root_price(row_fee nibble_price).
Lemma trie_price_checked:ridge_work set_price root_price(row_fee nibble_price)=trie_price.
Proof. vm_compute;reflexivity. Qed.
Definition trie_params:=match FLOOKUP Yi(strlit "build_mpt_indexed")with Some(ps,_)=>ps|None=>[]end.
Definition with_trie:list(mlstring*N):=(strlit "build_mpt_indexed",trie_price)::trie_tops++trie_layers.
Theorem sharp_trie_phase:phase_ok PayloadTrie trie_price.
Proof. rewrite<-trie_price_checked;refine(Ybn _ _ _(Yae _ _(Yae _ _ Ygi(Yae _ _ YcE live_inputs)) (Yae _ _ covered_setter_returns(Yae _ _ sharp_set sharp_root)))).
intros input ctxt s0 k((D&Facts&Live)&Setter&U&R).
refine(ridge_trie_budget _ _ _ _ _ _ _ U R). all:unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
all:pose proof(Yab _ _ _ D)as B.
- exact(continuing_cost _ _ M B(priced_rows_via_setter _ _ _ _ _ D Setter)).
- destruct(Ygb(set_clock k s0)M B(Ygc _(proj1 M)Sites))as(Un&P).
intros st At;split;[exact(YlgO _ _ 0 M B Un P(N.le_0_l _)At)|exact(Live st At)]. Qed.
Definition header_layers:=(strlit "compute_requests_hash",Qdw1.requests_hash_price)::(strlit "encode_execution_requests",requests_cost)::(strlit "encode_withdrawal_rlp",withdrawal_cost)::with_trie.
Definition Ylph:=Qdyx.enc_table|+ (strlit "block_rlp_length",Qdz2.length_price).
Definition Ylpi f:=if bool_decide(f=strlit "block_rlp_length")then YaN Ylph f else if bool_decide(f=strlit "compute_requests_hash")then Some req_limit else over header_layers f.
Definition payload_price:=Eval vm_compute in match normal_quote_using YloR Ylpi(Yh guestFn_payload_header)with Some k=>k|None=>0 end.
Print payload_price.
Lemma payload_checked:normal_quote_using YloR Ylpi(Yh guestFn_payload_header)=Some payload_price.
Proof. vm_compute;reflexivity. Qed.
Print payload_price.
End Qdz3.
Module Qdz4.
Import Base.
Import words.
Import mlstring.
Import string.
Import panSem.
Import QaTo QaTt QaTd QaTc Q6A QPO QWU QU QdxV QdxO QdxM.
Open Scope N_scope.
Local Opaque evaluate.
Import Qafc.
Theorem tracked_publish_full_index_handle `{pair_check:DescriptorPairCheck} {F}
(s t:state 64 F)h root ret arr n:Ya s(strlit "m")h ->Ya s(strlit "root")root ->typed_returned_node s h root ->Yg5 s arr h n ->w2n arr+16*n<=w2n h ->evaluate(YcHw,s)=(Some(panSem.Return ret),t) ->typed_root_handle t h/\Yg5 t arr h n.
Proof.
intros M R Node Values Fit Run.
destruct(tracked_publish_typed_indexed_root s t h root ret arr n M R Node Values Fit Run)as[Fields Final].
split;[apply join_indexed_root_fields;[|exact Fields]|exact Final].
apply(path_store_result s t h ret);[|exact Run].
exists root;split;[exact M|split;[exact R|]].
apply(proj2(Y1U s h root)).
destruct Node as(hp&live&kinds&Pool&_&In).
exists hp,live,kinds;exact(conj Pool In).
Qed.
End Qdz4.
Module Qdz5.
Import QaTo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX QbE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ Qtu QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ Qtu Qw2 QaKv QaOf Qah QG Qaw QaKm.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qdk Qaz Qa6Q Qak QaOd QaKx QaZ QbB.
Local Opaque guestAst Yi evaluate.
Import QaOs.
Import QaTp QaTr QaTd Qf8 QaTc QaOo QdxT QdxO QdxM QafJ QaUi QdyF QdyC.
Local Opaque guestAst.
Import Qafd.
Definition separated_setter_effect `{pair_check:DescriptorPairCheck} {F}(start:state 64 F):=forall s t h arr n ptr len ret,reached QG.entry_call start setter_body s ->Ya s(strlit "m")h ->typed_root_handle s h ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->(YmE h ptr len/\len<>n2w 0) ->Yg5 s arr h n ->w2n arr+16*n<=w2n h -> (exists out key,FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n arr) ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->typed_root_handle t h/\Yg5 t arr h n.
Theorem separated_rows_via_setter input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in @separated_setter_effect Ycfm _ start ->separated_index_rows start.
Proof.
intros D start Effect row t h arr n i Seen Hr Typed Ar Count Ix LT Bound Room Values(key&Key&Safe)Run.
pose proof(structural_typed_handle row h Typed)as Graph.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as Base.
destruct(YcHp _ _ _ _ _ _ _ Run)as(st&last&Bind&Tail& ->).
destruct(Ya1 _ _ _ _ Tail)as(done_&Step&Inc).
assert(Path:follows_route[binding_tail;seq_first]Yhf row indexed_set_call st).
{ do 2 eexists;split;[reflexivity|split;[exact Bind|]];do 2 eexists;split;[reflexivity|split;[apply seq_left_run|split;reflexivity]]. }
pose proof(YcHN _ _ _ _ _ _ _ Seen Path)as At.
destruct(YcVr start row st h(n2w i)M Base Seen Hr Ix Graph Path)as(H&Owned).
destruct(YbM _ _ _ _ _ Step Logic.I)as(vs&pc&ls&rt&v&mid&Args&Look&Call&_&EndState).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof(Yak _ _ _ _ _ _ _ _ _ C Yb1a Look)as ->.
assert(Enter:QJ.entry_call st(strlit "mpt_set")YcHj setter_body ls rt)by(exists vs;split;[exact Args|split;[exact Look|eapply Ykw;exact Step]]).
assert(Visit:reached QG.entry_call start setter_body(set_locals ls(dec_clock st)))by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
assert(ArgLocal:forall k,k<>strlit "klen" ->FLOOKUP(locals st)k=FLOOKUP(locals row)k).
{ destruct Path as(b&en& [= <-] &Bind0&b2&en2& [= <-] &Edge&_& <-);inversion Edge;subst.
destruct(YlU _ _ _ _ _ _ _ _ _ _ index_encoder_path(YJ _ _(proj1 M)_ _ Seen)Bind0)as(pc0&ls0&rt0&val&z&_&_& ->).
intros name N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Ast:Ya st(strlit "slice_arr")arr)by(unfold Ya;rewrite ArgLocal by discriminate;exact Ar).
assert(Ist:Ya st(strlit "i")(n2w i))by(unfold Ya;rewrite ArgLocal by discriminate;exact Ix).
destruct(indexed_row_descriptor_frame row st h arr key(n2w i)n(YJ _ _(proj1 M)_ _ Seen)Ix Key Safe Room Values Typed Path)as(Fst&Vst&Gl).
destruct(YcW8 start row Yhf M Base eq_refl Seen)as(out&dst&Hash&Dst&Range);rewrite Key in Dst;injection Dst as<-.
assert(Ord:exists out key,FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals st)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n arr)by(exists out,key;rewrite Gl;auto).
destruct(Ycfp st arr h n i ls rt C Ast Ist Vst LT Enter)as(ptr&len&Ptr&Len&Good).
pose proof(YcVt st h(strlit "m")_ _ _ _ ls rt C H Enter)as Hin.
subst done_;destruct(YcZ _ _ _ _ Inc)as(val&_& ->).
exact(Effect(set_locals ls(dec_clock st))mid h arr n ptr len v Visit Hin(join_indexed_root_fields st h Owned Fst)Ptr Len Good Vst Room Ord Call).
Qed.
End Qdz5.
Module Qdz6.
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
Import QN QaD QU Qtu QaTo Qan QaL0 QaLs QZe Qf8 QaTd QbE QaN QQ QaUi Qafc QaTt Qaf Quf QJ Qa1 Qafd QyZ QaTv QaTw QHd QD9 QG QaU8 QaTc QaUe Qgn QdxO QdyC Qdz4 QdxV Qdz5 QdxX Qdxf QdxM Qdy8.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qafe.
Definition internal_index_insertion `{pair_check:DescriptorPairCheck} {F}(start:state 64 F):=forall(s t:state 64 F)h node vp vl arr count,mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yso s ->Ya s(strlit "m")h ->Ya s(strlit "root")node ->YKC s h ->memory s h=Word node ->node<>n2w 0 ->(theWord(memory s node)=n2w 2 \/theWord(memory s node)=n2w 3) ->typed_root_handle s h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vl ->YmE h vp vl ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Yso,s)=(None,t) ->exists r,Ya t(strlit "m")h/\Ya t(strlit "root")r/\typed_returned_node t h r/\Yg5 t arr h count.
Theorem separated_typed_setter_arm `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h arr n old ptr len:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YwN s ->Ya s(strlit "m")h ->Ya s(strlit "root")old ->memory s h=Word old ->YKC s h ->typed_root_handle s h ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->YmE h ptr len ->len<>n2w 0 ->Yg5 s arr h n ->w2n arr+16*n<=w2n h ->internal_index_insertion start ->evaluate(YwN,s)=(None,t) ->exists r,Ya t(strlit "m")h/\Ya t(strlit "root")r/\typed_returned_node t h r/\Yg5 t arr h n.
Proof.
intros M B At H R Cell Paths Typed P L Range Nonzero V Room Internal Run.
destruct(decide(old=n2w 0))as[->|Nz].
{ apply(tracked_typed_empty_path_arm start s t h arr n M B At H R Paths);[exists ptr,len;auto|exact Run]. }
assert(Pos:(n2w 0<+len)%w=true).
{ apply WORD_LO;change(0<w2n len);destruct(N.eq_dec(w2n len)0)as[Eq|Ne];[exfalso;apply Nonzero;rewrite<-(n2w_w2n len),Eq;reflexivity|lia]. }
assert(Ptr:ptr<>n2w 0).
{ intro Eq;subst ptr;destruct(proj2 Range Pos)as(_&Lo&_);change(w2n YG<=0)in Lo;vm_compute in Lo;lia. }
let g:=eval hnf in YwN in lazymatch g with If ?guard _ _=>change(evaluate(If guard YyD Yso,s)=(None,t))in Run;assert(G:eval s guard=Some(ValWord(n2w 0)))end.
{ cbn[eval extra.OPT_MMAP asm.word_cmp];rewrite P,L;cbn[ValWord];assert(X:bool_decide(ptr=n2w 0)=false)by(destruct(bool_decide(ptr=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]);assert(Y:bool_decide(len=n2w 0)=false)by(destruct(bool_decide(len=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]);rewrite X,Y;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ G))as Visit;rewrite(Ym2 _ _ _ _ G)in Run.
destruct(decide(theWord(memory s old)=n2w 1))as[Tag|Other].
- exact(tracked_typed_leaf_insert_update start s t h old ptr len arr n M B Visit H R Paths Cell Nz Tag Typed P L Range V Room Run).
- assert(Tags:theWord(memory s old)=n2w 2 \/theWord(memory s old)=n2w 3).
{ destruct Typed as(hp&r&live&kinds& (_&_&_&_&_&_&_&_&_&_&_&_&Graph&_) & (_&_&Edges) &Stored&Member).
rewrite Cell in Stored;injection Stored as<-;destruct Member as[Z|In];[contradiction|].
pose proof(proj1(Graph old In))as Tag;specialize(Edges old In);destruct(kinds old);cbn[YmH]in Tag;intuition congruence. }
exact(Internal s t h old ptr len arr n M B Visit H R Paths Cell Nz Tags Typed P L Range V Room Run).
Qed.
Theorem separated_descriptor_setter `{pair_check:DescriptorPairCheck} {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->internal_index_insertion start ->separated_setter_effect start.
Proof.
intros M B Internal s t h arr n ptr len ret At H Typed Ptr Len(Valid&Nz)V Size(out&dst&O&D&OL&DL)E.
pose proof(structural_typed_handle s h Typed)as Own.
destruct(YcI0 _ _ _ _ _ _ _ _ E)as(en&last&Edge&Tail& ->).
pose proof(YcJs start s en h M B At H Own Edge)as(Hm&Data).
pose proof(Ycfs start s setter_body M B eq_refl At out O)as Sponge.
assert(WS:YgG out<=w2n arr)by(unfold YgG;apply N.max_lub;lia).
destruct(tracked_setter_binding_fields start s en h arr n out M B At H Typed V O WS Size Edge)as(Fields&Ven).
assert(Args:Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")len).
{ destruct(YlU _ _ _ _ _ _ _ _ _ _ setter_binding_path(YJ _ _(proj1 M)_ _ At)Edge)as(pc&ls&rt&val&z&_&_& ->).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
pose proof(reached_child _ _ _ _ _ _ At Edge)as RootSite.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&end_&Read&Rest& ->).
destruct(YC4 _ _ _ _ _ _ _ _ _ RootSite Tail)as(v2&z&Read2&_&Parent&_).
rewrite Read in Read2;injection Read2 as<-.
destruct(YcFV en v Read)as(handle&old&Handle&Cell& ->).
unfold Ya in Handle;rewrite Hm in Handle;injection Handle as<-.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>destruct(YaE p q st end_ ret eq_refl Rest)as(before&Step&Store)end.
pose proof(reached_child _ _ _ _ _ _ Parent(seq_left_run _ _ _))as Site.
assert(Data':YKC(set_var(strlit "root")(ValWord old)en)h).
{ destruct Data as(hpv&o0&d0&root&sec&live&kinds&key&sz&Graph&Pair&More).
exists hpv,o0,d0,root,sec,live,kinds,key,sz;split;[exact Graph|split;[|exact More]].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pair. }
assert(HH:Ya(set_var(strlit "root")(ValWord old)en)(strlit "m")h)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hm).
assert(RR:Ya(set_var(strlit "root")(ValWord old)en)(strlit "root")old)by reflexivity.
destruct Args as(PtrE&LenE).
set(row:=set_var(strlit "root")(ValWord old)en)in*.
assert(Args':Ya row(strlit "vptr")ptr/\Ya row(strlit "vlen")len)by(unfold row,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct(separated_typed_setter_arm start row before h arr n old ptr len M B Site HH RR Cell Data' (join_indexed_root_fields row h(YcJr row h Data')Fields) (proj1 Args') (proj2 Args')Valid Nz Ven Size Internal Step)as(r&Hafter&Rafter&Node&Vafter).
exact(tracked_publish_full_index_handle before end_ h r ret arr n Hafter Rafter Node Vafter Size Store).
Qed.
End Qdz6.
Module Qdz7.
Import Base.
Import words.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qafe Qafd QafJ QaUg QaUd QaTo QN Qah Qaw QaOG Qdz6 Qdz5 QdyF QdyA Qdy7.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qaff.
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
- exact(Yab _ _ _ D).
- apply execution_internal_index_insertion.
Qed.
End Qdz7.
Module Qdz8.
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
Import Qao Qbb Qa6 Qf1.
Import Parameters.
Import ProtectedGlobal QnC.
Import Qaf1 QJ QQ QG QyZ.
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
Import QN QT QU QQ Qbb QaIo QnC QJ.
Import Parameters.
Import QyZ QJ QG QeN QaTa QdxE Qaf0.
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
Import QJ QU Qf1 Qaf QQ QaA QmQ Qb5 QbY QG Qgr QdK8 QdKD QnC Qfc.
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
Import Qaf QaN.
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
Import QN QT QU Qbb QaIo.
Import QnC QyZ QQ.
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
Import QN QT QU QaN QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB.
Import alignment.
Import QaP QnV Q0y QU.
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
Import QN QT QU QaN QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB.
Import alignment.
Import QaP QnV Q0y QU.
Import SourceSemantics.
Import QnC.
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
Import QN QT QU QaN QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB.
Import alignment.
Import QaP QnV Q0y QU.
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
Import QN QT QU QaN QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB.
Import alignment.
Import QaP QnV Q0y QU.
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
Import QN QT QU QaN QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB.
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
Import QN QT QU QaN QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB.
Import alignment.
Import QaP QnV Q0y QU.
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
Import QN QT QU QaN QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB.
Import alignment.
Import QaP QnV Q0y QU.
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
Import QN QT QU QaN QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB.
Import alignment.
Import QaP QnV Q0y QU.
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
Import QN QT QU QQ QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import Qb5 QaR Qe3 QU QaA QbY QT QN QQ QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd.
Import QsF QdIn.
Import IRBackCapDecoderItems Qab QdIq.
Import QaP Q87 QyZ QAd.
Import alist finite_map.
Import Qdc1 QoU Qrj Qbb.
Import QbIX Qbb QAd Q87 Qdc1 QQz QQ Qdc2 Qdc3 Qau Qdc4 QbJ.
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
Import QN QT QU QQ Qb5 QaA.
Import List Lia Bool.
Import Q0y Qdc6 Qdc5 QQz Qdc2 QdqV.
Import QdxF QdxG.
Import QdxF QdxG QdxH.
Import QdxF QdxG QdxH QdxI.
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
Import QN QT QU QaN QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB.
Import alignment.
Import QaP QnV Q0y QU.
Import SourceSemantics.
Import QnC.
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
Import QN QT QU QaN QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB.
Import alignment.
Import QaP QnV Q0y QU.
Import SourceSemantics.
Import QnC.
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
Import QN QT QU QaN QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB.
Import alignment.
Import QnC QyZ QdxF QdxG QdxH QdxI QdxJ.
Import Qaf0 QnC QdxL.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf6 QaTc QaTa QG SiteTracker QJ Qaf QT QN QU Qab QeN.
Import QQ Q0y QdxM QdxE QdxF QdxH QdyI.
Import ListNotations.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Definition Ylpj:=Yh guestFn_node_rlp.
Definition hash_code:=Yh guestFn_node_hash.
Definition root_code:=Yh guestFn_mpt_root.
Definition field_of i:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w i)]).
Definition Ylpk e:exp 64:=Cmp NotEqual e(panLang.Const(n2w 0)).
Definition Ylpl:prog 64:=match Ylpj with Dec _ _ _(Seq(If _ p _)_)=>p|_=>panLang.Skip end.
Definition Ylpm:prog 64:=match Ylpj with Dec _ _ _(Seq _(Seq _(Seq _ p)))=>p|_=>panLang.Skip end.
Definition Ylpn:prog 64:=panLang.Call(Some(None,None))(strlit "mpt_fail")[panLang.Const(n2w 2)].
Definition Ylpo:prog 64:=panLang.Call(Some(None,None))(strlit "_node_rlp_fill")[Var Local(strlit "node")].
Definition Ylpp:exp 64:=Ylpk(Var Local(strlit "cached")).
Definition Ylpq:exp 64:=Cmp Equal(field_of 0)(panLang.Const(n2w 0)).
Lemma Ylpr:Ylpj=Dec(strlit "cached")One(field_of 8)(Seq(If Ylpp Ylpl panLang.Skip)(Seq(If Ylpq Ylpn panLang.Skip)(Seq Ylpo Ylpm))).
Proof. vm_compute;reflexivity. Qed.
Definition hash_rest:prog 64:=match hash_code with Dec _ _ _(Seq _(DecCall _ _ _ _ p))=>p|_=>panLang.Skip end.
Lemma hash_shape:hash_code=Dec(strlit "cached")One(field_of 24)(Seq(If Ylpp(panLang.Return(Var Local(strlit "cached")))panLang.Skip)(DecCall(strlit "r")(Comb[One;One])(strlit "node_rlp")[Var Local(strlit "node")]hash_rest)).
Proof. vm_compute;reflexivity. Qed.
Definition Ylps:prog 64:=match root_code with Dec _ _ _(Seq(If _ p _)_)=>p|_=>panLang.Skip end.
Definition Ylpt:prog 64:=match root_code with Dec _ _ _(Seq _(DecCall _ _ _ _ p))=>p|_=>panLang.Skip end.
Lemma root_shape:root_code=Dec(strlit "root")One(panLang.Load One(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w 0)])) (Seq(If(Cmp Equal(Var Local(strlit "root"))(panLang.Const(n2w 0)))Ylps panLang.Skip)(DecCall(strlit "h")One(strlit "node_hash")[Var Local(strlit "root")]Ylpt)).
Proof. vm_compute;reflexivity. Qed.
Definition cell p:N:=match QdKD.cell_body QdqQ.YNf p with Some n=>n|None=>0 end.
Definition Ylpu:N:=Eval vm_compute in cell(If Ylpp Ylpl panLang.Skip)+cell(If Ylpq Ylpn panLang.Skip)+cell Ylpm.
Definition Ylpv:N:=Eval vm_compute in cell(If Ylpp(panLang.Return(Var Local(strlit "cached")))panLang.Skip)+cell hash_rest.
Definition Ylpw:N:=Eval vm_compute in cell(If(Cmp Equal(Var Local(strlit "root"))(panLang.Const(n2w 0)))Ylps panLang.Skip)+cell Ylpt.
Definition Ylpx:N:=Eval vm_compute in YloI+Ylpu+2000.
Definition Ylpy:N:=Eval vm_compute in Ylpx+Ylpv+2000.
Definition Ylpz:N:=Eval vm_compute in Ylpy+Ylpw+2000.
Print Ylpu.
Print Ylpv.
Print Ylpw.
Print Ylpz.
Lemma Ylq0:FLOOKUP Yi(strlit "_node_rlp_fill")=Some([(strlit "node",One)],(FB,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ylq1:FLOOKUP Yi(strlit "node_rlp")=Some([(strlit "node",One)],(Ylpj,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma Ylq2:FLOOKUP Yi(strlit "node_hash")=Some([(strlit "node",One)],(hash_code,One)).
Proof. vm_compute;reflexivity. Qed.
Section Root.
Context {F:Type}.
Local Abbreviation work:=(@Qb5.Ybr F).
Local Abbreviation top:=QG.entry_call.
Definition Ylq3(start:state 64 F):=YdOY start/\YbFk top start.
Lemma cells s p n:mapped s ->(match QdKD.cell_body QdqQ.YNf p with Some _=>true|None=>false end)=true ->cell p<=n ->work s p n.
Proof.
intros M Q B;apply piece;[exact M|];unfold cell in B;destruct(QdKD.cell_body QdqQ.YNf p);[apply N.leb_le;exact B|discriminate Q].
Qed.
Lemma Ylq4(s u:state 64 F)p:leaves p=true ->evaluate(If Ylpp p panLang.Skip,s)=(None,u) ->u=s.
Proof. intros L E;exact(proj1(passed _ _ _ _ L E)). Qed.
Theorem Ylq5(start s:state 64 F)h node:Ylq3 start ->reached top start Ylpj s ->mapped s ->Ya s(strlit "node")node ->typed_encoding_root s h node ->work s Ylpj Ylpx.
Proof.
intros(Setup&Sites)At M Nd Typed;rewrite Ylpr in At|-*.
refine(Qdc2.work_most s _(YloI+Ylpu+2000)_ _ _);[|vm_compute;discriminate].
refine(Qdc2.work_most s _ _ _(Qdc6.YNp s _ _ _ _(YloI+Ylpu+1500)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros c C;destruct(QdLG.loaded_word s(strlit "node")node 8 _ C Nd)as(cw& -> &Cell).
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ C eq_refl))as A1.
match goal with|-Qb5.Ybr ?st _ _=>set(a:=st)in*end.
assert(Ma:mapped a)by exact M.
assert(Na:Ya a(strlit "node")node)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(Side:cell(If Ylpp Ylpl panLang.Skip)+cell(If Ylpq Ylpn panLang.Skip)+cell Ylpm=Ylpu)by(vm_compute;reflexivity).
set(c1:=cell(If Ylpp Ylpl panLang.Skip))in Side;set(c2:=cell(If Ylpq Ylpn panLang.Skip))in Side;set(c3:=cell Ylpm)in Side.
refine(Qdc2.work_most a _ _ _(QQz.flat_seq a _ _ c1(YloI+c2+c3+1000)_ _)_);[apply cells;[exact Ma|vm_compute;reflexivity|apply N.le_refl]| |lia].
intros u1 E1;pose proof(Ylq4 a u1 Ylpl eq_refl E1)as ->.
refine(Qdc2.work_most a _ _ _(QQz.flat_seq a _ _ c2(YloI+c3+800)_ _)_);[apply cells;[exact Ma|vm_compute;reflexivity|apply N.le_refl]| |lia].
intros u2 E2;pose proof(YIu _ _ _ _(proj1 Ma)E2)as ->.
assert(A2:reached top start Ylpo a).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[exact A1|apply seq_right_run;exact E1]|apply seq_right_run;exact E2]|apply seq_left_run]. }
refine(Qdc2.work_most a _ _ _(QQz.flat_seq a _ _(YloI+100) (c3+100)_ _)_);[| |lia].
- refine(Qdc2.work_most a _ _ _(QQz.flat_call a _ _ _ YloI(or_intror eq_refl)_)_);[|vm_compute;discriminate].
intros b l r En;pose proof(reached_child _ _ _ _ _ _ A2(called_run _ _ _ _ _ _ _ En))as A3.
assert(Args:extra.OPT_MMAP(eval a)[Var Local(strlit "node")]=Some[ValWord node]).
{ unfold Ya in Na;cbn[extra.OPT_MMAP eval lookup_kvar];rewrite Na;reflexivity. }
destruct(entered a(strlit "_node_rlp_fill")_ b l r _ _ _ _(proj1 Ma)Ylq0 Args En)as(-> & ->).
destruct(Setup _ A3)as(Mx&Ax&Lx).
refine(YloM top start _ Sites A3 _).
exists h,node;split;[exact Mx|split;[exact Ax|split;[reflexivity|split;[exact Typed|exact Lx]]]].
- intros u U;apply cells;[exact(YI _ _ _ _ U Ma)|vm_compute;reflexivity|lia].
Qed.
Theorem Ylq6(start s:state 64 F)h node:Ylq3 start ->reached top start hash_code s ->mapped s ->Ya s(strlit "node")node ->typed_encoding_root s h node ->work s hash_code Ylpy.
Proof.
intros Ready At M Nd Typed;rewrite hash_shape in At|-*.
refine(Qdc2.work_most s _(Ylpx+Ylpv+2000)_ _ _);[|vm_compute;discriminate].
refine(Qdc2.work_most s _ _ _(Qdc6.YNp s _ _ _ _(Ylpx+Ylpv+1500)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros c C;destruct(QdLG.loaded_word s(strlit "node")node 24 _ C Nd)as(cw& -> &Cell).
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ C eq_refl))as A1.
match goal with|-Qb5.Ybr ?st _ _=>set(a:=st)in*end.
assert(Ma:mapped a)by exact M.
assert(Na:Ya a(strlit "node")node)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(Side:cell(If Ylpp(panLang.Return(Var Local(strlit "cached")))panLang.Skip)+cell hash_rest=Ylpv)by(vm_compute;reflexivity).
set(c1:=cell(If Ylpp(panLang.Return(Var Local(strlit "cached")))panLang.Skip))in Side;set(c3:=cell hash_rest)in Side.
refine(Qdc2.work_most a _ _ _(QQz.flat_seq a _ _ c1(Ylpx+c3+1000)_ _)_);[apply cells;[exact Ma|vm_compute;reflexivity|apply N.le_refl]| |lia].
intros u1 E1;pose proof(Ylq4 a u1(panLang.Return(Var Local(strlit "cached")))eq_refl E1)as ->.
pose proof(reached_child _ _ _ _ _ _ A1(seq_right_run _ _ _ _ E1))as A2.
refine(Qdc2.work_most a _ _ _(QQz.flat_bind a _ _ _ _ _ Ylpx(c3+100)_ _)_);[| |match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
- intros b l r En;pose proof(reached_child _ _ _ _ _ _ A2(bound_run _ _ _ _ _ _ _ _ _ En))as A3.
assert(Args:extra.OPT_MMAP(eval a)[Var Local(strlit "node")]=Some[ValWord node]).
{ unfold Ya in Na;cbn[extra.OPT_MMAP eval lookup_kvar];rewrite Na;reflexivity. }
destruct(entered a(strlit "node_rlp")_ b l r _ _ _ _(proj1 Ma)Ylq1 Args En)as(-> & ->).
exact(Ylq5 start _ h node Ready A3 M eq_refl Typed).
- intros b l r v z En Run;apply cells;[exact(YI _ _ _ _ Run Ma)|vm_compute;reflexivity|lia].
Qed.
Theorem root_work(start s:state 64 F)h:Ylq3 start ->reached top start root_code s ->mapped s ->Ya s(strlit "m")h ->typed_root_handle s h ->work s root_code Ylpz.
Proof.
intros Ready At M Hm Typed;rewrite root_shape in At|-*.
refine(Qdc2.work_most s _(Ylpy+Ylpw+2000)_ _ _);[|vm_compute;discriminate].
refine(Qdc2.work_most s _ _ _(Qdc6.YNp s _ _ _ _(Ylpy+Ylpw+1500)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros c C;destruct(QdLG.loaded_word s(strlit "m")h 0 _ C Hm)as(node& -> &Cell).
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ C eq_refl))as A1.
change(memory s(h+n2w 0)%w=panSem.Word node)in Cell;rewrite(proj1 WORD_ADD_0)in Cell.
match goal with|-Qb5.Ybr ?st _ _=>set(a:=st)in*end.
assert(Ma:mapped a)by exact M.
assert(Na:Ya a(strlit "root")node)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Side:cell(If(Cmp Equal(Var Local(strlit "root"))(panLang.Const(n2w 0)))Ylps panLang.Skip)+cell Ylpt=Ylpw)by(vm_compute;reflexivity).
set(c1:=cell(If(Cmp Equal(Var Local(strlit "root"))(panLang.Const(n2w 0)))Ylps panLang.Skip))in Side;set(c3:=cell Ylpt)in Side.
refine(Qdc2.work_most a _ _ _(QQz.flat_seq a _ _ c1(Ylpy+c3+1000)_ _)_);[apply cells;[exact Ma|vm_compute;reflexivity|apply N.le_refl]| |lia].
intros u1 E1;destruct(passed a u1 _ Ylps eq_refl E1)as(-> &G).
assert(Nz:node<>n2w 0).
{ destruct(guard_reads _ _ G)as(x&X&Nx);cbn[eval lookup_kvar]in X;unfold Ya in Na;rewrite Na in X;injection X as<-;exact Nx. }
assert(T:typed_encoding_root a h node).
{ destruct Typed as(hp&rootnode&live&kinds&Pool&Data&Read&Child);rewrite Cell in Read;injection Read as<-.
destruct Child as[Z|In];[contradiction|];exists hp,live,kinds;exact(conj Pool(conj Data In)). }
pose proof(reached_child _ _ _ _ _ _ A1(seq_right_run _ _ _ _ E1))as A2.
refine(Qdc2.work_most a _ _ _(QQz.flat_bind a _ _ _ _ _ Ylpy(c3+100)_ _)_);[| |match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
- intros b l r En;pose proof(reached_child _ _ _ _ _ _ A2(bound_run _ _ _ _ _ _ _ _ _ En))as A3.
assert(Args:extra.OPT_MMAP(eval a)[Var Local(strlit "root")]=Some[ValWord node]).
{ unfold Ya in Na;cbn[extra.OPT_MMAP eval lookup_kvar];rewrite Na;reflexivity. }
destruct(entered a(strlit "node_hash")_ b l r _ _ _ _(proj1 Ma)Ylq2 Args En)as(-> & ->).
exact(Ylq6 start _ h node Ready A3 M eq_refl T).
- intros b l r v z En Run;apply cells;[exact(YI _ _ _ _ Run Ma)|vm_compute;reflexivity|lia].
Qed.
End Root.
End Qdz8.
Module Qdz9.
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
Import QN QT QU QQ QaP QG QaT Qaq Qah Qaw Qke QbX Qb6 QcH QaEw QhS QaA Qap Qab Qw2 QdsR QY QJ QcN QcO QzR QfP QC5 QEb QahF Qafa.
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
Import QU QT Qbe Qb5 Qap QQ QN QbQ QbY QaA.
Import extra.
Import SourceSemantics Parameters.
Import list.
Import QJ Qw2 QuM QyD QdsR Qdwx.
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
Import Qao Qbb QaZ Qa6 Qf1.
Import Parameters.
Import ProtectedGlobal.
Import QJ QQ QY QG QyZ.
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
Import QY QN QT QU QQ Qbb QaZ QaIo QJ.
Import Parameters.
Import QyZ QJ QG Qaq QeN.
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
Import QJ QU QaZ Qf1 QQ Qap QaA QmQ Qb5 QbY QbQ Qbe QG QcN QcO Qgr QdK8 QdKD QdKE Qfc Qaw Qah Qdq QyA.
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
Import QaN.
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
Import QY QN QT QU Qbb QaZ QaIo.
Import QyZ QQ.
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
Import QN QT QY QU QaN QJ QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB.
Import alignment.
Import QaP QnV Q0y QU QaZ.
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
Import QN QT QY QU QaN QJ QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB.
Import alignment.
Import QaP QnV Q0y QU QaZ.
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
Import QN QT QY QU QaN QJ QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB.
Import alignment.
Import QaP QnV Q0y QU QaZ.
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
Import QN QT QY QU QaN QJ QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB.
Import alignment.
Import QaP QnV Q0y QU QaZ.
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
Import QN QT QY QU QaN QJ QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB.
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
Import QN QT QY QU QaN QJ QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB.
Import alignment.
Import QaP QnV Q0y QU QaZ.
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
Import QN QT QY QU QaN QJ QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB.
Import alignment.
Import QaP QnV Q0y QU QaZ.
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
Import QN QT QY QU QaN QJ QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB.
Import alignment.
Import QaP QnV Q0y QU QaZ.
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
Import Qap QN QT QU QQ Qbe QbQ QdW Qfc Qii QnQ Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import Qb5 QaR Qe3 QU QaA QbY Qap QT QN QQ QdW Qbe QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd.
Import QbQ Qbe QsF QdIn.
Import IRBackCapDecoderItems Qab QdIq.
Import QaP Q87 QyZ QAd.
Import alist finite_map.
Import Qdc1 QoU Qrj Qbb.
Import QbIX Qbb QAd Q87 Qdc1 QQz QQ Qdc2 Qdc3 Qau Qdc4 QbJ.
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
Import Qap QN QT QU QQ Qbe QbQ Qb5 QaA.
Import List Lia Bool.
Import Q0y Qdc6 Qdc5 QQz Qdc2 QdqV.
Import QdxF QdxG.
Import QdxF QdxG QdxH.
Import QdxF QdxG QdxH QdxI.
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
Import QN QT QY QU QaN QJ QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB.
Import alignment.
Import QaP QnV Q0y QU QaZ.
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
Import QN QT QY QU QaN QJ QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB.
Import alignment.
Import QaP QnV Q0y QU QaZ.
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
Import QN QT QY QU QaN QJ QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ QbX Qbb QqB.
Import alignment.
Import QyZ QdxF QdxG QdxH QdxI QdxJ.
Import QdxL.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaTc QG SiteTracker QJ Qaq QT QN QU Qaw Qah Qab QeN.
Import QcH Qb6 QQ Q0y QdxM QdyH QdxF QdxH QdyI.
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
Import Qb5 QaR Qe3 QU QaA QbY Qap QT QN QQ QdW QsF QBL QB1 QdJB Qkc Qp5 QdIq Qbe QbQ QbX QJ Qjf QcN QcO Qgr QyA QdrK QdPi QdKD Qaw QcH Qb6 Qdq QdsR Qdwt QdyK QY Qdyi Qdyj Qdyk Qdyu Qafa QafA QyD QdyT Qdz3 QdxM QdyH Qdz7 QdxH QdyI Qdz8.
Import ListNotations.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate.
  Theorem Ylq7:covered_starts(fun _ _ s0 k=>Y7p(set_clock k s0)).
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi YkKl)).
intros input ctxt s0 k(D&Funds&Output&Next&Steps&Writers&Arrays&Withdrawals&Layout).
unfold start_setup in D;set(start:=set_clock k s0)in*.
assert(Roots:YdXm start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n&Pot&_);exists n;exact Pot).
pose proof(YdyI input ctxt s0 k D Roots Next)as Records.
destruct(YhrV input ctxt s0 k D Output Layout Records)as(Sites&Zero).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yab _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
apply(YdVt input ctxt s0 k D Sites(Arrays Sites)).
exact(Withdrawals Sites).
Qed.
Theorem Ylq8:covered_starts(fun _ _ s0 k=>Ylq3(set_clock k s0)).
Proof.
refine(Ybn _ _ _(Yae _ _(Yae _ _ Ygi YcE)Ykb2)).
intros input ctxt s0 k((D&Facts)&Sites);split;[|exact Sites].
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Pairs&_).
pose proof(Yab _ _ _ D)as B.
destruct(Ygb(set_clock k s0)M B(Ygc _(proj1 M)Pairs))as(Un&P).
intros e At;destruct(YdOy _ e M B Un P At)as(Me&Ae&_&Le);exact(conj Me(conj Ae Le)).
Qed.
Local Opaque Yi source_work.
Definition Ylq9:=Yh guestFn_build_mpt_indexed.
Definition root_call:prog 64:=panLang.Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "m");Var Local(strlit "out")].
Definition YlqA:prog 64:=match Ylq9 with DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Seq _(Seq _ p))))=>p|_=>panLang.Skip end.
Lemma Ya3r:Ylq9=DecCall(strlit "mark")One(strlit "heap_mark")[](DecCall(strlit "m")One(strlit "mpt_new")[panLang.Const(n2w 0);panLang.Const(n2w 0)] (Dec(strlit "i")One(panLang.Const(n2w 0))(Seq ridge(Seq root_call YlqA)))).
Proof. vm_compute;reflexivity. Qed.
Definition mark_fee:N:=Eval vm_compute in call_price(strlit "heap_mark").
Definition YlqB:N:=Eval vm_compute in call_price(strlit "mpt_new").
Lemma YlqC:YaN QdqQ.YNf(strlit "heap_mark")=Some mark_fee/\YaN QdqQ.YNf(strlit "mpt_new")=Some YlqB.
Proof. vm_compute;split;reflexivity. Qed.
Definition YlqD:N:=YF ridge.
Definition YlqE:N:=(340+set_price)+YlqD+(YlqD+row_fee nibble_price)*(1+10485760).
Definition YlqF:N:=Eval vm_compute in mark_fee+YlqB+cell YlqA.
Definition YlqG:N:=Eval vm_compute in YlqE+Ylpz+YlqF+2000.
Print YlqG.
Print trie_price.
Lemma root_known:FLOOKUP Yi(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(root_code,One)).
Proof. vm_compute;reflexivity. Qed.
Section Builder.
Context {F:Type}.
Local Abbreviation work:=(@Qb5.Ybr F).
Local Abbreviation top:=QG.entry_call.
Definition YlqH(start:state 64 F):Prop:=forall en site caller args,reached top start Ylq9 en ->lreach Ylq9 en site caller ->YN site(strlit "mpt_root")args ->exists mark,Ya caller(strlit "m")mark/\typed_root_handle caller mark.
Lemma shaped_bind(s:state 64 F)key sh f args q a b: (forall body ls rt,QJ.entry_call s f args body ls rt ->work(set_locals ls(dec_clock s))body a) -> (forall body ls rt v z,QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->shape_of v=sh ->shape_of v=rt ->work(set_var key v(set_locals(locals s)z))q b) ->work s(DecCall key sh f args q) (YF(DecCall key sh f args q)+(a+b)).
Proof.
intros P Q r t k E good W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;apply N.add_le_mono_l,N.le_0_l].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;apply N.add_le_mono_l,N.le_0_l].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(P _ _ _ En)as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaD YF body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Bd _ _ _ B Good J)as X.
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;try solve[injection W as<-;lazymatch goal with|-?m+(_+0)<=_=>change(m+(j+0)<=m+(a+b))end;lia].
destruct(andb _ _)eqn:Sh;[|injection W as<-;lazymatch goal with|-?m+(_+0)<=_=>change(m+(j+0)<=m+(a+b))end;lia].
apply andb_true_iff in Sh as(Sh1&Sh2);apply bool_decide_spec in Sh1;apply bool_decide_spec in Sh2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaD YF q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;injection E as<- <-;pose proof(Q _ _ _ _ _ En B Sh1 Sh2 o2 y h Qe good Hw)as X2 end.
injection W as<-;lazymatch goal with|-?m+_<=_=>change(m+(j+h)<=m+(a+b))end;lia.
Qed.
Theorem builder_work(start en:state 64 F):Ylq3 start ->YlqH start ->Yb0 top start ridge YlqE ->reached top start Ylq9 en ->mapped en ->work en Ylq9 YlqG.
Proof.
intros Ready Handles Loop At M;destruct YlqC as(Pm&Pn);pose proof(lr0 Ylq9 en)as L0.
rewrite Ya3r in L0 at 2;rewrite Ya3r at 1.
refine(Qdc2.work_most en _(YlqE+Ylpz+(mark_fee+YlqB+cell YlqA)+2000)_ _ _);[|vm_compute;discriminate].
refine(Qdc2.work_most en _ _ _(shaped_bind en _ _ _ _ _ mark_fee(YlqE+Ylpz+(YlqB+cell YlqA)+1800)_ _)_);[| |match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
{ intros b l r En;exact(QdqV.body_at _(QdqQ.Ylc2 F)en _ _ b l r _ M Pm En). }
intros b1 l1 r1 v1 z1 En1 Run1 Sa1 Sb1;pose proof(YI _ _ _ _ Run1 M)as M1.
pose proof(lrs _ _ _ _ _ _ L0(l_cont _ _ _ _ _ _ _ _ _ _ _ En1 Run1 Sa1 Sb1))as L1.
match goal with|-Qb5.Ybr ?st _ _=>set(a:=st)in*end.
assert(Ma:mapped a)by exact M1.
refine(Qdc2.work_most a _ _ _(shaped_bind a _ _ _ _ _ YlqB(YlqE+Ylpz+cell YlqA+1600)_ _)_);[| |match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
{ intros b l r En;exact(QdqV.body_at _(QdqQ.Ylc2 F)a _ _ b l r _ Ma Pn En). }
intros b2 l2 r2 v2 z2 En2 Run2 Sa2 Sb2;pose proof(YI _ _ _ _ Run2 Ma)as M2.
pose proof(lrs _ _ _ _ _ _ L1(l_cont _ _ _ _ _ _ _ _ _ _ _ En2 Run2 Sa2 Sb2))as L2.
match goal with|-Qb5.Ybr ?st _ _=>set(c:=st)in*end.
assert(Mc:mapped c)by exact M2.
refine(Qdc2.work_most c _ _ _(Qdc6.YNp c _ _ _ _(YlqE+Ylpz+cell YlqA+1400)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros v V;cbn[eval]in V;injection V as<-.
pose proof(lrs _ _ _ _ _ _ L2(l_dec(strlit "i")One(panLang.Const(n2w 0)) (Seq ridge(Seq root_call YlqA))c(ValWord(n2w 0))eq_refl eq_refl))as L3.
match goal with|-Qb5.Ybr ?st _ _=>set(d:=st)in*end.
assert(Md:mapped d)by exact M2.
pose proof(lrs _ _ _ _ _ _ L3(l_seql _ _ _))as L4.
refine(Qdc2.work_most d _ _ _(QQz.flat_seq d _ _ YlqE(Ylpz+cell YlqA+1200)_ _)_);[| |lia].
{ intros r t k E Nt W;exact(Loop d r t k(reached_trans top start en Ylq9 At _ _(Yaa _ _ _ _ L4))Md E Nt W). }
intros u Eu;pose proof(YI _ _ _ _ Eu Md)as Mu.
pose proof(lrs _ _ _ _ _ _(lrs _ _ _ _ _ _ L3(l_seqr _ _ _ _ Eu))(l_seql _ _ _))as L5.
destruct(Handles en root_call u _ At L5(conj eq_refl eq_refl))as(mark&Hm&Typed).
refine(Qdc2.work_most u _ _ _(QQz.flat_seq u _ _(Ylpz+100) (cell YlqA+100)_ _)_);[| |lia].
- refine(Qdc2.work_most u _ _ _(QQz.flat_call u _ _ _ Ylpz(or_intror eq_refl)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros b l r En;pose proof(reached_child _ _ _ _ _ _(reached_trans top start en Ylq9 At _ _(Yaa _ _ _ _ L5))(called_run _ _ _ _ _ _ _ En))as A5.
pose proof En as(vs&Args&_);cbn[extra.OPT_MMAP]in Args.
assert(Ev:eval u(Var Local(strlit "m"))=Some(ValWord mark))by exact Hm.
rewrite Ev in Args;destruct(eval u(Var Local(strlit "out")))as[o|]eqn:Out;[|discriminate Args].
assert(A2:extra.OPT_MMAP(eval u)[Var Local(strlit "m");Var Local(strlit "out")]=Some[ValWord mark;o])by(cbn[extra.OPT_MMAP];rewrite Ev,Out;reflexivity).
destruct(entered u(strlit "mpt_root")_ b l r _ _ _ _(proj1 Mu)root_known A2 En)as(-> & ->).
exact(root_work start _ mark Ready A5 Mu eq_refl Typed).
- intros y Y;apply cells;[exact(YI _ _ _ _ Y Mu)|vm_compute;reflexivity|lia].
Qed.
End Builder.
Theorem YlqI:phase_ok PayloadTrie YlqG.
Proof.
refine(Ybn _ _ _(Yae _ _(Yae _ _(Yae _ _ Ygi(Yae _ _ YcE live_inputs)) (Yae _ _ covered_setter_returns(Yae _ _ sharp_set sharp_root)))(Yae _ _ Ylq8 Ylq7))).
intros input ctxt s0 k(((D&Facts&Live)&Setter&U&R)&Ready&Entries).
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as B.
destruct(Ygb(set_clock k s0)M B(Ygc _(proj1 M)Sites))as(Un&P).
intros s r t w At Ms E Nt W.
refine(builder_work(set_clock k s0)s Ready _ _ At Ms r t w E Nt W).
- intros en site caller args A L C;exact(reached_builder_root_handle input ctxt s0 k en site caller args D Sites(initialized_execution_index_rows input ctxt s0 k D)Entries A L C).
- pose proof(Yc9d _ _ _ _ U R)as Env.
refine(Qdwx.ridge_return_budget _ _(row_fee nibble_price) (340+set_price)_ _ _).
+exact(continuing_cost _ _ M B(priced_rows_via_setter _ _ _ _ _ D Setter)).
+intros st Here;split;[exact(YlgO _ _ 0 M B Un P(N.le_0_l _)Here)|exact(Live st Here)].
+exact(YND _ _ _ _ Env Yhf _(YSo _) (Yc9g set_price root_price)).
Qed.
End Qdz9.
Module QdzA.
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
Import QaR Qe3 QaA QbY QT QN QdW QsF QBL QB1 QdJB Qkc Qp5 QdIq Qbe QbQ QdJD QbX QJ Qjf QcO Qgr QdJE QyA QdrK QdPi QdKD QoO QyD.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Import Qaw QcH Qb6 Qdq Qdwt QdyK QdyL QdyM QdyN QdyO QdyS QdyR Qac QWx Qku QY Qdyk.
  Import Qdz3 Qdz9.
  Definition YlqJ:list(mlstring*N):=(strlit "build_mpt_indexed",YlqG)::trie_tops++trie_layers.
Definition YlqK:=(strlit "compute_requests_hash",Qdw1.requests_hash_price)::(strlit "encode_execution_requests",requests_cost)::(strlit "encode_withdrawal_rlp",withdrawal_cost)::YlqJ.
Lemma YlqL:Y2Z YlqK.
Proof.
refine(YRa _ _ _ _ _ _ _ QdJE.requests_decl(Ybn _ _ _ Ygi)).
2:{ intros input ctxt s0 k _;apply YdP;exact(Qdw1.requests_hash_work _). }
refine(YRa _ _ _ _ _ _ _ requests_known(Ybn _ _ _ Ygi)).
2:{ intros input ctxt s0 k _;apply YdP;exact(Ykb1 _ _ _ _(Ykb7 _)requests_checked). }
refine(YRa _ _ _ _ _ _ _ YkvX(Ybn _ _ _ Ygi)).
2:{ intros input ctxt s0 k _;apply YdP;exact(YkvW _). }
exact(YRa _ _ _ _ _ _ trie_env_covered trie_decl YlqI).
Qed.
Definition YlqM:=Qdyx.enc_table|+ (strlit "block_rlp_length",Qdz2.length_price).
Lemma YlqN F:@Ydp F(YaN YlqM).
Proof.
refine(YlN _ _ _ _ _ _(Qdyx.YlpU F)_(Qdz2.Ylpg F)).
vm_compute;reflexivity.
Qed.
Definition YlqO f:=if bool_decide(f=strlit "block_rlp_length")then YaN YlqM f else if bool_decide(f=strlit "compute_requests_hash")then Some req_limit else over YlqK f.
Definition YlqP:=Eval vm_compute in match normal_quote_using YloR YlqO(Yh guestFn_payload_header)with Some k=>k|None=>0 end.
Print YlqP.
Lemma YlqQ:normal_quote_using YloR YlqO(Yh guestFn_payload_header)=Some YlqP.
Proof. vm_compute;reflexivity. Qed.
Theorem YlqR:phase_ok Header YlqP.
Proof.
refine(Ybn _ _ _(Yae _ _(Yae _ _ Ygi YcE)YlqL)).
intros input ctxt s0 k((D&Facts)&Env).
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as B.
destruct(Ygb(set_clock k s0)M B(Ygc _(proj1 M)Sites))as(Un&P).
set(body0:=Yh guestFn_payload_header).
intros start out fin cost AtH Mh.
assert(Prices:Yik body0 start YlqO).
{ intros f ps p sh n Decl;unfold YlqO;destruct(bool_decide(f=strlit "block_rlp_length"))eqn:Len.
{ intros Fee;apply YdP;exact(YlqN _ _ _ _ _ _ Decl Fee). }
destruct(bool_decide(f=strlit "compute_requests_hash"))eqn:Test.
- apply bool_decide_spec in Test;rewrite Test in Decl;intros[= <-].
rewrite QdJE.requests_decl in Decl;injection Decl as _<- _.
intros en r t j Path Me.
destruct(Y5d _ _ _ no_hash _ _ YloV start en _(proj1 Mh)Path hash_marked)as(v&V&Tail).
pose proof(cut_path_reaches _ _ _ _ _ V)as Rv.
pose proof(reached_trans _ _ _ _ _ _ AtH Rv)as Full.
destruct(Yloa _ v 0 M B Un P(N.le_0_l _)Full)as(hp&fp&sp& (H&_) &Low&Cap&_).
exact(YloS en Me(Ylob v en hp(path_mapped _ _ _ _ M Full)H Cap Tail)r t j).
- intros Fee st r t j At;exact(Env _ _ _ _ _ Decl Fee st r t j(reached_trans _ _ _ _ _ _ AtH At)). }
refine(YVI _ _ _ _ Prices _ _ _ YlqQ start out fin cost(reached_root _ _)Mh).
unfold Yh;cbn[guestFn_payload_header body reached_loops].
repeat split;intros extra Q;injection Q as<-.
intros st r t j At Map E Nt W.
destruct(YloQ _ st 0 M B Un P(N.le_0_l _) (reached_trans _ _ _ _ _ _ AtH At))as(hp&fp&sp& (H&_) &Low&Cap&_).
exact(wd_loop_price st t hp r j Map H Low Cap E Nt W).
Qed.
Print YlqP.
Print payload_price.
End QdzA.
Module QdzB.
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
Import QaR Qe3 QaA QbY QT QN QQ QdW QsF QBL QB1 QdJB Qkc Qp5 QdIq QbX Qsl QJ Qjf Qgr QdPi QdKD QyD.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import QdPj QmH QG QaV QdSi QdSj Qdvz.
  Import Qdw2 QcL QbX Qb2 Qgr QaD.
Definition silent(_:exp 64)(_:prog 64):option N:=None.
Lemma silent_checks {F} root(start:state 64 F):forall p,reached_loops root start silent p.
Proof.
fix IH 1;intro p;destruct p;cbn[reached_loops];try exact I;try solve[split;apply IH|apply IH|intros n H;discriminate].
destruct o as[[dst[[tag[key h]]|]]|];try exact I;apply IH.
Qed.
Definition from_beacon(n:N)(p:prog 64):option N:=if YkW "process_unchecked_system_transaction" p then Some n else None.
Example one_cut n:marked_regions(from_beacon n)Yi5=[(YaO,n)].
Proof. reflexivity. Qed.
Definition pre_quote n:=region_quote(from_beacon n)silent block_known Yi5.
Theorem priced_head(start:state 64 HostMemory.HostMemory)n k:Yb0 QG.entry_call start YaO n ->region_quote(from_beacon n)silent block_known Yi5=Some k ->Yb0 QG.entry_call start Yi5 k.
Proof.
intros R Q;refine(Y4f(from_beacon n)silent block_known(reached QG.entry_call start)(fun _=>true)_ _ Yi5 k _ _ Q).
- intros p s q u _ _ T Step;exact(reached_child _ _ _ _ _ _ T Step).
- intros f ps p sh z D H;apply(YdP QG.entry_call start);exact(block_known_sound _ _ _ _ _ _ D H).
- apply YSN;rewrite one_cut;intros q m[E|[]];injection E as<- <-;exact R.
- apply loops_checks,silent_checks.
Qed.
Theorem YlqS(start:state 64 HostMemory.HostMemory)cost:let root:=QG.entry_call in mapped start ->Yb0 root start YvU bloom_call_price ->YanW root start cost ->forall p n,region_quote bloom_marks silent(known_env cost)p=Some n ->Yb0 root start p n.
Proof.
intros root M Bloom Calls p0 n0 Quote.
refine(Y4f bloom_marks silent(known_env cost)(reached root start)(fun _=>true)_ _ p0 n0 _ _ Quote).
- intros p s q u _ _ R Step;exact(reached_child _ _ _ _ _ _ R Step).
- intros f ps p sh n D;unfold known_env;destruct(existsb(fun k=>bool_decide(f=k))YanL)eqn:H.
+intros[= <-];apply existsb_exists in H as(k&Mem&Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+intro Q;apply(YdP root start);exact(block_known_sound _ _ _ _ _ _ D Q).
- apply marked_regions_hold;intros q n Q s r t k At Ms E Ok W;unfold bloom_marks in Q;destruct(YCI q)eqn:Mk;[injection Q as<-|discriminate Q].
pose proof(Yc3 YCI _ _ _ _(proj1 M)At Mk)as In;change(List.In q(YeI YCI QG.entry_call))in In;rewrite Yl30 in In;destruct In as[<-|[]].
exact(Bloom s r t k At Ms E Ok W).
- apply loops_checks,silent_checks.
Qed.
End QdzB.
Module QdzC.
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
Import QaR Qe3 QaA QbY Qap QT QN QQ QdW QsF QBL QB1 QdJB Qkc Qp5 QdIq QbX Qsl QJ Qjf Qgr QdPi QdKD QyD.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import QdPj QmH QG QdSa QdSi QdSj Qdvz.
  Import Qdw2 QcL QbX Qb2 Qgr QdzB QdPV.
Definition request_name:=strlit "process_general_purpose_requests".
Definition request_program:=Yh guestFn_process_general_purpose_requests.
Definition system_name:=strlit "process_unchecked_system_transaction".
Definition ordinary c:=region_quote bloom_marks silent(known_env c).
Definition item c a d(p:prog 64):=match p with|panLang.Call(Some(None,None))f _=>if bool_decide(f=system_name)then Some(YF p+(a+0))else if bool_decide(f=request_name)then Some(YF p+(d+0))else ordinary c p|_=>ordinary c p end.
Fixpoint pool(c:mlstring->N)(a b d:N)(fuel:nat)(p:prog 64):option N:=match fuel,p with|O,_=>ordinary c p|Datatypes.S j,Seq(While _ _)q=>YiW 1(Yog(Some b)(pool c a b d j q)) |Datatypes.S j,Seq l q=>YiW 1(Yog(item c a d l)(pool c a b d j q)) |Datatypes.S j,Dec _ _ _ q=>YiW(YF p)(pool c a b d j q) |_,_=>None end.
Section Block.
Variable start:state 64 HostMemory.HostMemory.
Variables(c:mlstring->N)(C a b d:N).
Hypothesis M:mapped start.
Hypothesis Bloom:Yb0 QG.entry_call start YvU bloom_call_price.
Hypothesis Calls:YanW QG.entry_call start c.
Hypothesis Sys:YbF C QG.entry_call start YvC a.
Hypothesis Req:YbF C QG.entry_call start request_program d.
Hypothesis Tx:YbF C QG.entry_call start Yen b.
Definition enough p v:=forall n,v=Some n ->YbF C QG.entry_call start p n.
Lemma ordinary_ok p:floor_ok p=true ->enough p(ordinary c p).
Proof.
intros Fl n Q;apply Ys1;[exact Fl|exact(YlqS start c M Bloom Calls p n Q)].
Qed.
Lemma item_ok p:floor_ok p=true ->enough p(item c a d p).
Proof.
intros Fl;destruct p;try exact(ordinary_ok _ Fl).
destruct o as[[dst h]|];try exact(ordinary_ok _ Fl).
destruct dst;try exact(ordinary_ok _ Fl);destruct h;try exact(ordinary_ok _ Fl).
cbn[item];destruct(bool_decide(m=system_name))eqn:D.
2:{ destruct(bool_decide(m=request_name))eqn:R;[|exact(ordinary_ok _ Fl)].
apply bool_decide_spec in R;subst;intros n[= <-].
apply paid_call.
- intros ps p sh Decl.
assert(E:FLOOKUP Yi request_name=Some([], (request_program,One)))by(vm_compute;reflexivity).
rewrite E in Decl;injection Decl as _<- _;exact Req.
- unfold floor_ok in Fl;apply Bool.andb_true_iff in Fl as[F _];apply Bool.andb_true_iff in F;exact(proj2 F).
- intros;discriminate. }
apply bool_decide_spec in D;subst;intros n[= <-].
apply paid_call.
- intros ps p sh Decl.
assert(E:FLOOKUP Yi system_name=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(YvC,One)))by(vm_compute;reflexivity).
rewrite E in Decl;injection Decl as _<- _;exact Sys.
- unfold floor_ok in Fl;apply Bool.andb_true_iff in Fl as[F _];apply Bool.andb_true_iff in F;exact(proj2 F).
- intros;discriminate.
Qed.
Lemma seq_ok l q x y:enough l x ->enough q y ->enough(Seq l q)(YiW 1(Yog x y)).
Proof.
intros L R n;destruct x as[i|],y as[j|];try discriminate;intros[= <-];exact(paid_seq C QG.entry_call start l q i j(L i eq_refl)(R j eq_refl)).
Qed.
Lemma pool_seq l q j:(match l with While _ _=>false|_=>true end)=true ->floor_ok l=true ->enough q(pool c a b d j q)->enough(Seq l q)(pool c a b d(Datatypes.S j) (Seq l q)).
Proof. intros K F Q;pose proof(seq_ok _ _ _ _(item_ok _ F)Q)as B;destruct l;try discriminate;exact B. Qed.
Lemma pool_dec k sh e q j:enough q(pool c a b d j q)->enough(Dec k sh e q)(pool c a b d(Datatypes.S j) (Dec k sh e q)).
Proof.
intros Q n;cbn[pool];destruct(pool c a b d j q)as[x|]eqn:E;try discriminate;intros[= <-];exact(paid_dec C QG.entry_call start k sh e q x(Q x eq_refl)).
Qed.
Lemma YlqT p:floor_ok p=true ->enough p(pool c a b d O p).
Proof. intro F;destruct p;exact(ordinary_ok _ F). Qed.
Lemma pool_loop q j:enough q(pool c a b d j q) ->enough(Seq Yen q)(pool c a b d(Datatypes.S j) (Seq Yen q)).
Proof. intro Q;refine(seq_ok Yen q(Some b)_ _ Q);intros n[= <-];exact Tx. Qed.
Local Opaque pool enough.
Theorem pool_ok:enough YaO(pool c a b d 15%nat YaO).
Proof.
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_dec.
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_dec.
apply pool_dec.
apply pool_loop.
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply YlqT;vm_compute;reflexivity.
Qed.
End Block.
End QdzC.
Module QdzD.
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
Import QG Qg1 QN QT QJ Qa3f QbX Qsl QcN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qgr.
Definition combined(p:prices)block:=p Attempt+p Init+p Header+block.
Definition YlqU(p:prices)n:=covered_starts(fun _ _ s0 k=>YanW QG.entry_call(set_clock k s0)(Y2Q p) ->Yb0 QG.entry_call(set_clock k s0)Yi5 n).
End QdzD.
Module QdzE.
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
Import QN QT QU Qam QZ QaH QaM Qa6 QlW Qvs QQ Qae Qad Qbb QqB Qaa Qf4 QaB QQI QaP.
Import alignment.
Import list.
Import Qvs QQ Qae Qad Qbb QqB Qaa QaB.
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
Import QcT QeN QJ SiteTracker QU QG QQ QN QT Qad Qae.
Import QaM QaH Qam QZ Qgs Qag Qaa QaP QbX Qc4 QT3 Qgv QaN Qab QWS Qbc.
Import QSe QQI Qf4 Qvs.
Import QRZ QaK QcX QaB Qsy QaZ Qc8 QbB QQc QLz.
Import QZX.
Import QdT3 QaB7 QcJ5 Qlf Qam QaH QaM QcX QaB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Definition good_rows {F}(Good:word 64->Prop)(s:state 64 F)(d:word 64)(n:N):=forall i,i<n ->exists w,Yj s d(8*i)=Word w/\Good w.
Definition list_state {F}(Good:word 64->Prop)(s:state 64 F)(l:word 64):=exists hp d n c,Yn s hp/\aligned 3 hp/\w2n hp<=w2n Yy/\Ye4 s l d n c/\0<c/\n<=c/\ w2n l+24<=w2n d/\w2n d+8*c<=w2n hp/\((n=0 \/aligned 3 d) /\w2n l+8*c<=w2n d+128/\ (exists exponent:N,c=2^exponent)) /\good_rows Good s d n.
Lemma slot_base_aligned(base:word 64)n:w2n base+n*8<dimword 64 ->aligned 3(base+n2w n*n2w 8)%w ->aligned 3 base.
Proof.
intros Fit A;apply aligned_w2n in A;apply aligned_w2n.
rewrite word_mul_n2w,Yo in A by exact Fit.
change(2^3)with 8 in*;rewrite N.Div0.mod_add in A;exact A.
Qed.
Theorem pushed_list_state {F}(s z t:state 64 F)(Good:word 64->Prop)l key e rv value:mapped s ->list_state Good s l ->evaluate(Yh guestFn_lst_push,YMv s l)=(Some(panSem.Return rv),z) ->let writer:=set_var key rv(set_locals(locals s)z)in eval writer e=Some(ValWord value) ->Good value ->evaluate(Store(Var Local key)e,writer)=(None,t) ->list_state Good t l.
Proof.
intros M(hp&data&n&cap&Heap&AlH&Limit&Words&Pos&Size&Header&End& (AlD&Space&Pow) &Rows)Run.
assert(Fit:16*cap<dimword 64)by(change(w2n Yy)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct Words as(B&Len&K).
destruct(Ye8W(YMv s l)z l hp n cap 8 rv M Heap Limit ltac:(lia)Size ltac:(lia)eq_refl eq_refl Len K Run)as(Frontier&Gain).
assert(Old:forall i,i<n ->Yj z(if n<?cap then data else hp)(8*i)=Yj s data(8*i)).
{ intros i I;destruct(n<?cap)eqn:Room.
- apply N.ltb_lt in Room.
assert(Lt:w2n(n2w n:word 64)<w2n(n2w cap:word 64))by(rewrite !w2n_n2w,!N.mod_small by lia;lia).
destruct(YcMq(YMv s l)z l data(n2w n) (n2w cap) (n2w 8)rv eq_refl eq_refl B Len K Lt Run)as(_&_&Keep).
unfold Yj;rewrite Keep;[reflexivity|].
intro Clash;apply(f_equal w2n)in Clash;pose proof(w2n_lt hp);rewrite !Yo in Clash by lia;lia.
- apply N.ltb_ge in Room;assert(Eq:cap=n)by lia;subst cap.
destruct AlD as[Z|AlD];[lia|].
rewrite(N.mul_comm 8 i).
refine(Yl3T(YMv s l)z l hp n rv M Heap Limit Fit eq_refl eq_refl Len K data B AlD AlH(or_introl End)_ _ Pos Run i I);pose proof(w2n_lt hp);lia. }
destruct(YdU4 s z l data hp n cap rv M Heap Limit Fit Size(conj B(conj Len K))Run)as(-> &New&Span).
intros writer Val Gv Write.
destruct(YbS writer t(Var Local key)e _ value(YaT _ _ _)Val Write)as(Dom&At&Keep).
set(base:=if n<?cap then data else hp)in*;set(capacity:=if n<?cap then cap else 2*cap)in*.
set(stop:=if n<?cap then hp else Yac hp(n2w(8*cap*2)))in*.
assert(AlSlot:aligned 3(base+n2w n*n2w 8)%w).
{ apply YbYa;pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dz.
change(memaddrs writer)with(memaddrs z)in Dom;rewrite Dz in Dom.
change(memaddrs(YMv s l))with(memaddrs s)in Dom;rewrite(proj2 M)in Dom;exact Dom. }
assert(AlStop:aligned 3 stop)by(unfold stop;destruct(n<?cap);[exact AlH|exact(Yl7 _ _)]).
assert(Shape:0<capacity/\n+1<=capacity/\w2n l+24<=w2n base/\w2n base+8*capacity<=w2n stop/\w2n stop<=w2n Yy).
{ unfold base,capacity,stop in*;destruct(n<?cap)eqn:Test; [apply N.ltb_lt in Test|apply N.ltb_ge in Test];repeat split;lia. }
destruct Shape as(Pos' &Size' &Head' &End' &Lim').
pose proof(w2n_lt stop).
assert(Index:w2n(base+n2w n*n2w 8)%w=w2n base+n*8)by(rewrite word_mul_n2w,Yo by lia;reflexivity).
exists stop,base,(n+1),capacity;split.
{ unfold Yn;rewrite(proj2(Ybl _ _ _ _ Write));exact Frontier. }
split;[exact AlStop|split;[exact Lim'|split]].
{ destruct New as(B' &N' &K');unfold Ye4,Yj in*.
split;[|split];rewrite Keep;try assumption;intro Clash;apply(f_equal w2n)in Clash;rewrite Index,Yo in Clash by lia;lia. }
split;[exact Pos'|split;[exact Size'|split;[exact Head'|split;[exact End'|split]]]].
{ split;[right;apply(slot_base_aligned base n);[lia|exact AlSlot]|].
split;[unfold base,capacity;destruct(n<?cap);lia|].
unfold capacity;destruct(n<?cap);[exact Pow|].
destruct Pow as(expo& ->);exists(N.succ expo);rewrite N.pow_succ_r' by lia;reflexivity. }
intros i I;destruct(N.eq_dec i n)as[->|Ne].
- exists value;split;[|exact Gv].
unfold Yj;rewrite<-At;f_equal;rewrite word_mul_n2w,N.mul_comm;reflexivity.
- destruct(Rows i ltac:(lia))as(w&Cell&G);exists w;split;[|exact G].
rewrite<-Cell,<-(Old i ltac:(lia));unfold Yj;apply Keep.
intro Clash;apply(f_equal w2n)in Clash;rewrite Index,Yo in Clash by lia;lia.
Qed.
Lemma loaded_cell {F}(s:state 64 F)e p w:eval s e=Some(ValWord p) ->eval s(panLang.Load One e)=Some(ValWord w) ->memory s p=Word w.
Proof.
intros E R;cbn[eval]in R;rewrite E in R;cbn[ValWord mem_load mem_load_f is_wf_shape]in R.
destruct(classical_dec _)in R;[|discriminate R];injection R as R;destruct(memory s p);congruence.
Qed.
  Section Loop.
Context {F:Type}(Good:word 64->Prop)(P:footprint)(s0:state 64 F)(bo l lp:word 64)(c0:N).
Let Kept_word:=fun a:word 64=>P a \/Qcr1.Yqn a.
Hypothesis Source:forall i,i<c0 ->Kept_word(lp+n2w(i*8))%w/\exists w,Yj s0 lp(i*8)=Word w/\Good w.
Hypothesis Small:c0<4611686018427387904.
Hypothesis Cell:P(bo+n2w 40)%w.
Definition loop_inv(u:state 64 F):=mapped u/\FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\ Yao u bo 40 l/\YDa u l P/\(forall a,Kept_word a ->memory u a=memory s0 a) /\list_state Good u l/\ Ya u(strlit "lp")lp/\Ya u(strlit "nl")(n2w c0) /\exists j,j<=c0/\Ya u(strlit "i")(n2w j).
Lemma loop_row u t w:loop_inv u ->eval u(Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "nl")))=Some(ValWord w) ->w<>n2w 0 ->evaluate(Ywr,u)=(None,t) ->loop_inv t.
Proof.
intros(M&Bo&Slot&Live&Old&State&Lp&Nl&j&Jc&Ij)Test Nz Run.
assert(Lt:j<c0).
{ pose proof(Yhsg u _ _ _ _ _ Ij Nl Test Nz)as L.
rewrite small_less,!w2n_n2w,!N.mod_small in L by(rewrite ?w2n_n2w,?N.mod_small;change(dimword 64)with 18446744073709551616;lia).
apply N.ltb_lt in L;exact L. }
destruct(YfCy u t bo l P M Bo Slot Live Run)as(LiveT&Kept0).
assert(Kept:forall a,Kept_word a ->memory t a=memory u a).
{ intros a[A|A];[exact(Kept0 a A)|exact(Qcr1.YjDA u t bo l P a M Bo Slot Live Run A)]. }
assert(Locals:forall k,QcT.keeps_local k Ywr=true ->FLOOKUP(locals t)k=FLOOKUP(locals u)k)by(intros k K;exact(QcT.YeJ k(Ywr,u)K _ _ Run(or_introl eq_refl))).
pose proof(YI _ _ _ _ Run M)as Mt.
assert(BoT:FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo)).
{ rewrite(Yap _ _(proj1 block_output_name_checked) (_,u) (proj1 M) (eq_refl:keeps_key(strlit "bo")YnT Ywr=true)_ _ Run);exact Bo. }
assert(SlotT:Yao t bo 40 l).
{ split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 Slot)|unfold Yj;rewrite Kept by(left;exact Cell);exact(proj2 Slot)]. }
assert(LpT:Ya t(strlit "lp")lp)by(unfold Ya;rewrite Locals by(vm_compute;reflexivity);exact Lp).
assert(NlT:Ya t(strlit "nl")(n2w c0))by(unfold Ya;rewrite Locals by(vm_compute;reflexivity);exact Nl).
enough(list_state Good t l/\Ya t(strlit "i")(n2w(j+1)))as(StateT&It).
{ split;[exact Mt|split;[exact BoT|split;[exact SlotT|split;[exact LiveT|split;[intros a A;rewrite Kept by exact A;exact(Old a A)|split;[exact StateT|split;[exact LpT|split;[exact NlT|exists(j+1);split;[lia|exact It]]]]]]]]]. }
clear Locals LpT NlT SlotT BoT Mt LiveT Kept Kept0.
destruct Slot as(Dom&Ptr).
destruct(Yhl _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&rv&z&x&Args&Look&Call&Tail& ->).
assert(Enter:QJ.entry_call u(strlit "lst_push")(Y13 false)pc ls rt).
{ exists vs;split;[exact Args|split;[exact Look|exact(YHV _ _ _ _ _ _ _ Run)]]. }
destruct(Ya1 _ _ _ _ Tail)as(mid&Store&Step).
destruct(Yug _ _ _ _ Store)as(v&Val).
destruct(Yhi _ _ _ Val)as[r ->].
destruct(YdTS false u pc ls rt(proj1 M)Enter)as(actual&Operand& -> &Eq).
pose proof(YMI u _ _ _(YdJ u _ _ _ Bo)Dom Ptr)as Read.
change(eval u(Ybb(strlit "bo")(YSM false))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
rewrite Eq in Call.
set(writer:=set_var(YJe false)rv(set_locals(locals u)z))in*.
assert(Lw:Ya writer(strlit "lp")lp)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lp).
assert(Iw:Ya writer(strlit "i")(n2w j))by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ij).
assert(Addr:eval writer(YdJP(strlit "lp"))=Some(ValWord(lp+n2w(j*8))%w)).
{ exact(YdJV writer _ _ _ Lw Iw). }
pose proof(loaded_cell writer _ _ r Addr Val)as Here.
destruct(Source j Lt)as(Pj&g&Cg&Gg).
assert(Gr:Good r).
{ enough(E:Word r=(Word g:word_lab 64))by(injection E as ->;exact Gg).
rewrite<-Here,<-Cg;change(memory writer)with(memory z);unfold Yj;rewrite<-(Old _ Pj).
destruct Live as(hp&data&n&cap&Heap&Words&Pos&Size&Header& (End&Limit) &Sep).
assert(Fit:16*cap<dimword 64)by(change(w2n Yy)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct Words as(B&Len&K).
assert(Protected:YcMs u l Kept_word).
{ apply(YdU3 u l data hp n cap Kept_word M Heap Limit Fit Size B Len K).
- intros Spare a[A|A][E|E];[destruct(Sep a A)as(_&Head&Buffer)|destruct(Sep a A)as(_&Head&Buffer)|unfold Qcr1.Yqn in A..];apply(f_equal w2n)in E.
+rewrite Yo in E by(pose proof(w2n_lt hp);lia);lia.
+rewrite word_mul_n2w,Yo in E by(pose proof(w2n_lt hp);lia);lia.
+rewrite Yo in E by(pose proof(w2n_lt hp);lia);lia.
+rewrite word_mul_n2w,Yo in E by(pose proof(w2n_lt hp);lia);lia.
- intros Full Span a[A|A][(off&In&E)|(Over&Up)].
+destruct(Sep a A)as(Low&Head&_).
destruct In as[<-|[<-|[<-|[]]]];apply(f_equal w2n)in E;rewrite Yo in E by(pose proof(w2n_lt hp);lia);lia.
+destruct(Sep a A)as(Low&Head&_);lia.
+unfold Qcr1.Yqn in A;destruct In as[<-|[<-|[<-|[]]]];apply(f_equal w2n)in E;rewrite Yo in E by(pose proof(w2n_lt hp);lia);lia.
+unfold Qcr1.Yqn in A;lia. }
destruct(Protected z rv Call)as(slot&_&Other);exact(proj2(Other _ Pj)). }
pose proof(pushed_list_state u z mid Good l(YJe false)(Y8m false)rv r M State Call Val Gr Store)as After.
destruct(YcZ _ _ _ _ Step)as(value&Inc& ->).
split;[exact After|].
assert(Im:Ya mid(strlit "i")(n2w j))by(unfold Ya;rewrite(proj1(Ybl _ _ _ _ Store));exact Iw).
pose proof(Ybh mid(strlit "i")_(n2w 1)Im)as V.
rewrite V in Inc;injection Inc as<-.
rewrite word_add_n2w;unfold Ya,YcU;cbn[set_locals set_var locals res_var].
destruct(FLOOKUP(locals u)(YJe false));[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM].
all:reflexivity.
Qed.
Theorem raw_loop_rows s t:loop_inv s ->evaluate(Ytt,s)=(None,t) ->loop_inv t.
Proof.
intros I Run.
refine(proj1(YhsX loop_inv _ Ywr eq_refl _ _ _ s t I Run)).
- intros u A;exact A.
- reflexivity.
- intros u z w A;exact(loop_row u z w A).
Qed.
End Loop.
End QdzE.
Module QdzF.
Import Qau.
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
Import QZ QT QU Qan QQ QbO Qac Qaf QJ QnN QY QN Qar Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5h Qkg QaN QcmM QcmK QaT Ql9 Qat Qau Qha Qad QnN QccS Qaj Qab QZQ Qaq QvH QaP QaK Qfm.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8e Qcqa QMr Q86 QMa Qbs Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1d QbnH Qcqf QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qcr0 Qd4 Qab QaM Qav QYv QQc QWx QYu QeN QaN Qku QZX QLz Qf4 QaZ QcmX Qc4 Q0D.
Import Qcr1 Qcr2 Qcr3.
Import Q9S Qd2e.
Import Qbj Q1o Qd2f QdzE.
Local Opaque evaluate guestAst Yi.
  Definition rows_state {F}(Good:word 64->Prop)(s:state 64 F)(raw stb:word 64):=list_state Good s raw/\ forall d n c d2 n2 c2,Ye4 s raw d n c ->Ye4 s stb d2 n2 c2 ->8*c<=w2n Yy ->8*c2<=w2n Yy ->YU d(8*c)d2(8*c2).
Lemma cap_same(c c1:N):(n2w c:word 64)=n2w c1 ->8*c<=w2n Yy ->8*c1<=w2n Yy ->c=c1.
Proof.
intros E A B;apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E;[exact E|..];change(w2n Yy)with 2952790016 in*;change(dimword 64)with 18446744073709551616;lia.
Qed.
Lemma words_same {F}(s:state 64 F)l d n c d1 n1 c1:Ye4 s l d n c ->Ye4 s l d1 n1 c1 ->8*c<=w2n Yy ->8*c1<=w2n Yy ->d=d1/\c=c1.
Proof.
intros(A&_&B)(A1&_&B1)Lc Lc1;rewrite A in A1;rewrite B in B1.
split;[congruence|exact(cap_same c c1 ltac:(congruence)Lc Lc1)].
Qed.
Lemma moved_weaken {F}(f g l d0:word 64)c0(s:state 64 F):w2n g<=w2n f ->YLd f l d0 c0 s ->YLd g l d0 c0 s.
Proof.
intros L(hp&d&n&c&H&Sp&W&A&B&C&E&G&P);exists hp,d,n,c.
split;[exact H|split;[lia|split;[exact W|split;[exact A|split;[exact B|split;[exact C|split;[exact E|split;[exact G|]]]]]]]].
destruct P as[P|P];[left;exact P|right;lia].
Qed.
Section Rows.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(Yn9 O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yus bs tx msg fence first).
Hypothesis Layout:YqG O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n YG<=w2n ws.
Variable caller:S.
Hypothesis Mc:mapped caller.
Hypothesis Bo:FLOOKUP(globals caller)(strlit "bo")=Some(ValWord bo).
Variables(rcs:word 64)(j:N).
Variables(raw rd stb sd:word 64)(rn rc sn sc:N).
Local Abbreviation Writes0:=(YyI bo rcs j).
Local Abbreviation Inv0:=(YGj O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Local Abbreviation Steady0:=(steady O bs log Writes0).
Local Abbreviation Yhx:=(Q9S.Yhx bo rcs j raw rd stb sd rc sc).
Local Abbreviation Steady:=(steady O bs log Yhx).
Local Abbreviation Carry:=(carry O ws item bs pl rows n bo arr tx log buf msg fence first Yhx caller).
Hypothesis Free:YKE O item bs arr tx msg Yhx.
Hypothesis Facts:Q9S.YjDj O bs bo log caller rcs j raw rd stb sd rn rc sn sc.
Hypothesis Headers:YU raw 24 sd(8*sc).
Hypothesis Apart:YU rd(8*rc)sd(8*sc).
Variable Good:word 64->Prop.
Hypothesis RowsC:good_rows Good caller rd rn.
Hypothesis RdIn:forall i,i<rc ->Steady0(rd+n2w(8*i))%w.
Hypothesis AlRd:(rn=0 \/aligned 3 rd) /\w2n raw+8*rc<=w2n rd+128/\ (exists exponent:N,rc=2^exponent).
Definition source_at(z:S):=exists hz lp c0,Yn z hz/\Ya z(strlit "lp")lp/\Ya z(strlit "nl")(n2w c0) /\Ya z(strlit "i")(n2w 0) /\ c0<=4294967296/\forall i,i<c0 ->let a:=(lp+n2w(i*8))%w in(w2n a+8<=w2n hz/\outside Yhx a \/Yqn a) /\ exists w,Yj z lp(i*8)=Word w/\Good w.
  Definition vectors_after(z w:S):=exists hz,Yn z hz/\ (YLd hz raw rd rc w/\YLd hz stb sd sc w) /\Yj9(YOY(w2n hz))w/\ (forall k,List.In k(strlit "bs"::strlit "ts"::YVt) ->FLOOKUP(globals w)k=FLOOKUP(globals z)k) /\memaddrs w=memaddrs z/\be w=be z/\ forall a,w2n YG<=w2n a ->w2n a+8<=w2n hz ->outside Yhx a ->memory w a=memory z a.
Theorem rows_exit_rows z t:source_at z ->Inv0 z ->reached Yb3 caller receipt_rows z ->evaluate(receipt_rows,z)=(None,t) ->exists w u,rows_state Good w raw stb/\vectors_after z w/\reached Yb3 caller Yze w/\Carry w/\ FLOOKUP(locals w)(strlit "out")=FLOOKUP(locals caller)(strlit "out") /\evaluate(Yze,w)=(None,u) /\ Yx t=Yx u/\memaddrs t=memaddrs u/\be t=be u/\ (forall q y,reached receipt_rows z q y ->YQ1 q=true ->reached Yze w q y) /\ forall c,Ya z(strlit "nl")c ->8*w2n c<dimword 64 ->held z w.
Proof.
intros Source Inv At Run;pose proof(path_mapped _ _ _ _ Mc At)as Mz.
pose proof Inv as((Pz&Kz&Sz) &Lz);destruct Facts as(Raw&Stb&Hdr&Data).
destruct(YjCm O ws item bs pl rows n bo arr tx log buf msg fence first Writes0 caller z(proj1 Inv))as(hp&H&Al&Lim).
assert(Names:forall p s k,List.In k fixed_names ->reached Yb3 caller p s ->FLOOKUP(globals s)k=FLOOKUP(globals caller)k).
{ intros p s k I V;exact(YjCu Yb3 p caller s None k I(proj1 Mc)(or_introl eq_refl)(or_introl V)). }
assert(Oct:forall o,List.In o[0;8;16] ->o<=16)by(intros o Io;cbn in Io;clear -Io;intuition lia).
  destruct(YjCn[strlit "out"]store_leaf Yrn(fun f _=>YjDd f)receipt_rows z(fun s=>FLOOKUP(locals s)(strlit "out")=FLOOKUP(locals z)(strlit "out") /\FLOOKUP(globals s)(strlit "scratch_ptr")=FLOOKUP(globals z)(strlit "scratch_ptr"))ltac:(intros s0 t0 D _ _ L(E&G);split;[rewrite L by(left;reflexivity);exact E|exact(eq_trans(f_equal(fun d=>FLOOKUP(snd d)(strlit "scratch_ptr"))D)G)])ltac:(intros p s0 t0 Lf _(E&G)Ev;destruct p;try discriminate Lf;split;[rewrite(proj1(Ybl _ _ _ _ Ev));exact E|rewrite(proj2(Ybl _ _ _ _ Ev));exact G])ltac:(intros p u0 f args b ls rt v t0 Lr _ Au(E&G)Enter Ev;split;[exact E|exact(eq_trans(YjDe u0 t0 f args b ls rt v(YJ _ _(proj1 Mz)_ _ Au)Lr Enter Ev)G)])receipt_rows stable_push rows_scan z t(reached_root _ _)(conj eq_refl eq_refl)Run)as(x&t1&Path& (Out&Ptr) &Push&D1&D2&D3).
pose proof(reached_trans _ _ _ _ _ _ At(cut_path_reaches _ _ _ _ _ Path))as Atx.
pose proof(path_mapped _ _ _ _ Mc Atx)as Mx.
inversion Path;subst.
match goal with A:evaluate(Ytt,z)=(None,?m),B:caller_path _ _ _ YBj ?m|- _=>rename m into u1,A into Loop,B into Path1 end.
pose proof(YI _ _ _ _ Loop Mz)as M1.
  set(P1:=fun a=>w2n a+8<=w2n hp/\(outside Yhx a \/exists o,List.In o[0;8;16] /\a=(stb+n2w o)%w)).
set(P2:=fun a=>w2n a+8<=w2n hp/\(outside Yhx a \/exists o,List.In o[0;8;16] /\a=(raw+n2w o)%w)).
assert(Head:forall o,List.In o[0;8;16] ->w2n(stb+n2w o)%w=w2n stb+o).
{ intros o Io;destruct Stb as(_&_&_&_&_&Hd&_);rewrite Yo;[reflexivity|].
pose proof(w2n_lt sd);pose proof(Oct o Io);lia. }
assert(HeadRaw:forall o,List.In o[0;8;16] ->w2n(raw+n2w o)%w=w2n raw+o).
{ intros o Io;destruct Raw as(_&_&_&_&_&Hd&_);rewrite Yo;[reflexivity|].
pose proof(w2n_lt rd);pose proof(Oct o Io);lia. }
assert(Below:forall b len,Yhx b len ->w2n b+len<=w2n hp).
{ intros b len I;destruct Pz as(_& (hq&_&_&_&Hq&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit) &_).
pose proof(Yde z hp hq H Hq)as E;subst hq.
destruct(Free b len I)as((B&L&Own&B1&B2) &_);destruct(Fit B L Own)as(_&_&End);lia. }
assert(Rraw:Yhx raw 24)by(right;left;left;split;reflexivity).
assert(Rrd:Yhx rd(8*rc))by(right;left;right;split;reflexivity).
assert(Rstb:Yhx stb 24)by(right;right;left;split;reflexivity).
assert(Rsd:Yhx sd(8*sc))by(right;right;right;split;reflexivity).
destruct(Q9S.YZI O ws item bs pl rows n bo arr tx log buf msg fence first Early caller Mc rcs j raw rd stb sd rc sc Free z hp 40 raw rd rn rc P1 Inv H Mz Raw Rrd)as(Slot1&Live1).
{ intros a(Hi& [Free1|(o&Io& ->)]);(split;[exact Hi|]).
- pose proof(Free1 _ _ Rraw);pose proof(Free1 _ _ Rrd);lia.
- pose proof(Head o Io)as E;unfold YU in Hdr,Data;pose proof(Oct o Io);lia. }
pose proof(eq_trans(Names _ z(strlit "bo")ltac:(left;reflexivity)At)Bo)as Bz.
assert(Slot40:P1(bo+n2w 40)%w).
{ destruct Raw as(_&Sc&_);split;[|left;exact(proj2 Sc)].
exact(proj2(YjCk O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Writes0 caller z hp _(proj1 Inv)H(Q9S.YOI O bs bo log rcs j raw rd stb sd rc sc _ Sc))). }
destruct(YfCz z u1 bo raw P1 Mz Bz Slot40 Slot1 Live1 Loop)as(_&Keep1).
assert(Start:forall l d count cap off,Ye4 z l d count cap ->0<cap ->count<=cap ->w2n l+24<=w2n d ->Yhx d(8*cap) ->off=0 ->YLd hp l d cap z).
{ intros l d count cap off V Pos0 Size0 Hd0 Rd _;pose proof(Below _ _ Rd).
exists hp,d,count,cap;split;[exact H|split;[lia|split;[exact V|split;[exact Pos0|split;[exact Size0|split;[lia|split;[exact Hd0|split;[lia|left;auto]]]]]]]]. }
assert(Wz:forall l d count cap,Ye4 caller l d count cap ->(forall o,List.In o[0;8;16] ->Steady0(l+n2w o)%w) ->Ye4 z l d count cap).
{ intros l d count cap(V1&V2&V3)Hw;unfold Ye4,Yj in*;rewrite !Sz by(apply Hw;cbn;auto);auto. }
pose proof Raw as(_&_&VRaw&PosRaw&SizeRaw&HdRaw&WRaw).
pose proof Stb as(_&_&VStb&PosStb&SizeStb&HdStb&WStb).
pose proof(YjiY z u1 bo hp raw rd rc P1 Mz Bz Slot40 Slot1 Live1(Start raw rd rn rc 0(Wz _ _ _ _ VRaw WRaw)PosRaw SizeRaw HdRaw Rrd eq_refl)Loop)as MovedRaw1.
pose proof rows_loop_marks as Safe;repeat rewrite andb_true_iff in Safe;destruct Safe as((A1&A2) &A3).
pose proof(YjCg Ytt z u1(w2n hp)None(proj1 Mz)A1 A2 A3(ex_intro _ hp(conj H(conj(conj(N.le_refl _)Lim)Al)))Loop Logic.I)as Top1.
clear A1 A2 A3;pose proof rows_tail_marks as Safe;repeat rewrite andb_true_iff in Safe;destruct Safe as((A1&A2) &A3).
destruct stable_loop_routes as(_&_&_&Replace&_).
destruct Top1 as(hp1&H1& (Grow1&Lim1) &Al1).
pose proof(cut_path_reaches _ _ _ _ _ Path1)as At1.
  destruct Source as(hs&lp&c0&Hs&Lp&Nl&Iz&C0&Src).
pose proof(Yde z hp hs H Hs)as Ehs;subst hs.
assert(Capped:w2n hp<=w2n Yy)by exact Lim.
assert(QState:list_state Good z raw).
{ exists hp,rd,rn,rc;split;[exact H|split;[exact Al|split;[exact Lim|split;[exact(Wz _ _ _ _ VRaw WRaw)|split;[exact PosRaw|split;[exact SizeRaw|split;[exact HdRaw|split;[exact(Below _ _ Rrd)|split;[exact AlRd|]]]]]]]]].
intros i I;destruct(RowsC i I)as(w&Cw&Gw);exists w;split;[|exact Gw].
unfold Yj in*;rewrite(Sz _(RdIn i ltac:(lia)));exact Cw. }
assert(QInv:loop_inv Good P1 z bo raw lp c0 z).
{ split;[exact Mz|split;[exact Bz|split;[exact Slot1|split;[exact Live1|split;[reflexivity|split;[exact QState|split;[exact Lp|split;[exact Nl|exists 0;split;[lia|exact Iz]]]]]]]]]. }
assert(QSrc:forall i,i<c0 ->(P1(lp+n2w(i*8))%w \/Yqn(lp+n2w(i*8))%w) /\exists w,Yj z lp(i*8)=Word w/\Good w).
{ intros i I;destruct(Src i I)as([(A&B)|A] &R);(split;[|exact R]);[left;split;[exact A|left;exact B]|right;exact A]. }
destruct(raw_loop_rows Good P1 z bo raw lp c0 QSrc ltac:(lia)Slot40 z u1 QInv Loop)as(_&_&_&_&_& (qh&qd&qn&qc&Qh&_&_&Qw&Qpos&Qsize&Qhd&Qend&Qal&Qrows) &_).
pose proof(Yde u1 hp1 qh H1 Qh)as Eqh;subst qh.
assert(QPlace:(qd=rd/\qc=rc) \/w2n hp<=w2n qd).
{ destruct MovedRaw1 as(h2&d2&n2&c2&Hh2& (_&Lh2) &Vq&_&_&_&_&Eq2&Pl).
destruct(words_same u1 raw qd qn qc d2 n2 c2 Qw Vq ltac:(lia)ltac:(lia))as(-> & ->);exact Pl. }
clear Src QSrc QInv QState.
destruct(YfDH u1 x stable_site hp1 M1 H1 Lim1(cut_path_reaches _ _ _ _ _(Yhpe Yrn stable_site _ _ _ _ Path1 eq_refl _ Replace))eq_refl)as(_&Keep2).
assert(NoInit:forall p s args,reached YBj u1 p s ->YN p(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaS _ _ Closed _ _ _ _(proj1 M1)A3 Visit)as Off.
destruct q;cbn[Qaq.YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
pose proof(YjCe YBj u1(w2n hp)(proj1 M1)NoInit Yrn rows_observed A1 A2(ex_intro _ hp1(conj H1(conj(conj Grow1 Lim1)Al1)))stable_push x At1 rows_mark)as Top2.
  pose proof(eq_trans(Names _ x(strlit "bo")ltac:(left;reflexivity)Atx)Bo)as Bx.
assert(Kept:forall a,P1 a ->memory x a=memory z a).
{ intros a I;rewrite Keep2 by(destruct I as(Hi&_);lia);exact(Keep1 a I). }
pose proof Top2 as(hx&Hx& (Growx&Limx) &_).
destruct(Q9S.YZI O ws item bs pl rows n bo arr tx log buf msg fence first Early caller Mc rcs j raw rd stb sd rc sc Free z hp 72 stb sd sn sc P2 Inv H Mz Stb Rsd)as((Dom72&Slot72) & (hz&dz&nz&cz&Hz&Vz&Pos&Size&Hd& (End&_) &Sep)).
{ intros a(Hi& [Free1|(o&Io& ->)]);(split;[exact Hi|]).
- pose proof(Free1 _ _ Rstb);pose proof(Free1 _ _ Rsd);lia.
- pose proof(HeadRaw o Io)as E;unfold YU in Hdr,Headers;pose proof(Oct o Io);lia. }
pose proof(Yde z hp hz H Hz)as E;subst hz.
assert(Slot72x:Yao x bo 72 stb).
{ split;[rewrite(proj2 Mx);rewrite<-(proj2 Mz);exact Dom72|unfold Yj in*;rewrite Kept;[exact Slot72|]].
destruct Stb as(_&Sc&_);split;[|left;exact(proj2 Sc)].
exact(proj2(YjCk O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Writes0 caller z hp _(proj1 Inv)H(Q9S.YOI O bs bo log rcs j raw rd stb sd rc sc _ Sc))). }
  set(P3:=fun a=>P2 a \/(w2n qd<=w2n a/\w2n a+8<=w2n qd+8*qc)).
assert(Growx1:w2n hp1<=w2n hx).
{ pose proof(YjCe YBj u1(w2n hp1)(proj1 M1)NoInit Yrn rows_observed A1 A2(ex_intro _ hp1(conj H1(conj(conj(N.le_refl _)Lim1)Al1)))stable_push x At1 rows_mark)as(h3&Hh3& (G3&_) &_).
pose proof(Yde x hx h3 Hx Hh3)as Eh3;(rewrite Eh3 in G3||rewrite<-Eh3 in G3);exact G3. }
assert(Edz:dz=sd/\cz=sc).
{ pose proof(Below _ _ Rsd);exact(words_same z stb dz nz cz sd sn sc Vz(Wz _ _ _ _ VStb WStb)ltac:(lia)ltac:(lia)). }
destruct Edz as(-> & ->).
assert(Live2:YDa x stb P3).
{ exists hx,sd,nz,sc;split;[exact Hx|split;[|split;[exact Pos|split;[exact Size|split;[exact Hd|split;[lia|]]]]]].
- assert(Hw:forall o,List.In o[0;8;16] ->memory x(stb+n2w o)%w=memory z(stb+n2w o)%w).
{ intros o Io;apply Kept;split;[rewrite(Head o Io);pose proof(Below _ _ Rstb);pose proof(Oct o Io);lia|right;exists o;auto]. }
unfold Ye4,Yj in*;rewrite !Hw by(cbn;auto);exact Vz.
- intros a[I|(I1&I2)];[destruct(Sep a I);split;[lia|assumption]|].
pose proof(Below _ _ Rstb);pose proof(Below _ _ Rsd);split;[lia|].
destruct QPlace as[(-> & ->)|Far];[|lia].
unfold YU in Hdr,Data,Apart;lia. }
assert(StbX:YLd hx stb sd sc x).
{ exists hx,sd,sn,sc;split;[exact Hx|split;[lia|split;[|split;[exact PosStb|split;[exact SizeStb|split;[lia|split;[exact HdStb|split;[pose proof(Below _ _ Rsd);lia|left;auto]]]]]]]].
assert(Hw:forall o,List.In o[0;8;16] ->memory x(stb+n2w o)%w=memory z(stb+n2w o)%w).
{ intros o Io;apply Kept;split;[rewrite(Head o Io);pose proof(Below _ _ Rstb);pose proof(Oct o Io);lia|right;exists o;auto]. }
pose proof(Wz _ _ _ _ VStb WStb)as Vq;unfold Ye4,Yj in*;rewrite !Hw by(cbn;auto);exact Vq. }
assert(MovedStb:YLd hp stb sd sc x).
{ refine(YjiV hp stb sd sc z x hx(Start stb sd sn sc 0(Wz _ _ _ _ VStb WStb)PosStb SizeStb HdStb Rsd eq_refl)Hx ltac:(lia)_ _).
- intros h Hh;rewrite<-(Yde z h hp Hh H);lia.
- intros o Io;apply Kept;split;[rewrite(Head o Io);pose proof(Below _ _ Rstb);pose proof(Oct o Io);lia|right;exists o;auto]. }
destruct(push_step_moved caller x t1 bo stb P3 hx sd sc Mc Atx Mx Bx Slot72x Live2 StbX Push)as(w&u&MovedWX&Rest&Lw&Kw&Mw&Dw&Bw&Topw&E1&E2&E3& (Pw&Sw) &Edge&Sites).
pose proof(reached_trans _ _ _ _ _ _ Atx Edge)as Atw.
pose proof(moved_weaken hx hp stb sd sc w Growx MovedWX)as MovedW.
assert(MovedRaw:YLd hp raw rd rc w).
{ pose proof(YjCe YBj u1(w2n hp1)(proj1 M1)NoInit Yrn rows_observed A1 A2(ex_intro _ hp1(conj H1(conj(conj(N.le_refl _)Lim1)Al1)))stable_push x At1 rows_mark)as Top3.
destruct(Topw _ Top3)as(hw&Hw& (Groww&Limw) &_).
refine(YjiV hp raw rd rc u1 w hw MovedRaw1 Hw Limw _ _).
- intros h Hh;rewrite<-(Yde u1 h hp1 Hh H1);exact Groww.
- intros o Io;assert(Hi:w2n(raw+n2w o)%w+8<=w2n hp)by(rewrite(HeadRaw o Io);pose proof(Below _ _ Rraw);pose proof(Oct o Io);lia).
rewrite Kw by(left;split;[exact Hi|right;exists o;auto]);apply Keep2;lia. }
assert(Step:(forall k,List.In k(strlit "bs"::strlit "ts"::YVt) ->FLOOKUP(globals w)k=FLOOKUP(globals z)k) /\memaddrs w=memaddrs z/\be w=be z/\ forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->outside Yhx a ->memory w a=memory z a).
{ split;[|split;[|split]].
+intros k I;rewrite(Names _ w k ltac:(right;right;exact I)Atw);symmetry;exact(Names _ z k ltac:(right;right;exact I)At).
+rewrite(proj2 Mw);exact(eq_sym(proj2 Mz)).
+rewrite Bw;exact(reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Path)).
+intros a _ Hi Free1;rewrite Kw by(left;exact(conj Hi(or_introl Free1)));apply Kept;exact(conj Hi(or_introl Free1)). }
  assert(Extra:rows_state Good w raw stb).
{ pose proof(YjCe YBj u1(w2n hp1)(proj1 M1)NoInit Yrn rows_observed A1 A2(ex_intro _ hp1(conj H1(conj(conj(N.le_refl _)Lim1)Al1)))stable_push x At1 rows_mark)as Top3.
destruct(Topw _ Top3)as(hw&Hw& (Groww&Limw) &Alw).
assert(Same:forall o,List.In o[0;8;16] ->memory w(raw+n2w o)%w=memory u1(raw+n2w o)%w).
{ intros o Io;assert(Hi:w2n(raw+n2w o)%w+8<=w2n hp)by(rewrite(HeadRaw o Io);pose proof(Below _ _ Rraw);pose proof(Oct o Io);lia).
rewrite Kw by(left;split;[exact Hi|right;exists o;auto]);apply Keep2;lia. }
assert(Vw:Ye4 w raw qd qn qc)by(unfold Ye4,Yj in*;rewrite !Same by(cbn;auto);exact Qw).
split.
- exists hw,qd,qn,qc;split;[exact Hw|split;[exact Alw|split;[exact Limw|split;[exact Vw|split;[exact Qpos|split;[exact Qsize|split;[exact Qhd|split;[lia|split;[exact Qal|]]]]]]]]].
intros i I;destruct(Qrows i I)as(v&Cv&Gv);exists v;split;[|exact Gv].
assert(Ei:w2n(qd+n2w(8*i))%w=w2n qd+8*i)by(rewrite Yo;[reflexivity|pose proof(w2n_lt hp1);lia]).
unfold Yj in*;rewrite Kw by(right;rewrite Ei;lia);rewrite Keep2 by(rewrite Ei;lia);exact Cv.
- intros dA nA cA dB nB cB V V2 Lc Lc2.
destruct(words_same w raw dA nA cA qd qn qc V Vw Lc ltac:(lia))as(-> & ->).
destruct MovedWX as(h3&d3&n3&c3&Hh3& (_&Lh3) &V3&_&_&_&_&Eq3&Pl).
destruct(words_same w stb dB nB cB d3 n3 c3 V2 V3 Lc2 ltac:(lia))as(-> & ->).
pose proof(Below _ _ Rsd).
destruct Pl as[(-> & ->)|Far];[|left;lia].
destruct QPlace as[(-> & ->)|Far];[exact Apart|right;lia]. }
exists w,u;split;[exact Extra|];split;[exists hp;exact(conj H(conj(conj MovedRaw MovedW)(conj(Topw _ Top2)Step)))|];split;[exact Atw|split;[|split;[|split;[exact Rest|split;[exact(eq_trans D1 E1)|split;[exact(eq_trans D2 E2)|split;[exact(eq_trans D3 E3)|split]]]]]]].
- assert(Cz:Carry z).
{ split;[exact Pz|split;[exact Kz|intros a A;exact(Sz a(Q9S.YOI O bs bo log rcs j raw rd stb sd rc sc a A))]]. }
destruct Step as(St1&St2&St3&St4).
exact(YjCl O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Yhx Free caller z w hp Cz H(Topw _ Top2)St1 St2 St3 St4).
- rewrite Lw by discriminate;rewrite Out;apply Lz;cbn;auto.
- intros q y Aty Mark.
destruct(Y5d Yrn YQ1 late(proj1 before_checks)_ _ rows_sites z y q(proj1 Mz)Aty Mark)as(v&Pv&Inside).
destruct(YjDg _ _ _ _ _ _ _ Path Pv)as(_& <-).
exact(Sites q y Inside Mark).
-   intros c Nl0 Fit;split;[exact(eq_trans Pw Ptr)|intros a(Hi&_)].
assert(Nu:Ya u1(strlit "nl")c)by(unfold Ya;rewrite(QcT.YeJ(strlit "nl")(Ytt,z)YjDf _ _ Loop(or_introl eq_refl));exact Nl0).
rewrite(Sw a Hi).
rewrite(YjDc u1 x stable_site hp1 c M1 H1 Lim1 Nu Fit(cut_path_reaches _ _ _ _ _(Yhpe Yrn stable_site _ _ _ _ Path1 eq_refl _ Replace))eq_refl a Hi).
exact(YjDB z u1 bo raw P1 Mz Bz Slot40 Slot1 Live1 Loop a Hi).
Qed.
End Rows.
End QdzF.
Module QdzG.
Import Qcra Qau.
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
Import QZ QT Qan QQ QbO Qac Qai QJ Qb0 QnN QN Qar QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5h Qa4 Qkg QaN QcmM QcmK QaT Ql9 Qay QaE Qat Qau Qha QnN QccS Qaj Qab QZQ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8e Qcqa QMr Q86 QMa Qbs Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1d QbnH Qcqf.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qcr0 Q9S Qcr2 Qcrb Q6W QaZ QcmS QaN Qku.
Import Q6W Qcrc Qcrd QvH Qf4 Qab Qd2f Qd2g.
Import Qd2h QdzE QdzF.
Local Opaque evaluate guestAst Yi.
  Section Exit.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk0:=(fun O=>Yn9 O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Pk:=(Yn9 O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yus bs tx msg fence first).
Hypothesis Layout:YqG O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n YG<=w2n ws.
Variables(be0 rcs skey fee:word 64)(j:N)(raw rd stb sd:word 64)(rn rc sn sc:N)(out del:word 64).
Local Abbreviation W:=(Yhx bo rcs j raw rd stb sd rc sc).
Variables(input:Basic.InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N)(caller cut:S).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yd0 caller.
Hypothesis U:YC QG.entry_call start lower.
Hypothesis Pairs:YB QG.entry_call start lower.
Hypothesis World:Ya5 start ws.
Hypothesis Storage:YPB O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller.
Hypothesis P:Pk caller.
Hypothesis Run:evaluate(Yb3,caller)=(None,cut).
Hypothesis Time:lower<=clock cut.
Variable u:S.
Hypothesis Frame:Yl cut=Yl u.
Hypothesis Headers:YU raw 24 sd(8*sc).
Hypothesis Caps:3<=rc/\3<=sc.
Hypothesis Apart:YU rd(8*rc)sd(8*sc).
Variable Good:word 64->Prop.
Hypothesis RowsC:good_rows Good caller rd rn.
Hypothesis RdIn:forall i,i<rc ->steady O bs log(YyI bo rcs j)(rd+n2w(8*i))%w.
Hypothesis AlRd:(rn=0 \/aligned 3 rd) /\w2n raw+8*rc<=w2n rd+128/\ (exists exponent:N,rc=2^exponent).
Hypothesis Source:forall z,YGj O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j z ->(del<>n2w 0 ->held caller z) ->reached Yb3 caller receipt_rows z ->source_at bo rcs j raw rd stb sd rc sc Good z.
Theorem prefix_rows:rows_state Good u raw stb.
Proof.
pose proof(prefix_query O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller cut D Root U Pairs World Layout Run Time)as Query.
pose proof(prefix_held O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller cut D M0 Base Root U Pairs World Layout Run Time)as Held.
destruct(early_exit O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del Layout Early start caller cut M0 Base Root Query Held Storage P Run)as(z&t&Path&Inv&Hz&Tail&D1&D2&D3).
pose proof(proj2(YjFq O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del Layout Early start caller cut M0 Base Root Query Held Storage P Run))as Small.
pose proof(YjFr O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del Layout Early start caller cut M0 Base Root Query Held Storage P Run)as Whole.
pose proof Storage as(_&Free&Before&Rows&Scan&_).
pose proof(path_mapped _ _ _ _ M0 Root)as Mc.
pose proof(cut_path_reaches _ _ _ _ _ Path)as At.
destruct(rows_exit_rows O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early caller Mc(proj1 Before)rcs j raw rd stb sd rn rc sn sc Free Rows Headers Apart Good RowsC RdIn AlRd z t(Source z Inv Hz At)Inv At Tail)as(w&v&RowsW& (hz&H& (Mraw&Mstb) &Ptr&Nm&Dm&Bt&Wr) &Atw&C&Out&Last&E1&E2&E3&_&Keep).
assert(Cw:YjDx O ws item bs pl rows n bo arr tx log buf msg fence first caller W del w).
{ split;[exact C|intro Nz;refine(YjDH caller z w(Hz Nz)_)].
destruct(YjFn z t Tail)as(cnt&Cnt);exact(Keep cnt Cnt(Small Nz z cnt At Cnt)). }
pose proof(proj1(proj1 Inv):Pk z)as Pz.
destruct(fresh_packet O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early W Free z w hz Pz H Ptr Nm Dm Bt Wr)as(stop&Stop&Grow&Pw).
set(Y:=with_fresh O hz stop)in*.
assert(Inc:forall b len,O b len ->Y b len)by(intros;left;assumption).
pose proof(layout_more O ws item bs pl rows n bo arr tx log buf fence first Layout Y Inc)as LayY.
pose proof(prefix_query Y ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller cut D Root U Pairs World LayY Run Time)as QueryY.
set(J:=carry Y ws item bs pl rows n bo arr tx log buf msg fence first(fun _ _=>False)w).
assert(JData:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->J s ->J t)by(intros s q A1 A2 A3 A4;exact(YjCi Y ws item bs pl rows n bo arr tx log buf msg fence first _ w s q A1 A2 A3 A4)).
assert(Jv:J v).
{ refine(YjiZ O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base Root Query W out del Held Scan J JData _ w v Atw Cw(YjCh Y ws item bs pl rows n bo arr tx log buf msg fence first _ w Pw)Out Last).
intros p x f args b ls rt key r y Writer Here Ax Enter _ Kx Addr Jx Ex.
destruct(YjCN Y ws item bs pl rows n bo arr tx log buf msg fence first LayY start caller M0 Base Root QueryY p x f args b ls rt Writer Here Ax Enter(proj1 Jx)key Kx Addr r y Ex)as(_&Pt&Kt).
exact(YjCj Y ws item bs pl rows n bo arr tx log buf msg fence first _ w x y Jx Pt(YjBx bs tx log msg fence first x y ls Kt)). }
assert(F1:Yx u=Yx cut)by exact(f_equal(@Yx HostMemory.HostMemory) (eq_sym Frame)).
assert(F2:memaddrs u=memaddrs cut)by exact(f_equal(@memaddrs 64 HostMemory.HostMemory) (eq_sym Frame)).
assert(F3:be u=be cut)by exact(f_equal(@be 64 HostMemory.HostMemory) (eq_sym Frame)).
assert(Ju:J u)by exact(JData v u(eq_trans F1(eq_trans D1 E1))(eq_trans F2(eq_trans D2 E2))(eq_trans F3(eq_trans D3 E3))Jv).
  destruct Rows as(Raw&Stb&_).
assert(Hw:Yn w stop)by exact Stop.
assert(HSame:forall off l d count cap,YjDi O bs bo log caller rcs j raw rd stb sd rc sc off l d count cap ->forall o,List.In o[0;8;16] ->memory u(l+n2w o)%w=memory w(l+n2w o)%w).
{ intros off l d count cap(_&_&_&_&_&_&Head)o Io;apply(proj2(proj2 Ju));split;[|intros b len[]].
destruct(proj1(Head o Io))as(b&len&Ob&Rest);exists b,len;exact(conj(Inc _ _ Ob)Rest). }
pose proof(HSame 40 raw rd rn rc Raw)as SameR;pose proof(HSame 72 stb sd sn sc Stb)as SameS.
destruct(proj1(proj2 Pz))as(h&_&_&_&Hh&_&_&BsTx&TxF&FM&MF&Fh&_&_&_&_&_&_&_&Bounds).
pose proof(Yde z hz h H Hh)as E;subst h.
destruct(proj1(proj2(proj1 Ju)))as(top&_&_&_&Htop&Altop&Max&_&_&_&_&_&_&_&_&_&_&_&_&BoundY).
destruct RowsW as((hw&d&n1&c&Hhw&Alw&Lw&Vw&Pos&Size&Hd&End&AlD&RowsD) &ApartW).
pose proof(Yde w stop hw Hw Hhw)as E;subst hw.
assert(Place:((d=rd/\c=rc) \/w2n hz<=w2n d) /\rc<=c).
{ destruct Mraw as(h2&d2&n2&c2&Hh2& (_&Lh2) &V2&_&_&C2&_&Eq2&Pl).
destruct(words_same w raw d n1 c d2 n2 c2 Vw V2 ltac:(lia)ltac:(lia))as(-> & ->);split;[exact Pl|exact C2]. }
destruct Place as(Place&Three).
assert(Low:w2n log+YP<=w2n hz/\w2n(YD bs)+64<=w2n hz).
{ destruct Raw as(_&_&_&_&_&_&Head).
destruct(proj1(Head 0 ltac:(cbn;auto)))as(b&len&Ob&L1&L2&_);pose proof(Bounds b len Ob);lia. }
assert(EndU:w2n d+8*c<=w2n top).
{ destruct Place as[(-> & ->)|Far].
- destruct(Free rd(8*rc)(or_intror(or_introl(or_intror(conj eq_refl eq_refl)))))as((B&L&I&Fit) &_);pose proof(BoundY B L(Inc _ _ I));lia.
- assert(I:Y d(8*c))by(right;lia);pose proof(BoundY d(8*c)I);lia. }
assert(DSame:forall i,i<n1 ->memory u(d+n2w(8*i))%w=memory w(d+n2w(8*i))%w).
{ intros i I;apply(proj2(proj2 Ju));split;[|intros b len[]].
destruct Place as[(-> & ->)|Far].
- destruct(proj1(RdIn i ltac:(lia)))as(b&len&Ob&Rest);exists b,len;exact(conj(Inc _ _ Ob)Rest).
- exists d,(8*c);split;[right;lia|split;[lia|split;[lia|]]].
unfold YA;rewrite Yo by(pose proof(w2n_lt top);lia);lia. }
split.
- exists top,d,n1,c;split;[exact Htop|split;[exact Altop|split;[exact Max|split;[|split;[exact Pos|split;[exact Size|split;[exact Hd|split;[exact EndU|split;[exact AlD|]]]]]]]]].
+unfold Ye4,Yj in*;rewrite !SameR by(cbn;auto);exact Vw.
+intros i I;destruct(RowsD i I)as(g&Cg&Gg);exists g;split;[|exact Gg];unfold Yj in*;rewrite(DSame i I);exact Cg.
- intros d1 m c1 d2 m2 c2 V1 V2 L1 L2;refine(ApartW d1 m c1 d2 m2 c2 _ _ L1 L2);unfold Ye4,Yj in*.
+rewrite<-!SameR by(cbn;auto);exact V1.
+rewrite<-!SameS by(cbn;auto);exact V2.
Qed.
End Exit.
End QdzG.
Module QdzH.
Import Qcra Qau.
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
Import QZ QT QU Qan Qah QQ QbO Qai QJ Qb0 QaQ QN Qar QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5h Qa4 Qkg QaN QcmM QcmK QaT Qay QaE Qat Qau Qha QjQ QccS Qab QZQ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8e Qcqa QMr Q86 QMa Qbs Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1d QbnH Qcqf QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qcr0 Q9S Qcr2 Qcrb Q6W QcmS QaN.
Import Q6W Qcrc Qcrd QvH QaQ Qab Qd2f Qd2g Qaw Qd2h Qg2 QeY Qcso QvO Qzg Qzh Que QTR QHI QET QcF Qno QN Qae.
Import Qd2n QEB QcrP QdP7 QdT1 QdzE QdzF QdzG QdT8.
Import Logic.FunctionalExtensionality.
Local Opaque evaluate guestAst Yi.
  Definition row_below(hc w:word 64):=w2n YG<=w2n w/\w2n w+40<=w2n hc.
Lemma before_writes_index(bo rcs:word 64)j j1:(n2w j:word 64)=n2w j1 ->YyI bo rcs j=YyI bo rcs j1.
Proof.
intro E.
assert(X:forall h:bool,(rcs+n2w(16*j+(if h then 8 else 0)))%w=(rcs+n2w(16*j1+(if h then 8 else 0)))%w).
{ intro h;rewrite<-!word_add_n2w,<-!word_mul_n2w,E;reflexivity. }
apply functional_extensionality;intro b;apply functional_extensionality;intro len;unfold YyI.
assert(Y:(fun h:bool=>b=(rcs+n2w(16*j+(if h then 8 else 0)))%w)=(fun h:bool=>b=(rcs+n2w(16*j1+(if h then 8 else 0)))%w))by(apply functional_extensionality;intro h;rewrite X;reflexivity).
exact(f_equal(fun Q=>len=8/\((exists c,List.In c[0;8;16;48] /\b=(bo+n2w c)%w) \/ex Q))Y).
Qed.
Lemma prefix_writes_index(bo rcs:word 64)j j1 raw rd stb sd rc sc:(n2w j:word 64)=n2w j1 ->Yhx bo rcs j raw rd stb sd rc sc=Yhx bo rcs j1 raw rd stb sd rc sc.
Proof.
intro E;pose proof(before_writes_index bo rcs j j1 E)as W.
apply functional_extensionality;intro b;apply functional_extensionality;intro len;unfold Yhx.
exact(f_equal(fun Q=>Q b len \/((b=raw/\len=24) \/(b=rd/\len=8*rc)) \/(b=stb/\len=24) \/(b=sd/\len=8*sc))W).
Qed.
Lemma storage_index O item bs bo arr tx log msg fence first be0 rcs skey fee j j1 raw rd stb sd rn rc sn sc out del(caller:S): (n2w j:word 64)=n2w j1 ->w2n rcs+16*j1+24<dimword 64 ->YPB O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller ->YPB O item bs bo arr tx log msg fence first be0 rcs skey fee j1 raw rd stb sd rn rc sn sc out del caller.
Proof.
intros E Low(Scr&Free&Early&Rows&Scan&Pub).
pose proof(before_writes_index bo rcs j j1 E)as W0.
pose proof(prefix_writes_index bo rcs j j1 raw rd stb sd rc sc E)as W1.
split;[exact Scr|split;[rewrite<-W1;exact Free|split;[|split;[|split;[rewrite<-W1;exact Scan|]]]]].
- unfold YjCv in*;rewrite<-E,<-W0;exact Early.
- unfold YjDj,YjDi in*;rewrite<-W1,<-W0;exact Rows.
- intro Nz;destruct(Pub Nz)as(logs&hp&A1&A2&A3&A4&A5&A6&A7&A8&A9&_).
assert(Same:j=j1).
{ pose proof(w2n_lt out);apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E by lia;exact E. }
subst j1;exact(Pub Nz).
Qed.
Lemma rows_from_storage O ws item(bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee:word 64)jn(raw rdata stable sdata:word 64)rn rcap sn0 scap(packet del:word 64)input ctxt s0 k lower(caller cut u:S)(hc:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yd0 caller ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yb3,caller)=(None,cut) ->lower<=clock cut ->Yl cut=Yl u -> (forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower<=clock t) ->Yn caller hc ->Ya5 start ws ->YqG O ws item bs pl rows n bo arr tx log buf fence first ->YPB O item bs bo arr tx log msg fence first be0 rcs skey fee jn raw rdata stable sdata rn rcap sn0 scap packet del caller ->Yn9 O ws item bs pl rows n bo arr tx log buf msg fence first caller -> (forall b len,Yhx bo rcs jn raw rdata stable sdata rcap scap b len ->w2n b+len<=w2n tx) ->w2n tx<=w2n packet ->YZ caller bs tx msg fence first(fun p l=>p=packet/\l=96) ->YdTu caller packet ->w2n YG<=w2n bo ->w2n bo+88<=w2n rcs ->w2n rcs+16*jn+24<=w2n raw ->w2n raw+24<=w2n rdata ->w2n rdata+8*rcap<=w2n tx ->w2n raw+24<=w2n stable ->w2n stable+24<=w2n sdata ->3<=rcap ->3<=scap ->YU rdata(8*rcap)sdata(8*scap) ->(rn=0 \/aligned 3 rdata) /\w2n raw+8*rcap<=w2n rdata+128/\ (exists exponent:N,rcap=2^exponent) ->good_rows(row_below hc)caller rdata rn ->O rdata(8*rcap) ->w2n log+YP<=w2n rdata ->w2n(YD bs)+64<=w2n rdata -> (forall en,reached Yb3 caller(Yh guestFn_encode_receipt)en ->YjF9 en) -> (del=n2w 0 ->Yj caller packet 16=Word(n2w 0)) ->(del<>n2w 0 ->Yl3O caller packet) ->rows_state(row_below hc)u raw stable.
Proof.
intros D start M0 Base Root U P Run Time Frame Ends Hc0 World Lay Stor Pk Older2 After OwnO Sponge Front BoRcs RowRaw HdR TxP Heads HdS RCap SCap Apart AlRd RowsC RdO LogRd KeyRd Logs NoTable Table.
refine(prefix_rows O ws item bs pl rows n bo arr tx log buf msg fence first Lay(proj1 World)be0 rcs skey fee jn raw rdata stable sdata rn rcap sn0 scap packet del input ctxt s0 k lower caller cut D M0 Base Root U P World Stor Pk Run Time u Frame ltac:(left;lia)(conj RCap SCap)Apart(row_below hc)RowsC _ AlRd _).
- intros i I;pose proof(w2n_lt tx)as SmallT.
assert(Ei:w2n(rdata+n2w(8*i))%w=w2n rdata+8*i)by(apply Yo;lia).
split.
+exists rdata,(8*rcap);split;[exact RdO|split;[exact LogRd|split;[exact KeyRd|unfold YA;lia]]].
+intros b len(-> & [(c1&C1& ->)|(h1& ->)]);right.
*assert(c1<=48)by(cbn in C1;intuition lia).
rewrite Yo by(pose proof(w2n_lt arr);lia);lia.
*assert((if h1 then 8 else 0)<=8)by(destruct h1;lia).
rewrite Yo by lia;lia.
- intros z Inv Hz Az.
destruct(Yl3Y O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee jn raw rdata stable sdata rn rcap sn0 scap packet del input ctxt s0 k lower caller D M0 Base Root U P World Lay Stor Pk Ends Older2 After OwnO Sponge Front BoRcs ltac:(lia)Logs NoTable Table hc z Hc0 Inv Hz Az)as(lp&c0&Lp&Nl&Iz&Small0&Cells).
pose proof(proj1(proj2(proj1(proj1 Inv))))as(hz&_&_&_&Hhz&_&_&_&_&_&_&_&_&_&_&_&_&_&_&BoundZ).
exists hz,lp,c0;split;[exact Hhz|split;[exact Lp|split;[exact Nl|split;[exact Iz|split;[exact Small0|]]]]].
intros i I a;destruct(Cells i I)as(Place&w&Hw&Good);split;[|exists w;exact(conj Hw Good)].
destruct Place as[(((b&len&Ob&_&_&Fit) &_) &Up)|Sc];[left|right;exact Sc].
split.
+pose proof(BoundZ b len Ob);fold a in Fit;destruct Fit;lia.
+intros b1 len1 I1;right;pose proof(Older2 b1 len1 I1);fold a in Up;lia.
Qed.
Theorem rows_after_message input ctxt s0 k lower(caller cut u:S)bs pl rows n bo arr tx log buf msg fence first Private Inner c raw rdata rn rcap stable sdata sn scap rcs log1 buf1 dir floor msg1 fence1 first1 packet1 stop1 owns held(X:word 64->N->Prop) (packet stop:word 64)jn(hc:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yd0 caller ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yb3,caller)=(None,cut) ->lower<=clock cut ->Yl cut=Yl u -> (forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower<=clock t) ->Yn caller hc ->Ya caller(strlit "out")packet ->YY3 start caller bs pl rows n bo arr tx log buf msg fence first Private Inner ->YbD caller msg ->settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log1 buf1 dir floor msg1 fence1 first1 packet1 stop1 owns held caller ->3<=rcap ->3<=scap ->w2n raw+24<=w2n stable -> (forall b len,YhX raw rdata rcap stable sdata scap b len ->w2n b+len<=w2n tx) ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n tx ->YZ caller bs tx msg fence first X ->X packet(w2n stop-w2n packet) ->96<=w2n stop-w2n packet ->w2n tx<=w2n packet ->Ya caller(strlit "index")(n2w jn) ->Yj caller bo 32=Word rcs ->w2n bo+88<=w2n rcs ->w2n rcs+16*jn+24<=w2n raw ->w2n YG<=w2n bo ->w2n log+YP<=w2n rdata ->w2n(YD bs)+64<=w2n rdata ->YU rdata(8*rcap)sdata(8*scap) ->(rn=0 \/aligned 3 rdata) /\w2n raw+8*rcap<=w2n rdata+128/\ (exists exponent:N,rcap=2^exponent) ->good_rows(row_below hc)caller rdata rn ->Ykrw caller(fun _=>True) -> (Yj caller packet 24=Word(n2w 0) ->Yj caller packet 16=Word(n2w 0)) -> (Yj caller packet 24<>Word(n2w 0) ->Yl3O caller packet) ->rows_state(row_below hc)u raw stable.
Proof.
intros D start Root U P Run Time Frame Ends Hc0 OutC(O&ws&item&be0&rcs0&skey&fee&j&raw1&rd&stb&sd&rn0&rc&sn0&sc&out&del&World&Lay&Stor&Pk&Gaps&Older&_)WarmC((_&hp&_&VA&_) & (Rt1&_) &_& (hp2&H2&OwnL) &_)RCap SCap Heads Vtx BoArr ArrTx RtX Res Size After Index Rcs BoRcs RowRaw Front LogRd KeyRd Apart AlRd RowsC Inputs NoTable Table.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yab _ _ _ D)as Base.
set(V:=YhX raw rdata rcap stable sdata scap)in*.
pose proof VA as(Hh&_& (_&Sraw) & (_&Sstb) & ((Vr1&Vr2&Vr3) &PosR&SzR&HdR&EdR) & ((Vs1&Vs2&Vs3) &PosS&SzS&HdS&EdS) &_&_& (Low88&_) &_).
pose proof(proj1(proj2 Pk))as Own.
pose proof Own as(h&_&_&_&Hc&_&_&BsTx&TxF&FM&MF&Fh&_&_&_&_&_&_&_&Bounds).
pose proof(Yde caller hp h Hh Hc)as E0;subst h.
pose proof Stor as(_&Free&_& (((_&Tr) &_& (Wr1&Wr2&Wr3) &Pr&Zr&Hr&_) & ((_&Ts) &_& (Ws1&Ws2&Ws3) &Ps&Zs&Hs&_) &_) &_).
assert(raw1=raw)by(rewrite Sraw in Tr;congruence);subst raw1.
assert(stb=stable)by(rewrite Sstb in Ts;congruence);subst stb.
assert(rd=rdata)by(rewrite Vr1 in Wr1;congruence);subst rd.
assert(sd=sdata)by(rewrite Vs1 in Ws1;congruence);subst sd.
pose proof(w2n_lt hp)as Small.
assert(Cut:forall l m,Yhx bo rcs0 j raw rdata stable sdata rc sc l m ->w2n l+m<=w2n hp).
{ intros l m I;destruct(Free l m I)as((B&L&Ob&Fit) &_);pose proof(Bounds B L Ob);lia. }
assert(rc=rcap).
{ rewrite Vr3 in Wr3;assert(E:(n2w rcap:word 64)=n2w rc)by congruence;apply(f_equal w2n)in E;rewrite !w2n_n2w in E.
pose proof(Cut rdata(8*rc)ltac:(right;left;right;auto)).
rewrite !N.mod_small in E by(change(dimword 64)with 18446744073709551616 in*;lia);congruence. }
assert(sc=scap).
{ rewrite Vs3 in Ws3;assert(E:(n2w scap:word 64)=n2w sc)by congruence;apply(f_equal w2n)in E;rewrite !w2n_n2w in E.
pose proof(Cut sdata(8*sc)ltac:(right;right;right;auto)).
rewrite !N.mod_small in E by(change(dimword 64)with 18446744073709551616 in*;lia);congruence. }
subst rc sc.
set(VL:=fun b len=>V b len \/(b=bo/\len=Ydk bo arr)).
assert(OwnV:YZ caller bs tx msg1 fence1 first1 VL).
{ refine(YdZ caller bs tx msg1 fence1 first1 owns VL _ Rt1);intros b len[I|I];[exact(OwnL b len(or_introl I))|exact(OwnL b len(or_intror(or_introl I)))]. }
assert(VLtx:forall b len,VL b len ->w2n b+len<=w2n tx).
{ intros b len[I|(-> & ->)];[exact(Vtx b len I)|unfold Ydk;lia]. }
pose proof(YH8 caller bs tx msg fence first O VL X(runtime_low caller bs tx msg fence first msg1 fence1 first1 O VL Own WarmC OwnV VLtx)RtX)as OwnAll.
set(O1:=fun b len=>O b len \/(VL b len \/X b len))in*.
assert(Inc:forall b len,O b len ->O1 b len)by(intros;now left).
pose proof(YjG2 O item bs bo arr tx log msg fence first be0 rcs0 skey fee j raw rdata stable sdata rn0 rcap sn0 scap out del O1 Inc caller Stor)as Stor1.
pose proof(layout_more O ws item bs pl rows n bo arr tx log buf fence first Lay O1 Inc)as Lay1.
pose proof(conj(proj1 Pk)(conj OwnAll(proj2(proj2 Pk))):Yn9 O1 ws item bs pl rows n bo arr tx log buf msg fence first caller)as Pk1.
  pose proof Stor1 as(_&_& (_&_&_&Index0& (Rcs1&_) &_) &_& (Out0&DelC&_) &_).
assert(rcs0=rcs)by(unfold Yj in Rcs,Rcs1;rewrite Rcs in Rcs1;now injection Rcs1);subst rcs0.
assert(out=packet)by(unfold Ya in Out0,OutC;rewrite OutC in Out0;now injection Out0);subst out.
assert(Ej:(n2w j:word 64)=n2w jn).
{ unfold Ya in Index,Index0;rewrite Index in Index0.
apply(f_equal(fun o:option(panSem.v 64)=>match o with Some(Val(Word w))=>w|_=>n2w 0 end))in Index0;exact(eq_sym Index0). }
pose proof(w2n_lt raw)as SmallRaw.
assert(TxP:w2n rdata+8*rcap<=w2n tx)by(apply Vtx;right;left;auto).
pose proof(storage_index O1 item bs bo arr tx log msg fence first be0 rcs skey fee j jn raw rdata stable sdata rn0 rcap sn0 scap packet del caller Ej ltac:(lia)Stor1)as Stor2.
assert(Older2:forall b len,Yhx bo rcs jn raw rdata stable sdata rcap scap b len ->w2n b+len<=w2n tx)by(intros b len I;apply Older;rewrite(prefix_writes_index bo rcs j jn raw rdata stable sdata rcap scap Ej);exact I).
assert(OwnO:YZ caller bs tx msg fence first(fun p l=>p=packet/\l=96)).
{ refine(runtime_within caller bs tx msg fence first X _ RtX _);intros b len(-> & ->);split;[lia|].
exists packet,(w2n stop-w2n packet);split;[exact Res|split;[exact(N.le_refl _)|lia]]. }
assert(rn0=rn).
{ rewrite Vr2 in Wr2;assert(E:(n2w rn:word 64)=n2w rn0)by congruence;apply(f_equal w2n)in E;rewrite !w2n_n2w in E.
rewrite !N.mod_small in E by(change(dimword 64)with 18446744073709551616 in*;lia);congruence. }
subst rn0.
destruct Inputs as(o&Oo&_&Sponge&Logs).
assert(o=packet)by(unfold Ya in Oo,OutC;rewrite OutC in Oo;now injection Oo);subst o.
exact(rows_from_storage O1 ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee jn raw rdata stable sdata rn rcap sn0 scap packet del input ctxt s0 k lower caller cut u hc D M0 Base Root U P Run Time Frame Ends Hc0 World Lay1 Stor2 Pk1 Older2 After OwnO Sponge Front BoRcs RowRaw HdR TxP Heads HdS RCap SCap Apart AlRd RowsC ltac:(right;left;left;right;left;auto)LogRd KeyRd(fun en Re=>Logs Logic.I en Re) (fun Z=>NoTable(eq_trans DelC(f_equal Word Z)))(fun Nz=>Table(fun Eq=>Nz ltac:(rewrite DelC in Eq;now injection Eq)))).
Qed.
End QdzH.
Module QdzI.
Import QLt Qtf QZ Qaa Qar.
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
Import QVS QXX.
Import QXE.
Import QWD QVE QXq QLt.
Import QYk Q6v.
Import Qqx QrH QQy QA8 QRy QBi QAj Q6M QS1 Q2Q Q2P QuX QZa Qci0 Qtf QN3 Q9x QcnW Qcnh QUD Qsf Q3J Qcj1 Qciz QTu QXg Q29 QL9 Q3w.
Import QfA Qeg QaN Qc4 Qbt Qd1 ProtectedGlobal QaX Qa4 QgU Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qm9 Qmi QJw QBq QkZ Qf4 QhS Qms Qhi Qgq Qj0 Qh8.
Import Qah.
Import QKQ QeB.
Import QYx QY3.
Import QZk.
Import QZu QZJ QUI Qvt QqP QbX Qak Qac QeS Qev Qdr Qab Qdz QeO QdT Qlj QaP QT Qag QU Qan Qma QQ Qaf QJ QN QEx Qau Qar Qbk Qiq QZ Qaa Qat QG QY Qae Qai QaT Qa8 Qad Quo QtL QPI QXl Qns QZD QU1 QQE QE3 QWL Q1r Q1N QzZ QsG Q1T Qa7 QqC QQ1 Qc3I Qcb Qpb Qcni Q1U.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcpi Q4H Qd2k QdBm QdBv QdBz QdC0.
Import QLt Qtf QZ Qaa Qar.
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
Import QVS QXX.
Import QXE.
Import QWD QVE QXq QLt.
Import QYk Q6v.
Import Qqx QrH QQy QA8 QRy QBi QAj Q6M QS1 Q2Q Q2P QZa Qci0 Qtf QN3 Q9x QcnW Qcnh Q3J Qciz QTu QXg Q29 Q3w.
Import QfA Qeg QaN Qc4 Qbt Qd1 ProtectedGlobal QaX Qa4 QgU Qiy Qid Qiu QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qm9 Qmi QJw QBq QkZ Qf4 QhS Qms Qhi Qgq Qj0 Qh8.
Import Qah.
Import QKQ QeB.
Import QYx QY3.
Import QZk.
Import QZu QZJ QUI Qvt QqP QbX Qak Qac QeS Qev Qdr Qab Qdz QeO QdT Qlj QaP QT Qag QU Qan Qma QQ Qaf QJ QN QEx Qau Qar Qbk Qiq QZ Qaa Qat QG QY Qae Qai QaT Qa8 Qad Quo QPI QXl Qns QZD QWL Q1N QsG Q1T Qa7.
Import Qc3I Qcb Qpb.
Import Qcpl Qcpj Qcpk.
Import Qcpo Qcpq QUD QE3 QU1 Qcpu Qcpp Q1U Qcj3 Qcpv Qcni Qcj1 QuX QL9 Qcpw Qcq0 Qcq2 Q1r QQE QtL Qcq3 Qcpi Qsf QQ1 QzZ QqC Qb2.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Qrv QET Q4H Qd2k Q8B QdBm QdBv QdBz QdC0.
Import Qcra Qau.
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
Import QZ QT Qag QU Qan Qah QQ QbO Qac Qai Qaf QJ QY QN Qar QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5h Qa4 Qa8 QaN QcmM QcmK QaT Qat Qau Qha Qad QccS Qab QZQ.
Import Q8e Qcqa QMr Q86 QMa Qbs Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1d QbnH Qcqf QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qcr0 Q9S Qcr2 Qcrb QcmS QaN Q6W Qcrc Qcrd QvH Qf4 Qab Qd2f Qd2g Qd2h QvO Qzg Qzh Que QTR QcF QN Q4U QFD QHI QVT Qd2m QET Qd2n Q7A Qd3E Qae Qau QPr Qcso QcqZ Q6d Qcs7 QaT Qan Qcs3 Qcs6 Qa4 Qcb Qcmt Qciu Qcms Qcmu Qns Qmi Qak Qac QDb QTu Qaa Q9G QQ QOk QuX QcnT QcnU QMq Qsf Qtf QXg QLt QZ Qar.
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
Import Qat QfA QT QU Qan Qai QJ Qab Qqx QrH QQy QA8 QRy QBi QN Qau QG QAj Qae QIH QJd QaX.
Import extra.
Import QXE Qm9 QkZ QWD QVE QXq Qa7 QL9 Qdr QE3 QVS QUD QXX Qbk QaT QYk QUE QPq Qtm Qh6 QrH Qag Qaf QY QI2 QS1 Q4U QDb Qtf Qsf Q1U Qcon Qab QET.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QI2 QFD Qcso QcqZ QUE QDb Qae Qcs8 Q6d QEB Qan Qcs3 Qcs6.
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
Import QZ QT Qag QU Qcb Qan Quo Qma QqC QQ Qai Qaf QJ QN Qau QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QsG Qlj Qau Qa7 Qar QZ QaP QaN QY QJ Qab Qa4 QQ Qac Qak Qad Qw9 QiG QzE Qaf.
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
Import QZ QaN QQ QbO Qbt Qac QJ Qa4 QN QG Qak Q1Q.
Open Scope N_scope.
Import Qh6 Qtm QVF QDb QPq Qns Qqx Qmi QrH Qrv QzZ Qsf Qah QuX Qm9 QI2 QXZ QMq Qa8 Qag Qb2 Qcri QIC QVG Qcrg QDa Qgs Qd1 Qaa QOk QPr Qcrt QcsA Qcrs QdT QSE Qcsn Qcsh Que QFD QzS QY.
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
Import SourceSemantics Parameters.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QZ QaN Qb2 Qcb QcU Qak Qa4 Qbt QJ Qab QzE QBQ Q9y QEe QVT QvO Q7T.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qrv Qah Qac QcvD QcvE QAv QIC QUE Qh6 Qtm QVG QDa Qd2c QPr Qd2d Qd3F Qd3E Q7A Q4H Q8B Q81 Qd3I QHI QBQ Que QvO Qzg Qzh QET Qlj QFD Qpb Qd3a QdBm QdBv QdBz QdC0.
Import QdC1 QdFV QdFd QdFY Qd2b Qd9D Qd2n Qd3d.
Local Opaque evaluate Yi guestAst.
Import QcqZ QDb Qd7x Qd8z QdT1 QdTB QdPD QdP7 QdzE QdzF QdTD QdTE QdzH QdSh QdTA.
Local Opaque evaluate Yi guestAst.
Definition block_rows(raw stable:word 64)(s:S):=exists hp d n c d2 n2 c2,Yn s hp/\w2n hp<=w2n Yy/\ Ye4 s raw d n c/\0<c/\n<=c/\w2n raw+24<=w2n d/\w2n d+8*c<=w2n hp/\((n=0 \/aligned 3 d) /\w2n raw+8*c<=w2n d+128/\ (exists exponent:N,c=2^exponent)) /\good_rows(row_below hp)s d n/\ Ye4 s stable d2 n2 c2/\w2n stable+24<=w2n d2/\w2n d2+8*c2<=w2n hp/\YU d(8*c)d2(8*c2).
Lemma count_same(a b0:N):(n2w a:word 64)=n2w b0 ->8*a<=w2n Yy ->8*b0<=w2n Yy ->a=b0.
Proof. exact(cap_same a b0). Qed.
Lemma row_below_up(hp top w:word 64):w2n hp<=w2n top ->row_below hp w ->row_below top w.
Proof. unfold row_below;lia. Qed.
Lemma block_rows_framed raw stable(s t:S)hp top:Yn s hp ->Yn t top ->w2n hp<=w2n top<=w2n Yy -> (forall a,w2n raw<=w2n a \/w2n stable<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->block_rows raw stable s ->block_rows raw stable t.
Proof.
intros H T Span Keep(h0&d&n&c&d2&n2&c2&H0&_& (A1&A2&A3) &Pos&Fit&Hd&Ed&Al&Good& (B1&B2&B3) &Hd2&Ed2&Apart).
assert(h0=hp)by(unfold Yn in H,H0;rewrite H in H0;now injection H0);subst h0.
pose proof(w2n_lt hp)as Small.
exists top,d,n,c,d2,n2,c2.
assert(K:forall(l:word 64)o,w2n raw<=w2n l \/w2n stable<=w2n l ->w2n l+o+8<=w2n hp ->memory t(l+n2w o)%w=memory s(l+n2w o)%w).
{ intros l o L E;assert(Eo:w2n(l+n2w o)%w=w2n l+o)by(apply Yo;lia).
apply Keep;rewrite Eo;[destruct L;[left|right];lia|lia]. }
split;[exact T|split;[exact(proj2 Span)|split;[|split;[exact Pos|split;[exact Fit|split;[exact Hd|split;[lia|split;[exact Al|split;[|split;[|split;[exact Hd2|split;[lia|exact Apart]]]]]]]]]]]].
- unfold Ye4,Yj in*;rewrite !K by(first[left;exact(N.le_refl _)|lia]);auto.
- intros i I;destruct(Good i I)as(w&Hw&Bw);exists w;split;[|exact(row_below_up hp top w(proj1 Span)Bw)].
unfold Yj in*;rewrite K by(first[left;lia|lia]);exact Hw.
- unfold Ye4,Yj in*;rewrite !K by(first[right;exact(N.le_refl _)|lia]);auto.
Qed.
Lemma block_rows_log(s:S)bo raw stable:Yj s bo 40=Word raw ->w2n YG<=w2n raw ->block_rows raw stable s ->exists data m cap,m<=8388608/\Yl2i s bo raw data m cap.
Proof.
intros Slot Low(hp&d&n&c&d2&n2&c2&H&Lim&Words&Pos&Fit&Hd&Ed& (_&Space& (e&Pow)) &Good&_).
exists d,n,c;split.
{ change(w2n Yy)with 2952790016 in Lim;change(w2n YG)with 2701132496 in Low.
assert(Small:e<=23).
{ destruct(N.le_gt_cases e 23);[assumption|].
assert(16777216<=c)by(rewrite Pow;change(2^24<=2^e);apply N.pow_le_mono_r;lia).
lia. }
assert(c<=8388608)by(rewrite Pow;change(2^e<=2^23);apply N.pow_le_mono_r;lia).
lia. }
exists hp;split;[exact H|split;[exact Slot|split;[exact Low|split]]].
- exact(conj Words(conj Pos(conj Fit(conj Hd(conj Ed Lim))))).
- exact Good.
Qed.
  Theorem rows_through_step input ctxt s0 k low bo arr pl rows n bs cell first rcs raw stable en fin rv site ls mid val caller z u mark:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=low+1 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YkX start bo pl bs cell ->reached QG.entry_call start YaO first ->YbR first bo arr pl rows n bs cell ->Yj first bo 40=Word raw ->Yj first bo 72=Word stable ->Yj first bo 32=Word rcs ->reached QG.entry_call start Yag en ->evaluate(Yag,en)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->count_state start en bo arr pl rows n bs cell ->YvI start bo arr pl rows n bs cell raw stable rcs en ->YjiK en fin rv lower site ls mid val caller z u mark ->Yl3a start lower en caller u fin bo arr pl rows n bs cell raw stable rcs -> (forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->low+16<=clock t) ->Yl3f start low ->message_rows start low ->Yks4 start low ->Yl3i start(low+13) -> (forall caller,reached QG.entry_call start Yd0 caller ->Ykrw caller(fun _=>True)) ->block_rows raw stable en ->block_rows raw stable fin.
Proof.
intros D start lower U P Places Rb Cat Raw St Cell Root Tx Cut State StateE Path Lists Ends Kept Rows0 None0 Returned Callers RowsE.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct Path as(_&Seen&Enter&Body&_&Name&Visit&_).
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Cont.
pose proof(path_mapped _ _ _ _ M Cont)as Mc.
destruct Lists as(tx&rdata&rn&rcap&sdata&sn&scap&log1&buf&dir1&floor1&msg1&fence1&first1&packet1&stop1&owns1&held&rdata1&rn1&rcap1&sdata1&sn1&scap1&cut&top&Pt& (RCap&SCap) &VecE&World& (LogBo&Heads0&BoArr&ArrTx&KeyBo&HRaw&Front) &Vtx&Run&Frame&Tc&New&PtF&Lim&Rise&DataF).
destruct New as(topU&PU&_&_& ((R1&R2&R3) &RPos&RSz&RHd&REd&RCapU) & ((S1&S2&S3) &SPos&SSz&SHd&SEd&_)).
pose proof(Rise topU PU)as RiseU.
pose proof(proj1 World)as ReadyC.
set(V1:=YhX raw rdata1 rcap1 stable sdata1 scap1)in*.
assert(HdRS:w2n raw+24<=w2n rdata/\w2n rdata+8*rcap<=w2n tx/\w2n sdata+8*scap<=w2n tx).
{ pose proof(Vtx rdata(8*rcap)(or_intror(or_introl(conj eq_refl eq_refl))));pose proof(Vtx sdata(8*scap)(or_intror(or_intror(or_intror(conj eq_refl eq_refl)))));destruct VecE as(? &_&_&_& (_&_&_& ? &_) &_);auto. }
destruct HdRS as(HdR&EdR&EdS).
  pose proof(reached_trans _ _ _ _ _ _ Root Seen)as RSite.
assert(Msg:reached QG.entry_call start Ybe(set_locals ls(dec_clock site)))by(eapply reached_child;[exact RSite|eapply bound_run;exact Enter]).
destruct(YyV _ _ _(YJ _ _(proj1 M)_ _ Msg)Body)as(packet&Ev&_);subst val.
pose proof(Ends _ _ _ _ Msg Body)as Tmid.
assert(EndsL:forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower<=clock t)by(intros p s r t A1 A2;pose proof(Ends p s r t A1 A2);unfold lower;lia).
pose proof Visit as Visit1;rewrite Name in Visit1.
pose proof Cont as Cont1;rewrite Name in Cont1.
destruct(Returned first en site mid ls packet bo arr pl rows n bs cell raw stable rcs Places Rb Cat Raw St Cell Root State(YjzY _ _ _ _ _ _ _ _ _ _ _ _ StateE)Seen Enter Body Visit1 ltac:(lia))as(tx3&log3&buf3&dir3&floor3&msg3&fence3&first3&stop3&j3&rd3&sd3&rc3&sc3&Inputs).
rewrite<-Name in Inputs.
destruct Inputs as((_&_&Own3&_&_&Warm3) &_&_&_&_&_&Arch3&_&_&Pt3&_&_&_&Lg3&_&_&_&_&_&_&_&_&_&_&_&Room3&Size3).
assert(tx3=tx)by(unfold Yn in Pt,Pt3;rewrite Pt in Pt3;now injection Pt3);subst tx3.
pose proof World as(_&_&_&_& (Jc&_) &_).
assert(log3=log1).
{ rewrite(proj2(Yaj _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(YJ _ _(proj1 M)_ _ Root) (eq_refl:keeps_key(strlit "journal")Ydu Yag=true)Visit)),Lg3 in Jc;now injection Jc. }
subst log3.
  destruct RowsE as(he&d&nn&cc&d2&n2&c2&He&LimE&WR&PosR&FitR&HdR0&EdR0&AlR&GoodE&WS&HdS0&EdS0&ApartE).
assert(he=tx)by(unfold Yn in He,Pt;rewrite Pt in He;now injection He);subst he.
pose proof VecE as(hE&_& (_&SlE40) & (_&SlE72) & (VWr&_&FRn&_& (EdR1&_)) & (VWs&_&_&_& (EdS1&_))).
destruct(words_same en raw d nn cc rdata rn rcap WR VWr ltac:(lia)ltac:(lia))as(-> & ->).
destruct(words_same en stable d2 n2 c2 sdata sn scap WS VWs ltac:(lia)ltac:(lia))as(-> & ->).
assert(nn=rn).
{ destruct WR as(_&Q1&_);destruct VWr as(_&Q2&_);unfold Yj in Q1,Q2;rewrite Q1 in Q2.
apply(f_equal(fun o:word_lab 64=>match o with Word w=>w end))in Q2.
exact(count_same nn rn Q2 ltac:(lia)ltac:(lia)). }
subst nn.
pose proof State as(((CatEn&_) &_) &_).
pose proof CatEn as(_& (idx9&h9&key9&log9&bs9&tab9&_&_&_&_&_&_&_&_&Fields9&_) &_).
assert(BoSite:FLOOKUP(globals site)(strlit "bo")=Some(ValWord bo)).
{ rewrite(proj2(Yaj _ _(proj1 block_output_name_checked)_ _ _ _(YJ _ _(proj1 M)_ _ Root) (eq_refl:keeps_key(strlit "bo")YnT Yag=true)Seen));exact(proj1 Fields9). }
destruct(Kept site ls mid packet en first bo raw rdata rn rcap stable sdata sn scap rcs RSite Enter Body ltac:(lia)Cont1 Root Seen Rb BoSite Cell SlE40 SlE72 VWr VWs ltac:(lia)ltac:(lia))as(SameM&jn&Ix&RowRaw&BoRcs).
pose proof ReadyC as(_&hC&LimC& (HcC&_) &_&RcsC).
pose proof Own3 as(ho&_&_&_&Ho&_&_&_&TxF3&FM3&MF3&FH3&_).
assert(ho=hC)by(unfold Yn in Ho,HcC;rewrite Ho in HcC;now injection HcC);subst ho.
assert(MemC:forall a,memory caller a=memory mid a)by(intro a;rewrite Name;reflexivity).
assert(GoodC:good_rows(row_below hC)caller rdata rn).
{ intros i I;destruct(GoodE i I)as(w&Hw&Bw);exists w;split;[|refine(row_below_up tx hC w _ Bw);lia].
unfold Yj in*;rewrite MemC,(SameM rdata(8*rcap)(rdata+n2w(8*i))%w).
- exact Hw.
- right;left;split;reflexivity.
- pose proof(w2n_lt tx);unfold YA;rewrite Yo by lia;lia. }
assert(OutC:Ya caller(strlit "out")packet).
{ rewrite Name;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|now destruct Ne]. }
assert(IxC:Ya caller(strlit "index")(n2w jn)).
{ rewrite Name;unfold Ya in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact Ix]. }
assert(NoT:Yj caller packet 24=Word(n2w 0) ->Yj caller packet 16=Word(n2w 0)).
{ unfold Yj;rewrite !MemC;exact(None0 site ls mid packet RSite Enter Body ltac:(lia)). }
assert(Tab:Yj caller packet 24<>Word(n2w 0) ->Yl3O caller packet).
{ rewrite Name;intro Nz;exact(Rows0 site ls mid packet RSite Enter Body ltac:(lia)Nz). }
assert(Avoid:Yjof(fun _ _=>False)(fun _=>False)bo rcs j3 raw rd3 stable sd3 rc3 sc3).
{ intros b len[[]|(q& [] &_)]. }
assert(RowsU:rows_state(row_below hC)u raw stable).
{ refine(rows_after_message input ctxt s0 k lower caller cut u bs pl rows n bo arr tx log1 buf3 msg3 fence3 first3 _ _ cell raw rdata rn rcap stable sdata sn scap rcs log1 buf dir1 floor1 msg1 fence1 first1 packet1 stop1 owns1 held _ packet stop3 jn hC D Cont U P Run ltac:(lia)Frame EndsL HcC OutC(Arch3 _ _ Avoid)Warm3 World RCap SCap Heads0 Vtx BoArr ArrTx Own3(or_introl(or_intror(conj eq_refl eq_refl)))ltac:(lia)ltac:(lia)IxC RcsC BoRcs RowRaw Front ltac:(lia)ltac:(lia)ApartE AlR GoodC(Callers caller Cont)NoT Tab). }
destruct RowsU as((hU&dU&nU&cU&HU&_&LU&WU&PU0&FU&HdU&EdU&AlU&GoodU) &ApartU).
assert(hU=topU)by(unfold Yn in HU,PU;rewrite HU in PU;now injection PU);subst hU.
destruct(words_same u raw dU nU cU rdata1 rn1 rcap1 WU(conj R1(conj R2 R3))ltac:(lia)ltac:(lia))as(-> & ->).
pose proof(Yj9y caller cut u(proj1 Mc)Run Frame hC topU HcC LimC PU)as RiseP.
assert(KF:forall(l:word 64)len o,V1 l len ->o+8<=len ->w2n l+len<=w2n topU ->memory fin(l+n2w o)%w=memory u(l+n2w o)%w).
{ intros l len o J O1 O2;pose proof(w2n_lt topU);apply(DataF l len _ J);unfold YA;rewrite Yo by lia;lia. }
exists top,rdata1,nU,rcap1,sdata1,sn1,scap1.
split;[exact PtF|split;[exact Lim|split;[|split;[exact PU0|split;[exact FU|split;[exact HdU|split;[lia|split;[exact AlU|split;[|split;[|split;[exact SHd|split;[lia|]]]]]]]]]]]].
- destruct WU as(Q1&Q2&Q3);unfold Ye4,Yj in*.
rewrite(KF raw 24 0),(KF raw 24 8),(KF raw 24 16)by(first[left;split;reflexivity|lia]);auto.
- intros i I;destruct(GoodU i I)as(w&Hw&Bw);exists w;split;[|refine(row_below_up hC top w _ Bw);lia].
unfold Yj in*;rewrite(KF rdata1(8*rcap1)(8*i))by(first[right;left;split;reflexivity|lia]);exact Hw.
- unfold Ye4,Yj in*;rewrite(KF stable 24 0),(KF stable 24 8),(KF stable 24 16)by(first[right;right;left;split;reflexivity|lia]);auto.
- exact(ApartU rdata1 rn1 rcap1 sdata1 sn1 scap1(conj R1(conj R2 R3))(conj S1(conj S2 S3))ltac:(lia)ltac:(lia)).
Qed.
End QdzI.
Module QdzJ.
Import Q3w Qab.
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
Import Qat QT Qag QQ QJ QG Q1U Q6v Qae Q2P Qa7 Q3w Qad QAj QS1 Q3J Q2Q Q29 QuX Qmi QZa Q9x QL9 QZA QN QaT Qc9O QW2 Qau Qdr Qsf Qcpp Qcpv Qcpi Qcpw Qcq6 Qcq3 Qrv Q9h QPS Qcq8 QXm QdBk QdBl QdBm QdBw QLt Qtf Qaa Qar.
Import HostMemory.
Import QRy QXE QQy QWD QVE QAj QXq QLt QrH QA8 QBi.
Import QVS QXX QXf QJv QGZ QYk Q6v.
Import Q9d.
Import Q6M Q2P Qci0 QN3 Q9x QcnW Qcnh Qciz QTu QXg Q3w.
Import QfA QZs QCx QL7 QWR Qeg QZt QY0 QUW QaN Qc4 Qdl ProtectedGlobal QaX QgU Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qmi QJw QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8.
Import Qah.
Import QcR.
Import QKQ.
Import QYx QY3.
Import QZk.
Import QOS QZu QfD QZJ QUI Qvt QqP QbX Qac QaJ QeS Qev Qdr Qab Qdz QeO QdT QaP QT Qag QU Qma QQ QJ QN QEx Qau Qar Qiq Qaa Qat QG QY Qae Qai QaT QdV Qad QDo Quo QPI QXl Qns QZD QWL Q1N QsG Q1T Qa7.
Import Qc3I.
Import Qcpl Qcpj Qcpk.
Import Qcpo Qcpq QUD QE3 QU1 Qcpu Q1U Qcj3 Qcni Qcj1 QL9 QW2 Qcpw Qcq0 Qcq2 Q1r QQE QtL Qcq3 Qcpi Qcpv Qcpp Qsf Q9G QQ1 QzZ QqC Qtf QS1 Q3J QQm Q2Q QZa QuX Qc9O Q29 Qqx Q75 Qm9.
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
Import QT Qag QU Qaa QKZ QQ Qai QJ Qab QY Qar Qau QG Qae Qa7.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QDo QcXv QX6 Qac.
Local Opaque evaluate guestAst.
Import QDo QQ Qad Qsf Q0r Qcph.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdr QqC QJ Qae Qaa QaJ Qai Qab QQ QG QN QT Qac Qad Qag Qev QkZ Que QfD Qw9 Qb2 Qf3.
Open Scope N_scope.
Import Qar QiG QwK Qa7 Qau QaT Q1R QA1 QFP Q2u.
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
Import Qah QR4 QeN QJ SiteTracker QU QG QQ QN QT QY Qai Qb6 Qad Qae.
Import Qgs Qag Qaa QbX Qac Qdl Qc4 Qgv QaN Qab QdL QWS QFP QaP QYP QYT.
Import QYu ProtectedGlobal.
Import HostMemory.
Import Qag Q1o Q2I Qar Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QbO Qbs Q1w QTd Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 QdT QYH Quo QsG Qma.
Import alist.
Import Qdz QeO.
Import panLang.
Open Scope N_scope.
Import QBQ Que Qzh QvO Qzg Qd3J QGd.
Open Scope N_scope.
Import QtM Qf3 Qfq.
Local Opaque evaluate Yi guestAst.
Import Qcra Qau.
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
Import QT Qag QU Qah QQ QbO Qac Qai QJ QY QN Qar QG Qae QdV QcR.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5h QaN QcmM QcmK QaT Qat Qau Qha Qad QjQ QccS Qab QZQ.
Import Q8e Qcqa QMr Q86 QMa Qbs Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1d QbnH Qcqf QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qcr0 Q9S Qcr2 Qcrb Q6W QcmS QaN.
Import Q6W Qcrc Qcrd QvH Qab Qd2f Qd2g Qd2h QvO Qzg Qzh Que QTR QcF QN Q4U QFD QHI QVT Qd2m QET Qd2n Q7A Qd3E Qae Qau QPr Qcso Q6d Qcs7 QaT Qcs3 Qcs6 QTP QaJ Qcmt Qciu Qcms Qcmu Qns Qmi Qac QDb QTu Qaa QfD Q9G QQ QOk Qpl QuX QcnT QcnU QMq Qsf Qtf QXg QLt Qar.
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
Import Qat QfA QT QU QJv QcR Qai QJ Qab Qqx QrH QQy QA8 QGZ QRy QBi QN Qau QG QAj Qae QIH QJd QAM QaX.
Import extra.
Import QXE Qm9 QkZ QWD QVE QXq Qa7 QL9 QCx Qdr QE3 QVS QUD QXX QXf QaT QYk QdV QUE QPq Qtm Qh6 QrH Qag QY QI2 QS1 Q4U QjQ QDb Qtf Qsf Q1U Qcon Qab QET.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QI2 QFD Qcso QUE QDb Qae Qcs8 Q6d QEB Qcs3 Qcs6.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT Qag QU Quo Qma QqC QQ Qai QJ QN Qau QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QsG Qau Qa7 Qar QaP QaN QY QJ Qab QQ Qac Qad Qw9 QiG QzE.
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
Import QaN QQ QbO Qac QJ QN QG Q1Q.
Open Scope N_scope.
Import Qh6 Qtm QVF QDb QPq Qns Qqx Qmi QrH Qrv QzZ Qsf QGd Qah QuX Qm9 QI2 QXZ QMq Qag Qb2 QfD Qcri QIC QVG Qcrg QDa QAM Qgs Qaa Qpl QOk QPr Qcrt QcsA Qcrs QOJ QtM QdT QSE Qcsn Qcsh Que QFD QzS QaJ QY QkH.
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
Import QG QN Qai QQ QaN Qb2 Qpl QcU QJ Qab QzE QBQ Q9y QEe QVT QvO Q7T.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qrv QtM Qah Qac QcvD QcvE QAv QIC QOJ QUE Qh6 Qtm QfD QVG QDa Qd2c QPr Qd2d Qd3F Qd3E Q7A Qd2b Q4H Q8B Q81 Qd3I QHI QBQ Que QvO Qzg Qzh Qd2n QET QFD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdr QqC QJ Qae Qaa QaJ Qai Qab QQ QG QN QT Qac Qad Qag Qev QkZ Que QfD Qw9 Qb2 Qf3.
Open Scope N_scope.
Import Qar QiG QwK Qa7 Qau QaT Q1R QA1 QFP Q2u.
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
Import Qah QR4 QeN QJ SiteTracker QU QG QQ QN QT QY Qai Qb6 Qad Qae.
Import Qgs Qag Qaa QbX Qac Qdl Qc4 Qgv QaN Qab QdL QWS QFP QaP QYP QYT.
Import QYu ProtectedGlobal.
Import HostMemory.
Import Qag Q1o Q2I Qar Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QbO Qbs Q1w QTd Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 QdT QYH Quo QsG Qma.
Import alist.
Import Qdz QeO.
Import panLang.
Open Scope N_scope.
Import QBQ Que Qzh QvO Qzg Qd3J QGd.
Open Scope N_scope.
Import QtM Qf3 Qfq Qd3K Qd3Y QUF Qh6 Qrv QPS QXm QKZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3Z QBQ Que QYH Qd3K Q9R QSV Qh6 QOJ QUK Qdz QSE QcI0 Q63 QtM Qtm Qrv QdT QeO Qac QQ.
Import QfA QZs QCx QL7 QWR Qeg QZt QY0 QUW QaN Qc4 Qdl ProtectedGlobal QaX QgU Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qm9 Qmi QJw QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8 QQE.
Import Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qag QU QG QQ QY.
Import SourceSemantics.
Import Qac Qah.
Import lemmas.
Import Qev.
Import alignment.
Import extra.
Import option.
Import Qat QtL.
Import asm.
Import list.
Import alist.
Import QcR.
Import ffi.
Import QKQ.
Import QYx QY3.
Import QZk.
Import QPI QOS QZu QfD QZJ QUI Qvt QqP QbX Qac QaJ QeS Qev Qdr Qab Qdz QeO QdT QaP QT Qag QU Qma QQ QJ QN QEx Qau Qar Qiq Qaa Qat QG QY Qa7 Qae Qai QaT QdV Qad QsG QDo QqC Quo.
Import HostMemory.
Import QtL QPI QXl Qns QZD QU1 QQE QE3 QWL Q1r Q1N QzZ QsG Q1T Qa7 QqC QQ1 QcqF QG QJ QN QT QU QQ Qac QY Qah Qai QaJ Qdz QbX QqP Qma Qvt QCW Qae Qad QeS QwK QiG QcqB QcqC.
Import QPS QdV QCW Qvt QqP Qrv Q0r Qcq8.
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
Import Qdr QqC QJ Qae Qaa QaJ Qai Qab QQ QG QN QT Qac Qad Qag Qev QkZ Que QfD Qw9 Qb2 Qf3.
Open Scope N_scope.
Import Qar QiG QwK Qa7 Qau QaT Q1R QA1 QFP Q2u.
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
Import Qah QR4 QeN QJ SiteTracker QU QG QQ QN QT QY Qai Qb6 Qad Qae.
Import Qgs Qag Qaa QbX Qac Qdl Qc4 Qgv QaN Qab QdL QWS QFP QaP QYP QYT.
Import QYu ProtectedGlobal.
Import HostMemory.
Import Qag Q1o Q2I Qar Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QbO Qbs Q1w QTd Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 QdT QYH Quo QsG Qma.
Import alist.
Import Qdz QeO.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3F Qd2m Que Qzh QkH Qd2d Q81 Qd3c QBQ QET Qh6 Qtm QSV QFD QcU.
Import Qd3h Q7A Qd3e Qd3d Qd3b Qd3a Qd3Z Q4H Q8B Qd3I Qd3K QvO Qzg Qd3J Q9h QcvM.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdBy QdBu QdEV QdEd Qd3i QdEU.
Import Qd3D Qd3I Qzg QR1 QZq Qzh Qd3a QdBm QdBv QdBz QdC0 QdC1 Qc3F Qcq8.
Import QN QT QJ QaN Qag Qdl ProtectedGlobal.
Import QQ QY Qad Qah QaT QG QU Qaa Qac QaX QeS QdT QeO Qab Qdz QaJ Qai QaYm Qma.
Import QaYo QqP.
Import Qc3S.
Import Qc3U Qc3Q QaZU QhZ QaY7 Qae Qev Qc3R.
Import Qc3C Qc39 Qc3E Qc3D Qc3I Qc3W Qke Qc4 Qc3V.
Import Qp8 QKZ QwK Qc3d Qh6 QcvM QXm QcqA QPS Qcq9 QcU QdEN QdEM QUF Qgs QdEO QdEP QdFw Qcq3 QzZ QqC Qb2.
Import Qdr QEz Qc3G Qc3X QdV QcR QWL QcY3 Qmi QQ1 Qrv Qsf Q0r Qtf Qcq7.
Import QdBx Qcq6 Qcpi QdSa QdSb QdSc QdSd QdSe QdSf QdSg.
Local Opaque evaluate Yi guestAst.
Import QdEU QdEV SiteTracker Qag7 QbX QqP.
Import QR4 Qhf Qss Qpc QdL Qb6.
Import QdSh QdSi Qdl Qc4.
  Import QdSj.
Definition YlqV(start:S)(lower:N):=forall b last,reached QG.entry_call start YaO b ->reached YaO b YfA last ->lower<=clock last ->exists bo arr pl rows n bs c raw stable rcs nib data m cap,Yl2P start bo arr pl rows n bs c raw stable rcs/\ Ya last(strlit "pl")pl/\ FLOOKUP(globals last)YaF=Some(ValWord nib) /\FLOOKUP(globals(YcG start))YaF=Some(ValWord nib) /\ w2n nib+64<=w2n c/\w2n nib+64<=w2n pl/\ Y43 start last bo arr pl rows n bs c/\ YvI start bo arr pl rows n bs c raw stable rcs last/\ Y0J last bo arr/\m<=8388608/\Yl2i last bo raw data m cap.
Theorem YlqW input ctxt s0 k high b last e:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start high ->YB QG.entry_call start high ->YbO start high ->Yl2Q start(high+1) ->Yg3 start -> (forall b,reached QG.entry_call start YaO b ->YlG YaO b(Yjb start)Y8b) -> (forall entry,reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry ->YdPl start entry) ->Yl2n start ->YlqV start(high+1) ->reached QG.entry_call start YaO b ->reached YaO b YfA last ->lreach YfA last Yxh e ->high+1<=clock e ->exists bo raw data m cap he,reached QG.entry_call start Yxh e/\Yn e he/\w2n he<=w2n Yy/\ FLOOKUP(globals e)(strlit "bo")=Some(ValWord bo) /\m<=8388608/\Yl2i e bo raw data m cap.
Proof.
intros D start U P Seeds Withdraw Pairs Calls Inputs List Exit Rb Tail Way Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Rb Tail)as At.
pose proof(path_mapped _ _ _ _ M At)as Ml.
assert(Cl:clock e<=clock last)by exact(Yay _ _ _ _(Yaa _ _ _ _ Way)).
destruct(Exit b last Rb Tail ltac:(lia))as(bo&arr&pl&rows&n&bs&c&raw&stable&rcs&nib&data&m&cap&VecAt&Pl&Nib&Nib0&NibC&NibPl&Count&Loop&Apart&Small&Rows).
destruct(loop_tail_to_requests input ctxt s0 k high b last e bo arr pl rows n bs c raw stable rcs nib D U P Seeds Withdraw VecAt Rb Tail Pl Nib Nib0 NibC NibPl Count Loop Apart Way Cut)as(z&Rz&Wz&Req&Step).
pose proof Step as(Lz&Kz).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Rb Rz))as Mz.
pose proof Rows as(hl&Hl&Raw&RawLo& ((V0&V8&V16) &Pos&Fit&Room&Lim) &Each).
assert(Hz:exists hz,Yn z hz).
{ destruct(Yl2W _ _ _ _ _ _ _ _ _ _ _ z Lz)as(? & ? & ? & ? & ? & ? &h&Hh&_);exists h;exact Hh. }
destruct Hz as(hz&Hz).
destruct(Yl2y input ctxt s0 k b z e bo arr pl rows n bs c raw stable rcs hz D Pairs Calls Inputs List(proj1 VecAt)Rb Rz Hz Lz Wz)as(Ae& (he&He&_&Le) &Rec&Area).
assert(Floor:exists h,FLOOKUP(globals e)(strlit "heap_ptr")=Some(ValWord h) /\w2n hl<=w2n h<=w2n Yy).
{ refine(YpF bloom_binding YfA last e Yxh(w2n hl)bloom_binding_writers(proj1 Ml)tail_floor _(Yaa _ _ _ _ Way)_).
- exists hl;split;[exact Hl|lia].
- vm_compute;reflexivity. }
destruct Floor as(h1&H1&Lo&_);unfold Yn in He;rewrite He in H1;injection H1 as<-.
assert(BoL:FLOOKUP(globals last)(strlit "bo")=Some(ValWord bo) /\w2n bo+88<=w2n arr).
{ destruct Loop as((rd&rn&rc&sd&sn&sc&_&_&_&top&_& (_& (_& (idx&hj&kj&lj&bj&tj&_&_&_&_&_&_&_&Gj& (B&_) &_) &_) &_) &_) &_);exact(conj B Gj). }
destruct BoL as(BoL&BoArr).
exists bo,raw,data,m,cap,he;split;[exact Ae|split;[exact He|split;[exact Le|split]]].
{ rewrite(proj2(Yaj _ _(proj1 block_output_name_checked)YfA last Yxh e(proj1 Ml)ltac:(vm_compute;reflexivity)(Yaa _ _ _ _ Way)));exact BoL. }
assert(Big:w2n Yy+4096<dimword 64)by(vm_compute;reflexivity).
destruct(Yl2W _ _ _ _ _ _ _ _ _ _ _ last Loop)as(d1&n1&k1&e1&m1&q1&B1).
destruct(Yl2W _ _ _ _ _ _ _ _ _ _ _ z Lz)as(d2&n2&k2&e2&m2&q2&B2).
assert(Same:d1=data/\k1=cap).
{ pose proof B1 as(h&_&_&_& ((A0&_&A16) &_&_&P2&P3) &_).
rewrite V0 in A0;rewrite V16 in A16;split;[congruence|].
assert(X:n2w cap=(n2w k1:word 64))by congruence.
apply(f_equal w2n)in X;rewrite !w2n_n2w,!N.mod_small in X by lia;now symmetry. }
destruct Same as(-> & ->).
assert(Keep:forall b len a,YpN last bo b len ->YA b len a ->memory e a=memory last a).
{ intros b0 len a J W;refine(eq_trans(Area b0 len a _ W)(Kz b0 len a J W)).
exact(proj1(Yl2X _ _ _ _ _ _ _ _ _ _ _ last z Loop Step b0 len)J). }
assert(Raws:YpN last bo raw 24)by exact(proj2(Ypb last _ _ _ _ _ _ _ _ _ raw 24 B1)(or_introl(conj eq_refl eq_refl))).
assert(Datas:YpN last bo data(8*cap))by exact(proj2(Ypb last _ _ _ _ _ _ _ _ _ data(8*cap)B1)(or_intror(or_introl(conj eq_refl eq_refl)))).
assert(RawHi:w2n raw+24<=w2n Yy)by lia.
split;[exact Small|].
refine(Yl2j last e bo raw data m cap hl he Hl He(conj Lo Le)_ _ _ Rows).
- destruct B1 as(_&_& (_&E1) &_);destruct B2 as(_&_& (_&E2) &_).
refine(eq_trans _(eq_trans E2(eq_sym E1))).
assert(BoH:w2n bo+88<=w2n Yy)by(pose proof(proj1(Yl2Y start bo arr pl rows n bs c raw stable rcs last hl Loop Hl raw 24 Raws));lia).
apply Rec;rewrite Yo by lia;lia.
- intros q Q;apply(Keep raw 24 _ Raws);unfold YA;rewrite Yo by(destruct Q as[->|[->| ->]];lia);destruct Q as[->|[->| ->]];lia.
- intros i I;apply(Keep data(8*cap)_ Datas);unfold YA;rewrite Yo by lia;lia.
Qed.
  End QdzJ.
Module QdzK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdr QbW Qks Qeh QqC QJ Qae Qaa Qab Qan QQ QN QT Qad QkZ Que QfD Qw9.
Open Scope N_scope.
Import Qar QZ Qcb QiG QbM Qa7 Qau QaT QbW Q1R Qcy Qcv QA1 QFP Q2u.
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
Import QeN QJ SiteTracker QQ QN QT Qad Qae.
Import QZ Qan Qaa QbX Qc4 Qgv QaN Qab QWS QaZ QFP QaP.
Import QYu ProtectedGlobal Qcb.
Import HostMemory.
Import Q1o Q2I Qar Qau QeF Qcx QA1 QDa Q2t.
Import Qat QHn QjQ QbO Qbs Q1w QTd QnN Q4n ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3b Q17 QcF QjA Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G QD1 Q4z Q1b Q36 QVt Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import QcC Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 QYH Quo QsG QHv.
Import alist.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QBQ.
  Section Carry.
Variables(start:S) (bo arr pl rows n bs c raw stable rcs:word 64).
Hypothesis Order:w2n bs+80<=w2n bo.
Theorem YlqX(Q:word 64->N->Prop)(s t:S)hp top:mapped s ->Yn s hp ->Yn t top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s ->YY7 s t hp bs -> (forall k,List.In k(strlit "ws"::Yha) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->loop_entry start bo arr pl rows n bs c raw stable rcs s ->YD3 s hp bs bo arr c Q ->YQ8 s hp arr Q ->YD3 t top bs bo arr c Q/\YQ8 t top arr Q.
Proof.
intros M H T Span D B Keep Keys Entry(QLow&QRows&QIndex&QW)QCache;destruct Entry as(rdata&rn&rcap&sdata&sn&scap&RCap&SCap&Live&h&Lim&At&Rows&Rcs).
pose proof At as(Ptr&_);unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof(fun b len=>YjIV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b len At)as Fit.
pose proof At as(_&Cat&SlotR&SlotS&FitR&FitS&Heads&Tail& (VLow&_&_&_) &_).
set(V:=YhX raw rdata rcap stable sdata scap)in*.
destruct QW as(dir&parts&records&zones&buf&floor&W&Protect).
pose proof W as(Dir&Views&Addr&Range&Buf&KeyEnd&Block&Cell&Buffer&KeyReg).
assert(Vr:V raw 24)by(left;auto).
assert(Vs:V stable 24)by(right;right;left;auto).
pose proof(VLow raw 24 Vr)as RawLow;pose proof(Fit raw 24 Vr)as RawTop.
assert(Names:forall k,List.In k Yha ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by(intros k In;apply Keys;right;exact In).
assert(Kin:forall k,List.In k[strlit "journal";strlit "bal_key_buf";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;apply Names;unfold Yha;cbn[List.In]in In|-*;tauto. }
pose proof(Ye9v s t bo arr pl rows n bs c hp top M H T Span D B Keep Names Cat)as CatT.
pose proof Cat as(_& (idx&Jn) &Idx&_).
pose proof Jn as(ho&key&log0&hdr&tab0&_&_&_&_&_&_&_&BoArr&_).
pose proof(w2n_lt hp)as Small.
destruct Live as(h1&world&item&P1&Work&Wc&Place&Gap).
unfold Yn in P1;rewrite H in P1;injection P1 as<-.
assert(Live:YdQ start s bs arr)by(exists hp,world,item;exact(conj H(conj Work(conj Wc(conj Place Gap))))).
pose proof(Yiga start s t bs pl rows n bo arr c hp top Cat ltac:(lia)H T(proj1 Span)D B(Keys _(or_introl eq_refl))Keep Live)as LiveT.
pose proof(fun P Q=>YevX s t bs pl rows n bo arr c hp P Cat H D B Keep Q)as RowStep.
assert(BlockLow:88<=w2n bs).
{ destruct(proj1 Block)as(b&len&R&Lo&Hi);pose proof(proj1(proj2(proj2(proj2 Dir)))b len R);lia. }
assert(BoField:forall off,off<=80 ->memory t(bo+n2w off)%w=memory s(bo+n2w off)%w)by(intros off O;apply Keep;rewrite Yo by lia;lia).
assert(HeadKeep:forall l,V l 24 ->forall a,header_word l a ->memory t a=memory s a).
{ intros l In a(off&O& ->);pose proof(VLow l 24 In);pose proof(Fit l 24 In).
apply Keep;rewrite Yo by(destruct O as[->|[->| ->]];lia);destruct O as[->|[->| ->]];lia. }
assert(WLo:sourceBase<=w2n world).
{ pose proof(proj1 Work);assert(sourceBase<=w2n YG)by(vm_compute;discriminate);lia. }
assert(CacheT:YbY t top world item).
{ refine(YiR s t hp top world item Wc(proj1 Span)(Keys _(or_introl eq_refl))D B _).
intros b len a Reg[L R];pose proof(YlB s hp world item WLo Wc b len Reg)as(F1&F2&F3).
apply Keep;[lia|lia|].
destruct Place as(lo&hi&_&tab&_&_&_&_&Eq&End&_).
pose proof Wc as(_& (_&Slot) &_&Room&_);unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
destruct Reg as[(-> & ->)|Seg];[left;lia|destruct(Gap b len Seg)as[Early|[Late _]];lia]. }
split.
- split;[exact QLow|split;[exact(RowStep _ QRows)|split]].
+intros r Nm Ready.
destruct Idx as(h2&log1&buf0&items&r0&Old&_&_&_&_&_&_&_&_&Bounds&Nm0&_&_&Ready0&Apart&_).
unfold Yn in Old;rewrite H in Old;injection Old as<-.
assert(ReadyT:YaC t top r0).
{ pose proof Ready0 as(Base&Wd&Wide&Content).
split;[exact Base|split;[exact Wd|split;[exact Wide|]]].
refine(Yf3 s t hp top _ _ _(table_lanes r0)_ Content(proj1 Span)Wd eq_refl D B _).
intros b len a Sg(L&U);pose proof(Ydn s hp r0 b len Ready0 Sg)as(Lo&Hi).
pose proof(Apart(n2w 88)(w2n bs+80-88)b len(or_introl(conj eq_refl eq_refl))Sg)as Z.
unfold sourceBase in Base;unfold YU in Z;change(w2n(n2w 88:word 64))with 88 in Z;apply Keep;lia. }
assert(E:r=r0).
{ apply(Ya8 t top top r r0(YaQ t top r Ready)(YaQ t top r0 ReadyT)).
rewrite(Kin(Yaf false))in Nm by(cbn;tauto);rewrite Nm0 in Nm;injection Nm as E;now symmetry. }
subst r;exact(QIndex r0 Nm0 Ready0).
+exists dir,parts,records,zones,buf,floor;split;[|exact Protect].
split;[|split;[|split;[exact Addr|split;[lia|split;[rewrite Kin by(cbn;tauto);exact Buf|auto]]]]].
*refine(Yp0 s t hp top dir parts parts records zones Dir M D B T(proj1 Span)(or_introl eq_refl) (Kin(strlit "bal_accounts")ltac:(cbn;tauto))_).
intros b len Pc a(L&U);pose proof(YnP s hp dir parts records zones Dir b len Pc)as(Lo&_&Hi).
pose proof(YCL s hp dir parts records zones bs 80(proj2(proj2(proj2(proj2(proj2 Dir))))) (proj1 Block)(proj1(proj2 Block))(proj2(proj2 Block))b len Pc)as Ap.
unfold YU in Ap;apply Keep;lia.
*exact(Ye9j s t hp top bs(proj1 Span)D B Keep ltac:(lia) (Kin(Yaf false)ltac:(cbn;tauto))pl rows n bo arr parts records zones H Idx Views).
- intros w it(L1& (_&L2) &_&_&L3)b len Sg High p k In.
destruct CacheT as(N1& (_&N2) &_&_&N3).
rewrite N1 in L1;injection L1 as<-;unfold Yj in L2,N2;rewrite N2 in L2;injection L2 as E.
pose proof(Ya8 t top top it item(YaQ t top it L3)(YaQ t top item N3)(eq_sym E))as ->.
exact(QCache world item Wc b len Sg High p k In).
Qed.
End Carry.
End QdzK.
Module QdzL.
Import QfA Qeg QaN Qc4 ProtectedGlobal QaX QgU Qfq Qbb Qm9 Qmi QJw QBq QkZ QbW Qf4 QhS Qms Qhi Qgq Qj0 Qh8 QQE.
Import Qay Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Import Parameters.
Import QQ.
Import SourceSemantics.
Import lemmas.
Import QZ.
Import alignment.
Import extra.
Import option.
Import Qcb Qat QtL.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKQ.
Import QYx Qew QY3.
Import QZk.
Import QPI QZu QZJ QbX Qdr Qab QaP QT Qcb QQ QJ QN QEx Qau Qar Qiq QZ Qaa Qat Qa7 Qae QaT Qad QqC.
Import HostMemory.
Import QtL QPI QXl Qns QZD QU1 QQE QE3 QWL Q1r Q1N QzZ Qa7 QqC QQ1 QcqF QJ QN QT QQ QbX Qcb QZ Qae Qad QiG.
Import QPS Qcb Qrv Q0r Qcq8.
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
Import Parameters.
Import Qdr QbW QqC QJ Qae Qaa Qab QQ QN QT Qad Qay QkZ Que Qw9 Qew.
Open Scope N_scope.
Import Qar QZ Qcb QiG Qa7 Qau QaT QbW Q1R QA1 Q2u Qf4.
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
Import QeN QJ SiteTracker QQ QN QT Qad Qae.
Import QZ Qaa QbX Qc4 Qgv QaN Qab QWS Qf4 QaP.
Import QYu ProtectedGlobal Qcb.
Import HostMemory.
Import Q1o Q2I Qar Qau QA1 QDa Q2t.
Import Qat QHn QbO Qbs Q1w QTd Q4n ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3b QcF QjA Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G QD1 QVt Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import Q22 Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QYH.
Import alist.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qd3a Qd3F Q4H Q8B Qd2m Que Qzh Q81 Qtm Qew QET Qf4 QdBm QdBv QdBz QdC0 Qcr7 Qcr5 QdEV QdC1 QBQ Qzg QvO QdzK.
  Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Definition YOi(s:St)(d:word 64)(m:N)(b:word 64)(len:N):=len=40/\exists i,i<m/\Yj s d(8*i)=Word b.
Definition few_topics(s:St)(b:word 64):=w2n(Qbv.Y8(memory s)b 16)<=1048576.
Definition YYH(bo arr bs c raw:word 64)(s:St):=exists hp buf d m cp,Yn s hp/\w2n hp<=w2n Yy/\FLOOKUP(globals s)Ybt=Some(ValWord buf) /\ Ye4 s raw d m cp/\m<=cp/\w2n bo<=w2n raw/\w2n raw+24<=w2n d/\w2n d+8*cp<=w2n hp/\ (forall b len,YOi s d m b len ->w2n arr+128<=w2n b/\w2n buf+64<=w2n b/\w2n b+len<=w2n hp/\few_topics s b) /\ (forall b len l k,YOi s d m b len ->YpN s bo l k ->YU b len l k) /\ Yjyi(fun b len=>Y0E(YpN s bo)arr b len \/YOi s d m b len)s bs arr/\ YD3 s hp bs bo arr c(YOi s d m) /\YQ8 s hp arr(YOi s d m).
Lemma YlqY {F}(s:state 64 F)hp bs bo arr c(V W:word 64->N->Prop):(forall b len,W b len ->V b len) ->YD3 s hp bs bo arr c V ->YD3 s hp bs bo arr c W.
Proof. exact(Yjjv s hp bs bo arr c V W). Qed.
Section Frame.
Variables(start:St)(bo arr pl rows n bs c raw stable rcs:word 64).
Hypothesis BlockLow:w2n bs+80<=w2n bo.
Hypothesis KeyLo:w2n bs+80<=w2n(YD bs).
Local Abbreviation Whole s:=(count_state start s bo arr pl rows n bs c/\YvI start bo arr pl rows n bs c raw stable rcs s).
Theorem YlqZ(s t:St)hp top:mapped s ->Yn s hp ->Yn t top ->w2n hp<=w2n top<=w2n Yy ->(aligned 3 top ->aligned 3 hp) ->memaddrs t=memaddrs s ->be t=be s ->YY7 s t hp bs -> (forall k,List.In k(strlit "ws"::Yaf true::Yha) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->Whole s ->YYH bo arr bs c raw s ->YYH bo arr bs c raw t.
Proof.
intros M H T Span Al Dom Byte Keep Keys Wh(h0&buf&d&m&cp&H0&Lim&Kb&Words&Fit&Lo&Hd&Ed&Rows&Apart&Clear&Region&Cache).
assert(h0=hp)by(unfold Yn in H,H0;rewrite H in H0;now injection H0);subst h0.
destruct(Yk60 start bo arr pl rows n bs c raw stable rcs BlockLow KeyLo s Wh)as(_&_&_&_&BsLow&_).
pose proof(Yk61 start bo arr pl rows n bs c raw stable rcs BlockLow KeyLo s t hp top M H T Span Al Dom Byte Keep Keys Wh)as WhT.
pose proof(w2n_lt hp)as Small.
assert(K:forall(l:word 64)o,w2n bo<=w2n l ->w2n l+o+8<=w2n hp ->memory t(l+n2w o)%w=memory s(l+n2w o)%w).
{ intros l o L E;assert(Eo:w2n(l+n2w o)%w=w2n l+o)by(apply Yo;lia).
apply Keep;rewrite Eo;[lia|lia|right;lia]. }
destruct Wh as(C&Entry&Reads&bufE&KbE&Sides).
pose proof Entry as(rdata&rn&rcap&sdata&sn&scap&R1&R2&Ready).
pose proof(YZ6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ready)as Vec.
assert(Vec1:YQ6 t bo raw rdata rn rcap stable sdata sn scap).
{ pose proof Vec as(h&P& (D40&Slot40) & (D72&Slot72) & ((A1&A2&A3) &A4&A5&A6& (A7&A8)) & ((B1&B2&B3) &B4&B5&B6& (B7&B8))).
assert(h=hp)by(unfold Yn in P,H;rewrite P in H;now injection H);subst h.
destruct Ready as(_&h9&_& (_&_&_&_&_&_&_&_& (Hi&_) &_) &_).
pose proof(Hi raw 24(or_introl(conj eq_refl eq_refl)))as RawHi.
pose proof(Hi stable 24(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))as StHi.
exists top;split;[exact T|].
split;[split;[rewrite Dom;exact D40|unfold Yj in*;rewrite K by lia;exact Slot40]|].
split;[split;[rewrite Dom;exact D72|unfold Yj in*;rewrite K by lia;exact Slot72]|].
unfold YHB,Ye4,Yj in*;rewrite !K by lia;split;repeat split;auto;lia. }
assert(Area:forall b len,YpN t bo b len ->YpN s bo b len).
{ intros b len J;exact(proj2(Ypb _ _ _ _ _ _ _ _ _ _ b len Vec)(proj1(Ypb _ _ _ _ _ _ _ _ _ _ b len Vec1)J)). }
assert(List:forall b len,YOi t d m b len ->YOi s d m b len).
{ intros b len(E&i&I&W);split;[exact E|exists i;split;[exact I|]].
unfold Yj in*;rewrite K in W by lia;exact W. }
assert(NamesL:forall k,List.In k(strlit "ws"::Yha) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k[E|I];[exact(Keys k(or_introl E))|exact(Keys k(or_intror(or_intror I)))]. }
destruct(YlqX start bo arr pl rows n bs c raw stable rcs BlockLow(YOi s d m)s t hp top M H T Span Dom Byte Keep NamesL Entry Region Cache)as(RegionT&CacheT).
exists top,buf,d,m,cp.
split;[exact T|split;[exact(proj2 Span)|split;[|split;[|split;[exact Fit|split;[exact Lo|split;[exact Hd|split;[lia|]]]]]]]].
- rewrite<-Kb;apply Keys;unfold Ybt;cbn;tauto.
- unfold Ye4,Yj in*;rewrite !K by lia;exact Words.
- split;[|split;[|split;[|split]]].
+intros b len J;destruct(Rows b len(List b len J))as(A1&A2&A3&A4);split;[exact A1|split;[exact A2|split;[lia|]]].
pose proof(proj1 Region b len(List b len J))as Low;destruct J as(-> &_);unfold few_topics,Qbv.Y8 in*.
rewrite K by lia;exact A4.
+intros b len l k J V;exact(Apart b len l k(List b len J)(Area l k V)).
+intros h1 P1 A1.
refine(Yjyk _ _ t bs arr h1 P1 _ _(YjzX _ start s t bo arr pl rows n bs c hp top M H T Span Al KeyLo Dom Byte Keep Keys(proj1 C)Clear h1 P1 A1)).
*intros b len[(J&Hi)|J];left;[left;exact(conj(Area b len J)Hi)|right;exact(List b len J)].
*destruct WhT as((((_&_&_&Seed&_) &_) &_) &_);eexists;exact Seed.
+exact(YlqY t top bs bo arr c _ _ List RegionT).
+intros w it Wt b len Sg Hb p k J;exact(CacheT w it Wt b len Sg Hb p k(List p k J)).
Qed.
End Frame.
End QdzL.
Module QdzM.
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
Import Parameters.
Import Qt4 Qat QN Qar Qau Qae Qvp Qtr QJ Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ReceiptHistoryRelocationStep.
Import Stdlib.Logic.Classical.
Import Qtr Qvp.
  Lemma Ylqa {A}(P:A->Prop)(xs:list A):exists ys,forall r,List.In r ys<->List.In r xs/\P r.
Proof.
induction xs as[|x xs(ys&IH)];[exists[];intro r;cbn;tauto|].
destruct(classic(P x))as[H|H].
- exists(x::ys);intro r;cbn;rewrite IH;split;[intros[<-|(I&Q)];auto|intros([<-|I] &Q);auto].
- exists ys;intro r;cbn;rewrite IH;split;[intros(I&Q);auto|intros([<-|I] &Q);[contradiction|auto]].
Qed.
Definition Ylqb {F}(s:state 64 F)tx(p:word 64)(k:N):=exists h outer src,Yn s h/\YhW s tx h outer src/\ YhC s h src(Ydd src) /\ forall c l,Ydd src c l ->YU p k c l.
End QdzM.
Module QdzN.
Import Q8b Qn6 QA8 Qu0 Qqx.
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
Import QfR QcC Qfk Qb3 Qt4 Qat Qdw Qa5 Qah Qcs Qbr QaR QQ QaI Qb8 Qac QJ Qab QhE Qgw Qgz QcSV Qn6 QN QG Qcu Q75.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcY9 Qm9.
Import HostMemory.
Import QcYA QTu Qcoo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qj6 Qke.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qaa QZ QaG Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ Qag ProtectedGlobal Qad.
Import Qac.
Import Qaj Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKw Qhl Qah Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QzG QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import QZ Qeg.
Import Classical.
Import Qnr.
Import QN QQ SiteTracker QJ Qiq Qad Qbb QbJ Qaj QjZ Qkz QeN QCA Qaa Qom.
Import alignment.
Import QvH QoA QDr Qao Qn5 QLG QN Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qaa Qat Qha.
Import SiteTracker Qac.
Import Qab Qau Qag QQ.
Import Qiq QSz Qaj QaP QaT QjZ QCy QRp QdQ.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Import asm.
Import QO2 QG QPC Qof Qsu QZ Q8C QbJ Qcw.
Import FrameIterationWork Qer Qa5.
Import Qab Qaj Qj5 Qag Ql3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import lemmas.
Import list.
Import extra.
Import QcC Qag Ql3 QQ Qab QN Qb3 Q8b Qn6 QA8 Qu0 Qqx.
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
Import QfR QcC Qfk Qb3 Qt4 Qat Qdw Qa5 Qah Qcs Qbr QaR QQ QaI Qb8 Qac QJ Qab QhE Qgw Qgz QcSV Qn6 QN QG Qcu Q75 QcY9 Qm9.
Import HostMemory.
Import HostMemory.
Import QaG QZ Qao Qac QcKa Qp1 Qgz QbR Ql3 QdQ Qau Qa3 QbF Qd22 QcrH QcrD QcYA Qd9J.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QdQ FrameIterationWork Qa5 Qbr QaR QaI Qb8 QJ Qab QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Import QdA5.
  Theorem Ylqc input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first floor(Live:S->Prop)last tailfin ret child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->YbV bs tx log bo arr floor -> (lower<=clock head ->YrW start bs pl rows n bo arr tx log buf msg fence first(Yc8 head)) ->YiMu start head lower bs tx msg fence first Live ->YiMv start head lower bs pl rows n bo arr tx log buf msg fence first Live -> (forall x,Qbr.driver_prefix head x ->Yan Yaq x=true ->lower<clock x ->live_history Live head x/\Yaw x) ->evaluate(driver,head)=(Some(panSem.Return ret),last) ->lower<=clock last ->Yl tailfin=Yl last ->Yjr2 head last lower child ->Yj tailfin child 160=panSem.Word(n2w 0) ->exists x rec tail ws item,Qbr.driver_prefix head x/\Yan Yaq x=true/\lower<clock x/\live_history Live head x/\ YaI x child rec tail/\payment_packet start bs tx msg fence first x/\ YfX bs pl rows n bo arr tx log buf msg fence first x((child,rec)::tail) /\ Yaz x ws item/\Yaz tailfin ws item/\ memory tailfin=memory x/\memaddrs tailfin=memaddrs x/\be tailfin=be x/\ (forall key,List.In key Yjr3 ->FLOOKUP(globals tailfin)key=FLOOKUP(globals x)key) /\ Ycc x tailfin bs tx msg fence first/\ Yaw x/\exists mid ep fin,Yl mid=Yl x/\evaluate(epilogue_call,mid)=(None,ep) /\ evaluate(YoN,ep)=(None,fin) /\Yl tailfin=Yl fin.
Proof.
intros D start Site Bounds Seed Packets Steps Ready _ _ Back Last Zero.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Mh.
destruct Last as(x&y&rec0&Pr&On&Iter&Go&Cut&Eq&Chain0).
destruct(Yjr1 x y(proj1(path_mapped _ _ _ _ Mh(Yck head x Pr)))On Iter Go)as(mid&ep&fin&Frame&Epi&Root&Fin).
pose proof(eq_trans Eq Fin)as End.
destruct(Ye8 x On)as(gw&_&_&Pos).
pose proof(evaluate_clock _ _ _ _ Iter)as Tick;change(clock(dec_clock x))with(clock x-1)in Tick.
assert(Age:lower<clock x)by lia.
destruct(Ready x Pr On Age)as(Hist&Links).
pose proof Bounds as(Before&B1&B2&B3&_).
pose proof(YYE input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first Live D Site Before ltac:(lia)Seed Packets Steps x Hist On ltac:(lia))as Chains.
pose proof(Packets x Hist On ltac:(lia))as Packet.
pose proof Packet as(((ev&rec&tail&root&stack&Exec&Nest&Spill&_) &_) &_).
pose proof(proj1 Exec)as(E&Cur&_).
pose proof(proj1 Chain0)as Active.
assert(ev=child)by(unfold YE in E,Active;rewrite Active in E;now injection E).
subst ev.
assert(Chain:YaI x child rec tail)by exact(conj Active(conj Cur Spill)).
pose proof(Chains child rec tail Chain)as Store.
pose proof(path_mapped _ _ _ _ Mh(Yck head x Pr))as Mx.
assert(Mm:mapped mid)by(change(mapped(Yl mid));now rewrite Frame).
destruct(YibW mid ep bs pl rows n bo arr tx log buf msg fence first _ floor Mm Bounds(Ycb x mid Frame Links) (YgL bs pl rows n bo arr tx log buf msg fence first x mid _ Frame Store)Epi)as(_&Owner&Move& (High&_) &_).
destruct(YiMz ep fin tailfin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(YI _ _ _ _ Epi Mm)Root(eq_trans Back End)Owner)as(_&Save&w&q&Prev&Done).
assert(MemF:memory tailfin=memory ep).
{ change(memory(Yl tailfin)=memory ep);rewrite Back,End;exact(YNJ ep fin Root). }
destruct(YaM _ _ _ Nest)as((Fr&_) &_).
pose proof Fr as(Lo&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Zm:Yj mid child 160=panSem.Word(n2w 0)).
{ unfold Yj in Zero|-*;rewrite MemF in Zero.
rewrite High in Zero;[exact Zero|].
change(w2n Yy)with scratchStart;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Am:YE mid child)by(change(YE(Yl mid)child);rewrite Frame;exact Active).
pose proof(Yjr0 mid ep child(proj1 Mm)Am Zm Epi)as Quiet.
pose proof(eq_trans Quiet Frame)as Ex.
destruct(evaluate_invariants _ _ _ _ Root)as(Dr&_&Br&_).
exists x,rec,tail,w,q.
split;[exact Pr|split;[exact On|split;[exact Age|split;[exact Hist|split;[exact Chain|split;[exact Packet|split;[exact Store|]]]]]]].
split;[exact(YpV ep x w q Prev(f_equal(@Yx _) (eq_sym Ex)) (f_equal(@memaddrs _ _)(eq_sym Ex)) (f_equal(@be _ _)(eq_sym Ex)))|].
split;[exact Done|].
split;[rewrite MemF;exact(f_equal(@memory _ _)Ex)|].
split;[change(memaddrs(Yl tailfin)=memaddrs(Yl x));rewrite Back,End,<-Ex;exact Dr|].
split;[change(be(Yl tailfin)=be(Yl x));rewrite Back,End,<-Ex;exact Br|].
split.
- intros key I;pose proof return_keys_kept as Check;rewrite forallb_forall in Check.
change(FLOOKUP(globals(Yl tailfin))key=FLOOKUP(globals(Yl x))key);rewrite Back,End,<-Ex.
change(FLOOKUP(globals fin)key=FLOOKUP(globals ep)key).
refine(Yap key(fun _=>false)_(YoN,ep)(proj1(YI _ _ _ _ Epi Mm)) (Check key I)_ _ Root).
apply forallb_forall;intros row _;reflexivity.
- split;[exact(Yfa x mid tailfin _ _ _ _ _(Ya3 x mid _ _ _ _ _ Frame) (Yfa mid ep tailfin _ _ _ _ _ Move Save))|split;[exact Links|exists mid,ep,fin;exact(conj Frame(conj Epi(conj Root(eq_trans Back End))))]].
Qed.
  Theorem Ylqd(x mid ep fin tailfin:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first frames floor:mapped x ->Yaw x ->YbV bs tx log bo arr floor ->YfX bs pl rows n bo arr tx log buf msg fence first x frames ->Yl mid=Yl x ->evaluate(epilogue_call,mid)=(None,ep) ->evaluate(YoN,ep)=(None,fin) ->Yl tailfin=Yl fin ->exists lo,w2n tx<=lo/\YpC lo tailfin tailfin bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Mx Links Bounds Store Frame Epi Root Back.
assert(Mm:mapped mid)by(change(mapped(Yl mid));now rewrite Frame).
pose proof(YgL bs pl rows n bo arr tx log buf msg fence first x mid _ Frame Store)as Sm.
destruct(YibW mid ep bs pl rows n bo arr tx log buf msg fence first _ floor Mm Bounds(Ycb x mid Frame Links)Sm Epi)as(_&Owner&_&_&Groups&ws&item&Old&New).
destruct(YiMz ep fin tailfin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(YI _ _ _ _ Epi Mm)Root Back Owner)as(Final&_&w&q&Prev&Done).
destruct(live_cache_unique ep ws item w q New Prev)as(-> & ->).
pose proof Final as(_&_&_&_&_& (_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_)).
pose proof Sm as(_&_&_&addr&lo&prior&Lo&Live&Floor&_).
exists lo;split;[exact Lo|].
refine(Yiap mid ep fin tailfin bs pl rows n bo arr tx log buf msg fence first _ floor _ _ Mm(Ycb x mid Frame Links)Bounds Epi Groups Sm Root Back Bs Ts Old Done lo _).
exists addr,prior;exact(conj Live Floor).
Qed.
End QdzN.
Module QdzO.
Import QVr QWz Qhl Q33 Q18 Qat QSA QXk Qfx QcK QUT QEl QJ QTC QF2 Qwg QQt QcU QV8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qah QQ QaI Qfx Qyl Qac Qai QJ Qab QOH QcF QjA Qfp QY QaQ QN QG Qae Qbs Qcu QQO QQn QxR.
Import HostMemory.
Import QXW QZ0 QXz Qao.
Import alignment.
Import QSh QcvS Q19 QQt Qwg QQ8 Q3m QVZ Q2T QxH QcvT QcvX QclV Qclp Q0w Qcx7 Qcm8 Qcx6 Qc4 Qcwb Qcx8 Qcx9 Qcx5 Qcm7 QcxA Qns Qm9 Qlz Qmi QkZ QcC Qau Qa7 QaQ Qcwe Qcw2 Qcw0 QcxB Qd1G Qd1H Qcw3 Qcl0 Qclj Qckj QxR Qi6 Qux QuC QcTw QcTH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qfg.
Import Qrq Qno Qb1 Qa3 Qckz Qd1K Qac4 Qb9 QbR QcF QlS Qpr Qnn Qd22 Qgw QhE Qd9J QdA5 QdA6 QdA7 QdA8 QdAo QdAq QdAr.
Import Qcr5 Qa5 QaR FrameIterationWork.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdAt Qcs Qu0 QdzN.
  Section Reads.
Context {W:ReadPieces}.
Theorem Ylqe input ctxt s0 k lower bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop front(p s last:S)child ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YbO start(lower+1) ->setter_tables_from start(lower+1) ->YhY start lower ->Yib start(lower+1) ->ordinary_range_roots start(lower+1+1) ->ordinary_range_debits start(lower+1+1) ->reached QG.entry_call start YaA p ->QSh.ordinary_open_state start(lower+1)bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p child ->reads_clear bs tx msg p ->(forall b len,read_piece b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n tx) ->reads_kept log(Qcx5.ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop)tx p ->YbD p msg ->Ybi p child msg ->YdF p dir(Yc0(Yh3 p)tx) ->evaluate(preparation,p)=(None,s) ->reached YaA p prepared s ->evaluate(prepared,s)=(Some(panSem.Return ret),last) ->lower+1+1+1+1<=clock last ->Yn p front ->(forall s z x y head finish out,Yjuf p s z x y head finish out ->lower+1+1+1+1<=clock finish ->Yjug bs tx msg fence first front pl bo arr log buf packet head) ->Yj last child 160=Word(n2w 0) ->exists head v rec tail,YaI v child rec tail/\memory last=memory v/\memaddrs last=memaddrs v/\be last=be v/\ FLOOKUP(globals last)(strlit "heap_ptr")=FLOOKUP(globals v)(strlit "heap_ptr") /\ (exists w item,Yaz v w item/\Yaz last w item) /\ (forall X,YZ v bs tx msg fence first X ->YZ last bs tx msg fence first X) /\ Qd28.Yjeg bs tx msg fence first front pl bo arr log buf(eq packet)head v/\ forall row,Qd28.YSP v row ->exists lo,w2n tx<=lo/\ YpC lo last last bs pl row(n2w 1)bo arr tx log buf msg fence first.
Proof.
intros D start U P Seeds Setters Auth Transfers Roots Debits Rp Open Clear Bounds Kept Order Links Area Prep PS Run Cut0 StopAt Rows Quiet.
assert(Cut:lower+1<=clock last)by lia.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(ordinary_open_reads _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p child Open Clear Bounds)as OpenW.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Rp PS))as Ms.
destruct(prepared_run s last ret Ms Run)as(z&x&y&head&finish&out&Rx&Store&Same&Snap&Txs&Call&Hf&Ch&Rh&Drive&Ef&Tf).
pose proof(reached_trans _ _ _ _ _ _ PS Rx)as PX.
pose proof(reached_trans _ _ _ _ _ _ PS Rh)as PH.
pose proof(reached_trans _ _ _ _ _ _ Rp PH)as At.
pose proof(evaluate_clock _ _ _ _ Drive)as Td.
assert(CutF:lower+1<=clock finish)by lia.
assert(Route:Yjuf p s z x y head finish out)by exact(conj Prep(conj PX(conj Store(conj Same(conj Snap(conj Txs(conj Call(conj Hf(conj Ch(conj PH Drive)))))))))).
destruct(Yjui input ctxt s0 k lower bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop front p s z x y head finish child out D U P Seeds Setters Auth Transfers Roots Debits Rp Open Clear Bounds Kept Order Links Area Route ltac:(lia)StopAt)as(_&Active& (rec0&Cur0&Kind0) &Geo&Protected&Fit&wide&WideP&LiveAt&Packets&Stored&Floor&Chained&Steps&Sorted&RowSteps).
assert(CutF3:lower+1+1+1<=clock finish)by lia.
assert(HistAt:forall x,Qbr.driver_prefix head x ->Yan Yaq x=true ->lower+1+1+1<clock x ->live_history(fun x=>(YbB x bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\Yaw x) /\Ycp x)head x/\Yaw x)by(intros x0 Past On T;exact(conj(proj1(LiveAt x0 Past On(N.lt_le_incl _ _ T)))(proj2(proj1(proj2(LiveAt x0 Past On(N.lt_le_incl _ _ T))))))).
assert(LastFrame:Yjr2 head finish(lower+1+1+1)child).
{ destruct(Qd0x.YjY7 head finish out child rec0(lower+1+1+1+1) (path_mapped _ _ _ _ M At)Drive ltac:(lia)Active Cur0 Kind0(fun x Past On T=>Chained x Past On ltac:(lia)) (fun x y1 Past On Ry On1 T=>Steps x y1 Past On Ry On1 ltac:(lia)) (fun x mid ep r Past On T Fm _ Epi _ Cr=>proj2(Yjr4 input ctxt s0 k head(lower+1+1+1)bs pl rows n bo arr tx log buf msg fence first floor _ D At Geo(fun _=>Protected)Packets Stored HistAt x mid ep Past On ltac:(lia)Fm Epi)r Cr))as(x1&y1&_&_&Past&On&Iter&T1&End&ChL&_&_&_&Off).
exists x1,y1,rec0;exact(conj Past(conj On(conj Iter(conj Off(conj(N.le_trans _ _ _(N.le_add_r _ 1)T1)(conj End ChL)))))). }
destruct(Ylqc input ctxt s0 k head(lower+1+1+1)bs pl rows n bo arr tx log buf msg fence first floor(fun x=>(YbB x bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\Yaw x) /\Ycp x)finish last out child D At Geo(fun _=>Protected)Packets Stored HistAt Drive CutF3 Ef LastFrame Quiet)as(v&rec&tail&w&item&Past&On&Tx&Hist&Chain&Packet&Storage&Cache&CacheF&Mem&Dom&Byte&Keys&Resv&Lnk&mid0&ep0&fin0&Fr0&Ep0&Ro0&Ba0).
assert(Heap:exists hp,Yn last hp/\w2n front<=w2n hp).
{ pose proof(proj1(proj1(proj1(proj2(LiveAt v Past On(N.lt_le_incl _ _ Tx))))))as(hp&_&_&_&Ptr&_).
exists hp;split;[|exact(Fit v Past hp Ptr)].
unfold Yn in Ptr|-*;rewrite(Keys(strlit "heap_ptr")ltac:(cbn;tauto));exact Ptr. }
destruct Heap as(hp&Ptr&Above).
assert(Low0:forall b len,YcK last child b len ->w2n front<=w2n b).
{ intros b len Pk;apply(Floor v Past On(N.lt_le_incl _ _ Tx)child rec tail Chain child rec(or_introl eq_refl)b len).
unfold YcK,YeP,Yj in Pk|-*;rewrite<-Mem;exact Pk. }
pose proof(Rows s z x y head finish out Route ltac:(lia))as Seed.
destruct(Qd28.prefix_rows bs tx msg fence first front pl bo arr log buf(eq packet)head head(lower+1+1+1+1) (path_mapped _ _ _ _ M At)Seed(fun x0 y0 Past0 On0 Ry On1 T=>RowSteps x0 y0 Past0 On0 Ry On1(N.le_trans _ _ _(N.le_add_r _ 1)T))v Past On ltac:(clear -Tx;lia))as(own&h1&Inv).
exists head,v,rec,tail;split;[exact Chain|split;[exact Mem|split;[exact Dom|split;[exact Byte|split;[exact(Keys(strlit "heap_ptr")ltac:(cbn;tauto))|split;[exists w,item;exact(conj Cache CacheF)|split;[exact Resv|split;[exists own,h1;exact Inv|]]]]]]]].
intros row Listed;pose proof Inv as(_&_&_&_&_&_&Stay&_).
exact(Ylqd v mid0 ep0 fin0 last bs pl row(n2w 1)bo arr tx log buf msg fence first _ floor(path_mapped _ _ _ _(path_mapped _ _ _ _ M At)(Yck head v Past))Lnk Geo(Stay row(or_introl Listed)child rec tail Chain)Fr0 Ep0 Ro0 Ba0).
Qed.
Theorem Ylqf input ctxt s0 k lower bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop front(p last:S)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YbO start(lower+1) ->setter_tables_from start(lower+1) ->YhY start lower ->Yib start(lower+1) ->ordinary_range_roots start(lower+1+1) ->ordinary_range_debits start(lower+1+1) ->reached QG.entry_call start YaA p ->QSh.ordinary_open_state start(lower+1)bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p child ->reads_clear bs tx msg p ->(forall b len,read_piece b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n tx) ->reads_kept log(Qcx5.ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop)tx p ->YbD p msg ->Ybi p child msg ->YdF p dir(Yc0(Yh3 p)tx) ->evaluate(YaA,p)=(Some(panSem.Return(ValWord child)),last) ->lower+1+1+1+1<=clock last ->Yn p front ->(forall s z x y head finish out,Yjuf p s z x y head finish out ->lower+1+1+1+1<=clock finish ->Yjug bs tx msg fence first front pl bo arr log buf packet head) ->Yj last child 160=Word(n2w 0) ->exists head v rec tail,YaI v child rec tail/\memory last=memory v/\memaddrs last=memaddrs v/\be last=be v/\ FLOOKUP(globals last)(strlit "heap_ptr")=FLOOKUP(globals v)(strlit "heap_ptr") /\ (exists w item,Yaz v w item/\Yaz last w item) /\ (forall X,YZ v bs tx msg fence first X ->YZ last bs tx msg fence first X) /\ Qd28.Yjeg bs tx msg fence first front pl bo arr log buf(eq packet)head v/\ forall row,Qd28.YSP v row ->exists lo,w2n tx<=lo/\ YpC lo last last bs pl row(n2w 1)bo arr tx log buf msg fence first.
Proof.
intros D start U P Seeds Setters Auth Transfers Roots Debits Rp Open Clear Bounds Kept Order Links Area Run Cut StopAt Facts Quiet.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Rp)as Mp.
assert(Site:reached YaA p(Seq preparation prepared)p).
{ eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as Prep.
pose proof Run as Whole.
change(evaluate(Seq Skip(Seq preparation prepared),p)=(Some(panSem.Return(ValWord child)),last))in Run.
rewrite Y4r,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(preparation,p))as[[r|]mid]eqn:E;[destruct r;try discriminate Run|].
2:{ pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ E))as Post.
exact(Ylqe input ctxt s0 k lower bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop front p mid last child(ValWord child)D U P Seeds Setters Auth Transfers Roots Debits Rp Open Clear Bounds Kept Order Links Area E Post Run Cut StopAt Facts Quiet). }
injection Run as -> ->;exfalso.
destruct Open as(_&_&_& (Layout&_&_&Msg&_) &_).
exact(Yjue p last msg child(ValWord child)Mp Msg(proj1 Layout) (proj1(proj2 Layout))E Quiet).
Qed.
End Reads.
End QdzO.
Module QdzP.
Import QVr QWz Qhl.
Import Q33.
Import Q18 Qat.
Import QSA QXk Qfx Qaa QcK QUT QEl QJ QTC QF2 Qwg QQt QcU QV8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QZ QT Qa2 QU QQ QaI Qfx Qyl QJI QJ Qab QOH QcF QjA Qfp QaQ QN Qae Qbs QuC QcTw QcTH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QQO QQn QxR.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QXW QZ0 QXz Qar Qao.
Import alignment.
Import QSh QcvS Q19 QQt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qad Qwg QQ8 Q3m QVZ Q2T QxH QcvX QclV Qclp Q0w Qcvy Qclq Qcvz QcvT Qcw0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qfg.
Import Qcw2 Qcw3 Qj1 QcPo Qgw QcTr QJq QQ8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa3 Ql6.
Import Qau QX6 Qcwd Qcwe QcxB QSh Qcw0 QaX QYQ Qm9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcm7 Qcx5 QcyF QczA Qd1K Qd6B QxR Qrq Qd6C QdAs QcxX Qb3 QcrO Qcr7 Qcr5 Qbv QnG QavK Qd8x Qcwd Qd9J QdA5 QdA6 QdAr QdAt QdAu Qf4 QdA7 QcC QcrD QcrH.
Local Definition sourceBase:N:=2701131776.
Local Definition scratchStart:N:=2952790016.
Local Definition scratchEnd:N:=2965299200.
  Local Ltac number c:=is_const c;let T:=type of c in unify T N;first[unify c 2952790016;change c with 2952790016 in*|unify c 2965299200;change c with 2965299200 in*|unify c 2701131776;change c with 2701131776 in*].
Local Ltac numbers:=change(w2n Yy)with 2952790016 in*;repeat match goal with|-context[?c]=>number c|H:context[?c]|-_=>number c end.
Local Ltac lia:=first[Lia.lia|numbers;Lia.lia].
  Import QdT1 QdzM QdzO QdAv QdAu QavK QCv Qd28 QcC QJI Ql6 Qu0 QcxX QbR Qfk.
  Definition rows_of(t:S)(logs b:word 64)(len:N):=len=40/\exists i,i<Ylc t logs/\b=Yp3 t(Yl0 t logs)i.
Definition Ylqg(t:S)(logs msg packet:word 64):=exists(s:S)bs tx fence first,Yoe t s tx packet/\Yoe s t tx packet/\ YZ t bs tx msg fence first(rows_of t logs) /\ (forall b len,rows_of t logs b len ->w2n packet+96<=w2n b) /\ (forall w q,Yaz t w q ->forall b len,rows_of t logs b len ->forall p k,YV q p k ->YU b len p k) /\ (forall b len,rows_of t logs b len ->Ylqb s tx b len) /\ forall i,i<Ylc t logs ->w2n(Y8(memory t)(Yp3 t(Yl0 t logs)i)16)<=1048576.
Lemma Ylqh(s before:S)lo bs pl row bo arr tx log buf msg fence first:YpC lo s before bs pl row(n2w 1)bo arr tx log buf msg fence first ->Ylqb s tx row 40.
Proof.
intros(h0&outer&src&hp&old&fresh&warm&Ptr&Dir&Rows&_&_&_&_&Sep).
exists h0,outer,src;split;[exact Ptr|split;[exact Dir|split;[exact Rows|]]].
intros c l(r&I&W&G).
assert(A:YU row 44 c l).
{ refine(proj2(Sep r I W)row 44 c l _ G);left;left;left;right;right;left.
split;[reflexivity|split;[vm_compute;reflexivity|vm_compute;reflexivity]]. }
unfold YU in*;lia.
Qed.
Lemma descriptor_same(mid ret:S) (logs data:word 64)(n cap:N)(front:word 64):Ye4 mid logs data n cap ->n<=cap ->w2n data+8*cap<=w2n logs ->w2n front<=w2n Yy ->(forall i,i<=16 ->held ret(logs+n2w i)%w) -> (forall a,w2n front<=w2n a ->memory ret a=memory mid a) -> (w2n data<scratchStart ->w2n front<=w2n data) ->Yl0 ret logs=data/\Ylc ret logs=n/\forall i,i<n ->Yp3 ret data i=Yp3 mid data i.
Proof.
intros(D0&D8&_)Fit Room Low Hl Keep LowData.
pose proof(w2n_lt logs)as Top;change(dimword 64)with 18446744073709551616 in Top.
change(w2n Yy)with 2952790016 in*;change scratchStart with 2952790016 in*.
pose proof(proj1(Hl 0 ltac:(lia)))as L0;pose proof(proj1(Hl 8 ltac:(lia)))as L8;change(w2n Yy)with 2952790016 in L0,L8.
split;[|split].
- unfold Yl0,Y8,Yj in*;rewrite Keep by lia;now rewrite D0.
- unfold Ylc,Y8,Yj in*;rewrite Keep by lia;rewrite D8;change(w2n(n2w n:word 64)=n);rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia].
- intros i I.
assert(Dl:w2n front<=w2n data)by(destruct(N.lt_ge_cases(w2n data)2952790016)as[B|B];[exact(LowData B)|lia]).
assert(Slot:w2n(data+n2w(i*8))%w=w2n data+i*8)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
unfold Yp3,Y8;rewrite Keep by(rewrite Slot;lia);reflexivity.
Qed.
  Definition Ylqi(s:S)bs tx msg fence first(front child:word 64):=exists logs data n cap owns,Yj s child 88=Word logs/\Ye4 s logs data n cap/\n<=cap/\w2n data+8*cap<=w2n logs/\ (w2n data<scratchStart ->w2n front<=w2n data) /\YZ s bs tx msg fence first owns/\ forall i,i<n ->let row:=Yp3 s data i in owns row 40/\w2n front<=w2n row/\Ylqb s tx row 40/\ forall w q,Yaz s w q ->forall p k,YV q p k ->YU row 40 p k.
Lemma Ylqj(s v head:S)bs tx msg fence first front pl bo arr log buf packet child rec tail:YaI v child rec tail ->memory s=memory v -> (exists w item,Yaz v w item/\Yaz s w item) -> (forall X,YZ v bs tx msg fence first X ->YZ s bs tx msg fence first X) ->Qd28.Yjeg bs tx msg fence first front pl bo arr log buf(eq packet)head v -> (forall row,Qd28.YSP v row ->exists lo,w2n tx<=lo/\ YpC lo s s bs pl row(n2w 1)bo arr tx log buf msg fence first) -> (forall logs data,Yj s child 88=Word logs ->Yj s logs 0=Word data ->w2n data<scratchStart ->w2n front<=w2n data) ->Ylqi s bs tx msg fence first front child.
Proof.
intros Chain Mem(w0&item&CacheV&CacheS)Resv(own&h1&OwnV&_&_&_& (Vecs&Listed) &Clear&_)Iter LowD.
destruct(Vecs child rec(ex_intro _ child(ex_intro _ rec(ex_intro _ tail(conj Chain(or_introl eq_refl))))))as(l&data&n&cap&St).
pose proof St as(Lv&Wv&_&Fit&_&EndD&_&_).
assert(Ls:Yj s child 88=Word l)by(unfold Yj in*;rewrite Mem;exact Lv).
assert(Ws:Ye4 s l data n cap)by(unfold Ye4,Yj in*;rewrite Mem;exact Wv).
exists l,data,n,cap,own.
split;[exact Ls|split;[exact Ws|split;[exact Fit|split;[exact EndD|split;[exact(LowD l data Ls(proj1 Ws))|split;[exact(Resv own OwnV)|]]]]]].
intros i I;cbv zeta.
assert(R:Qd28.YSP v(Yp3 s data i)).
{ exists child,rec,l,data,n,cap,i.
split;[exists child,rec,tail;exact(conj Chain(or_introl eq_refl))|split;[exact St|split;[exact I|]]].
unfold Yp3,Y8,Yj;rewrite Mem;destruct(memory v(data+n2w(i*8))%w);reflexivity. }
split;[exact(proj1(proj2(Listed _ R)))|split;[exact(proj1(Listed _ R))|split]].
- destruct(Iter _ R)as(lo&_&Hist);exact(Ylqh _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hist).
- intros w q Live p k Seg;destruct(live_cache_unique s w q w0 item Live CacheS)as(-> & ->).
exact(Clear _ _ CacheV _ 40(conj eq_refl(or_introl R))p k Seg).
Qed.
Theorem Ylqk(post s t last:S)bs tx msg fence first front packet child logs len safe(big:word 64->N->Prop):mapped post ->Yl post=Yl s ->Ya post(strlit "out")packet ->evaluate(YkY,post)=(Some(panSem.Return(ValWord packet)),last) ->Yl t=Yl last ->Ylqi s bs tx msg fence first front child ->YZ s bs tx msg fence first big ->big packet len ->96<=len ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n front ->w2n front<=w2n Yy ->Yj s child 88=Word logs ->(forall i,i<=16 ->held t(logs+n2w i)%w) -> (forall a,w2n front<=w2n a ->memory t a=memory s a) ->YEl t logs safe -> (forall w q,Yaz t w q ->w2n w+40<=w2n packet/\forall p k,YV q p k ->YU p k packet 96) ->Ylqg t logs msg packet.
Proof.
intros Mp FrP Out Run FrT(l&data&n&cap&own&Ls&Ws&Fit&EndD&LowD&OwnS&Rows)Big At0 Wide MsgP Room FrontLim L88 Held Keep Lay CacheT.
assert(l=logs)by(rewrite Ls in L88;now injection L88);subst l.
pose proof(w2n_lt Yy)as Limit.
assert(End:w2n packet+96<=dimword 64)by lia.
  assert(BigP:YZ post bs tx msg fence first big)by exact(Ya3 s post bs tx msg fence first FrP big Big).
assert(Out0:forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory t a=memory s a).
{ intros a Ne;transitivity(memory last a);[exact(f_equal(fun m=>m a)(f_equal(@memory _ _)FrT))|].
rewrite(YeDH post last packet a _(proj1 Mp)Out Ne Run);exact(f_equal(fun m=>m a)(f_equal(@memory _ _)FrP)). }
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
assert(DomT:memaddrs t=memaddrs s)by exact(eq_trans(f_equal(@memaddrs _ _)FrT)(eq_trans Domain(f_equal(@memaddrs _ _)FrP))).
assert(ByteT:be t=be s)by exact(eq_trans(f_equal(@be _ _)FrT)(eq_trans Byte(f_equal(@be _ _)FrP))).
assert(Keys:forall k,List.In k YrQ \/k=strlit "ws" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;transitivity(FLOOKUP(globals last)k);[exact(f_equal(fun g=>FLOOKUP g k)(f_equal(@globals _ _)FrT))|].
transitivity(FLOOKUP(globals post)k);[|exact(f_equal(fun g=>FLOOKUP g k)(f_equal(@globals _ _)FrP))].
refine(YbP k _(YbL k 5)YkY _ post last _(proj1 Mp)Run).
destruct K as[K| ->];[|vm_compute;reflexivity].
cbn in K;repeat(destruct K as[<-|K];[vm_compute;reflexivity|]);destruct K. }
assert(BigT:YZ t bs tx msg fence first big).
{ refine(Ya3 last t bs tx msg fence first FrT big _).
exact(Yjv0 post last packet _ bs tx msg fence first big len At0 Wide Mp Out MsgP BigP Run). }
assert(PubTS:Yoe t s tx packet).
{ refine(Y53 t s bs tx msg fence first big packet len BigT At0 Wide MsgP End(eq_sym DomT) (eq_sym ByteT)_ _).
- intros a Ne;symmetry;exact(Out0 a Ne).
- intros k K;symmetry;exact(Keys k(or_introl K)). }
assert(PubST:Yoe s t tx packet)by exact(Y53 s t bs tx msg fence first big packet len Big At0 Wide MsgP End DomT ByteT Out0(fun k K=>Keys k(or_introl K))).
destruct(descriptor_same s t logs data n cap front Ws Fit EndD FrontLim Held Keep LowD)as(Ed&En&Er).
assert(EachRow:forall b k,rows_of t logs b k ->k=40/\own b 40/\w2n front<=w2n b/\Ylqb s tx b 40/\ forall w q,Yaz s w q ->forall p j,YV q p j ->YU b 40 p j).
{ intros b k(-> &i&I& ->);rewrite En in I;rewrite Ed,(Er i I);exact(conj eq_refl(Rows i I)). }
exists s,bs,tx,fence,first.
split;[exact PubTS|split;[exact PubST|split;[|split;[|split;[|split]]]]].
- refine(YVz t bs tx msg fence first _(fun b k=>big b k \/own b k)_ _).
+refine(Ya3 last t bs tx msg fence first FrT _ _).
refine(Yjv0 post last packet _ bs tx msg fence first _ len(or_introl At0)Wide Mp Out MsgP _ Run).
refine(Ya3 s post bs tx msg fence first FrP _ _).
exact(Y3S s bs tx msg fence first big own Big OwnS).
+intros b k J;destruct(EachRow b k J)as(-> &R&_);right;exact R.
- intros b k J;destruct(EachRow b k J)as(-> &_&R&_);lia.
- intros w q Live b k J p i Seg;destruct(EachRow b k J)as(-> &_&_&_&Clear).
destruct(CacheT w q Live)as(Wp&Gap).
assert(LiveS:Yaz s w q).
{ destruct Live as(hp&Hh&A&Cap&Low&Ca).
exists hp;split;[unfold Yn;rewrite<-(Keys(strlit "heap_ptr"))by(left;cbn;tauto);exact Hh|].
refine(conj A(conj Cap(conj Low(YiR t s hp hp w q Ca(N.le_refl _) (eq_sym(Keys _(or_intror eq_refl))) (eq_sym DomT) (eq_sym ByteT)_)))).
intros c m a Reg Cell;symmetry;apply Out0;intros o Lo E;subst a.
unfold YA in Cell;rewrite Yo in Cell by lia.
destruct Reg as[(-> & ->)|Sg];[lia|].
pose proof(Gap c m Sg)as Sep;unfold YU in Sep;lia. }
exact(Clear w q LiveS p i Seg).
- intros b k J;destruct(EachRow b k J)as(-> &_&_&R&_);exact R.
- intros i I;destruct Lay as(_&_& (_&Lim) &_);exact(proj1(Lim i I)).
Qed.
End QdzP.
Module QdzQ.
Import QVr QWz Qhl.
Import Q33.
Import Q18 Qat.
Import QSA QXk Qfx Qaa QcK QUT QEl QJ QTC QF2 Qwg QQt QcU QV8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QZ QT Qa2 QU Qah QQ QaI Qfx Qyl Qac Qai QJ QaW Qab QOH QcF QjA Qfp QY QN QG Qae Qbs Qi6 Qux QuC QcTw QcTH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QQO QQn QxR.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QXW QZ0 QXz Qar Qao.
Import alignment.
Import QSh QcvS Q19 QQt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qad Qwg QQ8 Q3m QVZ Q2T QxH QcvX QclV Qclp Q0w Qcvy Qclq Qaf Qcvz QcvT Qcw0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qfg.
Import Qcw2 Qcw3 Qj1 QcPo Qgw QcTr QJq QQ8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa3 Ql6 Qan.
Import Qau QX6 Qcwc Qcwd Qcwe QcxB QcxC Q97 QSh Qcw0 QaX Qa4 QaW QYQ Qm9 Qh6 QkH Qby QaJ QRf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcm7 Qcx5 QcyF Qcxb QczA Qd1K Qd6B Qcwc QxR QaW Q97 Qrq Qbt QjL Qd6C QmW QdAs QcxX QcrO Qcr7 Qcr5 Qd8x Qcwd Qd9J QdA5 QdA6 QdAr QdAt QdAu QdA7 QcC QcrD QcrH QCX.
Local Definition sourceBase:N:=2701131776.
Local Definition scratchStart:N:=2952790016.
Local Definition scratchEnd:N:=2965299200.
  Local Ltac number c:=is_const c;let T:=type of c in unify T N;first[unify c 2952790016;change c with 2952790016 in*|unify c 2965299200;change c with 2965299200 in*|unify c 2701131776;change c with 2701131776 in*].
Local Ltac numbers:=change(w2n Yy)with 2952790016 in*;repeat match goal with|-context[?c]=>number c|H:context[?c]|-_=>number c end.
Local Ltac lia:=first[Lia.lia|numbers;Lia.lia].
Import QdAv.
  Import QdT1 QdzO QdzP.
  Local Example open_keeps_heap_top:call_global_check(strlit "heap_ptr")(preserves_key(strlit "heap_ptr")10)YfJ=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ylql input ctxt s0 k lower(sc ret:state 64 HostMemory.HostMemory)els msg ptr packet del:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YbO start(lower+1) ->Ymx start(lower+1) ->Yfx start(lower+1) ->Yg8 start(lower+1) ->setter_tables_from start(lower+1) ->YhY start lower ->Yib start(lower+1) ->ordinary_range_roots start(lower+1+1) ->ordinary_range_debits start(lower+1+1) ->reached QG.entry_call start YcO sc ->QJ.entry_call sc(strlit "process_message_call")[Var Local(strlit "m")]Ybe els One ->let e:=set_locals els(dec_clock sc)in Ya e(strlit "msg")msg ->Ypy e msg ->Yj e msg 24=Word ptr ->sourceBase<=w2n ptr ->Yn e packet ->evaluate(Ybe,e)=(Some(panSem.Return(ValWord packet)),ret) ->lower+1+1+1+1<=clock ret ->   (forall bo arr pl rows n bs ws key tx log buf dir floor fence first stop p child front s z x y head finish out,reached QG.entry_call start YaA p ->QSh.ordinary_open_state start(lower+1)bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p child ->Yn p front ->Yjuf p s z x y head finish out ->lower+1+1+1+1<=clock finish ->Yjug bs tx msg fence first front pl bo arr log buf packet head) ->Yj ret packet 24=Word del ->del<>n2w 0 -> (forall w q,Yaz ret w q ->w2n w+40<=w2n packet/\forall p k,YV q p k ->YU p k packet 96) ->forall logs,Yj ret packet 16=Word logs ->Ylqg ret logs msg packet.
Proof.
intros D start U P Seeds Systems Txs Rest Setters Auth Transfers Roots Debits Rc Enter e Msg Region Cell Low Top Run Time Rows Pub NZ CacheT.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(At:reached QG.entry_call start Ybe e)by(eapply reached_child;[exact Rc|eapply bound_run;exact Enter]).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(Yjuw e ret msg ptr packet(proj1 Me)Msg Region Cell Low Top Run)as(w&lw&mid&frame&post&res&brim&Route&Mw&WP&Men&Body&Post&FrPost&Out&Results&Final&Room&Layout&Span96&Zero&Named).
set(en:=set_locals lw(dec_clock w))in*.
pose proof(reached_trans _ _ _ _ _ _(YdG _ _ _ _ _ Route)WP)as Down.
change(reached Ybe e Ycl en)in Down.
pose proof(reached_trans _ _ _ _ _ _ At Down)as Ren.
destruct(YjNE en mid msg frame(YJ _ _(proj1 M)_ _ Ren)Men Body)as(o&ls&rt&child&t&last&OpenAt&Mo&Mso&Ent&Open&EP&Tail&FrMid& ->).
set(p:=set_var(strlit "child")(ValWord frame)(set_locals(locals o)t))in*.
pose proof(reached_trans _ _ _ _ _ _ Ren OpenAt)as Ro.
pose proof(reached_trans _ _ _ _ _ _ Ren EP)as Rp.
pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Down EP))as Tr.
rewrite Run,Tail in Tr;cbn[snd]in Tr.
pose proof(evaluate_clock _ _ _ _ Tail)as Tl.
pose proof(Yay _ _ _ _(reached_trans _ _ _ _ _ _ Down EP))as Te.
assert(Tp:lower+1+1<=clock p)by lia.
assert(Tsc:lower+1+1<=clock sc)by(change(clock e)with(clock sc-1)in Te;lia).
pose proof(YLy input ctxt s0 k sc lower D U P Systems Txs Rest Rc Tsc)as Facts.
destruct(YJP input ctxt s0 k sc lower D U P Systems Txs Rest Rc ltac:(lia))as(Reserve&Links&FeeSite).
pose proof Facts as(e1&b1&bo1&arr1&pl1&rows1&n1&bs1&ws1&_&_&_&_&_&_&_&_&_& (env&Indexed) &_).
assert(Indexed1:YCT start sc env(lower+1)).
{ destruct Indexed as((pr&md&R1&R2&R3&R4&R5&R6) &pre&mi&fst0&bs0&pl0&rows0&n0&bo0&arr0&ws0&cells0& (A1&A2&A3&A4&A5)).
assert(Lo:lower+1<=clock env)by lia.
split;[exists pr,md;exact(conj R1(conj R2(conj R3(conj R4(conj Lo R6)))))|].
exists pre,mi,fst0,bs0,pl0,rows0,n0,bo0,arr0,ws0,cells0;exact(conj A1(conj A2(conj A3(conj Lo A5)))). }
pose proof(YQw input ctxt s0 k lower D U P Rest)as Warm.
destruct(YjQf input ctxt s0 k lower sc els w lw o ls rt frame t msg D U P Facts Reserve Links(FeeSite(ex_intro _ env Indexed1))Rc Enter Route Mw WP Men Ro Mo Mso Ent Open EP ltac:(change(lower+1+1<=clock p);lia) (fun m0 Hm=>Warm sc m0 Rc ltac:(lia)Hm))as(bo&arr&pl&rows&n&bs&ws&key&tx&log&buf&dir&floor&fence&first&pk&stop&Pk&OpenS& (Order&ChildLinks) & (b&Rb&_&Pl) &Ts&Dir&Later).
assert(pk=packet)by(pose proof(eq_trans(eq_sym Pk)Top)as E0;injection E0 as E1;exact E1).
subst pk.
change(QSh.ordinary_open_state start(lower+1)bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p frame)in OpenS.
destruct(Y3w input ctxt s0 k(lower+1) (lower+1)sc env D U P Systems Txs Indexed1(N.le_refl _))as(tx1&dir1&Ts1&DirS&Area).
pose proof(eq_trans(eq_sym Ts)Ts1)as E1;injection E1 as<-.
assert(dir1=dir).
{ destruct Later as(_&_&_&Names);pose proof(Names(strlit "bal_accounts")ltac:(cbn;tauto))as Nd.
pose proof(eq_trans(eq_sym(eq_trans Nd DirS))Dir)as E;now injection E. }
subst dir1.
  assert(WsN:exists world,FLOOKUP(globals p)(strlit "ws")=Some(ValWord world)).
{ destruct OpenS as(_&_&_&_& (_& (w9&item&_&_& (? &_&_&_&_&Wn&_) &_) &_) &_);exists w9;exact Wn. }
destruct WsN as(world&Wn).
set(W:=Build_ReadPieces(fun _ _=>False)(fun _ _=>True)world bs).
assert(Clear:@Qcx5.reads_clear W bs tx msg p)by(intros h9 os fs wrs _ _ _ _ r _ _ b9 len c9 k9 Pc;destruct Pc).
assert(Bounds:forall b9 len,@read_piece W b9 len ->88<=w2n b9/\24<=len/\w2n b9+len<=w2n tx)by(intros b9 len Pc;destruct Pc).
assert(Kept:@reads_kept W log(@Qcx5.ordinary_owns W bo arr pl rows n bs key tx log buf fence first packet stop)tx p).
{ split;[intros b9 len Pc;destruct Pc|split;[intros b9 len a Pc;destruct Pc|split;[exact Wn|]]].
destruct OpenS as(_&_&_&_& (((h9&_&_&_&_&_&_&_&_&_&_&_&BsN&_) &_) &_) &_);exact BsN. }
  pose proof(table_heap_after _ _ _ _ Layout)as Brim.
assert(FrontAt:Yn p brim).
{ unfold Yn in Brim|-*.
pose proof(path_mapped _ _ _ _ M Ro)as Mobs.
change(FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord brim));rewrite(YbP(strlit "heap_ptr")_(YbL(strlit "heap_ptr")10)YfJ open_keeps_heap_top(set_locals ls(dec_clock o))t _(proj1 Mobs)Open).
change(FLOOKUP(globals o)(strlit "heap_ptr")=Some(ValWord brim));rewrite(f_equal snd Mo:globals o=globals en);exact Brim. }
pose proof OpenS as(Places&_&_&Slots&_).
pose proof(eq_trans FrPost FrMid)as Fr.
assert(Lower:w2n YG<=w2n msg).
{ pose proof OpenS as(_&_&_&_& ((Gp&_) &_) &_).
pose proof Places as(_&_&PlLo&PlBs&KBo&KArr&ArBuf&BufTx&_&BsKey&_).
pose proof Gp as(_&_&_&_&_&_&_&TxHi&TxFe&FeMsg&_).
clear -PlLo PlBs KArr ArBuf BufTx BsKey TxHi TxFe FeMsg;lia. }
assert(PacketKept:Yjul p packet(lower+1+1+1+1)).
{ exact(@Yjum W input ctxt s0 k lower bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop brim p frame D U P Seeds Setters Auth Transfers Roots Debits Rp OpenS Clear Bounds Kept Order ChildLinks(Area p Later)FrontAt(fun s z x y head finish out Route T=>Rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p frame brim s z x y head finish out Rp OpenS FrontAt Route T)). }
assert(Kept24:Yj mid packet 24=Yj en packet 24).
{ pose proof Room as RoomE;pose proof Span96 as SpanE.
assert(TopLow:w2n brim<=scratchStart)by exact(proj2(table_heap_span _ _ _ _ Layout)).
assert(Slot:w2n(packet+n2w 24)%w=w2n packet+24)by(apply Yo;pose proof(w2n_lt brim);lia).
destruct(YSU input ctxt s0 k o ls rt t frame lower D U P Ro Ent Open ltac:(change(lower+1+1<=clock t)in Tp;lia)msg Mso ltac:(lia))as(_&HeapT).
unfold Yj.
transitivity(memory last(packet+n2w 24)%w);[exact(f_equal(fun m=>m(packet+n2w 24)%w)(f_equal(@memory _ _)FrMid))|].
transitivity(memory p(packet+n2w 24)%w).
- exact(Yjun input ctxt s0 k(lower+1)bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p last frame D U P Seeds Rp OpenS Tail ltac:(lia) (fun s z x y head finish out Route Late=>PacketKept s z x y head finish out Route ltac:(lia))_ ltac:(split;rewrite Slot;lia)).
- change(memory t(packet+n2w 24)%w=memory en(packet+n2w 24)%w).
rewrite HeapT by(rewrite Slot;lia);exact(f_equal(fun m=>m(packet+n2w 24)%w)(f_equal fst Mo:memory o=memory en)). }
assert(Rec:YH frame)by exact(proj1(proj1 Slots)).
assert(Tables:Yj last frame 160=Word(n2w 0) ->Yjuq bs tx msg fence first brim last frame/\Yjuo last bs tx msg fence first packet/\Yjup last bs tx msg fence first brim frame/\Yjur last brim frame).
{ intro Good.
exact(@Yjuv W input ctxt s0 k lower bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop brim p last frame D U P Seeds Setters Auth Transfers Roots Debits Rp OpenS Clear Bounds Kept Order ChildLinks(Area p Later)Tail ltac:(lia)FrontAt(fun s z x y head finish out Route T=>Rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p frame brim s z x y head finish out Rp OpenS FrontAt Route T)Good). }
assert(Good:Yj mid frame 160=Word(n2w 0)).
{ destruct(classic(Yj mid frame 160=Word(n2w 0)))as[G|Bad];[exact G|].
refine(proj1(Yjux e ret en mid post res msg packet brim frame del(fun _ _=>True)Me Post FrPost Out Named Results Final Room Layout Span96 Lower Zero Pub NZ _)).
exact(conj Rec(conj Kept24(fun G=>False_ind _(Bad G)))). }
assert(GoodL:Yj last frame 160=Word(n2w 0))by(unfold Yj in Good|-*;rewrite<-(f_equal(@memory _ _)FrMid:memory mid=memory last);exact Good).
destruct(Yjv1 last mid bs tx msg fence first brim frame FrMid(proj1(Tables GoodL)))as(w0&item&owns&hp&Cache&Own&_&Fp&Range&Vec).
destruct(Yjux e ret en mid post res msg packet brim frame del(YjrA owns msg item)Me Post FrPost Out Named Results Final Room Layout Span96 Lower Zero Pub NZ(conj Rec(conj Kept24(fun _=>ex_intro _ hp Fp))))as(_&Dm&Dr&logs&hq&Hm&Hr&Lc&Ln&L0&L8&Held&Lay&Tab&L88&KeepR&Up).
assert(hq=hp)by(pose proof(eq_trans(eq_sym Hm)(proj1 Fp))as E0;injection E0 as E1;exact E1).
subst hq.
destruct(proj1(proj2(Tables GoodL)))as(big&len&Big&At0&Wide96).
destruct(@Ylqf W input ctxt s0 k lower bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop brim p last frame D U P Seeds Setters Auth Transfers Roots Debits Rp OpenS Clear Bounds Kept Order ChildLinks(Area p Later)Tail ltac:(lia)FrontAt(fun s z x y head finish out Route T=>Rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p frame brim s z x y head finish out Rp OpenS FrontAt Route T)GoodL)as(head&v&rec&tail&Chain&Mv&_&_&_&Caches&Resv&Inv&Iter).
pose proof(f_equal(@memory _ _)FrMid:memory mid=memory last)as Mm.
assert(L88l:Yj last frame 88=Word logs)by(unfold Yj in*;rewrite<-Mm;exact L88).
assert(State:Ylqi last bs tx msg fence first brim frame).
{ refine(Ylqj last v head bs tx msg fence first brim pl bo arr log buf packet frame rec tail Chain Mv Caches Resv Inv Iter _).
intros l9 data9 Lx Dx Lo9.
assert(l9=logs)by(rewrite L88l in Lx;now injection Lx);subst l9.
destruct(Vec logs L88)as(data&n0&cap&V&_&_&LowD&_).
assert(data9=data)by(pose proof(proj1 V)as D0;unfold Yj in*;rewrite Mm,Dx in D0;now injection D0).
subst data9;exact(proj1(LowD Lo9)). }
assert(Out16:forall l9,Yj ret packet 16=Word l9 ->l9=logs)by(intros l9 L9;unfold Yj in*;congruence).
intros l9 L9;rewrite(Out16 l9 L9).
refine(Ylqk post last ret res bs tx msg fence first brim packet frame logs len _ big(path_mapped _ _ _ _ Me Post) (eq_trans FrPost FrMid)Out Results Final State Big At0 Wide96 Room Span96(proj2(table_heap_span _ _ _ _ Layout))L88l Held _ Lay CacheT).
intros a A;rewrite<-Mm;exact(KeepR a A).
Qed.
End QdzQ.
Module QdzR.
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
Import Parameters.
Import Qmq QcC Qt4 QbbP Qat QdQ Qag QQ Qo5 Qgz QN Qar Qau Qae QfR Qdw QaT Qy9 Qbq2 QaE Qfk QYA Qcu.
Import list.
Import extra.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qao QG QT Qb4i Qbq2 Ql3 QJ Qab Qcu Qdw Qfk.
Import HostMemory.
Import QdCr Qm4.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdCt QcXy Qn6 Ql3 QJ Qab Qbq0 QdCu QdDG Qqi Qkf QcYA QdzN QdzM Qmq QcC QdDK QdDH QdDA QxQ Qd3t QYy QcSV QTo Qcv QFh QeY Qb0 QgW QZQ Qbs Qay.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Qai QG QU.
  Definition Ylqm(tx:word 64):word 64:=n2w(w2n tx-96).
Lemma Ylqn(tx:word 64):96<=w2n tx ->w2n(Ylqm tx)+96=w2n tx.
Proof. intros H;unfold Ylqm;rewrite w2n_n2w,N.mod_small;[lia|pose proof(w2n_lt tx);lia]. Qed.
Definition row_ready(s:S)bs pl rows n bo arr tx log buf msg fence first:=Yk1x bs pl rows n bo arr tx log buf msg fence first(Ylqm tx)s/\ YnO s bs pl rows n bo arr tx log buf msg fence first.
Theorem Ylqo(x mid ep fin t:S)bs pl rows n bo arr tx log buf msg fence first frames floor:mapped x ->Yaw x ->YbV bs tx log bo arr floor ->96<=w2n tx ->YfX bs pl rows n bo arr tx log buf msg fence first x frames ->Yl mid=Yl x ->evaluate(epilogue_call,mid)=(None,ep) ->evaluate(YoN,ep)=(None,fin) ->Yl t=Yl fin ->row_ready t bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Mx Links Bounds Txl Store Frame Epi Root Back.
assert(Mm:mapped mid)by(change(mapped(Yl mid));now rewrite Frame).
pose proof(YgL bs pl rows n bo arr tx log buf msg fence first x mid _ Frame Store)as Sm.
destruct(YibW mid ep bs pl rows n bo arr tx log buf msg fence first _ floor Mm Bounds(Ycb x mid Frame Links)Sm Epi)as(_&Owner&_&_&Groups&ws&item&Old&New).
pose proof(YI _ _ _ _ Epi Mm)as Me.
destruct(YiMz ep fin t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Me Root Back Owner)as(Final&_&w&q&Prev&Done).
destruct(live_cache_unique ep ws item w q New Prev)as(E1&E2);subst w q.
pose proof Sm as(_&Jap&_&a0&lo0&prior0&Lo0&Live0&Floor0&_).
assert(Extra:exists a,Yj7 mid bs pl rows n bo arr tx first log(n2w 0)a(BuilderKeyBuffer buf)msg fence first(w2n(Ylqm tx)+96)).
{ exists a0,prior0;split;[exact Live0|];intros p I;rewrite Ylqn by exact Txl;pose proof(Floor0 p I);lia. }
pose proof Final as(w1&q1&Gap1&Place1&Live1&Tab1).
destruct(live_cache_unique t w1 q1 ws item Live1 Done)as(E1&E2).
split.
- destruct(Yiam mid ep bs pl rows n bo arr tx log buf msg fence first _ floor Mm(Ycb x mid Frame Links)Bounds Epi Groups Sm _ Extra)as(address&lo&Low&Lp&Rows&Good).
pose proof Rows as(prior& (rn&N0&H) &Fl).
assert(R:Yr8 ep bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior)by(exists rn,Lp;exact(conj N0 H)).
destruct(evaluate_invariants _ _ _ _ Root)as(Dom&_&Byte&_).
assert(Keep:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts";journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals ep)k).
{ intros k K;transitivity(FLOOKUP(globals fin)k);[exact(f_equal(fun g=>FLOOKUP g k)(f_equal(@globals _ _)Back))|].
refine(Yap k(fun _=>false)_(YoN,ep)(proj1 Me)_ _ _ Root).
- apply forallb_forall;intros it _;reflexivity.
- cbn in K;repeat(destruct K as[<-|K];[reflexivity|]);destruct K. }
assert(Mem:memory t=memory ep)by exact(eq_trans(f_equal(@memory _ _)Back)(YNJ _ _ Root)).
pose proof R as(_&_&_&_&_&_& (h&old&fresh&warm&Lay) &_).
pose proof Lay as(Hh&Al&Cap&_).
assert(Step:table_heap_frame ep t h h).
{ constructor.
- exact Hh.
- unfold Yn;rewrite Keep by(cbn;tauto);exact Hh.
- exact Al.
- exact(conj(N.le_refl _)Cap).
- apply Keep;cbn;tauto.
- apply Keep;cbn;tauto.
- exact(eq_trans(f_equal(@memaddrs _ _)Back)Dom).
- exact(eq_trans(f_equal(@be _ _)Back)Byte).
- intros b B;now rewrite Mem. }
destruct Bounds as(BL&LB&BA&AT&AF).
pose proof(Yer1 ep t h h bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior R Step(Keep journal_key ltac:(cbn;tauto)) (Keep(strlit "journal")ltac:(cbn;tauto)) (Keep(strlit "journal_cap")ltac:(cbn;tauto))BL ltac:(lia))as Rt.
refine(Yk21 t ep bs pl rows n bo arr tx log buf msg fence first(Ylqm tx)address address lo prior _ _ _ Rt Low _).
+symmetry;exact Mem.
+symmetry;exact(eq_trans(f_equal(@memaddrs _ _)Back)Dom).
+symmetry;exact(Keep journal_key ltac:(cbn;tauto)).
+exists Lp;split;[exact Rows|intros r I v u Q].
destruct(live_cache_unique t v u ws item Q Done)as(E3&E4);subst v u;exact(Good r I ws item Old).
- exists w1,q1;split;[exact Gap1|split;[exact Place1|split;[exact Live1|split;[|exact Tab1]]]].
subst w1 q1;exact(Jap ws item Old).
Qed.
Theorem Ylqp(x y:S)hp stop0 bs pl rows n bo arr tx log buf msg fence first floor:YbV bs tx log bo arr floor ->table_heap_frame x y hp stop0 -> (forall k,k<>strlit "ev" ->k<>strlit "heap_ptr" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->row_ready x bs pl rows n bo arr tx log buf msg fence first ->row_ready y bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros(BL&LB&BA&AT&AF)Step Keys((address&lo&prior&Low&Live&Floor&Gap) &world&item&Gaps&Place&Cache&Jap&Tab).
pose proof Live as(rn&L&_&_&_&_&R&_&Ext&Cv).
pose proof R as(h&old&fresh&warm&Lay).
pose proof Lay as(H&_&_&BT&TF&FM&MF&FH&_).
pose proof(table_heap_before _ _ _ _ Step)as Ptr.
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
destruct(live_placed_at_open x y bs hp stop0 world item Step ltac:(lia) (Keys(strlit "ws")ltac:(discriminate)ltac:(discriminate))Cache Place)as(New&Placed).
split.
- exists address,lo,prior;split;[exact Low|split;[|split;[exact Floor|]]].
+refine(Yer1 x y hp stop0 bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior Live Step _ _ _ BL ltac:(lia));apply Keys;discriminate.
+pose proof Step as[A B C D E F Dom Byte Keep].
destruct(YeXb x y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first L hp stop0 R Ext A B C D E F Dom Byte Keep)as((top&os&fs&wm&Next) &ExtY).
intros p row P ReadyRow Reg b len c k(Above&w&q&Q&Seg)Part.
destruct(Cv _ Reg)as(r&I&Addr).
pose proof(proj1(proj1(proj1(ExtY top os fs wm Next))r(in_or_app _ _ _(or_introl I))))as NewRow.
pose proof(proj1(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl I))))as OldRow.
destruct(Ya8 y top p r row NewRow ReadyRow Addr).
destruct(live_cache_unique y world item w q New Q)as(-> & ->).
exact(Gap hp _ A OldRow Reg b len c k(conj Above(ex_intro _ _(ex_intro _ _(conj Cache Seg))))Part).
- exists world,item;exact(conj Gaps(conj Placed(conj New(conj Jap(YtW x y bs tx msg fence first _ hp stop0 Tab Step))))).
Qed.
Lemma Ylqq(s:S)bs pl rows n bo arr tx log buf msg fence first:row_ready s bs pl rows n bo arr tx log buf msg fence first ->96<=w2n tx ->w2n bs+80<=w2n(YD bs) ->exists w item lo address,w2n tx<=lo/\Yaz s w item/\ Ydh(item,(lo,address))s bs pl rows n bo arr tx log buf msg fence first w(YD bs) (fun _ _=>False).
Proof.
intros((address&lo&prior&Low&R&Fl&Gap) &w&item&Gaps&Place&Cache&Journal&Group)Txl Key.
rewrite Ylqn in Low by exact Txl.
pose proof Group as(h&_&_&_&_&_&_&BT&TF&FM&_).
pose proof(Ylq s w bs item Cache Place)as(WL&WH).
assert(Away:YfYS w item bs).
{ intros b len[(-> & ->)|Seg];unfold YU;[left;lia|].
destruct(proj1(Gaps b len Seg));[left|right];lia. }
pose proof(YP5 s w item(YD bs)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Away ltac:(intros b len Part;specialize(Away b len Part);unfold YU in*;lia)Group)as Prefix.
destruct(Y9O s bs pl rows n bo arr tx log buf address msg fence first lo prior R Fl)as(inner&Prev&Reg).
exists w,item,lo,address;refine(conj Low(conj Cache _)).
split;[exact(Yet s bs tx msg fence first _ _ Group(fun b len(e:False)=>False_rect _ e))|].
exists item,address,inner.
refine(conj(conj Place Prefix)(conj Gaps(conj Journal(conj _(conj _(conj _(conj eq_refl eq_refl))))))).
- intros b len[].
- unfold Yrz;cbn[fst snd];rewrite N.max_r by lia;exact Prev.
- intros q I b len c k[[]|Curr]Seg.
pose proof Prev as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&_) &_).
pose proof(proj1(proj1(proj1(Ext hp old fresh warm Lay))q(in_or_app _ _ _(or_introl I))))as Ready.
destruct(N.lt_ge_cases lo(w2n b+len))as[Large|Small].
+destruct Curr as[(-> & ->)|Part];[lia|].
exact(Gap hp q(proj1 Lay)Ready(Reg q I)b len c k(conj Large(ex_intro _ w(ex_intro _ item(conj Cache Part))))Seg).
+left;pose proof(Fl _(Reg q I));pose proof(proj1(YJa s hp q c k Ready Seg));lia.
Qed.
  Theorem Ylqr input ctxt s0 k lower(x y:S)hp len key rv world prev bs pl row bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_set_code)x ->w2n bs+80<=w2n log ->w2n log+QaE.YP<=w2n tx ->96<=w2n tx ->w2n bs+80<=w2n(YD bs) ->Ya5 start world ->Yaz x world prev ->YbC x log ->Yci x bs tx msg fence first key ->Ya x(strlit "code")hp ->Ya x(strlit "code_len")len ->Ya x(strlit "addr")key ->Yaw x ->evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return rv),y) ->lower<=clock y ->row_ready x bs pl row(n2w 1)bo arr tx log buf msg fence first ->Ylqb y tx row 40/\forall w q,Yaz y w q ->Yaz x w q.
Proof.
intros D start M Base U P Root BL LT Txl Key Work Old Names Made Code Len Addr Links Run Cut Ready.
destruct(Ylqq x bs pl row(n2w 1)bo arr tx log buf msg fence first Ready Txl Key)as(w&item&lo&address&Low&Live&Pin).
destruct(live_cache_unique x w item world prev Live Old)as(E1&E2);subst w item.
destruct(Yk2a(prev,(lo,address))input ctxt s0 k lower x y hp len key rv bs pl row(n2w 1)bo arr tx log buf msg fence first world(YD bs) (fun _ _=>False)D M Base U P Root BL LT Work Names Made Code Len Addr Links Run Cut Pin)as((_&it&addr&Ly& (_&Prefix) &_&_&_&Rows&Apart&Eq&Id) &_).
cbn[fst snd]in Eq,Id;subst it addr.
pose proof(proj1 Prefix)as New.
split.
- pose(builder:=BuilderKeyBuffer buf).
pose(Good:=fun r=>Yau(fun b len=>False \/Yop world prev b len)r).
pose proof Rows as(_& (_&_&_&_&_& (_&_&_&_&_&_&_&_&_&_&_&_&_&Ts0&_) &_) &_).
unfold Yrz in Rows;cbn[fst snd]in Rows.
destruct(Yh2T bs pl row(n2w 1)bo arr tx first log(n2w 0)address builder msg fence first Good y y(N.max(w2n tx)lo) (ex_intro _ Ly(conj Rows Apart))eq_refl eq_refl eq_refl Ts0)as(hp0&outer&sources&hp1&old&fresh&warm&Ptr&DirY&RowsY&_&_&_&_&Sep).
exists hp0,outer,sources;split;[exact Ptr|split;[exact DirY|split;[exact RowsY|]]].
intros c l(r&I&W&G).
assert(A:YU row 44 c l).
{ refine(proj1(proj2(Sep r I W))row 44 c l _ G);left;left;left;right;right;left.
split;[reflexivity|split;[vm_compute;reflexivity|vm_compute;reflexivity]]. }
unfold YU in*;lia.
- intros v q Q;destruct(live_cache_unique y world prev v q New Q)as(E1&E2);subst v q;exact Old.
Qed.
End QdzR.
Module QdzS.
Import QVr QWz Qhl Q33 Q18 Qat QSA QXk Qfx QcK QUT QEl QJ QTC QF2 Qwg QQt QcU QV8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qah QQ QaI Qfx Qyl Qac Qai QJ Qab QOH QcF QjA Qfp QY QaQ QN QG Qae Qbs Qcu QQO QQn QxR.
Import HostMemory.
Import QXW QZ0 QXz Qao.
Import alignment.
Import QSh QcvS Q19 QQt Qad Qwg QQ8 Q3m QVZ Q2T QxH QcvT QcvX QclV Qclp Q0w Qcx7 Qcm8 Qcx6 Qc4 Qcwb Qcx8 Qcx9 Qcx5 Qcm7 QcxA Qns Qm9 Qmi QkZ QcC Qau Qa7 QaQ Qcwe Qcw2 Qcw0 QcxB Qd1G Qd1H Qcw3 Qcl0 Qclj Qckj QxR Qi6 Qux QuC QcTw QcTH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qfg.
Import Qrq Qno Qb1 Qa3 Qckz Qd1K Qac4 Qb9 QbR QcF QlS Qpr Qnn Qd22 Qgw QhE Qd9J QdA5 QdA6 QdA7 QdA8 QdAo QdAq QdAr.
Import Qcr5 Qa5 QaR FrameIterationWork.
Import QcxW QcxY Qcxd QcyI QcyJ QcyM QcyK QdAt QdAu.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Import QdAw QdA5 Qcs Qu0 QdzN.
  Import QdzR.
Theorem Ylqs input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop front(head finish last:S)child out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yjv3 start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop front head child ->evaluate(driver,head)=(Some(panSem.Return out),finish) ->Yl last=Yl finish ->lower+1+1+1+1<=clock finish ->w2n packet+96<=w2n stop ->w2n front<=w2n Yy ->Yjug bs tx msg fence first front pl bo arr log buf packet head ->Yj last child 160=Word(n2w 0) ->exists v rec tail,YaI v child rec tail/\memory last=memory v/\memaddrs last=memaddrs v/\be last=be v/\ FLOOKUP(globals last)(strlit "heap_ptr")=FLOOKUP(globals v)(strlit "heap_ptr") /\ (exists w item,Yaz v w item/\Yaz last w item) /\ (forall X,YZ v bs tx msg fence first X ->YZ last bs tx msg fence first X) /\ Qd28.Yjeg bs tx msg fence first front pl bo arr log buf(eq packet)head v/\ forall row,Qd28.YSP v row ->exists lo,w2n tx<=lo/\ YpC lo last last bs pl row(n2w 1)bo arr tx log buf msg fence first/\ row_ready last bs pl row(n2w 1)bo arr tx log buf msg fence first.
Proof.
intros D start Setup Drive Ef Tl Span FrontLim Seed Quiet.
destruct Setup as(At&Active& (rec0&Cur0&Kind0) &Geo&Protected&Fit&wide&WideP&LiveAt&Packets&Stored&Floor&Chained&Steps&Sorted&RowStep).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(CutF3:lower+1+1+1<=clock finish)by lia.
assert(HistAt:forall x,Qbr.driver_prefix head x ->Yan Yaq x=true ->lower+1+1+1<clock x ->live_history(fun x=>(YbB x bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\Yaw x) /\Ycp x)head x/\Yaw x)by(intros x0 Past On T;exact(conj(proj1(LiveAt x0 Past On(N.lt_le_incl _ _ T)))(proj2(proj1(proj2(LiveAt x0 Past On(N.lt_le_incl _ _ T))))))).
assert(LastFrame:Yjr2 head finish(lower+1+1+1)child).
{ destruct(Qd0x.YjY7 head finish out child rec0(lower+1+1+1+1) (path_mapped _ _ _ _ M At)Drive ltac:(lia)Active Cur0 Kind0(fun x Past On T=>Chained x Past On ltac:(lia)) (fun x y1 Past On Ry On1 T=>Steps x y1 Past On Ry On1 ltac:(lia)) (fun x mid ep r Past On T Fm _ Epi _ Cr=>proj2(Yjr4 input ctxt s0 k head(lower+1+1+1)bs pl rows n bo arr tx log buf msg fence first floor _ D At Geo(fun _=>Protected)Packets Stored HistAt x mid ep Past On ltac:(lia)Fm Epi)r Cr))as(x1&y1&_&_&Past&On&Iter&T1&End&ChL&_&_&_&Off).
exists x1,y1,rec0;exact(conj Past(conj On(conj Iter(conj Off(conj(N.le_trans _ _ _(N.le_add_r _ 1)T1)(conj End ChL)))))). }
destruct(Ylqc input ctxt s0 k head(lower+1+1+1)bs pl rows n bo arr tx log buf msg fence first floor(fun x=>(YbB x bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\Yaw x) /\Ycp x)finish last out child D At Geo(fun _=>Protected)Packets Stored HistAt Drive CutF3 Ef LastFrame Quiet)as(v&rec&tail&w&item&Past&On&Tx&Hist&Chain&Packet&Storage&Cache&CacheF&Mem&Dom&Byte&Keys&Resv&Lnk&mid0&ep0&fin0&Fr0&Ep0&Ro0&Ba0).
assert(Heap:exists hp,Yn last hp/\w2n front<=w2n hp).
{ pose proof(proj1(proj1(proj1(proj2(LiveAt v Past On(N.lt_le_incl _ _ Tx))))))as(hp&_&_&_&Ptr&_).
exists hp;split;[|exact(Fit v Past hp Ptr)].
unfold Yn in Ptr|-*;rewrite(Keys(strlit "heap_ptr")ltac:(cbn;tauto));exact Ptr. }
destruct Heap as(hp&Ptr&Above).
assert(Low0:forall b len,YcK last child b len ->w2n front<=w2n b).
{ intros b len Pk;apply(Floor v Past On(N.lt_le_incl _ _ Tx)child rec tail Chain child rec(or_introl eq_refl)b len).
unfold YcK,YeP,Yj in Pk|-*;rewrite<-Mem;exact Pk. }
destruct(Qd28.prefix_rows bs tx msg fence first front pl bo arr log buf(eq packet)head head(lower+1+1+1+1) (path_mapped _ _ _ _ M At)Seed(fun x0 y0 Past0 On0 Ry On1 T=>RowStep x0 y0 Past0 On0 Ry On1(N.le_trans _ _ _(N.le_add_r _ 1)T))v Past On ltac:(clear -Tx;lia))as(own&h1&Inv).
exists v,rec,tail;split;[exact Chain|split;[exact Mem|split;[exact Dom|split;[exact Byte|split;[exact(Keys(strlit "heap_ptr")ltac:(cbn;tauto))|split;[exists w,item;exact(conj Cache CacheF)|split;[exact Resv|split;[exists own,h1;exact Inv|]]]]]]]].
intros row Listed;pose proof Inv as(_&_&_&_&_&_&Stay&_).
assert(Txl:96<=w2n tx)by(destruct Geo as(_&_&_&G4&_);clear -G4;lia).
pose proof(Ylqo v mid0 ep0 fin0 last bs pl row(n2w 1)bo arr tx log buf msg fence first _ floor(path_mapped _ _ _ _(path_mapped _ _ _ _ M At)(Yck head v Past))Lnk Geo Txl(Stay row(or_introl Listed)child rec tail Chain)Fr0 Ep0 Ro0 Ba0)as Ready.
destruct(Ylqd v mid0 ep0 fin0 last bs pl row(n2w 1)bo arr tx log buf msg fence first _ floor(path_mapped _ _ _ _(path_mapped _ _ _ _ M At)(Yck head v Past))Lnk Geo(Stay row(or_introl Listed)child rec tail Chain)Fr0 Ep0 Ro0 Ba0)as(lo&Lo&Iter9).
exists lo;exact(conj Lo(conj Iter9 Ready)).
Qed.
Theorem Ylqt input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns front(p last:S)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YbO start(lower+1) ->setter_tables_from start(lower+1) ->YhY start lower ->Yib start(lower+1) ->ordinary_range_roots start(lower+1+1) ->ordinary_range_debits start(lower+1+1) ->reached QG.entry_call start YaA p ->YAA start(lower+1)bo arr pl rows n bs ws msg tx log buf floor fence first packet stop owns ->YAz start(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child ->YbD p msg ->Ybi p child msg ->YDh p dir arr tx owns ->evaluate(YaA,p)=(Some(panSem.Return(ValWord child)),last) ->lower+1+1+1+1<=clock last ->Yn p front -> (forall s z x y head finish out,Yjuf p s z x y head finish out ->lower+1+1+1+1<=clock finish ->Yjug bs tx msg fence first front pl bo arr log buf packet head) ->Yj last child 160=Word(n2w 0) ->exists head v rec tail,YaI v child rec tail/\memory last=memory v/\memaddrs last=memaddrs v/\be last=be v/\ FLOOKUP(globals last)(strlit "heap_ptr")=FLOOKUP(globals v)(strlit "heap_ptr") /\ (exists w item,Yaz v w item/\Yaz last w item) /\ (forall X,YZ v bs tx msg fence first X ->YZ last bs tx msg fence first X) /\ Qd28.Yjeg bs tx msg fence first front pl bo arr log buf(eq packet)head v/\ forall row,Qd28.YSP v row ->exists lo,w2n tx<=lo/\ YpC lo last last bs pl row(n2w 1)bo arr tx log buf msg fence first/\ row_ready last bs pl row(n2w 1)bo arr tx log buf msg fence first.
Proof.
intros D start U P Seeds Setters Auth Transfers Roots Debits Rp Orders Open Order Links Area Run Cut StopAt Rows Quiet.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Rp)as Mp.
assert(Site:reached YaA p(Seq preparation prepared)p).
{ eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
change(evaluate(Seq Skip(Seq preparation prepared),p)=(Some(panSem.Return(ValWord child)),last))in Run.
rewrite Y4r,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(preparation,p))as[[r|]s]eqn:E;[destruct r;try discriminate Run|].
2:{ pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ E))as PS.
destruct(prepared_run s last _(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Rp PS))Run)as(z&x&y&head&finish&out&Rx&Store&Same&Snap&Txs&Call&Hf&Ch&Rh&Drive&Ef&Tf).
assert(Route:Yjuf p s z x y head finish out)by exact(conj E(conj(reached_trans _ _ _ _ _ _ PS Rx)(conj Store(conj Same(conj Snap(conj Txs(conj Call(conj Hf(conj Ch(conj(reached_trans _ _ _ _ _ _ PS Rh)Drive)))))))))).
pose proof Orders as(_&_&_&_&_&_&_&_&Span&_).
assert(FrontLim:w2n front<=w2n Yy).
{ pose proof Open as(_&_&_& ((GTab&_) &_) &_);destruct GTab as(h&_&_&_&Ptr&_&Max&_).
unfold Yn in Ptr,StopAt;rewrite StopAt in Ptr;injection Ptr as<-;exact Max. }
exists head;refine(Ylqs input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop front head finish last child out D _ Drive Ef ltac:(lia)Span FrontLim(Rows s z x y head finish out Route ltac:(lia))Quiet).
exact(Yjv4 input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns front p s z x y head finish child out D U P Seeds Setters Auth Transfers Roots Debits Rp Orders Open Order Links Area Route ltac:(lia)StopAt). }
injection Run as -> ->;exfalso.
destruct Open as(_&_& (Layout&_&_&_&Msg&_) &_).
exact(Yjue p last msg child(ValWord child)Mp Msg(proj1 Layout) (proj1(proj2 Layout))E Quiet).
Qed.
End QdzS.
Module QdzT.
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
Import QbjC QbjB QbjD QbRE QZ QT QU Qaa Qao Qbj QaG QQ Qxw Qac QJ QaW Qaj QcF QY Qae Qbs.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import QMX QcdL Qwg QQO.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcdM Qckl QxR Qcku QJq Qab QfL Qckv QdDI QdCl Qd8g Qd7x Qdw Qckz Qat QaC QbS QdDA QdCr QRW QcPn QgW QdDL QdzR QdzM Qai QY QG Qaw QU Qfk QcC Qkf Qd3t Qay Qah QZQ Qvp Qtr Qau.
  Lemma Ylqu(s t:S)tx b len:Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Ylqb s tx b len ->Ylqb t tx b len.
Proof.
intros E Dm Bt(h&outer&src&Ptr&Dir&Rows&Apart);injection E as Mem Gl.
exists h,outer,src;split;[unfold Yn;rewrite Gl;exact Ptr|split;[|split;[|exact Apart]]].
- refine(YL4 s t tx h outer src Dir _ _).
+split;[exact Dm|split;[exact Bt|split]].
*exact(f_equal(fun m=>m(tx+n2w 32)%w)Mem).
*intros hq r _ _ c l a _ _;now rewrite Mem.
+rewrite Gl;exact(proj1 Dir).
- refine(YgH5 s t _ _ _ Rows Dm Bt _);intros c l a _ _;now rewrite Mem.
Qed.
Theorem Ylqv input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(entry last:S)child ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_create_finish)entry ->YbV bs tx log bo arr floor ->96<=w2n tx ->w2n bs+80<=w2n(YD bs) ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->YE entry child ->YH child ->Ya entry(strlit "child")child ->Ya entry(strlit "msg")msg ->YbC entry log ->Yx9 entry msg ->evaluate(Yh guestFn_create_finish,entry)=(Some(panSem.Return ret),last) ->lower<=clock last ->Yjnl start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns entry ->forall row,row_ready entry bs pl row(n2w 1)bo arr tx log buf msg fence first ->Ylqb last tx row 40/\forall w q,Yaz last w q ->Yaz entry w q.
Proof.
intros D start U P Root Geo Txl BsKey Room Cover Active ChildPlaced Ch Ms Names Place Run Time Live row Ready.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
pose proof Live as(((Reg&_) &_) &Links&_&_& (key&wide&Cell&Tables&Query)).
pose proof Reg as(hp&os&fs&warm&H&Al&Cap&_).
destruct(YgpM entry last child msg ret M Active Ch Ms Run)as(len&c&done_&Visit&Narg&Small&_&Msg&_&Fee&Install&Back).
pose proof(path_mapped _ _ _ _ M Visit)as Mc.
assert(Hc:Yn c hp)by(unfold Yn;rewrite(proj1 Fee);exact H).
destruct(YgpO c done_ hp len ret Mc Hc Cap Narg Small Install)as(x&y&rv&Site&Code&Len&Limit&Fr&Gl&Body&Close& (m&addr&LocalMsg&Addr&Read) &High).
unfold Ya in Msg,LocalMsg;rewrite Msg in LocalMsg;injection LocalMsg as<-.
pose proof(YZq entry c x child _ _ ChildPlaced Fee Fr)as Step.
assert(E:addr=key).
{ destruct Step as[Ptr Top Align Size BG TG Dom Byte Older].
pose proof Tables as(h&_&_&_&Ph&_&_&_&_&_&Gap&Fits&_).
unfold Yn in Ptr,Ph;rewrite Ptr in Ph;injection Ph as<-.
unfold Yj in Read,Cell;rewrite Older in Read.
- rewrite Cell in Read;now injection Read.
- rewrite Yo by(pose proof(w2n_lt packet);lia);lia. }
subst addr.
assert(OwnedKey:YYz bs tx msg fence first x).
{
exists key,wide;split;[exact Addr|split;[|exact Query]].
destruct Step as[Ptr Top Align Size BG TG Dom Byte Older].
exact(YF7 entry x bs tx msg fence first _ _ wide Tables Ptr Top Align Size BG TG Dom Byte Older). }
pose proof(reached_trans _ _ _ _ _ _ Visit Site)as Hit.
pose proof(YaP _ _ _ _ Hit)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Ws:FLOOKUP(globals x)(strlit "ws")=FLOOKUP(globals entry)(strlit "ws"))by(rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity).
assert(Hx:Yjnl start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns x).
{ refine(Yjnq start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Cover Room Geo entry x _ _ M Step _ Live).
intros kk[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity. }
destruct(Place key Cell)as(AlK&FloorK).
assert(K:Yci x bs tx msg fence first key).
{ destruct OwnedKey as(k0&w&Name&R&Q).
unfold Ya in Name,Addr;rewrite Addr in Name;injection Name as<-.
exact(Y5Q x bs tx msg fence first w key R AlK FloorK Q). }
assert(Keys:forall j,j<>strlit "ev" ->j<>strlit "heap_ptr" ->FLOOKUP(globals x)j=FLOOKUP(globals entry)j).
{ intros j _ Ne;rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;destruct(decide(strlit "heap_ptr"=j));congruence. }
pose proof(Ylqp entry x _ _ bs pl row(n2w 1)bo arr tx log buf msg fence first floor Geo Step Keys Ready)as Rx.
pose proof Hx as((_&Coldx&Exit) &Linksx&_).
pose proof Exit as(world&q&wd&by0&_&_&_&_&Work&_&Lx&_).
pose proof(Ymv(Yh guestFn_create_finish)entry _ x log(proj1 M)ltac:(split;vm_compute;reflexivity)Hit Names)as Jx.
pose proof Geo as(BL&LB&BA&AT&AF).
destruct(Ylqr input ctxt s0 k lower x y hp len key rv world q bs pl row bo arr tx log buf msg fence first D M0(Yab _ _ _ D)U P(reached_trans _ _ _ _ _ _ Root Hit)BL ltac:(lia)Txl BsKey Work Lx Jx K Code Len Addr Linksx Body ltac:(lia)Rx)as(Ry&Back1).
destruct(evaluate_invariants _ _ _ _ Run)as(Dl&_&Bl&_).
destruct(evaluate_invariants _ _ _ _ Install)as(Di&_&Bi&_).
assert(Eq:Yx last=Yx y)by(rewrite<-Back;exact(f_equal(@Yx _)Close)).
assert(Dy:memaddrs last=memaddrs y).
{ rewrite Dl,<-(f_equal(@memaddrs _ _)Close:memaddrs done_=memaddrs y),Di,(proj2 Mc),(proj2 M);reflexivity. }
assert(By:be last=be y).
{ rewrite Bl,<-(f_equal(@be _ _)Close:be done_=be y),Bi,(Qbj.reached_byte_order _ _ _ _ Visit);reflexivity. }
split;[exact(Ylqu y last tx row 40 Eq Dy By Ry)|].
intros w0 q0 L0.
pose proof(Back1 w0 q0(YpV last y w0 q0 L0(eq_sym Eq)(eq_sym Dy)(eq_sym By)))as L1.
destruct Ready as(_&w1&q1&_&Pl1&Lc1&_&Tab1).
pose proof Tab1 as(h1&_&_&_&H1&_&_&Bt1&T1&T2&T3&T4&_).
assert(h1=hp)by(unfold Yn in H,H1;rewrite H in H1;now injection H1);subst h1.
destruct(live_placed_at_open entry x bs hp _ w1 q1 Step ltac:(lia) (Keys(strlit "ws")ltac:(discriminate)ltac:(discriminate))Lc1 Pl1)as(L2&_).
destruct(live_cache_unique x w0 q0 w1 q1 L1 L2)as(E1&E2);subst w0 q0;exact Lc1.
Qed.
End QdzT.
Module QdzU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qat QT QQ QcW Qac QJ Qckq QcF QN Qak.
Import alignment.
Import HostMemory.
Import Qcd8 QxR Qdw Qab QY QJq Qckr Qfk QcC QfL QUJ Qcku Qxk QaG Qao Qbs Qae QmM Qaf QN QT QbRB QcGk Qckv QcK Qckw Qckp QbK QU.
Import Parameters.
Import QcW QJ Qaf QT QN QcK QaG QQ QG QY Qac Qbs Qae Qao Qad QbK ProtectedGlobal QU.
Import Qdu Qab QbRB Qckn QZ Qlf.
Import extra.
Import QcGl QbRB QcGk QD1 QaN QjN QcW QdR QCX Qfp QaWZ QdF Qdu Qab QQ QG Qac QY QJ Qaf Qao QbK Qae Qad Qbs QN QT QU Qak QaW QbJ Qbt QaI.
Import SourceSemantics.
Import Qckl QxR Qcko QcGn Qai QaG QcK Qah.
Import QcWf Qcko Qcky Qckw Qckn Qckp Qd8N Qcoj Qd6E Qd6D Qd6i Qd6j Qd76 Qd77 Qd78 Qd79.
Import Qd7B.
Import Qd7C Qcx7 Qcm8 Qcx6 Qc4 Qcwb Qcx8 Qcx9 QcxA QkZ Qa7 Qd1G Qcl0 Qclj Qckj Qckz Qd1I Qcd8 Qd8K Qd8L.
Import Qcwf Qd1J QcdG QVr QWz Qhl Q33 Q18 QSA QXk QUT QEl QTC QF2 QcU QV8 Qaw Qah Qfx Qyl Qai QOH QjA Qfp QG QQn QcxZ Qbv QcC Qns Qmi QXW QZ0 QXz QcvS Q19 QQt QbK QaE Q3m QVZ Q2T QxH QcvX QclV Qclp Q0w Qcvy Qclq Qcvz QcvT Qfg Qcw2 Qcw3 Qj1 QcPo QcTr QQ8 Qa3 Qan Qau QX6 Qcwd Qcwe QSh Qcw0 QdR QaX Qa4 QYQ Qm9 Qh6 QkH QaJ Qcm7 Qcx5 QcyF QczA Qd1K Qd6B Qrq Qbt Qd6C Qd7D QcxB Qd7E Qd81 Qd8E Qd8Q Qd8P Qd8J Qd8N Qd8R Qd8L Qd7A Qd86 Qd8I Qd8S Qd8M Qd8F Qd8T Qd80 Qcxa QcxY Ql6 QcxW Qcxd Qcxb Qd8V Qd8W Qd8X Qd8h Qd8g Qd8i Qd8U.
Import FrameIterationWork.
Import QaI QlO Qbr QaR Qa5 Qaf QhE QcbB QcdB QcSb QcSY QcSZ Qoi Qak QcdE Qcd8 QcdF QcWe QcdD Qclg Qcli Qcl0 QceX QiH Qgw Qcd7 QbR.
Import QbRE QZ QT QU Qao QaG QQ Qac QJ QaW QcF QY Qar Qae Qbs Qad QcdL Qwg QQO QcdM Qckl QxR Qcku QJq Qab Qat QfL Qckv QN Qcky Qckz Qckp Qckw Qckx Qdw Qckr Qckt QcW QcK QcGk.
Import asm.
Import Qab QN Qar Qau Qae.
Import lemmas.
Import QcC.
Import QU ProtectedGlobal QQ QZ Qan.
Import pan_commonProps.
Import list.
Import Qcar.
Import QaG Qai Qao ProtectedGlobal QU QG Qaf Qab QY.
Import QxR Qat QT QQ Qac QJ QcWe QcF QN Qar Qae Qak Qt4 Qcd8 QXz QcdF Qcau QcSb QQn QcbB Qad Qckz Qcl0 Qclj Qd1J QcdG Qdw Qcwb Qd8j Qd8S Qux Qi6.
Import Parameters SourceSemantics.
Import Qad QVQ QbX QaR QaN QIH QJd Qc4 QVr QWz Qhl Q33 Q18 Qat QSA QXk QcK QUT Qak QEl QTC QF2.
Import QcU QV8 QZ QT QU Qaw QaG Qah QQ QaI Qfx Qyl Qac Qai QJ Qab QOH QcF QjA Qfp QY QN QG Qae Qbs Qi6 Qux QuC QcTw QcTH QcrA QQO QQn QXW QZ0 QXz Qar Qao.
Import QcvS Q19 QQt QbK QaE Qwg Q3m QVZ Q2T QxH QcvX QclV Qclp Q0w Qcvy Qclq Qaf Qcvz QcvT Qfg.
Import Qcw2 Qcw3 Qj1 QcPo Qgw QcTr QJq QQ8 Qa3 Ql6 Qan.
Import Qau QX6 Qcwe QcxB QSh Qcw0 QdR QaX Qa4 QYQ Qm9 Qh6 QkH QaJ Qcm7 Qcx5 QcyF Qcxb QczA Qd1K Qd6B QxR QaW Qrq Qbt Qd6C Qdw QdAs QcxX QcrO Qcr7 Qcr5 Qbv Qd8x Qcwd Qd9J QdA5 QdA6 QdAr QdAt QdAu Qf4 QdA7 QcC QcrD QcrH QCX QbRE QcxZ QdB0 Qd8g Qd8h Qd8j Qd8W QdB4 QdAv QdAw QdAx QdAy Qd0q Qx1.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdzS QdzR QdzT QdzP QdzM QRW QcC Qfk Qad QdCl Qvp Qtr Qau Qar Qbs QbR QRa QdB8.
Local Example body_message_site:prefix_target(YoR(strlit "process_message"))[strlit "msg"]creation_body=Some(DecCall(strlit "child")One(strlit "process_message")[Var Local(strlit "msg")]Yi8).
Proof. vm_compute;reflexivity. Qed.
  Lemma Ylqw(s t:S)w q:memory t=memory s ->memaddrs t=memaddrs s ->be t=be s -> (forall k,k<>strlit "ev" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->Yaz s w q ->Yaz t w q.
Proof.
intros Mem D B G(h&Ptr&A&Cap&Low&R).
exists h;split;[unfold Yn;rewrite G by discriminate;exact Ptr|].
refine(conj A(conj Cap(conj Low(YzS s t h h w q R(N.le_refl _)D B _ _)))).
- apply G;discriminate.
- intros;now rewrite Mem.
Qed.
Lemma Ylqx(s t:S)tx b len:memory t=memory s ->memaddrs t=memaddrs s ->be t=be s -> (forall k,k<>strlit "ev" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->Ylqb s tx b len ->Ylqb t tx b len.
Proof.
intros Mem Dm Bt G(h&outer&src&Ptr&Dir&Rows&Apart).
exists h,outer,src;split;[unfold Yn;rewrite G by discriminate;exact Ptr|split;[|split;[|exact Apart]]].
- refine(YL4 s t tx h outer src Dir _ _).
+split;[exact Dm|split;[exact Bt|split]].
*exact(f_equal(fun m=>m(tx+n2w 32)%w)Mem).
*intros hq r _ _ c l a _ _;now rewrite Mem.
+rewrite G by discriminate;exact(proj1 Dir).
- refine(YgH5 s t _ _ _ Rows Dm Bt _);intros c l a _ _;now rewrite Mem.
Qed.
Lemma Ylqy(x y:S)bs pl rows n bo arr tx log buf msg fence first floor:YbV bs tx log bo arr floor ->memory y=memory x ->memaddrs y=memaddrs x ->be y=be x -> (forall k,k<>strlit "ev" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->row_ready x bs pl rows n bo arr tx log buf msg fence first ->row_ready y bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Geo Mem Dm Bt G Ready.
pose proof Ready as(_&w&q&_&_&_&_&Tab).
pose proof Tab as(h&_&_&_&H&A&Cap&_).
refine(Ylqp x y h h bs pl rows n bo arr tx log buf msg fence first floor Geo _(fun k N0 _=>G k N0)Ready).
constructor;first[exact H|unfold Yn;rewrite G by discriminate;exact H|exact A|exact(conj(N.le_refl _)Cap)|apply G;discriminate|exact Dm|exact Bt|intros;now rewrite Mem].
Qed.
Lemma Ylqz(s:S)bs tx msg fence first packet front child owns rr item hp(good:word 64->Prop):YjvK s bs tx msg fence first packet front child owns rr item hp -> (forall logs data n cap i,Yj s child 88=Word logs ->Ye4 s logs data n cap ->n<=cap ->w2n data+8*cap<=w2n logs ->i<n ->good(Yp3 s data i)) ->YjvK s bs tx msg fence first packet front child owns(fun b l=>rr b l/\good b)item hp.
Proof.
intros(Big&Own&Rr&Rec&Pub&Range&logs&data&n&cap&L&V&Le&End&Low&High&Rows)Good.
refine(conj Big(conj Own(conj _(conj Rec(conj Pub(conj Range _)))))).
- exact(YVz s bs tx msg fence first _ _ Rr(fun b l I=>proj1 I)).
- exists logs,data,n,cap;refine(conj L(conj V(conj Le(conj End(conj Low(conj High _)))))).
intros i I;destruct(Rows i I)as(O&F);exact(conj(conj O(Good logs data n cap i L V Le End I))F).
Qed.
Lemma Ylr0(s v head:S)bs tx msg fence first front pl bo arr log buf packet child rec tail:YaI v child rec tail ->memory s=memory v ->Qd28.Yjeg bs tx msg fence first front pl bo arr log buf(eq packet)head v ->forall logs data n cap i,Yj s child 88=Word logs ->Ye4 s logs data n cap ->n<=cap ->w2n data+8*cap<=w2n logs ->i<n ->Qd28.YSP v(Yp3 s data i).
Proof.
intros Chain Mem(own&h1&_&_&_&_& (Vecs&_) &_)logs data n cap i L V Le End I.
destruct(Vecs child rec(ex_intro _ child(ex_intro _ rec(ex_intro _ tail(conj Chain(or_introl eq_refl))))))as(l&d&m&c&St).
pose proof St as(Lv&Wv&_&Fit&_&EndD&_&_).
assert(El:l=logs)by(unfold Yj in*;rewrite Mem in L;rewrite Lv in L;now injection L);subst l.
destruct V as(V0&V8&_);destruct Wv as(W0&W8&_).
assert(Ed:d=data)by(unfold Yj in*;rewrite Mem in V0;rewrite W0 in V0;now injection V0);subst d.
assert(Em:m=n).
{ unfold Yj in*;rewrite Mem in V8;rewrite W8 in V8;apply(f_equal(fun c=>match c with Word a=>w2n a end))in V8;cbn[w2n]in V8.
pose proof(w2n_lt logs)as B;change(dimword 64)with 18446744073709551616 in B.
rewrite !w2n_n2w,!N.mod_small in V8 by(change(dimword 64)with 18446744073709551616;lia);exact V8. }
subst m.
exists child,rec,logs,data,n,c,i.
split;[exists child,rec,tail;exact(conj Chain(or_introl eq_refl))|split;[exact St|split;[exact I|]]].
unfold Yp3,Y8,Yj;rewrite Mem;destruct(memory v(data+n2w(i*8))%w);reflexivity.
Qed.
Theorem Ylr1 input ctxt s0 k lower(site c last:S)els msg packet child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YbO start(lower+1) ->Ymx start(lower+1) ->Yfx start(lower+1) ->Yg8 start(lower+1) ->setter_tables_from start(lower+1) ->YhY start lower ->Yib start(lower+1) ->ordinary_range_roots start(lower+1+1) ->ordinary_range_debits start(lower+1+1) ->YjXO start(lower+1) ->YjXP start(lower+1) ->reached QG.entry_call start YcO site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe els One ->Ya(set_locals els(dec_clock site))(strlit "msg")msg ->Yn site packet ->reached Ybe(set_locals els(dec_clock site))creation_body c ->Ya c(strlit "msg")msg -> (forall post,reached creation_body c Yi8 post ->Yx9 post msg) ->evaluate(creation_body,c)=(Some(panSem.Return(ValWord child)),last) ->lower+1+1+1+1<=clock last ->YH child/\w2n YG<=w2n msg/\ (Yj last child 160=Word(n2w 0) ->exists bs tx fence first front hp owns rr item,(forall hc,Yn c hc ->w2n hc<=w2n Yy ->w2n hc<=w2n front) /\ YjvK last bs tx msg fence first packet front child owns rr item hp/\Yjv5 last child/\Ylqi last bs tx msg fence first front child).
Proof.
intros D start U P Seeds Systems Txs Rest Setters Auth Transfers Roots Debits High Cursor Rsc Enter Me Top AtC Mc Placed Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qaw.Yab _ _ _ D)as Base.
assert(At0:reached QG.entry_call start Ybe(set_locals els(dec_clock site)))by(eapply reached_child;[exact Rsc|eapply bound_run;exact Enter]).
pose proof(reached_trans _ _ _ _ _ _ At0 AtC)as Rc.
pose proof(path_mapped _ _ _ _ M Rc)as Mpc.
assert(Timed:forall p a r z,reached creation_body c p a ->evaluate(p,a)=(r,z) ->clock last<=clock z).
{ intros p a r z V E;pose proof(YaP _ _ _ _ V)as T;rewrite Run,E in T;exact T. }
destruct(Yg9 _ _ _ _ body_message_site creation_body c c last _(reached_root _ _)Run)as(w&end_&Path&At&Slots&Eval).
destruct(Ykm _ _ _ _ _ Path _ _ Eval)as(u&FinalEval&Close);rewrite Run in FinalEval;injection FinalEval as<-.
change(reached creation_body c Yfn w)in At.
destruct(YRQ _ _ _ _ _ creation_body c w end_ _ At Eval)as(vs&q&lw&rt&val&mid&last_&Args&Look&Inside&Child&InTail&Tail&End).
pose proof(path_mapped _ _ _ _ Mpc At)as Ms.
pose proof(Yak w _ _ _ _ _ _ _ _(proj1 Ms)process_decl Look)as ->.
destruct(YfC val(Ypw _ _ _ _ _ _ _ _ _ _ _ _ _ Eval Args Look Child))as(fr& ->).
pose proof(Y0d _ _ _ _ _ _ _ _ Eval)as Tick.
assert(EnterW:QJ.entry_call w(strlit "process_message")[Var Local(strlit "msg")]Ycl lw rt)by(exists vs;repeat split;try assumption;lia).
assert(Mw:Ya w(strlit "msg")msg)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Mc).
assert(Men:Ya(set_locals lw(dec_clock w))(strlit "msg")msg).
{ cbn[extra.OPT_MMAP eval]in Args;rewrite Mw in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),process_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look];reflexivity. }
pose proof(Timed _ _ _ _ Inside Child)as Time.
pose proof(Timed _ _ _ _ InTail Tail)as TimeT.
set(en:=set_var(strlit "child")(ValWord fr)(set_locals(locals w)mid))in*.
assert(Name:Ya en(strlit "child")fr)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Message:Ya en(strlit "msg")msg).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Mw. }
pose proof(reached_trans _ _ _ _ _ _ Rc InTail)as Ren.
assert(FrL:Yl last=Yl last_)by(rewrite Close,End;reflexivity).
  pose proof(reached_trans _ _ _ _ _ _ Rc At)as Rw.
pose proof(YbI Yfn w Yfn w _ _ Ycl lw rt(reached_root _ _)ltac:(split;reflexivity)EnterW)as WP.
change(reached Yfn w Ycl(set_locals lw(dec_clock w)))in WP.
pose proof(reached_trans _ _ _ _ _ _ Rw WP)as Rp0.
destruct(YjNE _ mid msg fr(YJ _ _(proj1 M)_ _ Rp0)Men Child)as(o&ls&rt1&ch&t&fin&OpenAt&Mo&Mso&Ent&Open&EP&TailP&FrEnd& ->).
set(p:=set_var(strlit "child")(ValWord fr)(set_locals(locals o)t))in*.
pose proof(reached_trans _ _ _ _ _ _ Rp0 OpenAt)as Ro.
pose proof(reached_trans _ _ _ _ _ _ Rp0 EP)as Rp.
pose proof(YaP _ _ _ _ EP)as Tr.
rewrite Child,TailP in Tr;cbn[snd]in Tr.
pose proof(evaluate_clock _ _ _ _ TailP)as Tl.
destruct(created_message_opened input ctxt s0 k lower w o t p lw ls rt1 fr msg D U P Systems Txs Rest ltac:(lia)Ro Ent Open eq_refl Mso Mw Men Mo WP EP Rw)as(sc&c1&bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&pk&stop&base&wide&_&_&_&Rc1&Path1&Entry&Inc&OpenS&_&_&_&WarmP&ReadsP).
pose proof(Yay _ _ _ _(reached_trans _ _ _ _ _ _ AtC(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ WP EP))))as Tsite.
change(clock p<=clock site-1)in Tsite.
assert(pk=packet).
{ destruct(Yjlu start site p(lower+1)YaA msg pk els M Base U P Rsc ltac:(lia)Enter Me(proj1 OpenS))as(H&_).
unfold Yn in H,Top;rewrite Top in H;now injection H. }
subst pk.
pose proof(Y9p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ wide Entry Inc)as Orders.
pose proof OpenS as(_&NamesP& (Layout&_&_&Links&_) & ((Own0&_) &_) &_).
assert(Rec:YH fr)by exact(proj1 Layout).
pose proof(path_mapped _ _ _ _ M Ren)as Mn.
pose proof(path_mapped _ _ _ _ M Rp)as Mp.
assert(Empty:Yil start(strlit "evm_empty"))by exact(YeQ input ctxt s0 k QG.entry_call _ start _ D(reached_root _ _)(or_introl eq_refl)).
pose proof(Cursor en fr Ren Name ltac:(pose proof(evaluate_clock _ _ _ _ Tail);lia))as Cur.
assert(Value:child=fr).
{ pose proof(YbQH 12(strlit "child")Yi8 ltac:(vm_compute;reflexivity)en last_ _ fr Name Tail)as Q;now injection Q. }
subst child.
split;[exact Rec|split].
{ pose proof Orders as(_&Q1&Q2&_& (G1&G2&G3&G4&_) &_).
pose proof Own0 as(_&_&_&_&_&_&_&_&TF&FM&_);lia. }
intro Good.
assert(GoodL:Yj last_ fr 160=Word(n2w 0))by(unfold Yj in*;rewrite<-Good;exact(eq_sym(f_equal(fun h=>memory h(fr+n2w 160)%w)FrL))).
destruct(YjvD start en(lower+1)fr M Ren High Rec Cur Empty last_ _ msg Name Message Tail ltac:(lia)GoodL)as(_&GoodM&x&rv&z&v&Rx&Fx&Nx&Mx&Dep&Cz&Ft).
assert(Fmid:Yl en=Yl fin)by(etransitivity;[|exact FrEnd];reflexivity).
assert(GoodF:Yj fin fr 160=Word(n2w 0))by(unfold Yj in*;rewrite<-GoodM;exact(eq_sym(f_equal(fun h=>memory h(fr+n2w 160)%w)Fmid))).
pose proof Own0 as(front&_&_&_&Hf&_&FrontCap&_).
destruct(Yjv8 input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide front p fin fr D U P Seeds Setters Auth Transfers Roots Debits Rp Orders OpenS WarmP Links ReadsP TailP ltac:(lia)Hf(fun s z0 x0 y head finish out Route T=>QdB7.Yjvg input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide front p s z0 x0 y head finish out fr D U P Seeds Setters Auth Transfers Rp Orders OpenS Route ltac:(pose proof(evaluate_clock _ _ _ _(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Route)))))))))))as Q;clear -Q T;lia)Hf)GoodF)as(Pub&PkR&RowR&Low&Ordered&_).
destruct(Yjo1 input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide p fin fr(fun _ _=>False)D U P Seeds Setters Auth Transfers Roots Debits Rp Orders OpenS WarmP Links ReadsP ltac:(intros ? ? [])ltac:(intros ? ? ? ? ? [])TailP ltac:(lia))as(Held&_).
destruct(YjvL fin bs tx msg fence first packet front fr Pub PkR RowR Ordered)as(owns&rr0&item&hp&Pk0).
destruct(Ylqt input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide front p fin fr D U P Seeds Setters Auth Transfers Roots Debits Rp Orders OpenS WarmP Links ReadsP TailP ltac:(lia)Hf(fun s z0 x0 y head finish out Route T=>QdB7.Yjvg input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide front p s z0 x0 y head finish out fr D U P Seeds Setters Auth Transfers Rp Orders OpenS Route ltac:(pose proof(evaluate_clock _ _ _ _(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Route)))))))))))as Q;clear -Q T;lia)Hf)GoodF)as(head0&v0&rec0&tail0&Chain0&Mem0&_&_&_&Caches0&_&Inv0&Iter0).
pose(good:=fun b=>row_ready fin bs pl b(n2w 1)bo arr tx log buf msg fence first/\ forall w q,Yaz fin w q ->forall c0 k0,YV q c0 k0 ->YU b 40 c0 k0).
pose(rr:=fun b l=>rr0 b l/\good b).
assert(Pk:YjvK fin bs tx msg fence first packet front fr owns rr item hp).
{ apply(Ylqz fin bs tx msg fence first packet front fr owns rr0 item hp good Pk0).
intros l d nn cc ii La Va Fa Ea Ia.
pose proof(Ylr0 fin v0 head0 bs tx msg fence first front pl bo arr log buf packet fr rec0 tail0 Chain0 Mem0 Inv0 l d nn cc ii La Va Fa Ea Ia)as Listed.
destruct(Iter0 _ Listed)as(lo&_&_&Ready);split;[exact Ready|].
intros w1 q1 Live c0 k0 Seg.
destruct Caches0 as(w2&q2&CacheV&CacheS);destruct(live_cache_unique fin w1 q1 w2 q2 Live CacheS)as(E1&E2);subst w1 q1.
pose proof Inv0 as(own&h2&_&_&_&_&_&Clear&_).
exact(Clear _ _ CacheV _ 40(conj eq_refl(or_introl Listed))c0 k0 Seg). }
pose proof(YjvM fin en bs tx msg fence first packet front fr owns rr item hp Fmid Pk)as Pe.
assert(LowE:Yjv5 en fr).
{ split;intros i I;[apply(proj1 Low)|apply(proj2 Low)];rewrite<-I;unfold Yj;exact(eq_sym(f_equal(fun h=>memory h _)Fmid)). }
destruct Cur as(fp&sp&Fp&Sp&Le1&Le2).
pose proof(Yjvi en(ValWord fr)bs tx msg fence first packet front fr owns rr item hp Pe LowE(ex_intro _ sp(conj Sp Le2)))as Pv.
pose proof(YjvM _ x bs tx msg fence first packet front fr owns rr item hp Fx Pv)as Px.
assert(Gx:globals x=globals(set_global(strlit "ev")(ValWord fr)en))by exact(f_equal(@globals _ _)Fx).
assert(Ex:memory x=memory en)by exact(f_equal(@memory _ _)Fx).
assert(LowX:Yjv5 x fr)by(destruct LowE as(A&B);split;intros i I;[apply A|apply B];unfold Yj in*;rewrite<-Ex;exact I).
assert(SpX:FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Gx;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;exact Sp).
assert(FpX:FLOOKUP(globals x)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Gx;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;exact Fp).
pose proof Orders as(Nib&SpPl&PlBs&Cover&Geo&_&KeyLog&RoomP&_).
assert(HeldX:Yjnm start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide(fun _=>False)fin x).
{ eapply held_frame;[exact Fx|]. eapply Yjnw;try eassumption. eapply held_frame;[exact Fmid|]. split;[exact Held|intros ? []]. }
pose proof(proj1 HeldX)as GivenX.
destruct HeldX as(((Tx&_) &LinksX&_&_&KeyX) &_).
pose proof(reached_trans _ _ _ _ _ _ InTail Rx)as CtoX.
pose proof(reached_trans _ _ _ _ _ _ Rc CtoX)as RootX.
assert(NamesX:YbC x log).
{ pose proof(Yepa YaA p fin _ log(proj1 Mp)ltac:(split;vm_compute;reflexivity)TailP(NamesP _ _(reached_root _ _)))as N1.
assert(N2:YbC en log)by(unfold YbC in*;rewrite(f_equal(@globals _ _)Fmid:globals en=globals fin);exact N1).
exact(Ymv Yi8 en _ x log(proj1 Mn)ltac:(split;vm_compute;reflexivity)Rx N2). }
assert(Out:YgM start(Yh guestFn_create_finish)x).
{ destruct(QcoG.creation_below_output start c(proj1 M)Rc)as(out&Q1&Q2);exists out;exact(conj Q1(reached_trans _ _ _ _ _ _ Q2 CtoX)). }
destruct(YjvE input ctxt s0 k(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide x z fr rv D U P Cover RoomP Geo Nib SpPl ltac:(lia)KeyLog NamesX Out RootX ltac:(unfold YE;rewrite Gx;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity)Rec Nx Mx Dep ltac:(lia)Tx LinksX KeyX ltac:(exists fp,sp;exact(conj FpX(conj SpX(conj Le1 Le2)))))as(h1&top&H1&Htop&Grow&Dom&Skz&Regions&Scr).
assert(h1=hp).
{ pose proof Px as(_&_&_&_& (H&_) &_);unfold Yn in H,H1;rewrite H in H1;now injection H1. }
subst h1.
assert(Floor:w2n log+QaE.YP<=w2n front).
{ pose proof Own0 as(h9&_&_&_&H9&_&_&_&TF&FM&MF&FH&_).
unfold Yn in Hf,H9;rewrite Hf in H9;injection H9 as<-.
pose proof Geo as(_&G2&G3&G4&_);lia. }
pose proof(YjvO x z bs tx msg fence first packet front fr owns rr item hp top _ Px LowX(ex_intro _ sp(conj SpX Le2))Htop Grow Dom Skz Floor Regions Scr)as Pz.
pose proof(Yjvh x z fr Rec LowX(ex_intro _ sp(conj SpX Le2))Scr)as LowZ.
pose proof(Yjvi z v bs tx msg fence first packet front fr owns rr item top Pz LowZ(ex_intro _ sp(conj(eq_trans Skz SpX)Le2)))as Pq.
pose proof(YjvM _ last bs tx msg fence first packet front fr owns rr item top(eq_trans FrL Ft)Pq)as Plast.
exists bs,tx,fence,first,front,top,owns,rr,item.
assert(Mz0:memory last=memory z)by exact(f_equal(@memory _ _)(eq_trans FrL Ft)).
assert(Gz0:forall j,j<>strlit "ev" ->FLOOKUP(globals last)j=FLOOKUP(globals z)j).
{ intros j Ne;rewrite(f_equal(@globals _ _)(eq_trans FrL Ft):globals last=globals(set_global(strlit "ev")v z));cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "ev"=j));congruence. }
assert(Dz0:memaddrs last=memaddrs z)by exact(f_equal(@memaddrs _ _)(eq_trans FrL Ft)).
assert(Bz0:be last=be z)by exact(f_equal(@be _ _)(eq_trans FrL Ft)).
assert(State:Ylqi last bs tx msg fence first front fr).
{ pose proof Plast as(_&_&Rr&_&_&_&logs&data&nn&cc&Lx&Vx&Fx9&Ex9&LowD&_&Named).
exists logs,data,nn,cc,rr.
refine(conj Lx(conj Vx(conj Fx9(conj Ex9(conj(fun B=>proj1(LowD B))(conj Rr _)))))).
intros i I;cbv zeta;destruct(Named i I)as((O0&Ready&Apart) &F0).
assert(ReadyX:row_ready x bs pl(Yp3 last data i)(n2w 1)bo arr tx log buf msg fence first).
{ refine(Ylqy fin x _ _ _ _ _ _ _ _ _ _ _ _ floor Geo _ _ _ _ Ready).
- exact(eq_trans Ex(f_equal(@memory _ _)Fmid)).
- exact(eq_trans(f_equal(@memaddrs _ _)Fx)(f_equal(@memaddrs _ _)Fmid)).
- exact(eq_trans(f_equal(@be _ _)Fx)(f_equal(@be _ _)Fmid)).
- intros j Ne;rewrite Gx;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "ev"=j));[congruence|exact(f_equal(fun g=>FLOOKUP g j)(f_equal(@globals _ _)Fmid))]. }
pose proof Orders as(_&_&_&_&_&BsKey&_).
destruct(Ylqv input ctxt s0 k(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide x z fr rv D U P RootX Geo ltac:(pose proof Geo as(_&_&_&G4&_);clear -G4;lia)BsKey RoomP Cover ltac:(unfold YE;rewrite Gx;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity)Rec Nx Mx NamesX(YI0 en x msg ltac:(unfold Yj;now rewrite Ex) (Placed en InTail))Dep ltac:(lia)GivenX _ ReadyX)as(Reg9&Back9).
split;[exact(conj O0(conj Ready Apart))|split;[exact F0|split]].
- exact(Ylqx z last tx _ 40 Mz0 Dz0 Bz0 Gz0 Reg9).
- intros w1 q1 L1;apply(Apart w1 q1).
refine(Ylqw x fin w1 q1 _ _ _ _(Back9 w1 q1(Ylqw last z w1 q1(eq_sym Mz0) (eq_sym Dz0) (eq_sym Bz0) (fun j Ne=>eq_sym(Gz0 j Ne))L1))).
+exact(eq_sym(eq_trans Ex(f_equal(@memory _ _)Fmid))).
+exact(eq_sym(eq_trans(f_equal(@memaddrs _ _)Fx)(f_equal(@memaddrs _ _)Fmid))).
+exact(eq_sym(eq_trans(f_equal(@be _ _)Fx)(f_equal(@be _ _)Fmid))).
+intros j Ne;symmetry;rewrite Gx;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "ev"=j));[congruence|exact(f_equal(fun g=>FLOOKUP g j)(f_equal(@globals _ _)Fmid))]. }
split;[|split;[exact Plast|split;[|exact State]]].
2:{ assert(Mz:memory last=memory z)by exact(f_equal(@memory _ _)(eq_trans FrL Ft)).
destruct LowZ as(A&B);split;intros i I;[apply A|apply B];unfold Yj in*;rewrite<-Mz;exact I. }
intros hc Hc Lc.
destruct(YjN9(w2n hc)c p(proj1 Mpc)ltac:(exists hc;exact(conj Hc(conj(N.le_refl _)Lc))) (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ WP EP)))as(h8&H8&L8&_).
unfold Yn in Hf;change(FLOOKUP(globals p)(strlit "heap_ptr")=Some(ValWord h8))in H8;rewrite Hf in H8;injection H8 as<-;exact L8.
Qed.
End QdzU.
Module QdzV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qat QT QQ QcW Qac QJ Qckq QcF QN.
Import alignment.
Import HostMemory.
Import Qcd8 QxR QJq Qckr QcC QfL QUJ Qcku Qxk QmM QcGk Qckv Qckw Qckp.
Import QcW QJ QT QN QcK QQ QG QY Qac Qbs Qae Qao Qad Qaa QbK ProtectedGlobal QU.
Import Qdu Qab QbRB Qckn QZ Qlf.
Import extra.
Import QbRB QcGk QD1 QaN QcW Qfp Qdu Qab QQ QG Qac QY QJ Qao QbK Qae Qad Qbs QN QT QU QaW QbJ Qbt QaI.
Import SourceSemantics.
Import Qckl QxR Qcko QcGn Qai QcK Qah.
Import QcWf Qcko Qcky Qckw Qckn Qckp Qd8N Qcoj Qd6E Qd6D Qd6i Qd6j Qd76 Qd77 Qd78 Qd79.
Import Qd7B.
Import Qd7C Qcx7 Qcm8 Qcx6 Qc4 Qcr Qcwb Qcx8 Qcx9 QcxA QkZ Qa7 Qd1G Qcl0 Qclj Qckj Qckz Qd1I Qcd8 Qd8K Qd8L.
Import Qcwf Qd1J QcdG QVr QWz Qhl Q33 Q18 QSA QXk QUT QEl QTC QF2 QcU QV8 Qaw Qah Qfx Qyl Qai QOH QjA Qfp QG QQn QcxZ QcC Qns Qmi QXW QZ0 QXz QcvS Q19 QQt QbK Q3m QVZ Q2T QxH QcvX QclV Qclp Q0w Qcvy Qclq Qcvz QcvT Qfg Qcw2 Qcw3 Qj1 QcPo QcTr QQ8 Qa3 Qau QX6 Qcwd Qcwe QSh Qcw0 QaX Qa4 QYQ Qm9 Qh6 QkH Qcm7 Qcx5 QcyF QczA Qd1K Qd6B Qrq Qbt QjL Qd6C Qd7D QcxB Qd7E Qd81 Qd8E Qd8Q Qd8P Qd8J Qd8N Qd8R Qd8L Qd7A Qd86 Qd8I Qd8S Qd8M Qd8F Qd8T Qd80 Qcxa QcxY Ql6 QcxW Qcxd Qd8V Qd8W Qd8X Qd8h Qd8g Qd8i Qd8U.
Import FrameIterationWork.
Import QbL QaI QlO Qbr QaR Qa5 QhE QcbB QcdB QcSb QcSY QcSZ Qoi QcdE Qcd8 QcdF QcWe QcdD Qclg Qcli Qcl0 QceX QiH Qgw Qcd7.
Import QbRE QZ QT QU Qaa Qao QQ Qac QJ QaW QcF QY Qar Qae Qbs Qad QcdL Qwg QQO QcdM Qckl QxR Qcku QJq Qab Qat QfL Qckv QN Qcky Qckz Qckp Qckw Qckx Qckr Qckt QcW QcK QcGk.
Import asm.
Import Qaa Qab QN Qar Qau Qae.
Import lemmas.
Import QcC.
Import QU ProtectedGlobal QQ QZ.
Import pan_commonProps.
Import list.
Import Qcar.
Import Qai Qao ProtectedGlobal QU QG Qab QY.
Import QxR Qat QT QQ Qac QJ QcWe QcF QN Qar Qae Qt4 Qcd8 QXz QcdF Qcau QcSb QQn QcbB Qad Qckz Qcl0 Qclj Qd1J QcdG Qcwb Qd8j Qd8S Qux Qi6.
Import SourceSemantics.
Import QVQ QbX QaR QIH QJd Qc4 Qcr Qx5 QVr QWz Qhl Q33 Q18 Qat QSA QXk QcK QUT QEl QTC QF2.
Import QcU QV8 QT QaI Qfx Qyl QOH QcF QjA Qfp QG Qi6 Qux QuC QcTw QcTH QcrA QQO QQn QXW QZ0 QXz Qar.
Import QcvS Q19 QQt.
Import QbK.
Import Qwg Q3m QVZ Q2T QcvX QclV Qclp Q0w Qcvy Qclq Qcvz QcvT Qfg.
Import Qcw2 Qcw3 Qj1 QcPo Qgw QcTr QJq QQ8 Qa3 Ql6.
Import Qau QX6 Qcwe QcxB QSh Qcw0 Qa4 QYQ Qm9 Qh6 QkH.
Import Qcm7 Qcx5 QcyF QczA Qd1K Qd6B QxR QaW Qrq.
Import Qd6C QdAs QcxX QcrO Qcr7 Qcr5 Qd8x Qcwd Qd9J QdA5 QdA6 QdAr QdAt QdAu QdA7 QcC QcrD QcrH QdAz QbRE QcxZ QdB0 Qd8g Qd8h Qd8j Qd8W QdB4 QdAv QdAw QdAx QdAy Qd0q.
Import QhC QtE QnV QcW QY.
Import QGw Qao Qac Qai QaT Qah Qaw QxH QaX QaN QQ QjL Qbt QJ QN Qae Qbs Qad QRW QcH2 Qab QbRB QcHW Qaa QZ QU.
Import panSem.
Import QaW QBb QbK Qaw Q7y QSP QjA QcF QT QG QQ QJ Qac Qae Qar Qat Qai QY QU Qad.
Import panProps.
Import Qah.
Import Ast HostMemory.
Import QUl Qbl1 Qbfi QdU Qat QT QU Qah QQ QbO Qai QJ Qab QcRE QmM QfL Qpv QY QN Qar QG QlU Qkf Qau Qac.
Import finite_map alist.
Import QN QT QJ QaI QG QU QhK QaN QcW QaX QZ Qa3 Qa6 Qbb QQ QbJ Qaa QcoG QAu Qx5 Qar QcC QjL Qa4 Qrq Qfg QkH Qh6 Qau Qad QaT Qbt Qd7E Qd80 Qd7A QcxB QcH2 Qd6C.
Import Qcqy Qcqw Q8e Qcr0 Q9S Q6W Qcrc Qcrb QcC QvO Qcra Q6d Qd8y.
Import Qd8z QcrO QcrD QcrH.
Import QN QT QU QfC Qgv Qa6 QZ Qa4 Qbt QY QaN QQ QaI QJ Qf1 QbL.
Import QGw Qad QG QbK Qah Qhi Qgq QcW Qab Qae Qaw QaP.
Import ffi.
Import Qbt QjL QaX QaN Qf1 Qae Qbs QaW QaI QZ QU Qac Qaa Qad QQ QG QN QT QJ QY Qab.
Import words alignment.
Import Qat QZ QT QU Qaw Qa5 Qah Qbr QaR QQ QjL QcW QaI Qbt Qac Qai QbJ QJ QaW Qab Qfp QY QN Qar Qau QG Qbs QcC.
Import alist.
Import option.
Import QY QN QT QU QQ Qbb Qaa Qcr7 Qae QVt QcrD QcrH QcrA Qcr5 Qao Qd21 Qd22 QcrO QD2 Q2b Qad QZ Qfp QcW QbJ Qd9J QdA5 QdA6 QGw QcGn Qac QbL QdB8 QdB0 QdAz QdB9 Qd0q Qd0l Qtm QVT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qd94 QEe QvO QR1 Qd8z.
Local Definition sourceBase:N:=2701131776.
Local Definition scratchStart:N:=2952790016.
Local Definition scratchEnd:N:=2965299200.
  Local Ltac number c:=is_const c;let T:=type of c in unify T N;first[unify c 2952790016;change c with 2952790016 in*|unify c 2965299200;change c with 2965299200 in*|unify c 2701131776;change c with 2701131776 in*].
Local Ltac numbers:=change(w2n Yy)with 2952790016 in*;repeat match goal with|-context[?c]=>number c|H:context[?c]|-_=>number c end.
Local Ltac lia:=first[Lia.lia|numbers;Lia.lia].
Import QdBA QdT1 QdzU QdzP QRW QcC Qau Qar.
Theorem Ylr2 input ctxt s0 k lower(site ret:S)els msg packet del:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YbO start(lower+1) ->Ymx start(lower+1) ->Yfx start(lower+1) ->Yg8 start(lower+1) ->setter_tables_from start(lower+1) ->YhY start lower ->Yib start(lower+1) ->ordinary_range_roots start(lower+1+1) ->ordinary_range_debits start(lower+1+1) ->YjXO start(lower+1) ->YjXP start(lower+1) ->Yjvp start(lower+1+1+1+1) ->reached QG.entry_call start YcO site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe els One ->let e:=set_locals els(dec_clock site)in Ya e(strlit "msg")msg ->Ypy e msg ->Yj e msg 24=Word(n2w 0) ->Yn e packet ->evaluate(Ybe,e)=(Some(panSem.Return(ValWord packet)),ret) ->lower+1+1+1+1<=clock ret ->Yj ret packet 24=Word del ->del<>n2w 0 ->   (forall c mid frame post,reached Ybe e creation_body c ->Ya c(strlit "msg")msg ->evaluate(creation_body,c)=(Some(panSem.Return(ValWord frame)),mid) ->lower+1+1+1+1<=clock mid ->reached creation_body c Yi8 post ->Yx9 post msg) -> (forall w q,Yaz ret w q ->w2n w+40<=w2n packet/\forall p k,YV q p k ->YU p k packet 96) ->forall logs,Yj ret packet 16=Word logs ->Ylqg ret logs msg packet.
Proof.
intros D start U P Seeds Systems Txs Rest Setters Auth Transfers Roots Debits High Cursor Kept Rsc Enter e Me Region Null Top Run Time Cell NZ Placed CacheT.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qaw.Yab _ _ _ D)as Base.
assert(At0:reached QG.entry_call start Ybe e)by(eapply reached_child;[exact Rsc|eapply bound_run;exact Enter]).
pose proof(path_mapped _ _ _ _ M At0)as Mape.
destruct(YjvI e ret msg packet(proj1 Mape)Me Region Null Top Run)as(route&stop&ls&rt&dep&v&AtR&ToB&Mr&Outr&Room&Layout&Span&Zero&EnterD&RunD&Td&Kind).
pose proof(reached_trans _ _ _ _ _ _ AtR ToB)as VisB.
pose proof(reached_trans _ _ _ _ _ _ At0 VisB)as Rb.
pose proof(path_mapped _ _ _ _ M Rb)as Mroute.
assert(Sub:reached create_branch route(Yh guestFn_account_deployable)(set_locals ls(dec_clock route))).
{ rewrite creation_shape;eapply reached_child;[apply reached_root|eapply bound_run;exact EnterD]. }
assert(Empty:empty_word dep)by exact(YtF _ _ dep _(strlit "evm_empty") (YeQ _ _ _ _ _ _ _(strlit "evm_empty")D(reached_trans _ _ _ _ _ _ Rb Sub) (or_introl eq_refl))RunD).
pose proof(range_payload_package input ctxt s0 k lower D U P Rest)as Pack.
pose proof(YLI start(lower+1)M Base U P)as Sources.
destruct(YjXC input ctxt s0 k(lower+1)route msg packet ls rt v dep D U P Sources Pack Rb Mr Outr EnterD RunD ltac:(lia))as(Fit&KeepD).
pose proof(w2n_lt Yy)as Limit.
assert(Off:forall i,i<=88 ->w2n(packet+n2w i)%w=w2n packet+i)by(intros i I;apply Yo;lia).
assert(Route24:Yj route packet 24=Word(n2w 0))by exact(Zero 3 ltac:(lia)).
assert(Dep24:Yj dep packet 24=Word(n2w 0)).
{ rewrite<-Route24;unfold Yj;apply KeepD;unfold YA;rewrite Off by lia;lia. }
destruct Kind as[Coll|(c&mid&frame&post&last&ToC&FrC&Mc&Exec&Post&FrPost&Out&Named&Results&Final&Ticks)].
{ exfalso;apply NZ;pose proof(Coll Empty)as Q;rewrite Cell,Dep24 in Q;now injection Q. }
pose proof(reached_trans _ _ _ _ _ _ AtR ToC)as VisC.
pose proof(reached_trans _ _ _ _ _ _ AtR Post)as VisPost.
pose proof(YaP _ _ _ _ VisC)as Tm;rewrite Run,Exec in Tm;cbn[snd]in Tm.
assert(Mid24:Yj mid packet 24=Yj route packet 24).
{ rewrite Route24,(Kept site els msg packet c frame mid Rsc Enter Me Top VisC Mc Exec ltac:(lia)).
unfold Yj in*;rewrite(f_equal(@memory _ _)FrC:memory c=memory dep);exact Dep24. }
destruct(Ylr1 input ctxt s0 k lower site c mid els msg packet frame D U P Seeds Systems Txs Rest Setters Auth Transfers Roots Debits High Cursor Rsc Enter Me Top VisC Mc(fun q=>Placed c mid frame q VisC Mc Exec ltac:(lia))Exec ltac:(lia))as(Rec&Low&Package).
assert(HeapC:exists hc,Yn c hc/\w2n stop<=w2n hc<=w2n Yy).
{ destruct(YhV(Yh guestFn_account_deployable)(set_locals ls(dec_clock route))dep(w2n stop)v(proj1 Mroute)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity) (ex_intro _ stop(conj(table_heap_after _ _ _ _ Layout)(conj(N.le_refl _)(proj2(table_heap_span _ _ _ _ Layout)))))RunD)as(h&H&L1&L2).
exists h;split;[unfold Yn;rewrite(f_equal(@globals _ _)FrC:globals c=globals dep);exact H|exact(conj L1 L2)]. }
destruct HeapC as(hc&Hc&StopHc&HcLim).
assert(Good:Yj mid frame 160=Word(n2w 0)).
{ destruct(classic(Yj mid frame 160=Word(n2w 0)))as[G|Bad];[exact G|].
refine(proj1(Yjux e ret route mid post last msg packet stop frame del(fun _ _=>True)Mape VisPost FrPost Out Named Results Final Room Layout Span Low Zero Cell NZ _)).
exact(conj Rec(conj Mid24(fun G=>False_ind _(Bad G)))). }
destruct(Package Good)as(bs&tx&fence&first&front&hp&owns&rr&item&Front& ((big&len&Big&AtP&Wide) &Own&Rr& (_&Ord) &Pub&Range&logs1&data&n&cap&L1&V&Fitn&End&LowD&HighD&Named88) &TabB&State).
pose proof(N.le_trans _ _ _ StopHc(Front hc Hc HcLim))as StopFront.
pose proof(Yjvo mid frame front stop hp _ StopFront Pub)as Fp.
destruct(Yjux e ret route mid post last msg packet stop frame del(YjrA owns msg item)Mape VisPost FrPost Out Named Results Final Room Layout Span Low Zero Cell NZ(conj Rec(conj Mid24(fun _=>ex_intro _ hp Fp))))as(_&Dm&Dr&logs&hq&Hm&Hr&Lc&Ln&L0&L8&Held&Lay&Tab&L88&KeepR&Up).
assert(hq=hp)by(pose proof(eq_trans(eq_sym Hm)(proj1 Fp))as E0;injection E0 as E1;exact E1).
subst hq.
assert(logs1=logs)by(rewrite L88 in L1;now injection L1);subst logs1.
intros l9 L9;assert(l9=logs)by(unfold Yj in*;congruence);subst l9.
refine(Ylqk post mid ret last bs tx msg fence first front packet frame logs len _ big(path_mapped _ _ _ _ Mape VisPost)FrPost Out Results Final State Big AtP Wide Room(N.le_trans _ _ _ Span StopFront) (N.le_trans _ _ _(proj1 Range)(proj2 Range))L88 Held _ Lay CacheT).
intros a A;exact(KeepR a(N.le_trans _ _ _ StopFront A)).
Qed.
End QdzV.
Module QdzW.
Import QdDR QceX QceU QcdD Qcjn Qcjj QiG QcjY Qcjo QJ Qfp Qcjp Q3m QQ8 Qcjq Qcd8 QaI Qwg Qat Qcjr Qcki Qckc Qcjm QEl QtL QQn QTC QF2 QcU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qaf QJ Qab QY QQ Qfp Qfx Qa4 QaI QjA QaC Qat Qae Qac Qbs Qai Qah QT QN QU QaT Qau QcF.
Import HostMemory.
Import QbKS QQO QxR QcjU Qcb QT.
Import words alignment.
Import extra.
Import panLang.
Import QaC Qat QU Qlf Qah QQ Qbt Qw9 Qac Qai QJ QjA Qdi Qa4 QN QG Qae QiG.
Import alignment.
Import QzE QG Qaf QY Qab QU Qbt Qw9 Qb3Y QaC Qdi Qat QtL QaP Qbs Qae QJ QiG QaI Qcb QaW Qah Qa4 QQ Qac Qak Qche QxR Qcar QxH QQn.
Import Parameters.
Import QxH QU QaX QaN QQ Qgm QoN Qbt QJ Qab Qdi QN.
Import QaC Qaw QBb Qbs Qae.
Import asm.
Import QN QT QU QfC Qgv Qa6 Qa4 QnG Qak Qbt QaN QQ QJ Qf1 QCu QbJ Qao QcW Qaf Qfx QY Qah Qai QaI Qfp Qab.
Import Parameters SourceSemantics.
Import QaX Qac.
Import finite_map alist.
Import Qak Qaf QhK QbJ QaN QcW Qa4 QdR QaJ QaI Qai QN QT QJ QU QG QQ.
Import SourceSemantics.
Import Qac Qah.
Import lemmas.
Import Qfp Qfx.
Import option.
Import list.
Import alist.
Import QhK QaI.
Import QbJ.
Import Qgm.
Import Qbs QaC QaW QN QT QJ Qaf Qbt QU QG QQ QY Qby QaX Qa4 Qae Qac Qah QaT Qaw QaJ Qb2 Qab Qau Qsa QAn QdR Qfp Qfx Qat QoN.
Import ffi.
Import Qb11 QcCm QtL Qp8 QiG QjA.
Import QaI QcW.
Import Qaf QaN Qc4 Qbt ProtectedGlobal.
Import Qak QgK Qa4 QgU QbX Qb2 Qfq Qa7 Qfp Qfx Qao.
Import Qet QbY QaP Qdi.
Import SiteTracker.
Import QcK.
Import QhK Qa3 Qa6 Qgm Qbb QoN Qhi.
Import QfC Qgv Qf1 QCu QBb Qvv QTO QGw Qgq QaRL QaRN.
Import Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qh8.
Import QaJ QN1 QKQ QaC Qat Qcb Qby Qai Qau Qbs QN QT QJ QU QG QQ QY QaX Qae Qac Qah QaT Qaw Qab QbJ Qsa QAn QcQ QdR.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbJ QU QdR QaX.
Import QaW QcQ QjH QaJ QN1 Qb0z QaC QQ QaI Qfx Qac QJ Qab Qdi Qfp QY QN Qae Qbs.
Import Base.
Import Qaw Qat QaN Qfx Qaf Qfp Qau QU QaW Qbs QhK QcYT QcYU QaC QT Qah QQ QaI Qac Qai QJ Qab Qdi QY QN QG Qae.
Import pan_commonProps.
Import QYQ QcoY QN1 QkZ.
Import Qcef Qceg Qoi QsD QpI Qsc Qpz.
Import Q8b Qtf QN3 QcfU QcfT QcfS QcfK QuX QcXu QcfX Qo7 QcfW QcfR QtA QcfP Qtz QcfO Qty QcfN Qtl QcTT QBi QA8 Qqx Qm9 Qcb Qpe Q0K QlO Qjw QcU Qj1 Q0v Qo2 Qccv Qccs Qcct Qccu Qccx Qcfc Ql6.
Import QcWl Q7t Qgw QcX2 Qcfk Qcfj Qcfs Qcg0 Qcg7 QJw QcY9 Qpp Qpr QcYm Q75 Qmi Qpn QoM QiH Qjg QcZK QrH Qns QX6 Q8A.
Import Qxp.
Import QbE7 QbB3 QbB0 QbB2.
Import Q9b QbQi QPW QZB Q8q QbBW QbBX QbBZ Q92 QUQ QbQd QbQe QbQf QbQg QbQh.
Import QPa.
Import QAD.
Import Q5S.
Import Qg1 Qpc.
Import Q1p QZE QFK Qxe Q8S.
Import QdP Qp5.
Import QnV.
Import QK1 QIs QCE.
Import Qmo QuM Qjf Qe7 QSX QfC.
Import QlW.
Import MessageFields.
Import QIH QJd.
Import QRx.
Import QUR QAk.
Import QV5.
Import Qaqp.
Import QGW.
Import Q4O.
Import QyQ Qvv.
Import QPh.
Import QDw Qwf Q8C.
Import Qzw QbOW Qbgd.
Import QbsK QbsZ.
Import QD2 QbRT Qsd QjP QoW QhE.
Import Q50 QT1 QW0.
Import Qxk.
Import QUp QBb Qfp.
Import QTO.
Import QqB.
Import QbsM Qbge Q9c Qbiu QbRh QP5 QcWq.
Import Qbsa QbsN QcWr Qbgf QcQk QcQA Q7d QcQY QcQb Q8M QcQB Qji.
Import QpX QyY Qb5f Q9O Q9u Qb5g Qb5h Q6U.
Import Qfx Qkc QcF Q2i.
Import QQ3.
Import QTG Qke.
Import Qdi.
Import RunInvCont.
Import Qc4 QKw Qhl QnG Qgq QhK QIc QKG QKo QrT QDB QwG QDv QGM.
Import QCH LowCells QJn.
Import QJ9 QoN QLd Qfq QKk QcQ QEz Qdr QDu QFV QjH QK5 QaN QgK Qa4 QgU QbX Qb2 Qa7 QK6 Qp8 QKu QK3 QLN QMB QNe QNf QMM QNq QNG QhC QLr Qf1 Qva QBE Qy8 QBf QBF QCt QNk QNE QcW Qgm Qsa QNZ QM6 QNF QN6 Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import QAA QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq Qkq.
Import Qkz.
Import QvH QDr Qbt QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import Qau QaC.
Import Qiq QSz QaT QjZ QRp QRT QcK Qdu Qbs.
Import QbY QuP QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QoA Qbb Qo0 CoreSites3 Qro Qj6 Qgp.
Import QIe QxJ LinDom LinRel.
Import QEg.
Import QPR SiteTracker QbR1 ProtectedGlobal.
Import QaP QRs QiV.
Import Qeg.
Import Q73 QaW QbRb QU QdR Qby QO2 QPC Qof Qsu QbJ QBm.
Import Qr6 Qj5 QUU QEN Qada Qer QaX Qom QaMh Qzs QCy Qcw QAm QbLX QcZO.
Import QbF Qt4 Qao QtQ Qgi QpN Q2S QAZ QkH Qjd Qjt QoS Qng Qo6 QbO QnL QjS Qob Qaf Qfg Qoj Qak QqA Qht QaJ QT.
Import QG QN QaI QJ.
Import FrameIterationWork.
Import Qa5 QY QkI Qab Qac QgA QfJ QmF Qae Qa3 Qbr QaR Qkn Qah Qaw QQ Qai Qh0.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qg1 Qsd QaN Qht QoW Qmo QSD.
Import Qun.
Import Qco0 Qco1 QtF Qco3 Qco4.
Import QcXN.
Import QaC FrameIterationWork Qa5 QaR Qfg QrV QiH Qpg Qsg Qj1.
Import Qrc Qqv Qo7 Qpz QcQ8 QqM QcR0 QhE QbF Qa3 QBo Qtg QcU Q0K QlO Qo2 QcSL Q0v Qoi Qjw QcTv QqO Qcw Qtt Qpr Ql6 Qpp.
Import BBCopy.
Import QpI Qr5 Qpe Qh0 Qbr QoM Qpn QpN QsI QjP Qjg Qtd Qs9 Qth QrX QrO QrM QrN Qgw QcF Q8A.
Import Qb2 QcHx Qcpa.
Import QYx QY3.
Import QZk.
Import QZu QZJ Qac QaJ QaW Qdr Qab QaP QT QU Qcb Qaf QEx Qiq Qat QY Qae QtL QPI QXl QZD QU1 QQE QE3 Q1r Q1N QzZ Qa7 QqC QQ1 Qchd Qns Qqx QJw Qm9 QaI QXm QPS QcqA Qrv Q9h QSE QRO QbX QzE QRf QiG Qak Qaw Qah QQ Qai QJ Qa4 QN QG QaT Qfq Qmi Qdi QxH Q19 QSh Qcwc Qcwd Qtf Q4U Qtm Qh6 QcxC Q97 Qcsw Qd81 QctC QWL Qd89 Qd8H Qd8p Qd8S Qd7A QzS QIC Qux Qi6 Qrq Qau QkH.
Open Scope N_scope.
Import QcxZ Qcx8 QcxX Qcwc QcxC Qns QkZ Qau Qcxa QaN Qrq Qcxb QcxW QcxD Qd8E Qd8F Qd8V Qd80 Qd89 Qd87.
Local Open Scope N_scope.
Import QcxY Qkf Qcxd QcxZ Qd8G Qd8q Qd8r Qd8s.
Local Open Scope N_scope.
Import Qd80 Qd86 Qgm QnG QcvT Qcxb QcxD Qd7x Qd7y QBi Qcms QdD6 QdD7 QdD8 QdDS QdCm QdDT QdDE QdDC Qd8g Qd8t.
Open Scope N_scope.
Local Opaque Ybe YdO YkY evaluate Yi guestAst.
Local Opaque YCM Qbt.create_branch Ytp.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdDW QdDP QRW QcW.
  Theorem Ylr3 input ctxt s0 k lower b en bo arr pl rows n bs ws tx(sc u c ret last post res:S)els lsd rtd mid val msg packet frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YbO start(lower+1) ->Ymx start(lower+1) ->Yfx start(lower+1) ->Yg8 start(lower+1) ->setter_tables_from start(lower+1) ->YhY start lower ->Yib start(lower+1) ->ordinary_range_roots start(lower+1) ->ordinary_range_debits start(lower+1) ->YkX start bo pl bs ws ->reached QG.entry_call start YaO b ->YbR b bo arr pl rows n bs ws ->reached QG.entry_call start Yag en ->count_state start en bo arr pl rows n bs ws ->Yn en tx ->reached Yag en YcO sc ->QJ.entry_call sc(strlit "process_message_call")[Var Local(strlit "m")]Ybe els One ->let e:=set_locals els(dec_clock sc)in Ya e(strlit "msg")msg ->Yn e packet ->lower+1+1+1<=clock ret ->follows_route Ypg YhF e YdO u ->reached Ybe e YdO u ->follows_route[seq_first;conditional_yes]YdO u Qbt.create_branch u ->Ya u(strlit "msg")msg ->QJ.entry_call u(strlit "account_deployable")YEi(Yh guestFn_account_deployable)lsd rtd ->evaluate(Yh guestFn_account_deployable,set_locals lsd(dec_clock u))=(Some(panSem.Return val),mid) ->clock ret<=clock mid ->reached Qbt.create_branch u QcW.creation_body c ->Yl c=Yl mid ->Ya c(strlit "msg")msg ->evaluate(QcW.creation_body,c)=(Some(panSem.Return(ValWord frame)),last) ->clock ret<=clock last ->reached Ybe e YkY post ->Yl post=Yl last ->Ya post(strlit "out")packet ->evaluate(YkY,post)=(Some(panSem.Return(ValWord packet)),res) ->Yl ret=Yl res ->forall at_,reached QcW.creation_body c Yi8 at_ ->Yx9 at_ msg.
Proof.
intros D start U P Seeds Systems Txs Rest Setters Auth Transfers Roots Debits Places Rb CatB Ren St Hen Hit Enter0 e Me0 Top Tret Steps VisitU Pick Mu0 EnterD RunD Tmid DC SameC Mc0 RunC Tlast AtPost FrPost OutP Results Final.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qaw.Yab _ _ _ D)as Base0.
pose proof(reached_trans _ _ _ _ _ _ Ren Hit)as Rsc.
pose proof(path_mapped _ _ _ _ M Rsc)as Msc0.
pose proof(Yk2q sc els msg(proj1 Msc0)Enter0 Me0)as Named0.
rename msg into msg0;rename Enter0 into Enter.
assert(At:reached QG.entry_call start Ybe e)by(eapply reached_child;[exact Rsc|eapply bound_run;exact Enter]).
pose proof(path_mapped _ _ _ _ M At)as Mapped.
pose proof(YdG _ _ _ _ _ Pick)as ToBranch.
pose proof(reached_trans _ _ _ _ _ _ VisitU(reached_trans _ _ _ _ _ _ ToBranch DC))as EtoC.
pose proof(reached_trans _ _ _ _ _ _ At EtoC)as Rc.
pose proof(Yay _ _ _ _ EtoC)as Tec.
pose proof(evaluate_clock _ _ _ _ RunC)as Tcl.
assert(Tsc:lower+1+1<=clock sc)by(change(clock e)with(clock sc-1)in Tec;lia).
pose proof Mu0 as Mu;pose proof Mc0 as Mc.
assert(Txs1:Yfx start(lower+1+1)).
{ intros bo' arr' pl' rows' n' bs' c' u' v rv Pc Ru' Ev Tv Cu.
assert(Tv1:lower+1<=clock v)by lia;exact(Txs bo' arr' pl' rows' n' bs' c' u' v rv Pc Ru' Ev Tv1 Cu). }
destruct(YUj input ctxt s0 k lower b en bo arr pl rows n bs ws D U P Seeds Rest Txs1 Places Rb CatB Ren St sc Hit Tsc)as(_&_&Reserve&Fee&_).
destruct Fee as(Inv&Env&_).
destruct Env as((tx1&log&buf&dir&floor&fence&e0&ToE&ToS&Fence&J&B&Buf&Floor&Group&Scan&WSeed&Install&msg&first&Named&Warm&Regular&SenderRegion&Empty&ptr&Target&Dest&Safe) &Position).
destruct(Install msg first Warm)as(Tables&Cold&Storage0).
assert(msg0=msg)by(unfold Ya in Named,Named0;rewrite Named in Named0;now injection Named0);subst msg0.
pose proof(YjoJ input ctxt s0 k lower b en bo arr pl rows n bs ws tx sc D U P Seeds Txs1 Rest Places Rb CatB Ren St Hen Hit Tsc)as TsSc.
assert(tx1=tx).
{ pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_);rewrite TsSc in Ts;now injection Ts. }
subst tx1.
assert(SmallS:YaV sc bs tx msg fence first(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)).
{ destruct Tables as(hp&old&fresh&warm&H1&H2&H3&H4&H5&H6&H7&H8&H9&H10&H11&H12&H13&Gr&ND&Bd).
exists hp,old,fresh,warm.
refine(conj H1(conj H2(conj H3(conj H4(conj H5(conj H6(conj H7(conj H8(conj H9(conj H10(conj H11(conj H12(conj H13(conj _(conj ND _))))))))))))))).
- split;[|exact(proj2 Gr)];intros item I;destruct(proj1 Gr item I)as(R&Apart);split;[exact R|].
intros b0 len d size O Seg;exact(Apart b0 len d size(or_introl O)Seg).
- intros b0 len O;exact(Bd b0 len(or_introl O)). }
assert(Given:Yjmc sc msg bo arr pl rows n bs ws ptr tx log buf dir floor fence first)by exact(conj Named(conj Inv(conj SmallS(conj Cold(conj Storage0(conj WSeed(conj Warm(conj Target(conj J(conj B(conj Floor Scan))))))))))).
pose proof(YLy input ctxt s0 k sc lower D U P Systems Txs Rest Rsc Tsc)as Facts.
destruct(YJP input ctxt s0 k sc lower D U P Systems Txs Rest Rsc ltac:(lia))as(Reserve1&Links&FeeSite).
pose proof Facts as(e1&b1&bo1&arr1&pl1&rows1&n1&bs1&ws1&_&_&_&_&_&_&_&_&_& (env&Indexed) &_).
assert(Indexed1:YCT start sc env(lower+1)).
{ destruct Indexed as((pr&md&R1&R2&R3&R4&R5&R6) &pre&mi&fst0&bs0&pl0&rows0&n0&bo0&arr0&ws0&cells0& (A1&A2&A3&A4&A5)).
assert(Lo:lower+1<=clock env)by lia.
split;[exists pr,md;exact(conj R1(conj R2(conj R3(conj R4(conj Lo R6)))))|].
exists pre,mi,fst0,bs0,pl0,rows0,n0,bo0,arr0,ws0,cells0;exact(conj A1(conj A2(conj A3(conj Lo A5)))). }
destruct(Yjmg input ctxt s0 k lower sc u c mid els lsd rtd val msg bo arr pl rows n bs ws ptr tx log buf dir floor fence first D U P(fun m0 Hm=>YQw input ctxt s0 k lower D U P Rest sc m0 Rsc ltac:(lia)Hm) (Y3w input ctxt s0 k(lower+1) (lower+1)sc env D U P Systems Txs Indexed1(N.le_refl _))Facts Places Given SenderRegion Empty Reserve1 Links(FeeSite(ex_intro _ env Indexed1))Rsc Enter Steps Pick Mu EnterD RunD ltac:(lia)DC SameC Mc)as(packet0&stop&base&Entry&WarmC&ReadsC&before&Later&BackC).
pose proof Entry as(Nib&SpPl&PlBs&Protect&Geo&BSKey&KeyLog&Src&Room&Span&_&SeedC&Ln&FeeC&Bag&BeforeX&Reg&_&_).
assert(Pk:packet0=packet).
{ pose proof Entry as(_&_&_&_&_&_&_& (site1&ls1&r1&R1&E1&_&T1&M1&H1&_) &_).
pose proof(Yk2q site1 ls1 msg(proj1(path_mapped _ _ _ _ M R1))E1 M1)as N1.
assert(site1=sc)by exact(Yjlt start site1 sc(lower+1)msg M Base0 U P R1 T1 N1 Rsc ltac:(lia)Named0).
subst site1.
pose proof(eq_trans(eq_sym(H1:FLOOKUP(globals sc)(strlit "heap_ptr")=Some(ValWord packet0)))(Top:FLOOKUP(globals sc)(strlit "heap_ptr")=Some(ValWord packet)))as E;now injection E. }
subst packet0.
destruct(YjmS input ctxt s0 k lower b en bo arr pl rows n bs ws tx D U P Seeds Rest Txs1 Places Rb CatB Ren St Hen sc before Hit Tsc Later)as(w&q&LiveE&LiveB&Area).
pose proof St as(((CatE&_) &_) &_).
pose proof(proj1(proj2(proj2 CatE)))as RowsE.
assert(Roots2:ordinary_range_roots start(lower+1+1))by(intros h R T;exact(Roots h R ltac:(lia))).
assert(Debits2:ordinary_range_debits start(lower+1+1)).
{ intros h x y R1 R2 R3 R4 R5 T;exact(Debits h x y R1 R2 R3 R4 R5 ltac:(lia)). }
assert(Tl3:lower+1+1+1<=clock last)by lia.
pose proof(Yk2l input ctxt s0 k lower sc c last(ValWord frame)msg bo arr pl rows n bs ws tx log buf dir floor fence first packet stop base D U P Seeds Setters Auth Transfers Roots2 Debits2 Rc Entry WarmC ReadsC RunC Tl3)as Frames.
pose proof SmallS as(h2&_&_&_&_&_&_&_&TxFence&FenceMsg&_).
assert(TxPk:w2n tx<=w2n packet)by lia.
pose proof(w2n_lt stop)as StopHi.
refine(Yk2h input ctxt s0 k lower en sc c last(ValWord frame)msg bo arr pl rows n bs ws tx log buf dir floor fence first packet stop base D U P Seeds Setters Auth Transfers Roots Debits Rc Entry WarmC ReadsC RowsE _ RunC Tl3).
intros w0 lw rt child fin Path EnterP ens Men Body Tfin p EP Tp.
pose proof(Yk2r c w0 lw rt msg(YJ _ _(proj1 M)_ _ Rc)Path EnterP Men)as Mw.
pose proof(Qku.cut_path_reaches _ _ _ _ _ Path)as ToW.
pose proof(reached_trans _ _ _ _ _ _ Rc ToW)as Rw.
pose proof(YbI Yfn w0 Yfn w0 _ _ Ycl lw rt(reached_root _ _)ltac:(split;reflexivity)EnterP)as WP.
change(reached Yfn w0 Ycl ens)in WP.
pose proof(reached_trans _ _ _ _ _ _ Rw WP)as Rens.
destruct(YjNE ens fin msg child(YJ _ _(proj1 M)_ _ Rens)Men Body)as(o&ls&rt1&ch&t&lastp&OpenAt&Mo&Mso&Ent&Open&EP0&Tail&FrEnd& ->).
set(p0:=set_var(strlit "child")(ValWord child)(set_locals(locals o)t))in*.
pose proof(reached_trans _ _ _ _ _ _ EtoC(reached_trans _ _ _ _ _ _ ToW WP))as EtoP.
assert(p=p0)by exact(YjmM e p p0(proj1 Mapped) (reached_trans _ _ _ _ _ _ EtoP EP)(reached_trans _ _ _ _ _ _ EtoP EP0)).
subst p.
pose proof(YaP _ _ _ _ EP0)as Tr;rewrite Body,Tail in Tr;cbn[snd]in Tr.
pose proof(evaluate_clock _ _ _ _ Tail)as Tl.
destruct(YjoK input ctxt s0 k lower b en bo arr pl rows n bs ws tx D U P Seeds Systems Txs Rest Places Rb CatB Ren St Hen sc w0 o t p0 lastp lw ls rt1 child msg Hit Named0 Tsc ltac:(lia) (reached_trans _ _ _ _ _ _ Rens OpenAt)Ent Open eq_refl Mso Mw Men Mo WP EP0 Rw Tail)as(log1&buf1&dir1&floor1&fence1&first1&packet1&stop1&owns1&_&_&_&_&_&Snap&Heads&Raised&_).
split;[exact Snap|split;[exact Heads|]].
intros depth finish v Rd Fr Ev Tf;destruct(Raised depth finish v Rd Fr Ev Tf)as(w2&old&A1&A2&_);exists w2,old;exact(conj A1 A2).
Qed.
End QdzW.
Module QdzX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdr QqC QJ Qae Qaa Qaw QaJ Qai Qab QQ QG QN QT Qac Qad Qay QkZ QZq QvO Qzg Que QBQ Qar QZ Qcb QiG Qa7 Qau QaT Q1R QA1 Q2u.
Import lemmas.
Import SourceSemantics Parameters.
Import Qah QeN QJ SiteTracker QU QG QQ QN QT QY Qaw Qai Qad Qae.
Import QZ Qaa QbX Qak Qac Qc4 Qgv QaN Qab QWS QaP.
Import QYu ProtectedGlobal Qbt Qcb.
Import HostMemory.
Import Q1o Q2I Qar QA1 QDa Q2t QTR QR1 QceX QceU QcdD Qcjn Qcjj QiG QcjY Qcjo Qcjp Q3m QQ8 Qcjq Qcd8 Qwg Qcjr Qcki Qckc Qay Qcjm QEl QtL QQn QTC QF2 QcU QG QJ Qab QY QQ Qfp Qfx Qa4 QaI QjA Qat Qae QZ Qac Qaa Qbs Qad Qai Qah QN QU QaT Qau QcF QbKS QQO QxR QcjU Qcb QT.
Import words alignment.
Import extra.
Import Qat QZ QU Qlf Qah QQ Qbt Qw9 QSH QQ4 Qac Qai QJ QjA Qa4 QN QG Qay Qae QiG.
Import alignment.
Import QzE QG QY Qw9 Qb3Y Qat QtL QaP Qay QiG QaI Qcb Qah Qa4 Qac Qak Qar Qche QxR Qcar QQn QxH QZ QU QaX QaN QQ QjL Qbt QJ Qab QN.
Import Qaw QBb Qbs Qad Qaa Qae.
Import asm.
Import QN QT QU QfC Qgv Qa6 QZ Qa4 QnG Qak Qbt QaN QQ QJ Qf1 QCu QbL QbJ Qao QcW Qfx QY Qah Qai QaI Qfp Qab.
Import Parameters SourceSemantics.
Import QaX QZ Qac.
Import finite_map alist.
Import Qak QhK QbJ QaN QcW Qa4 QaJ QaI Qai QN QT QJ QU QG QQ.
Import SourceSemantics.
Import Qac Qah QZ Qfp Qfx.
Import option.
Import list.
Import alist.
Import QhK QaI.
Import QbJ.
Import Qaa Qbs QN QT QJ Qbt QU QG QQ QY Qby QaX Qa4 Qae Qad Qac Qah QaT Qaw QZ QaJ Qb2 Qab Qau Qfp Qfx Qat QjL.
Import ffi.
Import Qb11 QcCm QtL Qp8 QiG QQ4 QjA.
Import QaI QcW Qaa.
Import QaN Qc4 Qbt ProtectedGlobal.
Import Qbg Qak Qa4 Qad QgU QbX Qb2 Qfq Qa7 Qfp Qfx Qao.
Import QbL QbK Qet QbY QaP QjL.
Import SiteTracker.
Import QcK.
Import Qx5 QhK Qa3 Qa6 Qbb Qhi.
Import QfC Qgv Qf1 QCu QBb Qvv QTO QGw Qgq.
Import Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qh8.
Import QaJ QN1 QKQ Qat QZ Qcb Qby Qai Qar Qau Qay Qbs QN QT QJ QU QG QQ QY QaX Qae Qac Qah QaT Qaw Qab QbJ.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbJ QU QaX.
Import Qay QaJ QN1 QZY Qb0z QZ QQ QaI Qfx Qac QJ Qab Qfp QY QN Qae Qbs.
Import Base.
Import Qaw Qat QZ QaN Qfx Qfp Qau Qay Qad QU Qbs QhK QcYT QcYU QT Qaa QbL Qah QbK QQ QaI Qac Qai QJ Qab QY QN QG Qae.
Import pan_commonProps.
Import QYQ QcoY QN1 QkZ.
Import Qcef Qceg Qoi QsD QpI Qsc Qpz.
Import Q8b Qtf QN3 QcfU QcfT QcfS QcfK QuX QcXu QcfX QcfW QcfR QtA QcfP Qtz QcfO Qty QcfN Qtl QcTT QBi QA8 Qqx Qm9 Qcb Qpe Q0K QlO Qjw QcU Qj1 Q0v Qo2 Qccv Qccs Qcct Qccu Qccx Qcfc Ql6.
Import QcWl Q7t Qgw QcX2 Qcfk Qcfj Qcfs Qcg0 Qcg7 QJw QcY9 Qpp Qpr QcYm Q75 Qmi Qpn QoM QiH Qjg QcZK QrH Qns QX6 Q8A.
Import Qxp.
Import QbE7 QbB3 QbB0 QbB2.
Import Q9b QbQi QPW QZB Q8q QbBW QbBX QbBZ Q92 QUQ QbQd QbQe QbQf QbQg QbQh.
Import QPa.
Import QAD.
Import Q5S.
Import Qg1.
Import Q1p QZE QFK Qxe Q8S.
Import QdP Qp5.
Import QnV QsO.
Import QK1 QIs QCE.
Import Qmo QuM Qjf Qe7 QSX QfC.
Import QlW.
Import MessageFields.
Import QIH QJd.
Import QXw.
Import QRx.
Import QUR QAk.
Import QV5.
Import Qaqp.
Import QGW.
Import Q4O.
Import QyQ Qvv.
Import QPh.
Import QDw Qwf Q8C.
Import Qzw QbOW Qbgd.
Import QbsK QbsZ.
Import QD2 QbRT Qsd QjP QoW QhE.
Import Q50 QT1 QW0.
Import Qxk.
Import QUp QBb Qfp.
Import QTO.
Import QqB.
Import QbsM Qbge Q9c Qbiu QbRh QP5 QcWq.
Import Qbsa QbsN QcWr Qbgf QcQk QcQb Q8M Qji.
Import QpX QyY Qb5f Q9O Q9u Qb5g Qb5h Q6U.
Import Qfx Qkc QcF Q2i.
Import QQ3.
Import QTG Qke.
Import RunInvCont.
Import Qc4 QKw Qhl QnG Qgq QhK QIc QKG QKo QrT QDB QwG QDv QGM.
Import QCH LowCells QJn.
Import QjL QJ9 QLd Qfq QKk QEz Qdr QDu QK5 QaN Qa4 QgU QbX Qb2 Qa7 QK6 Qp8 QKu QK3 QLN QMB QNe QNf QMM QNq QNG QhC QLr Qf1 Qva QBE Qy8 QBf QBF QCt QNk QNE QcW Qx5 QNZ QM6 QNF QN6 Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import QAA QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq Qkq.
Import Qkz.
Import QvH QDr Qbt QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import Qau Qar.
Import Qiq QSz QaT QjZ QRp QRT QcK Qdu Qbs.
Import QbY QuP QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QoA Qbb Qo0 CoreSites3 Qro Qj6 Qgp.
Import QIe QxJ LinDom LinRel.
Import QEg.
Import QPR SiteTracker QbR1 ProtectedGlobal.
Import QaP QRs QiV.
Import Qeg.
Import Q73 QbRb QU Qby QO2 QPC Qof Qsu QbJ QBm QbL.
Import Qr6 Qj5 QUU QEN Qada Qer QaX Qom QaMh Qzs QCy Qcw QAm QbLX QcZO.
Import QbF Qt4 Qao Qad QtQ Qgi QpN Q2S QAZ QkH Qjd Qjt QoS Qng Qo6 QbK QbO QnL QjS Qob Qfg Qoj Qak QqA Qht QaJ Qay QT.
Import QG QN QaI QJ.
Import FrameIterationWork.
Import Qbd Qa5 QY QkI QZ Qaa Qab Qac QgA QfJ QmF Qae Qa3 Qbr QaR Qkn Qbg Qah Qaw QQ Qai Qh0.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qg1 Qsd QaN Qht QoW Qmo QSD.
Import Qco0 Qco1 QtF Qco3 Qco4 QAu.
Import FrameIterationWork Qa5 QaR Qfg QrV QiH Qpg Qsg Qj1.
Import Qrc Qqv Qpz QqM QhE QbF Qa3 QBo Qtg QcU Q0K QlO Qo2 QcSL Q0v Qoi Qjw QcTv QqO Qcw Qtt Qpr Ql6 Qpp.
Import BBCopy.
Import QpI Qr5 Qpe Qh0 Qbr QoM Qpn QpN QsI QjP Qjg Qtd Qs9 Qth QrX QrO QrM QrN Qgw QcF Q8A.
Import Qb2 QcHx Qay Qcpa.
Import QYx QY3.
Import QZk.
Import QZu QZJ Qac QaJ Qdr Qab QaP QT QU Qcb QEx Qiq QZ Qaa Qat QY Qae Qad Qbg QtL QPI QXl QZD QU1 QQE QE3 Q1r Q1N QzZ Qa7 QqC QQ1 Qchd Qns Qqx QJw Qm9 QaI QXm QPS QcqA Qrv Q9h QSE QbX QzE QiG Qak Qaw Qah QQ Qai QJ Qa4 QN QG QaT Qfq Qmi QxH Q19 QSh Qcwd Qtf Q4U QzS Qtm Qh6 QcoX Qcsw Qd81 QctC QWL QIC Qux Qi6 Qrq Qau Qar QkH.
Import ListNotations.
Import Q3m Qcar QQn Qw9 QSH QQ4.
Import GasLimit.
Import Relations ZArith.
Import SourceAllocation Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import rich_list.
Import QkZ Qh6 Qa4 QtL Qby Qay Qai Qah QaJ QxH QcoX QcxD QRW QcF Qcl3 QJq QcW QGw QclV QUJ QmM Qcx8 Qmi Qns QcxB Qd8E QcxY Qd8F Qd8G Qd8B Qcwb Qcsw Qcms Qd8t Qd8D Qbt QjL QaX QaN Qf1 Qak QaI QY Qad QG QT QCu QbL Qaa QN Qar Qau Qae.
Import QU QnG ProtectedGlobal QQ QZ.
Import Qcar QJ Qab Qac Qat Qbs QxR QaT QcjQ Qcie QBi Qcon Q4U Qd7E.
Import QdDR Qd8H Qd8S Qd7A QzS Qcx8 Qns QkZ Qau Qcxa QaN Qrq.
Import QcxW Qd8E Qd8F Qd8V Qd87 QcxY Qkf Qcxd QcxZ Qd8G Qd8q Qd80 Qd86 QnG QjL QcvT QcxD Qd7y QBi Qcms QdD6 QdD7 QdD8 QdDS QdCm QdDT QdDE QdDC Qd8g Qd8t QdD2 Qd7G Qcw3 QCu Qcwb Qd8D Qd8u QdDV QdDU QdDW Qd8p QdDX Qd7x.
Open Scope N_scope.
Local Opaque Ybe YdO YkY evaluate Yi guestAst.
Local Opaque YCM Qbt.create_branch Ytp.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Import QdDY QdDW QdzW QRW QcW Qd86 QXw QdAz QdA6 Qd0l QdBB QJd.
  Definition Ylr4(p:prog 64):=match p with|DecCall _ _ f[]q=>andb(bool_decide(f=strlit "state_snapshot"))(match prefix_target(YoR(strlit "process_message"))[]q with Some _=>true|None=>false end) |_=>false end.
Definition Ylr5:=outside_names(map strlit["process_message_call";"process_create_message";"process_unchecked_system_transaction"]++YB6).
Example creation_once:YjmL Ylr4 Ylr5 Ybe/\Ylr4 QcW.creation_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ylr6 {F}(e s t:state 64 F):panSem.code e=Yi ->reached Ybe e QcW.creation_body s ->reached Ybe e QcW.creation_body t ->s=t.
Proof. destruct creation_once as((A&B&C) &H);intro G;exact(YjmK _ _ _ _ _ _ _ A B C H G). Qed.
Definition Ylr7(p:prog 64):=match p with|Seq(If _ _(panLang.Call _ f _))_=>bool_decide(f=strlit "process_message")|_=>false end.
Definition Ylr8:=outside_names(map strlit["process_message_call";"process_unchecked_system_transaction"]++YB6).
Example choice_once:YjmL Ylr7 Ylr8 Ybe/\Ylr7 YdO=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ylr9 {F}(e s t:state 64 F):panSem.code e=Yi ->reached Ybe e YdO s ->reached Ybe e YdO t ->s=t.
Proof. destruct choice_once as((A&B&C) &H);intro G;exact(YjmK _ _ _ _ _ _ _ A B C H G). Qed.
Theorem YlrA input ctxt s0 k lower b en bo arr pl rows n bs ws tx(sc ret:S)els msg packet:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YbO start(lower+1) ->Ymx start(lower+1) ->Yfx start(lower+1) ->Yg8 start(lower+1) ->setter_tables_from start(lower+1) ->YhY start lower ->Yib start(lower+1) ->ordinary_range_roots start(lower+1) ->ordinary_range_debits start(lower+1) ->YkX start bo pl bs ws ->reached QG.entry_call start YaO b ->YbR b bo arr pl rows n bs ws ->reached QG.entry_call start Yag en ->count_state start en bo arr pl rows n bs ws ->Yn en tx ->reached Yag en YcO sc ->QJ.entry_call sc(strlit "process_message_call")[Var Local(strlit "m")]Ybe els One ->let e:=set_locals els(dec_clock sc)in Ya e(strlit "msg")msg ->Yj e msg 24=Word(n2w 0) ->Yn e packet ->evaluate(Ybe,e)=(Some(panSem.Return(ValWord packet)),ret) ->lower+1+1+1<=clock ret ->forall del,Yj ret packet 24=Word del ->del<>n2w 0 ->forall c at_,reached Ybe e QcW.creation_body c ->reached QcW.creation_body c Yi8 at_ ->Yx9 at_ msg.
Proof.
intros D start U P Seeds Systems Txs Rest Setters Auth Transfers Roots Debits Places Rb CatB Ren St Hen Hit Enter e Me Zero Top Run Tret del Cell NZ c0 at_ ToC0 ToAt.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Ren Hit)as Rsc.
pose proof(path_mapped _ _ _ _ M Rsc)as Msc.
assert(At:reached QG.entry_call start Ybe e)by(eapply reached_child;[exact Rsc|eapply bound_run;exact Enter]).
pose proof(path_mapped _ _ _ _ M At)as Me1.
pose proof(evaluate_clock _ _ _ _ Run)as Te;change(clock e)with(clock sc-1)in Te.
assert(Tsc:lower+1+1<=clock sc)by lia.
assert(Region:Ypy e msg).
{ destruct(YUj input ctxt s0 k lower b en bo arr pl rows n bs ws D U P Seeds Rest ltac:(intros bo' arr' pl' rows' n' bs' c' u' v rv Pc Ru Ev Tv Cu;assert(Tv1:lower+1<=clock v)by lia;exact(Txs bo' arr' pl' rows' n' bs' c' u' v rv Pc Ru Ev Tv1 Cu))Places Rb CatB Ren St sc Hit Tsc)as(_&_&_&Fee&_).
destruct Fee as(Inv&Env&_).
destruct Env as((tx1&log&buf&dir&floor&fence&e0&ToE&ToS&Fence&J&B&Buf&Floor&Group&Scan&WSeed&Install&msg1&first&Named&Warm&Regular&SenderRegion&Empty&ptr&Target&Dest&Safe) &Position).
destruct(Install msg1 first Warm)as(Tables&_).
pose proof(Yk2q sc els msg(proj1 Msc)Enter Me)as Named0.
assert(msg1=msg)by(unfold Ya in Named,Named0;rewrite Named in Named0;now injection Named0);subst msg1.
assert(Lo:ptr=n2w 0 \/sourceBase<=w2n ptr)by(destruct Safe as[Z0|[L0 H0]];auto).
assert(BoArr0:w2n bo<=w2n arr)by(pose proof CatB as(_& (idx&hx&k0&lg&ow&tb&_&_&_&_&_&_&_&BA&_) &_);lia).
pose proof(Yay _ _ _ _ Hit)as Ten0.
destruct(Yx7 input ctxt s0 k(lower+1)en bo arr pl rows n bs ws D U P Places Ren ltac:(lia)St)as(_&KeyBo&_).
pose proof(Yhpo sc bs tx1 msg fence first _(YD bs)bo arr ltac:(lia)BoArr0 Tables)as Small.
assert(Fields0:Yhpm sc bo arr pl rows n bs ws msg ptr tx1 log buf dir floor fence first)by(exact(conj Named(conj Target(conj Lo(conj J(conj B(conj Buf(conj Floor(conj Small Scan))))))))).
exact(proj1(proj2(Yj1d input ctxt s0 k(lower+1)bo arr pl rows n bs ws sc els msg ptr tx1 log buf dir floor fence first D U P Rsc Enter ltac:(cbv zeta;change(lower+1<=clock sc-1);lia)Inv Fields0))). }
destruct(Yk2n e ret msg packet Me1 Me Region Zero Top Run)as(u&lsd&rtd&mid&val&Steps&VisitU&Pick&Mu&_&EnterD&RunD&Tmid&Arms).
destruct Arms as[(c&last&frame&post&res&DC&SameC&Mc&RunC&Tlast&AtPost&FrPost&OutP&Results&Final)| (x&z&AtX&OutX&_&FrX&Stores&Final)].
- change(reached Qbt.create_branch u QcW.creation_body c)in DC.
change(evaluate(QcW.creation_body,c)=(Some(panSem.Return(ValWord frame)),last))in RunC.
assert(c0=c)by exact(Ylr6 e c0 c(proj1 Me1)ToC0(reached_trans _ _ _ _ _ _ VisitU(reached_trans _ _ _ _ _ _(YdG _ _ _ _ _ Pick)DC))).
subst c0.
exact(Ylr3 input ctxt s0 k lower b en bo arr pl rows n bs ws tx sc u c ret last post res els lsd rtd mid val msg packet frame D U P Seeds Systems Txs Rest Setters Auth Transfers Roots Debits Places Rb CatB Ren St Hen Hit Enter Me Top Tret Steps VisitU Pick Mu EnterD RunD Tmid DC SameC Mc RunC Tlast AtPost FrPost OutP Results Final at_ ToAt).
- exfalso;apply NZ.
pose proof(Qaw.Yab _ _ _ D)as Base.
destruct(YjvI e ret msg packet(proj1 Me1)Me Region Zero Top Run)as(route&stop&ls1&rt1&dep&v1&AtR&ToB&Mr&Outr&Room&Layout&Span&Zeros&_).
pose proof(Ylr9 e route u(proj1 Me1)AtR VisitU)as ->.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ AtR ToB))as Rb1.
destruct(YjXC input ctxt s0 k(lower+1)u msg packet lsd rtd val mid D U P(YLI start(lower+1)M Base U P) (range_payload_package input ctxt s0 k lower D U P Rest)Rb1 Mr Outr EnterD RunD ltac:(lia))as(Fit&KeepD).
pose proof(w2n_lt Yy)as Limit.
assert(Sub:reached Qbt.create_branch u(Yh guestFn_account_deployable)(set_locals lsd(dec_clock u))).
{ rewrite creation_shape;eapply reached_child;[apply reached_root|eapply bound_run;exact EnterD]. }
assert(Empty:empty_word mid)by exact(YtF _ _ mid _(strlit "evm_empty") (YeQ _ _ _ _ _ _ _(strlit "evm_empty")D(reached_trans _ _ _ _ _ _ Rb1 Sub) (or_introl eq_refl))RunD).
assert(EmptyX:empty_word x)by(unfold empty_word in*;rewrite(f_equal(@globals _ _)FrX:globals x=globals mid);exact Empty).
pose proof(YjvG x z packet _ OutX EmptyX ltac:(lia)Stores)as Q.
assert(K:Yj mid packet 24=Yj u packet 24).
{ unfold Yj;apply KeepD;unfold YA;rewrite Yo by lia;lia. }
unfold Yj in Q,K,Cell.
rewrite(f_equal(@memory _ _)Final:memory ret=memory z),Q,(f_equal(@memory _ _)FrX:memory x=memory mid),K,(Zeros 3 ltac:(lia):memory u(packet+n2w 24)%w=_)in Cell.
now injection Cell.
Qed.
End QdzX.
Module QdzY.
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
Import alignment.
Import words alignment.
Import SourceSemantics.
Import SourceSemantics.
Import finite_map alist.
Import HostMemory.
Import Qc4 QVQ QaR QaX Q5u QbX QHG QUp Qhl Qj0 QBb QaI Qao Qfp Qcb QqC Qc0 Qa7 Qw9 QiG QzE Q1Q Qh6 Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf Qol Qaw QuX Qm9 QXZ QMq QaJ Qb2 QrH QOk QPq QI2 QIC Qd0e Qars QaP QhS Qeg Qms Qhi Qgq Qaec Qof QgU Qdu Qbt Qak Qd1 QbBM QahO ProtectedGlobal Qcrw QcC QZ QT Qah QQ QbO Qac Qai Qaf QJ QY QN Qar QG Qae Qa4 QcmM QcmK QaT Qat Qau Qha QccS QFh Qab QZQ Q8e Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Qcqf QU Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qcr0 Q9S Q6W QcmS QaN Qcrc Qfk Q6e Qcrd Q6d Qd0f.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qq4 QOJ Q8T QjA QbV Q97 QSh QvO QBQ Que QEe QR1 QVT QHI Qcsv Qd8w Qd8z Qd93 Qd0g.
Local Definition sourceBase:N:=2701131776.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qd94.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QcC QZ QT QU Qcb QqC QQ Qai Qaf Qc0 QJ QN Qau QG Qae.
Import HostMemory.
Import Qau Qa7 Qar QZ QaP QaN QY QJ Qab Qa4 QQ Qac Qak Qw9 QiG QzE Qaf.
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
Import QZ QaN QQ QbO Qbt Qac QJ Qa4 QN QG Qak Q1Q Qh6 Qtm QVF QDb QPq Qns Qqx Qmi QrH QcC Qrv QzZ Qsf Qol Qaw Qah QuX Qm9 QI2 QXZ QMq Qb2 Qcri QIC QVG Qcrg QDa Qd1 QOk QPr Qcrt Qcrs QOJ QSE Qcsn Qcsh Que QFD QzS QbV QaJ QY Q8T.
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
Import QG QN Qai QQ QZ QaN Qb2 Qcb QcU Qak Qa4 Qbt QJ Qab QzE Q9y QEe QVT Q7T Qrv Qaw Qah Qac QcvD QcvE QAv QIC QOJ QUE Qh6 Qtm QVG QDa Qd2c QPr Qd3F Qd3E Q7A Qd2b Q4H Q8B Qd3I QHI QBQ Que QvO Qzg Qzh Qd2n Qc0 QET QFD QCf Qd3m Qd3l Qd69 Qd2d Q81 Qd9E Qd9F Qi6 Qd1 Qd9G Qd9H QUF Q6e Qd0f Qd9C Qd9I QdBc QdBd QdC0 QdCB QdCC Qq4 QdDZ QdDa Qd3d Qd3a Qd94 QdBa Qvf Qfg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdBM QdBb Qd1 QdT2 QdT1 Qd94 QdBc QdBA QdzP QdzQ QdzV QdzX QdzW QxR QFh QcC Qau Qar Qayc.
  Lemma exit_cache_apart start(ret:S)bs arr tx msg fence first packet:process_cache_exit start ret bs arr tx msg fence first packet ->w2n msg+176<=w2n packet ->forall w q,Yaz ret w q ->w2n w+40<=w2n packet/\forall p k,YV q p k ->YU p k packet 96.
Proof.
intros(world&item&owns&by0&_&_&_&_&_&Placed&Live&Gap&High&Own)Room w q Lq.
destruct(live_cache_unique ret w q world item Lq Live)as(E1&E2);subst w q.
pose proof(Ylq ret world bs item Live Placed)as(_&Low).
pose proof Own as(h&_&_&_&_&_&_&A1&A2&A3&A4&_).
split;[lia|intros p k0 Seg].
destruct(Gap p k0 Seg)as[B|B];[unfold YU;lia|exact(proj1(High p k0 Seg B))].
Qed.
Definition YlrB(start:S)lower:=forall b0 en0 bo0 arr0 pl0 rows0 n0 bs0 c0 site ls ret out msg0,YkX start bo0 pl0 bs0 c0 ->reached QG.entry_call start YaO b0 ->Qcb.YbR b0 bo0 arr0 pl0 rows0 n0 bs0 c0 ->reached QG.entry_call start Yag en0 ->count_state start en0 bo0 arr0 pl0 rows0 n0 bs0 c0 ->reached Yag en0 YcO site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe ls One ->Ya(set_locals ls(dec_clock site))(strlit "msg")msg0 ->evaluate(Ybe,set_locals ls(dec_clock site))=(Some(panSem.Return(ValWord out)),ret) ->lower+13<=clock ret ->Yj ret out 24<>Word(n2w 0) ->forall logs,Yj ret out 16=Word logs ->Ylqg ret logs msg0 out.
Theorem YlrC input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yot start ->YnE start(lower+1) ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->vectors_at_entries start(lower+1+1) ->cache_clear_returns start(lower+1+1) ->Yjvp start(lower+1+1+1+1+1) ->YlrB start lower.
Proof.
intros D start(Transfers&Bank)Hist0 U P Vectors Clears Kept24 b0 en0 bo0 arr0 pl0 rows0 n0 bs0 c0 sc els ret packet msg0 Places0 Rb0 Cat0 Ren0 St0 Hit0 Enter Me0 Body Tfin Del9.
pose proof(reached_trans _ _ _ _ _ _ Ren0 Hit0)as Rc.
assert(DelW:exists del,Yj ret packet 24=Word del)by(destruct(Yj ret packet 24)as[w];exists w;reflexivity).
destruct DelW as(del&Del);assert(NZ:del<>n2w 0)by(intros ->;exact(Del9 Del)).
set(caller:=set_var(strlit "out")(ValWord packet)(set_locals(locals sc)ret)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ Body)as Tsc;change(clock ret<=clock sc-1)in Tsc.
pose proof(Yay _ _ _ _ Rc)as Tst.
destruct(Bank lower U P)as(((_&_&Later) &Cuts) &_).
destruct(Cuts ltac:(lia))as((Seeds& (Systems&Txs&Rest&_) &_) & (Setters&Auth&_)).
destruct(Later(lower+1+1)ltac:(lia))as(Roots&Debits).
pose proof(Transfers(lower+1)U P)as Sites.
destruct(Ycn _ _ _ U P)as(U1&P1).
destruct(YLy input ctxt s0 k sc(lower+1)D U1 P1 Systems Txs Rest Rc ltac:(lia))as(en&b&bo&arr&pl&rows&n&bs&c&At&Hit&Rb&Pl&Cat&Places&Sponge&CodeBo&State& (e&Indexed) &Cache&Admit&Fee&_).
destruct(YJP input ctxt s0 k sc(lower+1)D U1 P1 Systems Txs Rest Rc ltac:(lia))as(Reserve&_&Links).
pose proof(Yjoy _ _ _(lower+1+1) (lower+1+1+1)ltac:(lia)Indexed)as Indexed2.
pose proof(Links(ex_intro _ e Indexed2))as FeeLinks.
assert(Admit2:YIf start sc(lower+1+1)bs).
{ destruct Admit as(e1&a1&a2&a3&a4&a5&a6&a7&a8&Route1&Rest1);exists e1,a1,a2,a3,a4,a5,a6,a7,a8;exact(conj(Yjox _ _ _(lower+1+1) (lower+1+1+1)ltac:(lia)Route1)Rest1). }
pose proof Places as(_&_&_&_&_&CLow&CBs&_&KeyLo&BsBo).
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
pose proof(Yay _ _ _ _ Hit)as Ten.
destruct(YMh input ctxt s0 k b bo arr pl rows n bs c(lower+1)en D U P Rb Cat At ltac:(lia))as(Seed&Vec&Ntx).
pose proof Seed as(pub&count&txs&rcs&Pub&Count&Fields&S1&S2&S3).
assert(Rcs:Yj b bo 32=Word rcs)by(destruct Fields as(_&_&_&Fd);exact(proj2(proj2(Fd 32 rcs ltac:(cbn;tauto))))).
destruct(YjIM start b bs pl rows n bo arr c rcs Vec Ntx Rcs)as(raw&stb&Praw&Pstb&RawEnd&ArrStb).
pose proof(Vectors bo arr pl rows n bs c raw stb rcs b en Places Rb Cat Praw Pstb Rcs At ltac:(lia))as Entry.
destruct(Q8T.payment_history input ctxt s0 k(lower+1)sc b en bo arr pl rows n bs c D U1 P1 Rest Rc ltac:(lia)Rb Cat At ltac:(lia)State)as(Hist&Guard).
destruct(Yx7 input ctxt s0 k(lower+1)en bo arr pl rows n bs c D U P Places At ltac:(lia)State)as((LowPl&_) &_).
pose proof State as(((CatEn&_&Linked&_) &_) &_).
pose proof CatEn as((_&PlLo&PlHi&RowLo&RowHi&_) &_).
  destruct(YjLN input ctxt s0 k(lower+1)en D U P At ltac:(lia)Hist)as(env&fee&FeeCell&Names&Credit).
pose proof Fee as(InvS& (_&Position) &_&FeeWord).
pose proof(Names _ _ Hit)as Be.
assert(Cf:Yj sc env 32=Word fee)by exact(eq_trans(FeeWord env(Names _ _(reached_root _ _)))FeeCell).
pose proof(proj2 InvS c eq_refl)as CatS.
pose proof CatS as((Bs&_) & (idx&h1&key1&log1&bs1&tab1&_&Sk1&J1&_&_&KeyLog1&_&_&Fields1&_) &_).
pose proof(proj1 Fields1)as Bo.
assert(FeeKey:Qni.YcL bs fee).
{ destruct(Credit _ sc bs Hit FeeWord Bs(fun _ _=>False))as[(_&E)|(_& [])];left;exact E. }
  pose proof Entry as(rd&rn&rc&sd&sn&scap&Rc3&Sc3&Ready).
pose proof(RawEnd pub count Pub Count)as RawLo.
destruct(YjLO input ctxt s0 k(lower+1)b en sc els ret packet env fee bo arr pl rows n bs c raw rd rn rc stb sd sn scap rcs D U P LowPl CodeBo BsBo CBs Mb Seed Rcs ltac:(lia)ArrStb At Guard Rc3 Sc3 Ready Hit(ex_intro _ e(proj1 Indexed2))Reserve Fee FeeLinks Enter Body ltac:(lia)Be Cf)as(key&tx&log&buf&dir&floor&msg&ptr&fence&first&Facts).
pose proof Facts as(Layout&_).
destruct(Later(lower+1+1+1)ltac:(lia))as(Roots1&Debits1).
assert(Seeds1:YbO start(lower+1+1))by(intros h9 G9;exact(Seeds h9 ltac:(lia))).
pose proof Layout as(Me&Region&Cell& [Zero|Else] &_).
all:assert(Visit:reached QG.entry_call start Ybe(set_locals els(dec_clock sc)))by(eapply reached_child;[exact Rc|eapply bound_run;exact Enter]).
all:assert(HpE:Yn(set_locals els(dec_clock sc))packet)by(destruct(YyV _ ret(ValWord packet) (YJ _ _(proj1 M)_ _ Visit)Body)as(q&E&H);injection E as<-;exact(proj1 H)).
all:assert(msg0=msg)by(unfold Ya in Me,Me0;rewrite Me in Me0;now injection Me0);subst msg0.
all:assert(Ts0:FLOOKUP(globals sc)(strlit "ts")=Some(ValWord tx))by(pose proof Facts as(_&_&_& (Tab9&_) &_);destruct Tab9 as(? & ? & ? & ? &_&_&_&_&_&_&_&_&_&T9&_);exact T9).
all:assert(Room9:w2n msg+176<=w2n packet)by(destruct Region as(h9&fp9&sp9& (H9&_) &_&R9);unfold Yn in HpE;rewrite H9 in HpE;injection HpE as<-;exact R9).
all:assert(CacheT:forall w q,Yaz ret w q ->w2n w+40<=w2n packet/\forall p k9,YV q p k9 ->YU p k9 packet 96)by(destruct(Clears bo0 arr0 pl0 rows0 n0 bs0 c0 en0 sc els ret packet tx msg(fun _ _=>False)Places0 St0 Ren0 Hit0 Enter Body ltac:(lia)Ts0 Me ltac:(intros ? ? [])ltac:(intros ? ? ? ? ? []))as(fence9&first9&Exit9&_);exact(exit_cache_apart start ret bs0 arr0 tx msg fence9 first9 packet Exit9 Room9)).
- rewrite Zero in Cell.
assert(Fresh:reached QG.entry_call start fresh_tx_call en0).
{ change Yag with(Seq fresh_tx_call(Ydm false))in Ren0.
eapply reached_child;[exact Ren0|apply seq_left_run]. }
destruct(fresh_tx_site_heap start en0 fresh_tx_call M(Qaw.Yab _ _ _ D)eq_refl Fresh)as(tx0&Pt&_&_&_).
change(Yn en0 tx0)in Pt.
exact(Ylr2 input ctxt s0 k(lower+1)sc ret els msg packet del D U1 P1 Seeds1 Systems Txs Rest(Yiv _ _ Setters)(YmU start lower(lower+1)ltac:(lia)Auth)(Transfers _ U1 P1)Roots1 Debits1(Yjwh input ctxt s0 k(lower+1)D Hist0 U1 P1)(YjwG input ctxt s0 k(lower+1)D Hist0 U1 P1)Kept24 Rc Enter Me Region Cell HpE Body ltac:(lia)Del NZ(fun c9 mid9 frame9 post9 V9 _ _ _ R9=>YlrA input ctxt s0 k(lower+1)b0 en0 bo0 arr0 pl0 rows0 n0 bs0 c0 tx0 sc ret els msg packet D U1 P1 Seeds1 Systems Txs Rest(Yiv _ _ Setters)(YmU start lower(lower+1)ltac:(lia)Auth)(Transfers _ U1 P1)Roots Debits Places0 Rb0 Cat0 Ren0 St0 Pt Hit0 Enter Me Cell HpE Body ltac:(lia)del Del NZ c9 post9 V9 R9)CacheT).
- refine(Ylql input ctxt s0 k(lower+1)sc ret els msg ptr packet del D U1 P1 Seeds1 Systems Txs Rest(Yiv _ _ Setters)(YmU start lower(lower+1)ltac:(lia)Auth)(Transfers _ U1 P1)Roots1 Debits1 Rc Enter Me Region Cell Else HpE Body ltac:(lia)_ Del NZ CacheT).
intros bo9 arr9 pl9 rows9 n9 bs9 ws9 key9 tx9 log9 buf9 dir9 floor9 fence9 first9 stop p child front s z x y head finish out Rp Open Hp Route Time.
refine(QdB7.Yjvf input ctxt s0 k(lower+1)bo9 arr9 pl9 rows9 n9 bs9 ws9 key9 msg tx9 log9 buf9 dir9 floor9 fence9 first9 packet stop front p s z x y head finish out child D U1 P1 Seeds1(Yiv _ _ Setters)(YmU start lower(lower+1)ltac:(lia)Auth)(Transfers _ U1 P1)Rp Open Route _ Hp).
destruct Route as(_&_&_&_&_&_&_&_&_&_&Run9);pose proof(evaluate_clock _ _ _ _ Run9)as Le;lia.
Qed.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QcC QZ QT QU Qcb QqC QQ Qai Qaf Qc0 QJ QN Qau QG Qae.
Import HostMemory.
Import Qau Qa7 Qar QZ QaP QaN QY QJ Qab Qa4 QQ Qac Qak Qw9 QiG QzE Qaf.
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
Import QZ QaN QQ QbO Qbt Qac QJ Qa4 QN QG Qak Q1Q Qh6 Qtm QVF QDb QPq Qns Qqx Qmi QrH QcC Qrv QzZ Qsf Qol Qaw Qah QuX Qm9 QI2 QXZ QMq Qb2 Qcri QIC QVG Qcrg QDa Qd1 QOk QPr Qcrt Qcrs QOJ QSE Qcsn Qcsh Que QFD QzS QbV QaJ QY Q8T.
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
Import QG QN Qai QQ QZ QaN Qb2 Qcb QcU Qak Qa4 Qbt QJ Qab QzE Q9y QEe QVT Q7T Qrv Qaw Qah Qac QcvD QcvE QAv QIC QOJ QUE Qh6 Qtm QVG QDa Qd2c QPr Qd3F Qd3E Q7A Qd2b Q4H Q8B Qd3I QHI QBQ Que QvO Qzg Qzh Qd2n Qc0 QET QFD QCf Qd3m Qd3l Qd69 Qd2d Q81 Qd9E Qd9F Qi6 Qd1 Qd9G Qd9H QUF Q6e Qd0f Qd9C Qd9I QdBc QdBd QdC0 QdCB QdCC Qq4 QdDZ QdDa Qd3d Qd3a Qd94 QdBa Qvf Qfg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd94.
Local Opaque evaluate Yi guestAst.
Theorem YlrD input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yot start ->YIE start ->forall lower,lower<=clock start ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YlrB start lower.
Proof.
intros D start Meter Runs lower Bound U P.
destruct(Ycn _ _ _ U P)as(U1&P1).
destruct(proj2 Meter lower U P)as(((_&_&Work) &Facts) &_).
destruct(Facts Bound)as((Seeds& (_&_&Rest&_) &_) &Setters&Auth&_).
destruct(Runs lower Bound U P)as(Txs&Count).
pose proof(Work(lower+1+1+1)ltac:(lia))as(Roots1&Debits1).
assert(Seeds1:YbO start(lower+1+1))by(intros h G;exact(Seeds h ltac:(lia))).
pose proof(YwP input ctxt s0 k(lower+1)D U P Seeds)as Systems.
assert(Clears:cache_clear_returns start(lower+1+1)).
{ refine(Yjwv input ctxt s0 k(lower+1)D U1 P1 Seeds1 Rest(Y5x start(lower+1+1)(lower+1+1+1)ltac:(lia)Txs) (Yiv _ _ Setters) (YmU start lower(lower+1)ltac:(lia)Auth)(proj1 Meter _ U1 P1)_).
intros h G;exact(Work h ltac:(lia)). }
pose proof(YjkX input ctxt s0 k(lower+1)D U P Seeds(Yjzp start _(Yjzq input ctxt s0 k(lower+1)D U P Seeds)))as Leave.
assert(Vectors:vectors_at_entries start(lower+1+1)).
{ intros bo arr pl rows n bs c raw stable rcs first en Places Rb Cat Raw Stb Rcs At Time.
exact(proj1(proj2(YjkB input ctxt s0 k(lower+1)first en bo arr pl rows n bs c raw stable rcs D U P Seeds Rest Txs Leave(Yk33 input ctxt s0 k(lower+1)D U P Count)(writes_from_count input ctxt s0 k(lower+1)D U P Count)Places Rb Cat Raw Stb Rcs At Time))). }
exact(YlrC input ctxt s0 k lower D Meter(Y96 start(lower+1)Meter)U P Vectors Clears(Yjwt input ctxt s0 k(lower+1)D U1 P1 Seeds1 Systems Txs Rest(Yiv _ _ Setters)(YmU start lower(lower+1)ltac:(lia)Auth)(proj1 Meter _ U1 P1)Roots1 Debits1)).
Qed.
End QdzY.
Module QdzZ.
Import Q6d Qcs7 QaT Qcs3 Qcs6 Qkg Qba Qa4 QTP Qcmt Qciu QKs Qcms Qcmu Qns Qmi Qbj Qak Qac QDb QTu Q9G QQ QOy QOk QuX QcnT QcnU QMq Qsf Qda Qtf QXg QLt Qlr.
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
Import QaC QbW Qat QfA QT QbS QDm Qno Qai QJ Qab Qqx QrH QQy QA8 QRy Qu0 QBi Qk3 QN Qau QG QwL QAj Qae QFs QIH QJd QaX.
Import extra.
Import QXE Qm9 QkZ QWD QVE QXq Qa7 QL9 Qdr.
Import QE3 QVS QUD QXX QaT QYk.
Import QUE QPq Qtm QrH QY QS1 Q4U Q96 Qlr QDb Qtf Qsf Q1U Qcon Qab Qcso QaQ Qae Qau QbW Qk3 QPr QFD QI2.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Import Qd9C QA8 Qcms QvO QBQ Qtm QET Qd8z QDb Q1U QbW Q4U.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qah QY9 QdCF QdCG QdCK QdCL QdCI QdCH QdCT QdCV QdCU QdCe QdCJ Qcso Q6d Qzg Qzh Q8e Qcqw Qaw.
  Import Qd9C Qd9D QdCf.
  Definition YlrE(packet msg fence first:word 64)(start sys caller b:S)bs pl rows n bo arr:=forall buf v prev(Inner:table_instance->Prop)hp0 registry oldRegions private,YjI1 sys bo bs arr buf v prev Inner hp0 registry oldRegions private ->exists tx log cell dir floor(stop:word 64)initialX,let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in w2n arr+128<=floor/\ YbD b msg/\ YY3 start caller bs pl rows n bo arr tx log buf msg fence first private Inner/\ Ycd(Yix0 sys dir)sys b/\ 96<=w2n stop-w2n packet/\ YpC(w2n packet+96)caller caller bs pl rows n bo arr tx log buf msg fence first/\ YwH sys sys caller bs tx arr/\ Y9n sys caller packet/\ (forall p,FLOOKUP(globals sys)(Yaf true)=Some(ValWord p) ->YQZ sys b p) /\ named_storage_index_covered b initialX/\ Ydf b bs tx buf arr msg owns initialX/\ YdW b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun hp parts records zones=>YYJ(YBn private)initialX hp0 hp packet/\ Ylr registry oldRegions records zones/\ exists ix,FLOOKUP(globals b)(Yaf true)=Some(ValWord(Yq ix)) /\ Yav ix=60/\Yrt b hp parts records zones ix) /\ w2n msg+176<=w2n packet/\ YZ caller bs tx msg fence first(YyZ sys bs tx arr owns) /\ account_snapshot sys b bs tx/\ FLOOKUP(globals sys)(strlit "ws")=Some(ValWord cell) /\ FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log).
Definition YlrF:Prop:=forall input ctxt s0 k lower sys caller cut u bo arr pl rows n bs cell c raw stable packet tx log buf dir floor msg fence first stop rcs j rd sd rc sc,evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yag sys ->reached Yag sys Yd0 caller ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yb3,caller)=(None,cut) ->lower<=clock cut ->Yl cut=Yl u ->count_state start sys bo arr pl rows n bs cell ->loop_entry start bo arr pl rows n bs c raw stable rcs sys ->YjpO start sys caller bo arr pl rows n bs cell packet tx log buf dir floor msg fence first stop rcs j raw rd stable sd rc sc ->YlrE packet msg fence first start sys caller u bs pl rows n bo arr.
Theorem YlrG:YlrF.
Proof.
intros input ctxt s0 k lower sys caller cut u bo arr pl rows n bs cell c raw stable packet tx log buf dir floor msg fence first stop rcs j rd sd rc sc D start At Reach U Pairs Run Time Frame State Entry(View&Reg&DirF&Limits&Target&Vec&Arch&Sides&Above&Ptr&BufN&DirN&CellN&LogN&IxN&L1&L2&L3&L4&L5&L6&L7&L8&L9&L10&L11&L12)buf0 v prev Inner hp0 registry oldRegions private Archive.
assert(buf0=buf)by(pose proof(proj1(proj1 Archive))as Q;rewrite BufN in Q;now injection Q);subst buf0.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qaw.Yab _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ At Reach)as Root.
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(path_mapped _ _ _ _ M Root)as Mc.
pose proof(Qba.YbJ _ _ _ _ Reach)as Dom.
pose proof(Qbj.reached_byte_order _ _ _ _ Reach)as Byte.
destruct(evaluate_invariants _ _ _ _ Run)as(Dc&_&Bc&_).
assert(Du:memaddrs u=memaddrs cut)by exact(eq_sym(f_equal(@memaddrs 64 _)Frame)).
assert(Bu:be u=be cut)by exact(eq_sym(f_equal(@be 64 _)Frame)).
assert(Mu:memory u=memory cut)by exact(eq_sym(f_equal(@memory 64 _)Frame)).
assert(Dsu:memaddrs u=memaddrs sys)by(rewrite Du,Dc;exact Dom).
assert(Bsu:be u=be sys)by(rewrite Bu,Bc;exact Byte).
pose proof(Yk04 sys bo bs arr buf v prev Inner hp0 registry oldRegions private rcs j raw rd stable sd rc sc Archive L9 L10 Vec)as Avoid.
pose proof(Arch private Inner Avoid)as Data.
destruct View as(Owner&Snap&Own&Iter&Motion&Warm).
set(owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
destruct(YjLD input ctxt s0 k lower caller cut D M Base Root U Pairs Run Time u Frame sys bs pl rows n bo arr tx log buf msg fence first v prev Inner hp0 registry oldRegions private owns(proj1 Archive)Ptr Data Own)as(Pay&OwnU&_&_).
destruct(YjHM input ctxt s0 k lower caller cut D M Base Root U Pairs Run Time u Frame bs pl rows n bo arr tx log buf msg fence first packet Pay L11)as(_&_&_&_& (RMu&_&Fieldsu&_) &_).
assert(OwnFence:YyZ sys bs tx arr owns fence(w2n first-w2n fence))by(left;left;right;split;reflexivity).
assert(Warmu:YbD u msg).
{ exact(Yk02 input ctxt s0 k lower caller cut D M Base Root U Pairs Run Time u Frame bs pl rows n bo arr tx log buf msg fence first private Inner _ Data Own OwnFence Warm). }
  assert(Both:account_snapshot caller cut bs tx/\heads caller cut bs tx).
{ pose proof Data as(O&ws&item&be0&rcs1&skey&fee&j1&raw1&rd1&stb1&sd1&rn1&rc1&sn1&sc1&out&del&World&Layout&Storage&Pk&_).
split.
- refine(Yk0b O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs1 skey fee j1 raw1 rd1 stb1 sd1 rn1 rc1 sn1 sc1 out del input ctxt s0 k lower caller cut D M Base Root U Pairs World Layout Storage Pk Run Time L5).
- exact(Yk1Y O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs1 skey fee j1 raw1 rd1 stb1 sd1 rn1 rc1 sn1 sc1 out del input ctxt s0 k lower caller cut D M Base Root U Pairs World Layout Storage Pk Run Time L5). }
destruct Both as(Scut&Hcut).
assert(Snapu:account_snapshot sys u bs tx).
{ refine(Ycg sys caller u bs tx Snap(Ycg caller cut u bs tx Scut _)).
exact(Y0s cut u bs tx Mu Du Bu). }
assert(Emptyu:Yk0c u bs tx).
{ destruct(Yk1Z caller _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)as(E&G).
exact(Yk0j caller cut u bs tx(eq_sym Frame)Hcut E G). }
  destruct Entry as(rdata&rn&rcap&sdata&sn&scap&_&_&_&hl&_&Vat&_&_).
destruct Vat as(Hl&Prior0&Raw&Stab&Fr&Ft&_&_&Cat&_).
assert(hl=tx)by(unfold Yn in Hl,Ptr;rewrite Ptr in Hl;now injection Hl);subst hl.
assert(VecIn:forall b len,YhX raw rd rc stable sd sc b len ->YhX raw rdata rcap stable sdata scap b len).
{ intros b len V;exact(Yk1a sys tx bo raw rdata rn rcap stable sdata sn scap b len Ptr Raw Stab Fr Ft(Vec b len V)). }
destruct Cat as(_&_&IxApart&dir1&parts&records&zones&buf1&floor1& (Cat0&_) &Prot).
assert(dir1=dir)by(pose proof(proj1(proj2 Cat0))as Q;rewrite DirN in Q;now injection Q);subst dir1.
destruct(Yk06 input ctxt s0 k lower caller cut D M Base Root U Pairs Run Time u Frame sys bo arr pl rows n bs tx log buf msg fence first rcs j raw rd stable sd rc sc Arch L9 L10 cell dir floor packet(w2n stop-w2n packet)_ parts records zones Ms Mc Ptr Dom Byte DirF Reg Own Warm L6 Cat0(fun b len V=>Prot b len(VecIn b len V)) (fun r Nr Rr b len c0 l V Seg=>IxApart r Nr Rr b len c0 l(VecIn b len V)Seg))as(DirU&Req).
  assert(Index:forall ix,FLOOKUP(globals sys)(Yaf true)=Some(ValWord(Yq ix)) ->YaC sys tx ix ->Ycd(YV ix)sys u/\YQZ sys u(Yq ix)).
{ intros ix Nx Rx.
pose proof(proj1 Archive)as(_&_&_&_&_&_&_&ArchIx&_).
destruct(ArchIx tx ix Ptr Nx Rx)as(Clear&LowIx&_).
refine(Yk07 input ctxt s0 k lower caller cut D M Base Root U Pairs Run Time u Frame sys bo arr pl rows n bs tx log buf msg fence first rcs j raw rd stable sd rc sc Arch L9 L10 owns ix Target Clear Own Rx LowIx _).
intros b len c0 l V Seg.
exact(Yk03 sys bo bs arr buf v prev Inner hp0 registry oldRegions private tx ix Archive Sides Above Ptr Nx Rx b len c0 l(Vec b len V)Seg). }
pose proof(Yk01 caller cut u(proj1 Mc)Run Frame)as Names.
assert(IxU:FLOOKUP(globals u)(Yaf true)=FLOOKUP(globals sys)(Yaf true)).
{ refine(eq_trans(Names _ _)IxN);right;right;left;reflexivity. }
pose proof OwnU as(topu&_&_&_&Topu&_&_&_&TxF&FM&_&_&_&_&_&_&_&_&_&BoundsU).
assert(OwnPacket:YyZ sys bs tx arr owns packet(w2n stop-w2n packet))by(left;right;split;reflexivity).
destruct(Yk0g sys u bs pl rows n bo arr tx log buf cell dir packet(w2n stop-w2n packet)msg fence first Ms Ptr Dsu Bsu(proj1(proj1(proj1 State)))DirN BufN DirU Snapu RMu Fieldsu Emptyu ltac:(lia) (fun top H=>ltac:(unfold Yn in H,Topu;rewrite Topu in H;injection H as<-;exact(proj2(proj2(BoundsU _ _ OwnPacket))))))as(floor2&Fl&RegU&LimU).
destruct(Yk09 sys u bs pl rows n bo arr tx log buf cell dir floor2 packet stop msg fence first v prev Inner hp0 registry oldRegions private Archive Ms Ptr Dsu Bsu DirU IxU(fun ix Nx Rx b len Seg a W=>proj1(Index ix Nx Rx)b len a Seg W)OwnU RegU LimU Warmu L1 L2 ltac:(lia)L4 L7 L8 L11 L12)as(X&C10&C11&C12).
exists tx,log,cell,dir,floor2,stop,X;cbn zeta.
split;[exact Fl|split;[exact Warmu|split;[exact Data|split;[exact Req|split;[lia|]]]]].
split;[exact Iter|split;[exact Target|split;[exact Motion|split]]].
{ intros p Np;destruct(proj1(proj2(proj1 Archive))tx Ptr)as(ix&Nx&Rx).
rewrite Np in Nx;injection Nx as ->;exact(proj2(Index ix Np Rx)). }
split;[exact C10|split;[exact C11|split;[exact C12|split;[exact L11|split;[exact Own|split;[exact Snapu|split;[exact CellN|exact LogN]]]]]]].
Qed.
End QdzZ.
Module Qdza.
Import QVr QWz Qhl.
Import Q33.
Import Q18 Qat Qay.
Import QSA QXk Qfx QbV QcK QUT Qak QEl QJ QTC QF2 Qwg QQt QcU QV8 QbW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU Qbj Qah QQ QaI Qfx Qyl Qac Qai QJ Qab QOH QcF QjV QjA QbV Qfp QY QN QG Qae Qbs Qux Qi6 QQO QQn QxR.
Import HostMemory.
Import QXW QZ0 QXz Qao.
Import alignment.
Import QcvS Q19 Qad Q3m QVZ Q2T QxH QcvX QclV Qclp Q0w Qcvy Qclq Qcvz QcvT Qfg.
Import Qcw2 Qcw3 Qj1 QcPo Qgw QcTr QJq QQ8 Qa3.
Import Qan.
Import Qau QX6 Qcwd Qcwe QSh Qcw0 QaX Qa4 QYQ Qm9.
Import QkH QaJ Qcm7 Qcx5 QcyF QczA Qd1K Qd6B QjV QxR Qb2 Qrq Qbt QjL Qd6C Qd7A Qd7D QcxB Ql6 Qd7E Qcms Qd7y Qd7z Qd8B Qtm Qh6 Qd7F.
Import Qcan QcbB QcbC Qjg QsD QpI Qsc Qpz FrameIterationWork Qa5 QaR QrV Qo2 QlO Qoi QiH QjP QhE Qjw Qpg Qsg QqO Qrc Qqv Qo7 Qr5 Qpe Qh0 Qbr QoM Qpn QpN QsI Qcd7 QrX QrO QrM QrN QcdD QcdB QceX QcgB Qpp Qkh QhK QbO Qdu Qoj Qjd Qjt SiteTracker QwG Qxp QUQ QPW QjS Qng Qob Qbx Q1p QZE Qxe QFK Qa6 QbE7 QbB3 QbB0 QAA Qo0 QbB2 Q9b QnL QbQi Qgp QZB Q8q QbBW QbBX QbBZ Q92 Qj6 QaP SiteEm QbQd QbQe QbQf QbQg QbQh Qo6 QoS QbF Qgi QDw Qwf QtQ Qj5 QPa Qer QAD Q5S Qg1 Qmo Qpc Q8S QdP Qp5 QlW QjF QfC Qr6 QEN Qsu Qcw QP5 Qzs QnV QaN ProtectedGlobal Qa7 QK1 QIs QCE QuM Qjf QbX Qe7 QSX Qvv QyQ Qke QiY Qbb Qf1 Qva QBE Qy8 QBf QBF QCt QbJ QrT MessageFields QGW QIH QJd QuP QbY Qet QRx QUR QAk BBPc BBJump BBSwap QgA QV5 BBCopy Qgq Qaqp QiV QTG Qof QPh Q4O QD2 Qnr Q8C QPR QE7 QeN QuH Q2S Q9c Qbiu Qzw QbsK QbOW Qbgd QbsZ QRs QbRT Qsd QoW QfJ Qji QW0 QT1 Q50 Qxk QUp Qhi Qeg Qj0 QBb QaT QTO QqB Qha QbsM Qbge QbRh QcWq Qbsa QbsN QcWr Qbgf QcQk Qt4 QcQA Q7d QcQY QcQb Q8M QcQB QpX QRT Q2i QQ3 QyY Qb5f Q9O Q9u Qb5g Qb5h QCz Qul PlacedSites RunInvCont QiQ Qro HandlerFam3 CoreSites2 Qn5 CoreSites3 QuG QqW Qws QoA Qkc Qc4 QKw QIc QKG QKo QDB QDv QGM QCH Qkq LowCells QJn QJ9 QLd Qfq QKk QEz Qdr QDu QK5 QgU QK6 Qp8 QKu QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr QBm QNk Qkz QNE QNZ QM6 QNF QN6 Qw4 Qe3 QhS Qms Qh8 Qom LinRel LinDom QEg QIe QEL QJg QKl QDC RmdEffect ShaEffect QOC QIm QOf QHq Qiq QCA QCy QLG FirstDirectRows QDr QvH Qm6 Qww QRp QSz QbR1 Q73 QbRb QO2 QPC QUU Qada QaMh QAm QbLX QcZO QAZ Qht QqA QkI QmF Qkn Qcb QSD QiG Qun Qco0 Qco1 QtF Qco3 Qco4 QcXN QcR0 QcQ8 QBo QqM Qtg Qs9 Q0K QcSL Q0v Qcef Qceg Q7t Q8b Qtf QN3 QcfU QcfT QcfS QcfK QuX QcXu QcfX QcfW QcfR QtA QcfP Qtz QcfO Qty QcfN Qtl QcTT QBi QA8 Qqx Qccv Qccs Qcct Qccu Qccx Qcfc QcWl QcX2 Qcfk Qcfj Qcfs Qcg0 Qcg7 QJw QcY9 Qpr QcYm Q75 Qns Qmi QcZK QrH QcC QcTv Qtt Qtd Qth Qcok Qckj QcgA Qcol QcX7 Qcon Qcoq Qd76 Qclg Qd77 Q4U Qsf Q3w Q29 Q1U Q6v Q2P Qc9O Q2Q QAj QS1 Q3J QZa Q9x QL9 QZA QTu Qcie Qcif Qcio Qcir Qcoo Qceb QcjV Qcd8 QcUa QcUe QcS5 QcVU Q6n Qqe QdU QcVW QcR2 QfL QcSB QcVp QcW1 QcW8 Qkf QcfV Qd7G Qcwb Qcx8 Qcx9 QkZ Qd1G Qcl0 Qclj Qckz QcTx Qcly QcTw QuC Qd7H Qd7m Qd1J QcdG Qd6A Qd7s Qd7v.
Import Qd7w Qd7x Qd8C Qd8D Qd8u Qd8H Qd8v QVr QWz Qhl.
Import Q33.
Import Q18 Qat Qay.
Import QSA QXk Qfx QbV QcK QUT Qak QEl QJ QTC QF2 Qwg QQt QcU QV8 QbW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU Qbj Qah QQ QaI Qfx Qyl Qac Qai QJ Qab QOH QcF QjV QjA QbV Qfp QY QN QG Qae Qbs Qux Qi6 QQO QQn QxR.
Import HostMemory.
Import QXW QZ0 QXz Qao.
Import alignment.
Import QcvS Q19 QQt Qad Qwg Q3m QVZ Q2T QxH QcvX QclV Qclp Q0w Qcvy Qclq Qcvz QcvT Qfg.
Import Qcw2 Qcw3 Qj1 QcPo Qgw QcTr QJq QQ8 Qa3.
Import Qan.
Import Qau QX6 Qcwd Qcwe QSh Qcw0 QaX Qa4 QYQ Qm9.
Import QkH QaJ Qcm7 Qcx5 QcyF QczA Qd1K Qd6B QjV QxR Qb2 Qrq Qbt QjL Qd6C Qd7A Qd7D QcxB Ql6 Qd7E Qcms Qd7y Qd7z Qd8B Qtm Qh6 Qd7F.
Import Qcan QcbB QcbC Qjg QsD QpI Qsc Qpz FrameIterationWork Qa5 QaR QrV Qo2 QlO Qoi QiH QjP QhE Qjw Qpg Qsg QqO Qrc Qqv Qo7 Qr5 Qpe Qh0 Qbr QoM Qpn QpN QsI Qcd7 QrX QrO QrM QrN QcdD QcdB QceX QcgB Qpp Qkh QhK QbO Qdu Qoj Qjd Qjt SiteTracker QwG Qxp QUQ QPW QjS Qng Qob Qbx Q1p QZE Qxe QFK Qa6 QbE7 QbB3 QbB0 QAA Qo0 QbB2 Q9b QnL QbQi Qgp QZB Q8q QbBW QbBX QbBZ Q92 Qj6 QaP SiteEm QbQd QbQe QbQf QbQg QbQh Qo6 QoS QbF Qgi QDw Qwf QtQ Qj5 QPa Qer QAD Q5S Qg1 Qmo Qpc Q8S QdP Qp5 QlW QjF QfC Qr6 QEN Qsu Qcw QP5 Qzs QnV QaN ProtectedGlobal Qa7 QK1 QIs QCE QuM Qjf QbX Qe7 QSX Qvv QyQ Qke QiY Qbb Qf1 Qva QBE Qy8 QBf QBF QCt QbJ QrT MessageFields QGW QIH QJd QuP QbY Qet QRx QUR QAk BBPc BBJump BBSwap QgA QV5 BBCopy Qgq Qaqp QiV QTG Qof QPh Q4O QD2 Qnr Q8C QPR QE7 QeN QuH Q2S Q9c Qbiu Qzw QbsK QbOW Qbgd QbsZ QRs QbRT Qsd QoW QfJ Qji QW0 QT1 Q50 Qxk QUp Qhi Qeg Qj0 QBb QaT QTO QqB Qha QbsM Qbge QbRh QcWq Qbsa QbsN QcWr Qbgf QcQk Qt4 QcQA Q7d QcQY QcQb Q8M QcQB QpX QRT Q2i QQ3 QyY Qb5f Q9O Q9u Qb5g Qb5h QCz Qul PlacedSites RunInvCont QiQ Qro HandlerFam3 CoreSites2 Qn5 CoreSites3 QuG QqW Qws QoA Qkc Qc4 QKw QIc QKG QKo QDB QDv QGM QCH Qkq LowCells QJn QJ9 QLd Qfq QKk QEz Qdr QDu QK5 QgU QK6 Qp8 QKu QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr QBm QNk Qkz QNE QNZ QM6 QNF QN6 Qw4 Qe3 QhS Qms Qh8 Qom LinRel LinDom QEg QIe QEL QJg QKl QDC RmdEffect ShaEffect QOC QIm QOf QHq Qiq QCA QCy QLG FirstDirectRows QDr QvH Qm6 Qww QRp QSz QbR1 Q73 QbRb QO2 QPC QUU Qada QaMh QAm QbLX QcZO QAZ Qht QqA QkI QmF Qkn Qcb QSD QiG Qun Qco0 Qco1 QtF Qco3 Qco4 QcXN QcR0 QcQ8 QBo QqM Qtg Qs9 Q0K QcSL Q0v Qcef Qceg Q7t Q8b Qtf QN3 QcfU QcfT QcfS QcfK QuX QcXu QcfX QcfW QcfR QtA QcfP Qtz QcfO Qty QcfN Qtl QcTT QBi QA8 Qqx Qccv Qccs Qcct Qccu Qccx Qcfc QcWl QcX2 Qcfk Qcfj Qcfs Qcg0 Qcg7 QJw QcY9 Qpr QcYm Q75 Qns Qmi QcZK QrH QcC QcTv Qtt Qtd Qth Qcok Qckj QcgA Qcol QcX7 Qcon Qcoq Qd76 Qclg Qd77 Q4U Qsf Q3w Q29 Q1U Q6v Q2P Qc9O Q2Q QAj QS1 Q3J QZa Q9x QL9 QZA QTu Qcie Qcif Qcio Qcir Qcoo Qceb QcjV Qcd8 QcUa QcUe QcS5 QcVU Q6n Qqe QdU QcVW QcR2 QfL QcSB QcVp QcW1 QcW8 Qkf QcfV Qd7G Qcwb Qcx8 Qcx9 QkZ Qd1G Qcl0 Qclj Qckz QcTx Qcly QcTw QuC Qd7H Qd7m Qd1J QcdG Qd6A Qd7s Qd7v.
Import Qd7w Qd7x Qd8C Qd8D Qd8u Qd8H.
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
Import words alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import finite_map alist.
Import HostMemory.
Import Qc4 QVQ QaR QaX Q5u QbX QHG QUp Qhl Qj0 QBb QaI Qao QjL Qfp Qcb QqC Qa7 Qw9 QiG QzE Q1Q Qh6 QbW QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QuX Qm9 QXZ QMq QaJ QZz Qb2 QrH QOk QPq QI2 QIC Qd0e Qars QaP QhS Qeg Qms Qhi Qgq Qaec Qof QgU Qdu Qbt Qak QbBM QahO ProtectedGlobal Qcrw QcC QZ QT Qan Qah QQ QbO Qac Qai QJ QY QN QG Qae Qa4 QcmM QcmK QaT Qay Qbx Qat Qha Qad QccS Qab QZQ Q8e Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Qcqf QU Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qcr0 Q9S Q6W QcmS QaN Qcrc Q6e Qcrd Q6d Qd0f.
Import QjA QbV QSh QvO QBQ Que QEe QR1 QVT QHI Qd8w Qd0g QzS QPr Qcso Qd8z Qd94 Qd95 Qd93 Qd2d Qcsv Qtm Qcra Qau.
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
Import QcC QZ QT Qan Qah QQ QbO Qac Qai QJ QY QN QG Qae Qa4 QcmM QcmK QaT Qay Qbx Qat Qau Qha Qad QccS Qab QZQ.
Import Q8e Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Qcqf QU.
Import Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qcr0 Q9S Qcr2 Qcrb Q6W QcmS QaN.
Import Q6W Qcrc Qcrd QvH Qab Qd2f Qd2g Qd2h QvO Qzg Qzh Que QTR QcF QN Q4U QFD QHI QVT Qd2m QET Qd2n Q7A Qd3E Qae Qau QbW QjV QPr Qcso Q6d Qcs7 QaT Qan Qcs3 Qcs6 Qa4 Qcb QaJ Qcmt Qciu Qcms Qcmu Qns Qmi Qbj Qak Qac QDb QTu Q9G QQ QOk QuX QcnT QcnU QMq Qsf Qtf QXg QLt QZ.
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
Import QcC QbW Qat QfA QT QU Qan Qai QJ Qab Qqx QrH QQy QA8 QRy QBi QN Qau QG Qay QAj Qae QIH QJd QaX.
Import extra.
Import QXE Qm9 QkZ QWD QVE QXq Qa7 QL9 Qdr QE3 QVS QUD QXX QaT QYk QPq Qtm Qh6 QrH Qun QY QS1 Q4U Qtf Qsf Q1U Qcon Qab QET QI2 QFD Qcso QUE QDb Qae Qcs8 Q6d Qan Qcs3 Qcs6.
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
Import QcC QZ QT QU Qcb Qan QqC QQ Qai QJ QN Qau QG Qae.
Import HostMemory.
Import Qau Qa7 QZ QaP QaN QY QJ Qab Qa4 QQ Qac Qak Qad Qw9 QiG QzE.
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
Import QZ QaN QQ QbO Qbt Qac QJ Qa4 QN QG Qak Q1Q Qh6 Qtm QbW Qay QVF QDb QPq Qns Qqx Qmi QrH QcC Qrv QzZ Qsf Qah QuX Qm9 QI2 QXZ QMq QZz Qbx Qb2 Qcri QIC QVG Qcrg QDa QOk QPr Qcrt Qcrs QSE Qcsn Qcsh Que QFD QzS QbV QaJ QY QkH.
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
Import SourceSemantics Parameters.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QZ QaN Qb2 Qcb QcU Qak Qa4 Qbt QJ Qab QzE Q9y QEe QVT Q7T Qrv Qah Qac QcvD QcvE QAv QIC QUE Qh6 Qtm QVG QDa Qd2c QPr Qd2d Qd3E Q7A Qd2b Q81 Qd3I QHI Que QvO Qzg Qzh Qd2n QET Qun QFD Q4H Q8B QBQ Qd3F Qd3a Qd96 Qd97 Qd98 Qd99 Qd9A Qd8v Qd9B QjV QcXw Qcmu Qcms Qd9D Qd89 QtL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qd9E Qd9D.
  Theorem YlrH input ctxt s0 k lower b en(sc ret:S)els packet bo arr pl rows n bs c raw stb rcs:let caller:=set_var(strlit "out")(ValWord packet)(set_locals(locals sc)ret)in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YbO start(lower+1) ->Ymx start(lower+1+1) ->Yfx start(lower+1+1) ->Yg8 start(lower+1+1) ->setter_tables_from start(lower+1) ->YhY start lower ->Yib start(lower+1) ->ordinary_range_roots start(lower+1+1) ->ordinary_range_debits start(lower+1+1) ->cache_clear_returns start(lower+1+1) ->Yjow start(lower+1+1+1+1) ->YkX start bo pl bs c ->reached QG.entry_call start YaO b ->Qcb.YbR b bo arr pl rows n bs c ->Yj b bo 40=Word raw ->Yj b bo 72=Word stb ->Yj b bo 32=Word rcs ->reached QG.entry_call start Yag en ->count_state start en bo arr pl rows n bs c ->loop_state start bo arr pl rows n bs c raw stb rcs en ->reached Yag en YcO sc ->QJ.entry_call sc(strlit "process_message_call")[Var Local(strlit "m")]Ybe els One ->evaluate(Ybe,set_locals els(dec_clock sc))=(Some(panSem.Return(ValWord packet)),ret) ->lower+1+1+1+1<=clock ret ->reached QG.entry_call start Yd0 caller ->reached Yag en Yd0 caller -> (forall msg ptr tx,Ya(set_locals els(dec_clock sc))(strlit "msg")msg ->Ypy(set_locals els(dec_clock sc))msg ->Yj(set_locals els(dec_clock sc))msg 24=Word ptr ->(ptr=n2w 0 \/sourceBase<=w2n ptr) ->Yn en tx ->YjpC en ret bo arr pl rows n bs msg packet tx) ->exists tx log buf dir floor msg fence first stop j rd sd rc sc0,Ya(set_locals els(dec_clock sc))(strlit "msg")msg/\ YjpO start en caller bo arr pl rows n bs c packet tx log buf dir floor msg fence first stop rcs j raw rd stb sd rc sc0.
Proof.
intros caller D start U P Seeds Systems Txs Rest Setters Auth Sites Roots Debits Clears Results Places Rb Cat Raw Stb Rcs At State State1 Hit Enter Run Time Cont InTx Left.
pose proof(proj1 State1)as Entry.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Men.
destruct(YjpE input ctxt s0 k lower b en sc ret els packet bo arr pl rows n bs c raw stb rcs D U P Seeds Systems Txs Rest Setters Auth Sites Roots Debits Clears Results Places Rb Cat Raw Stb Rcs At State Entry Hit Enter Run Time Cont)as(rd&rn&rc&sd&sn&scap&key&tx&log&buf&dir&floor&msg&ptr&fence0&first0&j&env&fee&Rc3&Sc3&Ready&Facts&Ts&BoRcs&RcsArr& (stop0&Msg0&Room0&Reg) &Archive).
pose proof(evaluate_clock _ _ _ _ Run)as Te;change(clock(set_locals els(dec_clock sc)))with(clock sc-1)in Te.
pose proof State as(((Prior&CacheEn&Link&Reads&_) &_) &_).
assert(Hen:Yn en tx).
{ pose proof CacheEn as(h&_&_&Hh&_).
destruct(Ycn _ _ _ U P)as(U1&P1).
assert(Seeds1:YbO start(lower+1+1))by(intros high H;exact(Seeds high ltac:(lia))).
assert(Txs1:Yfx start(lower+1+1+1)).
{ intros bo' arr' pl' rows' n' bs' c' u v rv Pc Ru Ev Tv Cu.
assert(Tv1:lower+1+1<=clock v)by lia;exact(Txs bo' arr' pl' rows' n' bs' c' u v rv Pc Ru Ev Tv1 Cu). }
pose proof(Yjp5 input ctxt s0 k(lower+1)b en sc bo arr pl rows n bs c h D U1 P1 Seeds1 Txs1 Rest Places Rb Cat At State Hh Hit ltac:(lia))as T.
rewrite Ts in T;injection T as<-;exact Hh. }
pose proof Facts as(Layout&_&_& (Tabs&_) & (_&_& (Jl&_) &Kb) &_& (_&Bounds&KeyBo&_&ArrBuf&_&BufTx&_)).
pose proof Layout as(MsgW&Region&PtrCell&PtrLow&Geom&_).
destruct(Left msg ptr tx MsgW Region PtrCell PtrLow Hen)as(last&log1&buf1&dir1&fence&first&stop1& (Dir&Jen&Ben) &MsgP&Room&_&Frame&View&Words).
assert(Names:forall key0,List.In key0 YjoT ->FLOOKUP(globals sc)key0=FLOOKUP(globals en)key0)by(intros key0 K;exact(YjoV en sc _ key0 K(proj1 Men)Hit)).
pose proof(Names(strlit "journal") (or_introl eq_refl))as NJ;pose proof(Names(strlit "bal_key_buf") (or_intror(or_introl eq_refl)))as NB.
change(FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log))in Jl.
assert(log1=log).
{ rewrite<-NJ,Jl in Jen;now injection Jen. }
subst log1.
assert(buf1=buf).
{ rewrite<-NB,Kb in Ben;now injection Ben. }
subst buf1.
set(stop:=(n2w(w2n packet+96):word 64)).
pose proof(w2n_lt stop1)as Top1.
assert(Stop:w2n stop=w2n packet+96)by(unfold stop;rewrite w2n_n2w,N.mod_small;lia).
assert(FrameC:Yl caller=Yl ret)by reflexivity.
assert(B96:w2n packet+96<=w2n stop)by lia.
assert(BStop:w2n stop<=w2n stop1)by lia.
assert(BLen:w2n stop-w2n packet<=w2n stop0-w2n packet)by lia.
pose proof(YjpF _ _ _ _ _ _ _ _ _ _ _ _ _ _ en ret caller FrameC(YjpB _ _ _ _ _ _ _ _ _ _ _ _ _ _ stop en ret B96 BStop View))as ViewC.
pose proof View as(_&_&OwnR&_).
pose proof(YjpA ret _ _ _ _ _ _ _ _ _ _ _ _ _ _(w2n stop-w2n packet)BLen Reg)as RegS.
pose proof(proj2(Ygs ret caller _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FrameC(conj OwnR RegS)))as RegC.
pose proof RegC as(hc&parts&records&zones&old&fresh&ix&Hc&CatC&_&_&_&_&_&IxName&_&_&IxReady&_).
assert(dir1=dir).
{ destruct Frame as(? & ? & ? & ? & ? &_&_&_&A&_);destruct CatC as(_&B&_).
change(globals caller)with(globals ret)in B;rewrite A,Dir in B;now injection B. }
subst dir1.
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Rc.
assert(CallerAt:reached Yag en Yd0 caller)by exact InTx.
assert(TopTx:w2n tx<=w2n hc).
{ pose proof OwnR as(h2&_&_&_&H2&_&_&_&F1&F2&F3&F4&_).
change(Yn ret hc)in Hc;unfold Yn in Hc,H2;rewrite Hc in H2;injection H2 as<-;lia. }
assert(HeapLe:forall h,Yn en h ->w2n h<=w2n tx).
{ intros h Hh;unfold Yn in Hh,Hen;rewrite Hen in Hh;injection Hh as<-;lia. }
destruct(Yiwz en caller dir tx hc Frame Men Hc HeapLe TopTx(eq_trans(proj2(path_mapped _ _ _ _ Men CallerAt))(eq_sym(proj2 Men)))(reached_byte_order _ _ _ _ CallerAt))as(_&Transfer).
assert(OldCache:exists v prev,Yaz en v prev).
{ destruct(Ycn _ _ _ U P)as(U1&P1).
assert(Seeds1:YbO start(lower+1+1))by(intros high H;exact(Seeds high ltac:(lia))).
assert(Txs1:Yfx start(lower+1+1+1)).
{ intros bo' arr' pl' rows' n' bs' c' u v rv Pc Ru Ev Tv Cu.
assert(Tv1:lower+1+1<=clock v)by lia;exact(Txs bo' arr' pl' rows' n' bs' c' u v rv Pc Ru Ev Tv1 Cu). }
assert(HeapSc:exists hp,Yn sc hp/\aligned 3 hp/\w2n hp<=w2n Yy).
{ pose proof Tabs as(h&_&_&_&Hh&Al&Lh&_);exists h;exact(conj Hh(conj Al Lh)). }
destruct(YjmS input ctxt s0 k(lower+1)b en bo arr pl rows n bs c tx D U1 P1 Seeds1 Rest Txs1 Places Rb Cat At State Hen sc sc Hit ltac:(lia) (YjpQ sc HeapSc))as(w&q&Live&_);exists w,q;exact Live. }
destruct OldCache as(v&prev&OldCache).
pose proof View as(_&_&_&_& (boundary&BoundTx&Move) &_).
assert(TxPacket:w2n tx<=w2n packet).
{ pose proof OwnR as(h2&_&_&_&H2&_&_&_&F1&F2&F3&F4&_);lia. }
destruct(Yix4 en caller caller dir tx hc ix v prev eq_refl Hc IxName IxReady(Transfer _ Reads)OldCache)as(_&Limits).
{ intros w q LiveQ x len X1 X2 X3 X4;exact(Move v prev OldCache w q LiveQ x len X1 X2 ltac:(lia)X4). }
assert(AlTx:aligned 3 tx).
{ pose proof OldCache as(h&Hh&Al&_);unfold Yn in Hh,Hen;rewrite Hen in Hh;injection Hh as<-;exact Al. }
destruct(Yjp6 start en bo arr pl rows n bs c raw stb rcs tx State1 Hen AlTx)as(Sides&Index).
assert(Glob:forall key0,List.In key0 YjoT ->FLOOKUP(globals caller)key0=FLOOKUP(globals en)key0)by(intros key0 K;exact(YjoV en caller _ key0 K(proj1 Men)CallerAt)).
assert(BsKey:w2n bs+80<=w2n(YD bs))by(pose proof Places as(b2&_&_&_&_&_&_&_&Kb1&_);exact Kb1).
pose proof(Yay _ _ _ _ Hit)as Tsc.
assert(Ten:lower+1<=clock en)by lia.
assert(Ws:FLOOKUP(globals en)(strlit "ws")=Some(ValWord c)).
{ exact(proj2(proj1(Yx7 input ctxt s0 k(lower+1)en bo arr pl rows n bs c D U P Places At Ten State))). }
assert(Bs88:88<=w2n bs).
{ pose proof Places as(b2&_&_&_&_&Sw&Lw&_).
assert(Sp:88<=w2n YG)by(vm_compute;discriminate);lia. }
assert(KeyLog:w2n(YD bs)+64<=w2n log).
{ pose proof Facts as(_&_&_&_& (_& (_&All) &_) &_).
destruct(All c eq_refl)as(_&idxJ&_).
destruct idxJ as(idx&heap0&sk&jr&owner&tab&_&SK&J1&Cap&_&After0&_).
pose proof Layout as(_&_&_&_&_&SkSite&_).
change(FLOOKUP(globals sc)sk_key=Some(ValWord(YD bs)))in SkSite.
rewrite SkSite in SK;injection SK as<-;rewrite Jl in J1;injection J1 as<-;exact After0. }
pose proof(system_builder_storage_key_bound _ _ _ _ _ _ Geom)as G1.
pose proof(system_builder_floor _ _ _ _ _ _ Geom)as G2.
pose proof Bounds as(B1&B2&B3&B4&B5).
exists tx,log,buf,dir,floor,msg,fence,first,stop,j,rd,sd,rc,scap.
split;[exact MsgW|].
split;[exact ViewC|]. split;[exact RegC|]. split;[exact Frame|]. split;[exact Limits|]. split;[exact Words|].
split.
{ intros x len V. pose proof Ready as(_&h&_&Vat&_).
exact(proj2(Ypb en bo raw rd rn rc stb sd sn scap x len(YZ6 start en bo arr pl rows n bs c raw rd rn rc stb sd sn scap rcs Ready))V). }
split.
{ intros Q Inner Av. refine(Archive fence first _ OwnR _ Q Inner Av). left;left;right;split;reflexivity. }
split;[exact Sides|]. split;[exact Index|]. split;[exact Hen|].
split;[exact(eq_trans(eq_sym NB)Kb)|]. split;[exact Dir|]. split;[exact Ws|].
split;[exact(eq_trans(eq_sym NJ)Jl)|]. split;[exact(Glob(Yaf true)ltac:(cbn;tauto))|].
split;[exact Bs88|]. split;[exact BsKey|]. split;[exact G1|]. split;[lia|]. split;[exact KeyLog|]. split;[exact G2|].
split;[lia|]. split;[exact BufTx|]. split;[exact BoRcs|]. split;[exact RcsArr|]. split;[exact MsgP|lia].
Qed.
End Qdza.
Module Qdzb.
Import QVr QWz Qhl.
Import Q33.
Import Q18 Qat.
Import QSA QXk Qfx QbV QcK QUT Qak QEl QJ QTC QF2 Qwg QQt QcU QV8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU Qah QQ QaI Qfx Qyl Qac Qai QJ Qab QOH QcF QjA QbV Qfp QY QN QG Qbs Qux Qi6 QQO QQn QxR.
Import HostMemory.
Import QXW QZ0 QXz Qao.
Import alignment.
Import QcvS Q19 QLp Q3m QVZ Q2T QxH QcvX QclV Qclp Q0w Qcvy Qclq Qaf Qcvz QcvT Qfg.
Import Qcw2 Qcw3 Qj1 QcPo Qgw QcTr QJq QQ8 Qa3.
Import Qau QX6 Qcwd Qcwe QSh Qcw0 QaX Qa4 QYQ Qm9.
Import QkH QaJ Qcm7 Qcx5 QcyF QczA Qd1K Qd6B QxR Qb2 Qrq Qbt Qd6C Qd7A Qd7D QcxB Ql6 Qd7E Qcms Qd7y Qd7z Qd8B Qtm Qh6 Qd7F.
Import Qcan QcbB QcbC Qjg QsD QpI Qsc Qpz FrameIterationWork Qa5 QaR QrV Qo2 QlO Qoi QiH QjP QhE Qjw Qpg Qsg QqO Qrc Qqv Qo7 Qr5 Qpe Qh0 Qbr QoM Qpn QpN QsI Qcd7 QrX QrO QrM QrN QcdD QcdB QceX QcgB Qpp Qkh QhK QbO Qdu Qoj Qjd Qjt SiteTracker QwG Qxp QUQ QPW QjS Qng Qob Q1p QZE Qxe QFK Qa6 QbE7 QbB3 QbB0 QAA Qo0 QbB2 Q9b QnL QbQi Qgp QZB Q8q QbBW QbBX QbBZ Q92 Qj6 QaP SiteEm QbQd QbQe QbQf QbQg QbQh Qo6 QoS QbF Qgi QDw Qwf QtQ Qj5 QPa Qer QAD Q5S Qg1 Qmo Q8S QdP Qp5 QlW QjF QfC Qr6 QEN Qsu Qcw QP5 Qzs QnV QaN ProtectedGlobal Qa7 QK1 QIs QCE QuM Qjf QbX Qe7 QSX Qvv QyQ Qke QiY Qbb Qf1 Qva QBE Qy8 QBf QBF QCt QbJ QrT MessageFields QGW QIH QJd QuP QbY Qet QRx QUR QAk BBPc BBJump BBSwap QgA QV5 BBCopy Qgq Qaqp QiV QTG Qof QPh Q4O QD2 Qnr Q8C QPR QE7 QeN Q2S Q9c Qbiu Qzw QbsK QbOW Qbgd QbsZ QRs QbRT Qsd QoW QfJ Qji QW0 QT1 Q50 Qxk QUp Qhi Qeg Qj0 QBb QaT QTO QqB Qha QbsM Qbge QbRh QcWq Qbsa QbsN QcWr Qbgf QcQk Qt4 QcQA Q7d QcQY QcQb Q8M QcQB QpX QRT Q2i QQ3 QyY Qb5f Q9O Q9u Qb5g Qb5h QCz Qul PlacedSites RunInvCont QiQ Qro HandlerFam3 CoreSites2 Qn5 CoreSites3 QuG QqW Qws QoA Qkc Qc4 QKw Qd1 QIc QKG QKo QDB QDv QGM QCH Qkq LowCells QJn QJ9 QLd Qfq QKk QEz Qdr QDu QK5 QgU QK6 Qp8 QKu QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr QBm QNk Qkz QNE QNZ QM6 QNF QN6 Qw4 Qe3 QhS Qms Qh8 Qom LinRel LinDom QEg QIe QEL QJg QKl QDC RmdEffect ShaEffect QOC QIm QOf QHq Qiq QCA QCy QLG FirstDirectRows QDr QvH Qm6 Qww QRp QSz QbR1 Q73 QbRb QO2 QPC QUU Qada QaMh QAm QbLX QcZO QAZ Qht QqA QkI QmF Qkn Qcb QSD QiG Qco0 Qco1 QtF Qco3 Qco4 QcXN QcR0 QcQ8 QBo QqM Qtg Qs9 Q0K QcSL Q0v Qcef Qceg Q7t Q8b Qtf QN3 QcfU QcfT QcfS QcfK QuX QcXu QcfX QcfW QcfR QtA QcfP Qtz QcfO Qty QcfN Qtl QcTT QBi QA8 Qqx Qccv Qccs Qcct Qccu Qccx Qcfc QcWl QcX2 Qcfk Qcfj Qcfs Qcg0 Qcg7 QJw QcY9 Qpr QcYm Q75 Qns Qmi QcZK QrH QcTv Qtt Qtd Qth Qcok Qckj QcgA Qcol QcX7 Qcon Qcoq Qd76 Qclg Qd77 Q4U Qsf Q3w Q29 Q1U Q6v Q2P Qc9O Q2Q QAj QS1 Q3J QZa Q9x QL9 QZA QTu Qcie Qcif Qcio Qcir Qcoo Qceb QcjV Qcd8 QcUa QcUe QcS5 QcVU Q6n Qqe QdU QcVW QcR2 QfL QcSB QcVp QcW1 QcW8 Qkf QcfV Qd7G Qcwb Qcx8 Qcx9 QkZ Qd1G Qcl0 Qclj Qckz QcTx Qcly QcTw QuC Qd7H Qd7m Qd1J QcdG Qd6A Qd7s Qd7v.
Import Qd7w Qd7x Qd8C Qd8D Qd8u Qd8H Qd8v QVr QWz Qhl.
Import Q33.
Import Q18 Qat.
Import QSA QXk Qfx QbV QcK QUT Qak QEl QJ QTC QF2 Qwg QQt QcU QV8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU Qah QQ QaI Qfx Qyl Qac Qai QJ Qab QOH QcF QjA QbV Qfp QY QN QG Qbs Qux Qi6 QQO QQn QxR.
Import HostMemory.
Import QXW QZ0 QXz Qao.
Import alignment.
Import QcvS Q19 QQt Qwg QLp Q3m QVZ Q2T QxH QcvX QclV Qclp Q0w Qcvy Qclq Qaf Qcvz QcvT Qfg.
Import Qcw2 Qcw3 Qj1 QcPo Qgw QcTr QJq QQ8 Qa3.
Import Qau QX6 Qcwd Qcwe QSh Qcw0 QaX Qa4 QYQ Qm9.
Import QkH QaJ Qcm7 Qcx5 QcyF QczA Qd1K Qd6B QxR Qb2 Qrq Qbt Qd6C Qd7A Qd7D QcxB Ql6 Qd7E Qcms Qd7y Qd7z Qd8B Qtm Qh6 Qd7F.
Import Qcan QcbB QcbC Qjg QsD QpI Qsc Qpz FrameIterationWork Qa5 QaR QrV Qo2 QlO Qoi QiH QjP QhE Qjw Qpg Qsg QqO Qrc Qqv Qo7 Qr5 Qpe Qh0 Qbr QoM Qpn QpN QsI Qcd7 QrX QrO QrM QrN QcdD QcdB QceX QcgB Qpp Qkh QhK QbO Qdu Qoj Qjd Qjt SiteTracker QwG Qxp QUQ QPW QjS Qng Qob Q1p QZE Qxe QFK Qa6 QbE7 QbB3 QbB0 QAA Qo0 QbB2 Q9b QnL QbQi Qgp QZB Q8q QbBW QbBX QbBZ Q92 Qj6 QaP SiteEm QbQd QbQe QbQf QbQg QbQh Qo6 QoS QbF Qgi QDw Qwf QtQ Qj5 QPa Qer QAD Q5S Qg1 Qmo Q8S QdP Qp5 QlW QjF QfC Qr6 QEN Qsu Qcw QP5 Qzs QnV QaN ProtectedGlobal Qa7 QK1 QIs QCE QuM Qjf QbX Qe7 QSX Qvv QyQ Qke QiY Qbb Qf1 Qva QBE Qy8 QBf QBF QCt QbJ QrT MessageFields QGW QIH QJd QuP QbY Qet QRx QUR QAk BBPc BBJump BBSwap QgA QV5 BBCopy Qgq Qaqp QiV QTG Qof QPh Q4O QD2 Qnr Q8C QPR QE7 QeN Q2S Q9c Qbiu Qzw QbsK QbOW Qbgd QbsZ QRs QbRT Qsd QoW QfJ Qji QW0 QT1 Q50 Qxk QUp Qhi Qeg Qj0 QBb QaT QTO QqB Qha QbsM Qbge QbRh QcWq Qbsa QbsN QcWr Qbgf QcQk Qt4 QcQA Q7d QcQY QcQb Q8M QcQB QpX QRT Q2i QQ3 QyY Qb5f Q9O Q9u Qb5g Qb5h QCz Qul PlacedSites RunInvCont QiQ Qro HandlerFam3 CoreSites2 Qn5 CoreSites3 QuG QqW Qws QoA Qkc Qc4 QKw Qd1 QIc QKG QKo QDB QDv QGM QCH Qkq LowCells QJn QJ9 QLd Qfq QKk QEz Qdr QDu QK5 QgU QK6 Qp8 QKu QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr QBm QNk Qkz QNE QNZ QM6 QNF QN6 Qw4 Qe3 QhS Qms Qh8 Qom LinRel LinDom QEg QIe QEL QJg QKl QDC RmdEffect ShaEffect QOC QIm QOf QHq Qiq QCA QCy QLG FirstDirectRows QDr QvH Qm6 Qww QRp QSz QbR1 Q73 QbRb QO2 QPC QUU Qada QaMh QAm QbLX QcZO QAZ Qht QqA QkI QmF Qkn Qcb QSD QiG Qco0 Qco1 QtF Qco3 Qco4 QcXN QcR0 QcQ8 QBo QqM Qtg Qs9 Q0K QcSL Q0v Qcef Qceg Q7t Q8b Qtf QN3 QcfU QcfT QcfS QcfK QuX QcXu QcfX QcfW QcfR QtA QcfP Qtz QcfO Qty QcfN Qtl QcTT QBi QA8 Qqx Qccv Qccs Qcct Qccu Qccx Qcfc QcWl QcX2 Qcfk Qcfj Qcfs Qcg0 Qcg7 QJw QcY9 Qpr QcYm Q75 Qns Qmi QcZK QrH QcTv Qtt Qtd Qth Qcok Qckj QcgA Qcol QcX7 Qcon Qcoq Qd76 Qclg Qd77 Q4U Qsf Q3w Q29 Q1U Q6v Q2P Qc9O Q2Q QAj QS1 Q3J QZa Q9x QL9 QZA QTu Qcie Qcif Qcio Qcir Qcoo Qceb QcjV Qcd8 QcUa QcUe QcS5 QcVU Q6n Qqe QdU QcVW QcR2 QfL QcSB QcVp QcW1 QcW8 Qkf QcfV Qd7G Qcwb Qcx8 Qcx9 QkZ Qd1G Qcl0 Qclj Qckz QcTx Qcly QcTw QuC Qd7H Qd7m Qd1J QcdG Qd6A Qd7s Qd7v.
Import Qd7w Qd7x Qd8C Qd8D Qd8u Qd8H.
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
Import words alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import finite_map alist.
Import HostMemory.
Import Qc4 QVQ QaR QaX Q5u QbX QHG QUp Qhl Qj0 QBb QaI Qao Qfp Qcb QqC Qa7 Qw9 QiG QzE Q1Q Qh6 QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QuX Qm9 QXZ QMq QaJ Qb2 QrH QOk QPq QI2 QIC Qd0e Qars QaP QhS Qeg Qms Qhi Qgq Qaec Qof QgU Qdu Qbt Qak Qd1 QbBM QahO ProtectedGlobal Qcrw QZ QT Qah QQ QbO Qac Qai Qaf QJ QY QN QG Qa4 Qkg QcmM QcmK QaT Qat Qha QnN QccS Qab QZQ Q8e Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Qcqf QU Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qcr0 Q9S Q6W QcmS QaN Qcrc Q6e Qcrd Q6d Qd0f.
Import QOJ QjA QbV QSh QvO QBQ Que QEe QR1 QVT QHI Qd8w Qd0g QzS QPr Qcso Qd8z Qd94 Qd95 Qd93 Qd2d Qcsv Qtm Qcra Qau.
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
Import QZ QT Qah QQ QbO Qac Qai Qaf QJ QY QN QG Qa4 Qkg QcmM QcmK QaT Qat Qau Qha QnN QccS Qab QZQ.
Import Q8e Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Qcqf QU.
Import Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qcr0 Q9S Qcr2 Qcrb Q6W QcmS QaN.
Import Q6W Qcrc Qcrd QvH Qab Qd2f Qd2g Qd2h QvO Qzg Qzh Que QTR QcF QN Q4U QFD QHI QVT Qd2m QET Qd2n Q7A Qd3E Qau QPr Qcso Q6d Qcs7 QaT Qcs3 Qcs6 Qkg Qa4 Qcb QaJ Qcmt Qciu Qcms Qcmu Qns Qmi Qak Qac QDb QTu Q9G QQ QOk QuX QcnT QcnU QMq Qsf Qtf QXg QLt QZ.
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
Import Qat QfA QT QU Qai QJ Qab Qqx QrH QQy QA8 QRy QBi QN Qau QG QAj QIH QJd QaX.
Import extra.
Import QXE Qm9 QkZ QWD QVE QXq Qa7 QL9 Qdr QE3 QVS QUD QXX QaT QYk QPq Qtm Qh6 QrH Qaf QY QS1 Q4U Qtf Qsf Q1U Qcon Qab QET QI2 QFD Qcso QUE QDb Qcs8 Q6d Qcs3 Qcs6.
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
Import QZ QT QU Qcb QqC QQ Qai Qaf QJ QN Qau QG.
Import HostMemory.
Import Qau Qa7 QZ QaP QaN QY QJ Qab Qa4 Qkg QQ Qac Qak Qw9 QiG QzE Qaf.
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
Import QZ QaN QQ QbO Qbt Qac QJ Qa4 QN QG Qak Q1Q Qh6 Qtm QVF QDb QPq Qns Qqx Qmi QrH Qrv QzZ Qsf Qah QuX Qm9 QI2 QXZ QMq Qb2 Qcri QIC QVG Qcrg QDa Qd1 QOk QPr Qcrt Qcrs QOJ QSE Qcsn Qcsh Que QFD QzS QbV QaJ QY QkH.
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
Import SourceSemantics Parameters.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QZ QaN Qb2 Qcb QcU Qak Qa4 Qbt QJ Qab Qkg QzE Q9y QEe QVT Q7T Qrv Qah Qac QcvD QcvE QAv QIC QOJ QUE Qh6 Qtm QVG QDa Qd2c QPr Qd2d Qd3E Q7A Qd2b Q81 Qd3I QHI Que QvO Qzg Qzh Qd2n QET QFD Q4H Q8B QBQ Qd3F Qd3a Qd96 Qd97 Qd98 Qd99 Qd9A Qd8v Qd9B QcXw Qcmu Qcms Qd9D QtL.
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
Import QZ Qah QaJ QQ Qai Qaf QJ QY QN QG Qak Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QzE Qdr QqC QJ QaJ Qai Qab QQ QG QN QT Qaf Qac QkZ Que Qw9 QZ Qcb QiG Qkg Qa7 Qau QaT Q1R QA1 Q2u.
Import lemmas.
Import SourceSemantics Parameters.
Import Qaf Qah QeN QJ SiteTracker QU QG QQ QN QT QY Qai.
Import QZ QbX Qak Qac Qc4 Qgv QaN Qab QWS QaP.
Import QYu Qkg ProtectedGlobal Qbt Qcb.
Import HostMemory.
Import Q1o Q2I Qau QA1 QDa Q2t.
Import Qat QHn QbO Qbs Q1w QTd QnN Q4n Qa4 ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3b QcF QjA Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import Q4A Q4G QD1 QVt Qdu QHI Q46 Qd1 Q5s Q4x QbV Q22 Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq Qb2 QEe QYH QBQ QcsZ Qa4 QLp.
Import alist.
Import words alignment.
Import Qdr Qah Qai QQ QG QN QJ Qaf QY QaT Qau Qat QZ Qab QU Qac QaP QT QaJ.
Import QaN ProtectedGlobal Qak QD1.
Import QHG QiG QbX Qcb QbV.
Import extra.
Import SiteTracker QbJ.
Import Qp8 QU Qah QaJ QZ Qab QiG QaN Qa4 Qbt Qat QG QN QT QJ Qaf QQ Qac QY.
Import QHG Qak Qcb Qai QcEs QbX QbV Qcsa Que QBQ Qcsc QzE QEe QVT Qcsv QR1 QvO QYm.
Import FunctionalExtensionality PropExtensionality.
Import Q7T Qcsu Qcsw Q9y Qcsx QEe Qcsv QBQ QcvD QctC Qd61 Q8s Qzh QTR.
Import Qmi Qns Qd67 Qd68 Qfg Qrq Qrv Qux Qi6.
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
Import QZ Qah QaJ QQ Qai Qaf QJ QY QN QG Qak Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QzE Qdr QqC QJ QaJ Qai Qab QQ QG QN QT Qaf Qac QkZ Que Qw9 QZ Qcb QiG Qkg Qa7 Qau QaT Q1R QA1 Q2u.
Import lemmas.
Import SourceSemantics Parameters.
Import Qaf Qah QeN QJ SiteTracker QU QG QQ QN QT QY Qai.
Import QZ QbX Qak Qac Qc4 Qgv QaN Qab QWS QaP.
Import QYu Qkg ProtectedGlobal Qbt Qcb.
Import HostMemory.
Import Q1o Q2I Qau QA1 QDa Q2t.
Import Qat QHn QbO Qbs Q1w QTd QnN Q4n Qa4 ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3b QcF QjA Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import Q4A Q4G QD1 QVt Qdu QHI Q46 Qd1 Q5s Q4x QbV Q22 Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq Qb2 QEe QYH QBQ QcsZ Qa4 QLp.
Import alist.
Import words alignment.
Import Qdr Qah Qai QQ QG QN QJ Qaf QY QaT Qau Qat QZ Qab QU Qac QaP QT QaJ.
Import QaN ProtectedGlobal Qak QD1.
Import QHG QiG QbX Qcb QbV.
Import extra.
Import SiteTracker QbJ.
Import Qp8 QU Qah QaJ QZ Qab QiG QaN Qa4 Qbt Qat QG QN QT QJ Qaf QQ Qac QY.
Import QHG Qak Qcb Qai QcEs QbX QbV Qcsa Que QBQ Qcsc QzE QEe QVT Qcsv QR1 QvO QYm.
Import FunctionalExtensionality PropExtensionality.
Import Q7T Qcsu Qcsw Q9y Qcsx QEe Qcsv QBQ QcvD QctC Qd61 Q8s Qzh QTR.
Import Qmi Qns Qd67 Qrv.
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
Import QZ Qah QaJ QQ Qai Qaf QJ QY QN QG Qak Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QzE Qdr QqC QJ QaJ Qai Qab QQ QG QN QT Qaf Qac QkZ Que Qw9 QZ Qcb QiG Qkg Qa7 Qau QaT Q1R QA1 Q2u.
Import lemmas.
Import SourceSemantics Parameters.
Import Qaf Qah QeN QJ SiteTracker QU QG QQ QN QT QY Qai.
Import QZ QbX Qak Qac Qc4 Qgv QaN Qab QWS QaP.
Import QYu Qkg ProtectedGlobal Qbt Qcb.
Import HostMemory.
Import Q1o Q2I Qau QA1 QDa Q2t.
Import Qat QHn QbO Qbs Q1w QTd QnN Q4n Qa4 ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3b QcF QjA Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import Q4A Q4G QD1 QVt Qdu QHI Q46 Qd1 Q5s Q4x QbV Q22 Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq Qb2 QEe QYH QBQ QcsZ Qa4 QLp.
Import alist.
Import words alignment.
Import Qdr Qah Qai QQ QG QN QJ Qaf QY QaT Qau Qat QZ Qab QU Qac QaP QT QaJ.
Import QaN ProtectedGlobal Qak QD1.
Import QHG QiG QbX Qcb QbV.
Import extra.
Import SiteTracker QbJ.
Import Qp8 QU Qah QaJ QZ Qab QiG QaN Qa4 Qbt Qat QG QN QT QJ Qaf QQ Qac QY.
Import QHG Qak Qcb Qai QcEs QbX QbV Qcsa Que QBQ Qcsc QzE QEe QVT Qcsv QR1 QvO QYm.
Import FunctionalExtensionality PropExtensionality.
Import Q7T Qcsu Qcsw Q9y Qcsx QEe Qcsv QBQ QcvD QctC Qd61 Q8s Qzh QTR.
Import Qmi Qns.
Import Qd61 Q8s Qfg Qrq Qux Qi6 Qau QPr Qcso Q6d Qcs7 QaT Qcs3 Qcs6 Qkg Qa4 Qcb QaJ Qcmt Qciu Qcms Qcmu Qns Qmi Qak Qac QDb QTu Q9G QQ QOk QuX QcnT QcnU QMq Qsf Qtf QXg QLt QZ.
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
Import Qat QfA QT QU Qai QJ Qab Qqx QrH QQy QA8 QRy QBi QN Qau QG QAj QIH QJd QaX.
Import extra.
Import QXE Qm9 QkZ QWD QVE QXq Qa7 QL9 Qdr QE3 QVS QUD QXX QaT QYk QPq Qtm Qh6 QrH Qaf QY QS1 Q4U Qtf Qsf Q1U Qcon Qab QET QI2 QFD Qcso QUE QDb Qcs8 Q6d Qcs3 Qcs6.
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
Import QZ QT QU Qcb QqC QQ Qai Qaf QJ QN Qau QG.
Import HostMemory.
Import Qau Qa7 QZ QaP QaN QY QJ Qab Qa4 Qkg QQ Qac Qak Qw9 QiG QzE Qaf.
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
Import QZ QaN QQ QbO Qbt Qac QJ Qa4 QN QG Qak Q1Q Qh6 Qtm QVF QDb QPq Qns Qqx Qmi QrH Qrv QzZ Qsf Qah QuX Qm9 QI2 QXZ QMq Qb2 Qcri QIC QVG Qcrg QDa Qd1 QOk QPr Qcrt Qcrs QOJ QSE Qcsn Qcsh Que QFD QzS QbV QaJ QY QkH.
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
Import SourceSemantics Parameters.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QZ QaN Qb2 Qcb QcU Qak Qa4 Qbt QJ Qab Qkg QzE QBQ Q9y QEe QVT QvO Q7T Qrv Qah Qac QcvD QcvE QAv QIC QOJ QUE Qh6 Qtm QVG QDa Q81 Qd2b QHI Qd2c QFD QET QPr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdr QqC QJ QaJ Qai Qab QQ QG QN QT Qaf Qac QkZ Que Qw9 Qb2 QZ Qcb QiG Qkg Qa7 Qau QaT Q1R QA1 Q2u.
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
Import Qaf Qah QeN QJ SiteTracker QU QG QQ QN QT QY Qai.
Import QZ QbX Qak Qac Qc4 Qgv QaN Qab QWS QaP.
Import QYu Qkg ProtectedGlobal Qbt Qcb.
Import HostMemory.
Import Q1o Q2I Qau QA1 QDa Q2t.
Import Qat QHn QbO Qbs Q1w QTd QnN Q4n Qa4 ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3b QcF QjA Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Import Q4A Q4G QD1 QVt Qdu QHI.
Import panLang.
Import alignment.
Import Q46 Qd1.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import QbV Q22 Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QYH.
Import alist.
Import panLang.
Import Qzh QvO Qzg Qd3J.
Import Qd3Y QPS QXm Qd3Z QBQ Que QYH Qd3K Qh6 QOJ QSE QbV Qtm Qrv Qcb Qac QQ.
Import QfA Qeg QaN Qc4 Qbt Qd1 ProtectedGlobal QaX Qa4 QgU Qb2 Qfq Qbb Qm9 Qmi QJw QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8 QQE.
Import Qai.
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
Import QG QQ QY.
Import SourceSemantics.
Import Qac Qah.
Import lemmas.
Import QZ.
Import alignment.
Import extra.
Import option.
Import Qcb Qat QtL.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKQ.
Import QYx QY3.
Import QZk.
Import QPI QZu QZJ QbX Qak Qac QaJ Qdr Qab QaP QT QU Qcb QQ Qaf QJ QN QEx Qau Qiq QZ Qat QG QY Qa7 Qai QaT QqC.
Import HostMemory.
Import QtL QPI QXl Qns QZD QU1 QQE QE3 QWL Q1r Q1N QzZ Qa7 QqC QQ1 QcqF QG QJ QN QT QU QQ Qac QY Qah Qaf Qai QaJ Qak QbX Qcb QZ QiG.
Import QPS Qcb Qrv Q0r Qcq8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdr QqC QJ QaJ Qai Qab QQ QG QN QT Qaf Qac QkZ Que Qw9 Qb2 QZ Qcb QiG Qkg Qa7 Qau QaT Q1R QA1 Q2u.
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
Import Qaf Qah QeN QJ SiteTracker QU QG QQ QN QT QY Qai.
Import QZ QbX Qak Qac Qc4 Qgv QaN Qab QWS QaP.
Import QYu Qkg ProtectedGlobal Qbt Qcb.
Import HostMemory.
Import Q1o Q2I Qau QA1 QDa Q2t.
Import Qat QHn QbO Qbs Q1w QTd QnN Q4n Qa4 ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3b QcF QjA Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Import Q4A Q4G QD1 QVt Qdu QHI.
Import panLang.
Import alignment.
Import Q46 Qd1.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import QbV Q22 Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QYH.
Import alist.
Import panLang.
Import Qd3F Q4H Q8B Qd2m Que QvO Qzg Qzh QkH Qd3b Qd3a Qd2d Q81 Qd3c QBQ QET Qh6 Qtm QFD QcU.
Import Qd2d Qd3d Qd67 Qd68 Q81.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdr QqC QJ QaJ Qai Qab QQ QG QN QT Qaf Qac QkZ Que Qw9 Qb2 QZ Qcb QiG Qkg Qa7 Qau QaT Q1R QA1 Q2u.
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
Import Qaf Qah QeN QJ SiteTracker QU QG QQ QN QT QY Qai.
Import QZ QbX Qak Qac Qc4 Qgv QaN Qab QWS QaP.
Import QYu Qkg ProtectedGlobal Qbt Qcb.
Import HostMemory.
Import Q1o Q2I Qau QA1 QDa Q2t.
Import Qat QHn QbO Qbs Q1w QTd QnN Q4n Qa4 ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3b QcF QjA Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Import Q4A Q4G QD1 QVt Qdu QHI.
Import panLang.
Import alignment.
Import Q46 Qd1.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import QbV Q22 Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QYH.
Import alist.
Import panLang.
Import Qzh QvO Qzg Qd3J.
Import Qd3Y QPS QXm Qd3Z QBQ Que QYH Qd3K Qh6 QOJ QSE QbV Qtm Qrv Qcb Qac QQ.
Import QfA Qeg QaN Qc4 Qbt Qd1 ProtectedGlobal QaX Qa4 QgU Qb2 Qfq Qbb Qm9 Qmi QJw QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8 QQE.
Import Qai.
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
Import QG QQ QY.
Import SourceSemantics.
Import Qac Qah.
Import lemmas.
Import QZ.
Import alignment.
Import extra.
Import option.
Import Qcb Qat QtL.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKQ.
Import QYx QY3.
Import QZk.
Import QPI QZu QZJ QbX Qak Qac QaJ Qdr Qab QaP QT QU Qcb QQ Qaf QJ QN QEx Qau Qiq QZ Qat QG QY Qa7 Qai QaT QqC.
Import HostMemory.
Import QtL QPI QXl Qns QZD QU1 QQE QE3 QWL Q1r Q1N QzZ Qa7 QqC QQ1 QcqF QG QJ QN QT QU QQ Qac QY Qah Qaf Qai QaJ Qak QbX Qcb QZ QiG.
Import QPS Qcb Qrv Q0r Qcq8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdr QqC QJ QaJ Qai Qab QQ QG QN QT Qaf Qac QkZ Que Qw9 Qb2 QZ Qcb QiG Qkg Qa7 Qau QaT Q1R QA1 Q2u.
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
Import Qaf Qah QeN QJ SiteTracker QU QG QQ QN QT QY Qai.
Import QZ QbX Qak Qac Qc4 Qgv QaN Qab QWS QaP.
Import QYu Qkg ProtectedGlobal Qbt Qcb.
Import HostMemory.
Import Q1o Q2I Qau QA1 QDa Q2t.
Import Qat QHn QbO Qbs Q1w QTd QnN Q4n Qa4 ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3b QcF QjA Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Import Q4A Q4G QD1 QVt Qdu QHI.
Import panLang.
Import alignment.
Import Q46 Qd1.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import QbV Q22 Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QYH.
Import alist.
Import panLang.
Import Qd3F Q4H Q8B Qd2m Que QvO Qzg Qzh QkH Qd3b Qd3a Qd2d Q81 Qd3c QBQ QET Qh6 Qtm QFD QcU Qcra Qau.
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
Import QZ QT Qah QQ QbO Qac Qai Qaf QJ QY QN QG Qa4 Qkg QcmM QcmK QaT Qat Qau Qha QnN QccS Qab QZQ.
Import Q8e Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Qcqf QU.
Import Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qcr0 Q9S Qcr2 Qcrb Q6W QcmS QaN.
Import Q6W Qcrc Qcrd QvH Qab Qd2f Qd2g Qd2h QvO Qzg Qzh Que QTR QcF QN Q4U QFD QHI QVT Qd2m QET Qd2n Q7A Qd3E Qau QPr Qcso Q6d Qcs7 QaT Qcs3 Qcs6 Qkg Qa4 Qcb QaJ Qcmt Qciu Qcms Qcmu Qns Qmi Qak Qac QDb QTu Q9G QQ QOk QuX QcnT QcnU QMq Qsf Qtf QXg QLt QZ.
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
Import Qat QfA QT QU Qai QJ Qab Qqx QrH QQy QA8 QRy QBi QN Qau QG QAj QIH QJd QaX.
Import extra.
Import QXE Qm9 QkZ QWD QVE QXq Qa7 QL9 Qdr QE3 QVS QUD QXX QaT QYk QPq Qtm Qh6 QrH Qaf QY QS1 Q4U Qtf Qsf Q1U Qcon Qab QET QI2 QFD Qcso QUE QDb Qcs8 Q6d Qcs3 Qcs6.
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
Import QZ QT QU Qcb QqC QQ Qai Qaf QJ QN Qau QG.
Import HostMemory.
Import Qau Qa7 QZ QaP QaN QY QJ Qab Qa4 Qkg QQ Qac Qak Qw9 QiG QzE Qaf.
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
Import QZ QaN QQ QbO Qbt Qac QJ Qa4 QN QG Qak Q1Q Qh6 Qtm QVF QDb QPq Qns Qqx Qmi QrH Qrv QzZ Qsf Qah QuX Qm9 QI2 QXZ QMq Qb2 Qcri QIC QVG Qcrg QDa Qd1 QOk QPr Qcrt Qcrs QOJ QSE Qcsn Qcsh Que QFD QzS QbV QaJ QY QkH.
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
Import SourceSemantics Parameters.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QZ QaN Qb2 Qcb QcU Qak Qa4 Qbt QJ Qab Qkg QzE Q9y QEe QVT Q7T Qrv Qah Qac QcvD QcvE QAv QIC QOJ QUE Qh6 Qtm QVG QDa Qd2c QPr Qd3F Qd3E Q7A Qd2b Q4H Q8B Qd3I QHI QBQ Que QvO Qzg Qzh Qd2n QET QFD QkH QCf Qd3m Qd3l Qd69 Qd3a Qd3d Qd2d Q81 Qd9E Qd9F Qux Qi6 Qd1.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qd9C.
  Import Qd9G Qd9E Qd9D QdzZ Qdza.
  Theorem YlrI input ctxt s0 k lower b en(site mid cut u:S)ls packet bo arr pl rows n0 bs c raw stable rcs:let caller:=set_var(strlit "out")(ValWord packet)(set_locals(locals site)mid)in YjpZ ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YbO start(lower+1) ->Ymx start(lower+1+1) ->Yfx start(lower+1+1) ->Yg8 start(lower+1+1) ->setter_tables_from start(lower+1) ->YhY start lower ->Yib start(lower+1) ->ordinary_range_roots start(lower+1+1) ->ordinary_range_debits start(lower+1+1) ->cache_clear_returns start(lower+1+1+1) ->Yjow start(lower+1+1+1+1+1) ->YkX start bo pl bs c ->reached QG.entry_call start YaO b ->Qcb.YbR b bo arr pl rows n0 bs c ->Yj b bo 40=Word raw ->Yj b bo 72=Word stable ->Yj b bo 32=Word rcs ->reached QG.entry_call start Yag en ->count_state start en bo arr pl rows n0 bs c ->loop_state start bo arr pl rows n0 bs c raw stable rcs en ->reached Yag en YcO site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe ls One ->evaluate(Ybe,set_locals ls(dec_clock site))=(Some(panSem.Return(ValWord packet)),mid) ->reached Yag en Yd0 caller ->evaluate(Yb3,caller)=(None,cut) ->lower+1<=clock cut ->Yl cut=Yl u ->exists msg fence first,Ya(set_locals ls(dec_clock site))(strlit "msg")msg/\ YlrE packet msg fence first start en caller u bs pl rows n0 bo arr.
Proof.
intros caller Created D start U P Seeds Systems Txs Rest Setters Auth Sites Roots Debits Clears Results Places Rb Cat Raw0 Stb0 Rcs0 Ren State Ls Hit Enter Body Visit Run Tcut Frame.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Ycn _ _ _ U P)as(U1&P1).
assert(Seeds1:YbO start(lower+1+1))by(intros high H;exact(Seeds high ltac:(lia))).
pose proof(YjpT start(lower+1+1)(lower+1+1+1)ltac:(lia)Rest)as Rest1.
pose proof(Y5x start(lower+1+1)(lower+1+1+1)ltac:(lia)Txs)as Txs1.
assert(Systems1:Ymx start(lower+1+1+1)).
{ intros bo9 arr9 pl9 rows9 n9 bs9 cell9 sys9 fin9 rv9 A9 B9 C9 T9;assert(T8:lower+1+1<=clock fin9)by lia;intros Q9;destruct(Systems bo9 arr9 pl9 rows9 n9 bs9 cell9 sys9 fin9 rv9 A9 B9 C9 T8 Q9)as(E9&R9);split;[|exact R9].
intros s9 t9 ch9 G1 G2 G3 G4;assert(G5:lower+1+1<=clock t9)by lia;exact(E9 s9 t9 ch9 G1 G2 G3 G5). }
pose proof(YmU start lower(lower+1)ltac:(lia)Auth)as Auth1.
pose proof(Y4A start(lower+1)(lower+1+1)ltac:(lia)Sites)as Sites1.
assert(Roots1:ordinary_range_roots start(lower+1+1+1))by(intros head R T;exact(Roots head R ltac:(lia))).
assert(Debits1:ordinary_range_debits start(lower+1+1+1))by(intros head x y R Px Lx Ex Ly Ty;exact(Debits head x y R Px Lx Ex Ly ltac:(lia))).
pose proof(evaluate_clock _ _ _ _ Body)as Tb;change(clock(set_locals ls(dec_clock site)))with(clock site-1)in Tb.
pose proof(Yay _ _ _ _ Hit)as Ts.
pose proof(sure_calls_tick _ _ _ Run)as Ticks.
assert(Num:sure_calls Yb3=12)by(vm_compute;reflexivity);rewrite Num in Ticks.
change(clock caller)with(clock mid)in Ticks.
pose proof(path_mapped _ _ _ _ M Ren)as Men.
assert(Msg:reached QG.entry_call start Ybe(set_locals ls(dec_clock site)))by(eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Ren Hit)|eapply bound_run;exact Enter]).
destruct(YyV _ _ _(YJ _ _(proj1 M)_ _ Msg)Body)as(out&Out&Top&_).
injection Out as<-.
destruct(YMh input ctxt s0 k b bo arr pl rows n0 bs c(lower+1)en D U P Rb Cat Ren ltac:(lia))as(Seed&_&_).
pose proof(reached_trans _ _ _ _ _ _ Ren Visit)as Cont.
destruct(YlrH input ctxt s0 k(lower+1)b en site mid ls packet bo arr pl rows n0 bs c raw stable rcs D U1 P1 Seeds1 Systems1 Txs1 Rest1(Yiv _ _ Setters)Auth1 Sites1 Roots1 Debits1 Clears Results Places Rb Cat Raw0 Stb0 Rcs0 Ren State Ls Hit Enter Body ltac:(lia)Cont Visit)as(tx&log&buf&dir&floor&msg&fence&first&stop&j&rd&sd&rc&sc0&MsgAt&Inputs).
{ intros msg ptr tx MsgW Region Cell[->|Low]Hen.
- exact(Created input ctxt s0 k(lower+1)b en bo arr pl rows n0 bs c tx site mid ls msg packet D U1 P1 Seeds1 Systems Txs Rest(Yiv _ _ Setters)Auth1 Sites1 Roots Debits Places Rb Cat Ren State Hen Hit Enter MsgW Cell Top Body ltac:(lia)).
- exact(YjpD input ctxt s0 k(lower+1)b en site mid ls msg ptr packet bo arr pl rows n0 bs c rcs tx D U1 P1 Seeds1 Systems Txs Rest(Yiv _ _ Setters)Auth1 Sites1 Roots Debits Places Rb Cat Seed Rcs0 Ren State Hen Hit Enter MsgW Region Cell Low Top Body ltac:(lia)). }
destruct(Yx7 input ctxt s0 k(lower+1)en bo arr pl rows n0 bs c D U P Places Ren ltac:(lia)State)as((Low&_) &_).
exists msg,fence,first;split;[exact MsgAt|].
exact(YlrG input ctxt s0 k(lower+1)en _ cut u bo arr pl rows n0 bs c c raw stable packet tx log buf dir floor msg fence first stop rcs j rd sd rc sc0 D Ren Visit U P Run Tcut Frame State(proj1 Ls)Inputs).
Qed.
End Qdzb.
Module Qdzc.
Import QVr QWz Qhl.
Import Q33.
Import Q18 Qat.
Import QSA QXk Qfx QbV QcK QUT Qak QEl QJ QTC QF2 Qwg QQt QcU QV8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU QaI Qfx Qyl Qai QJ Qab QOH QcF QjA QbV Qfp QN QG Qbs Qux Qi6 QQO QQn QxR.
Import HostMemory.
Import QXW QZ0 QXz Qao.
Import alignment.
Import QcvS Q19 QLp Q3m QVZ Q2T QxH QcvX QclV Qclp Q0w Qcvy Qclq Qcvz QcvT Qfg.
Import Qcw2 Qcw3 Qj1 QcPo Qgw QJq QQ8 Qa3.
Import Qau QX6 Qcwd Qcwe QSh Qcw0 QaX Qa4 QYQ Qm9.
Import QkH Qcm7 Qcx5 QcyF QczA Qd1K Qd6B QxR Qb2 Qrq Qbt Qd6C Qd7A Qd7D QcxB Ql6 Qd7E Qcms Qd7y Qd7z Qd8B Qtm Qh6 Qd7F.
Import Qcan QcbB QcbC Qjg QsD QpI Qsc Qpz FrameIterationWork Qa5 QaR QrV Qo2 QlO Qoi QiH QjP QhE Qjw Qpg Qsg QqO Qrc Qqv Qr5 Qpe Qh0 Qbr QoM Qpn QpN QsI Qcd7 QrX QrO QrM QrN QcdD QcdB QceX QcgB Qpp Qkh QhK QbO Qdu Qoj Qjd Qjt SiteTracker QwG Qxp QUQ QPW QjS Qng Qob Q1p QZE Qxe QFK Qa6 QbE7 QbB3 QbB0 QAA Qo0 QbB2 Q9b QnL QbQi QZB Q8q QbBW QbBX QbBZ Q92 Qj6 QaP SiteEm QbQd QbQe QbQf QbQg QbQh Qo6 QoS QbF Qgi QDw Qwf QtQ Qj5 QPa Qer QAD Q5S Qg1 Qmo Q8S QdP Qp5 QlW QjF QfC Qr6 QEN Qsu Qcw QP5 Qzs QnV QaN ProtectedGlobal Qa7 QK1 QIs QCE QuM Qjf QbX Qe7 QSX Qvv QyQ Qke QiY Qbb Qf1 Qva QBE Qy8 QBf QBF QCt QbJ QrT MessageFields QGW QIH QJd QuP QbY Qet QRx QUR QAk BBPc BBJump BBSwap QgA QV5 BBCopy Qgq Qaqp QiV QTG Qof QPh Q4O QD2 Qnr Q8C QPR QE7 QeN Q2S Q9c Qbiu Qzw QbsK QbOW Qbgd QbsZ QRs QbRT Qsd QoW QfJ Qji QW0 QT1 Q50 Qxk QUp Qhi Qeg Qj0 QBb QaT QTO QqB Qha QbsM Qbge QbRh QcWq Qbsa QbsN QcWr Qbgf QcQk Qt4 QcQb Q8M QpX QRT Q2i QQ3 QyY Qb5f Q9O Q9u Qb5g Qb5h QCz Qul PlacedSites RunInvCont QiQ Qro HandlerFam3 CoreSites2 Qn5 CoreSites3 QuG QqW Qws QoA Qkc Qc4 QKw QIc QKG QKo QDB QDv QGM QCH Qkq LowCells QJn QJ9 QLd Qfq QKk QEz Qdr QDu QK5 QgU QK6 Qp8 QKu QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr QBm QNk Qkz QNE QNZ QM6 QNF QN6 Qw4 Qe3 QhS Qms Qh8 Qom LinRel LinDom QEg QIe QEL QJg QKl QDC RmdEffect ShaEffect QOC QIm QOf QHq Qiq QCA QCy QLG FirstDirectRows QDr QvH Qm6 Qww QRp QSz QbR1 Q73 QbRb QO2 QPC QUU Qada QaMh QAm QbLX QcZO QAZ Qht QqA QkI QmF Qkn Qcb QSD QiG Qco0 Qco1 QtF Qco3 Qco4 QBo QqM Qtg Qs9 Q0K QcSL Q0v Qcef Qceg Q7t Q8b Qtf QN3 QcfU QcfT QcfS QcfK QuX QcXu QcfX QcfW QcfR QtA QcfP Qtz QcfO Qty QcfN Qtl QcTT QBi QA8 Qqx Qccv Qccs Qcct Qccu Qccx Qcfc QcWl QcX2 Qcfk Qcfj Qcfs Qcg0 Qcg7 QJw QcY9 Qpr QcYm Q75 Qns Qmi QcZK QrH QcTv Qtt Qtd Qth Qcok Qckj QcgA Qcol QcX7 Qcon Qcoq Qd76 Qclg Qd77 Q4U Qsf Q3w Q29 Q1U Q6v Q2P Qc9O Q2Q QAj QS1 Q3J QZa Q9x QL9 QZA QTu Qcie Qcif Qcio Qcir Qcoo Qceb QcjV Qcd8 QcUa QcUe QcS5 QcVU Q6n Qqe QdU QcVW QcR2 QfL QcSB QcVp QcW1 QcW8 Qkf QcfV Qd7G Qcwb Qcx8 Qcx9 QkZ Qd1G Qcl0 Qclj Qckz QcTx Qcly QcTw QuC Qd7H Qd7m Qd1J QcdG Qd6A Qd7s Qd7v.
Import Qd7w Qd7x Qd8C Qd8D Qd8u Qd8H Qd8v QVr QWz Qhl.
Import Q33.
Import Q18 Qat.
Import QSA QXk Qfx QbV QcK QUT Qak QEl QJ QTC QF2 Qwg QQt QcU QV8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU QaI Qfx Qyl Qai QJ Qab QOH QcF QjA QbV Qfp QN QG Qbs Qux Qi6 QQO QQn QxR.
Import HostMemory.
Import QXW QZ0 QXz Qao.
Import alignment.
Import QcvS Q19 QQt Qwg QLp Q3m QVZ Q2T QxH QcvX QclV Qclp Q0w Qcvy Qclq Qcvz QcvT Qfg.
Import Qcw2 Qcw3 Qj1 QcPo Qgw QJq QQ8 Qa3.
Import Qau QX6 Qcwd Qcwe QSh Qcw0 QaX Qa4 QYQ Qm9.
Import QkH Qcm7 Qcx5 QcyF QczA Qd1K Qd6B QxR Qb2 Qrq Qbt Qd6C Qd7A Qd7D QcxB Ql6 Qd7E Qcms Qd7y Qd7z Qd8B Qtm Qh6 Qd7F.
Import Qcan QcbB QcbC Qjg QsD QpI Qsc Qpz FrameIterationWork Qa5 QaR QrV Qo2 QlO Qoi QiH QjP QhE Qjw Qpg Qsg QqO Qrc Qqv Qr5 Qpe Qh0 Qbr QoM Qpn QpN QsI Qcd7 QrX QrO QrM QrN QcdD QcdB QceX QcgB Qpp Qkh QhK QbO Qdu Qoj Qjd Qjt SiteTracker QwG Qxp QUQ QPW QjS Qng Qob Q1p QZE Qxe QFK Qa6 QbE7 QbB3 QbB0 QAA Qo0 QbB2 Q9b QnL QbQi QZB Q8q QbBW QbBX QbBZ Q92 Qj6 QaP SiteEm QbQd QbQe QbQf QbQg QbQh Qo6 QoS QbF Qgi QDw Qwf QtQ Qj5 QPa Qer QAD Q5S Qg1 Qmo Q8S QdP Qp5 QlW QjF QfC Qr6 QEN Qsu Qcw QP5 Qzs QnV QaN ProtectedGlobal Qa7 QK1 QIs QCE QuM Qjf QbX Qe7 QSX Qvv QyQ Qke QiY Qbb Qf1 Qva QBE Qy8 QBf QBF QCt QbJ QrT MessageFields QGW QIH QJd QuP QbY Qet QRx QUR QAk BBPc BBJump BBSwap QgA QV5 BBCopy Qgq Qaqp QiV QTG Qof QPh Q4O QD2 Qnr Q8C QPR QE7 QeN Q2S Q9c Qbiu Qzw QbsK QbOW Qbgd QbsZ QRs QbRT Qsd QoW QfJ Qji QW0 QT1 Q50 Qxk QUp Qhi Qeg Qj0 QBb QaT QTO QqB Qha QbsM Qbge QbRh QcWq Qbsa QbsN QcWr Qbgf QcQk Qt4 QcQb Q8M QpX QRT Q2i QQ3 QyY Qb5f Q9O Q9u Qb5g Qb5h QCz Qul PlacedSites RunInvCont QiQ Qro HandlerFam3 CoreSites2 Qn5 CoreSites3 QuG QqW Qws QoA Qkc Qc4 QKw QIc QKG QKo QDB QDv QGM QCH Qkq LowCells QJn QJ9 QLd Qfq QKk QEz Qdr QDu QK5 QgU QK6 Qp8 QKu QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr QBm QNk Qkz QNE QNZ QM6 QNF QN6 Qw4 Qe3 QhS Qms Qh8 Qom LinRel LinDom QEg QIe QEL QJg QKl QDC RmdEffect ShaEffect QOC QIm QOf QHq Qiq QCA QCy QLG FirstDirectRows QDr QvH Qm6 Qww QRp QSz QbR1 Q73 QbRb QO2 QPC QUU Qada QaMh QAm QbLX QcZO QAZ Qht QqA QkI QmF Qkn Qcb QSD QiG Qco0 Qco1 QtF Qco3 Qco4 QBo QqM Qtg Qs9 Q0K QcSL Q0v Qcef Qceg Q7t Q8b Qtf QN3 QcfU QcfT QcfS QcfK QuX QcXu QcfX QcfW QcfR QtA QcfP Qtz QcfO Qty QcfN Qtl QcTT QBi QA8 Qqx Qccv Qccs Qcct Qccu Qccx Qcfc QcWl QcX2 Qcfk Qcfj Qcfs Qcg0 Qcg7 QJw QcY9 Qpr QcYm Q75 Qns Qmi QcZK QrH QcTv Qtt Qtd Qth Qcok Qckj QcgA Qcol QcX7 Qcon Qcoq Qd76 Qclg Qd77 Q4U Qsf Q3w Q29 Q1U Q6v Q2P Qc9O Q2Q QAj QS1 Q3J QZa Q9x QL9 QZA QTu Qcie Qcif Qcio Qcir Qcoo Qceb QcjV Qcd8 QcUa QcUe QcS5 QcVU Q6n Qqe QdU QcVW QcR2 QfL QcSB QcVp QcW1 QcW8 Qkf QcfV Qd7G Qcwb Qcx8 Qcx9 QkZ Qd1G Qcl0 Qclj Qckz QcTx Qcly QcTw QuC Qd7H Qd7m Qd1J QcdG Qd6A Qd7s Qd7v.
Import Qd7w Qd7x Qd8C Qd8D Qd8u Qd8H.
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
Import words alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import finite_map alist.
Import HostMemory.
Import Qc4 QVQ QaR QaX Q5u QbX QHG QUp Qhl Qj0 QBb QaI Qao Qfp Qcb QqC Qa7 Qw9 QiG QzE Q1Q Qh6 QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QuX Qm9 QXZ QMq Qb2 QrH QOk QPq QI2 QIC Qd0e Qars QaP QhS Qeg Qms Qhi Qgq Qaec Qof QgU Qdu Qbt Qak QbBM QahO ProtectedGlobal Qcrw QZ QT QbO Qai QJ QN QG Qa4 Qkg QcmM QcmK QaT Qat Qha QccS Qab QZQ Q8e Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Qcqf QU Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qcr0 Q9S Q6W QcmS QaN Qcrc Q6e Qcrd Q6d Qd0f.
Import QkJ Qq4 QjA QbV QSh QvO QBQ Que QEe QR1 QVT QHI Qd8w Qd0g QzS QPr Qcso Qd8z Qd94 Qd95 Qd93 Qd2d Qcsv Qtm Qcra Qau.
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
Import QZ QT QbO Qai QJ QN QG Qa4 Qkg QcmM QcmK QaT Qat Qau Qha QccS Qab QZQ.
Import Q8e Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Qcqf QU.
Import Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qcr0 Q9S Qcr2 Qcrb Q6W QcmS QaN.
Import Q6W Qcrc Qcrd QvH Qab Qd2f Qd2g Qd2h QvO Qzg Qzh Que QTR QcF QN Q4U QFD QHI QVT Qd2m QET Qd2n Q7A Qd3E Qau QPr Qcso Q6d Qcs7 QaT Qcs3 Qcs6 Qkg Qa4 Qcb Qcmt Qciu Qcms Qcmu Qns Qmi Qak QDb QTu Q9G QOk QuX QcnT QcnU QMq Qsf Qtf QXg QLt QZ.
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
Import Qat QfA QT QU Qai QJ Qab Qqx QrH QQy QA8 QRy QBi QN Qau QG QAj QIH QJd QaX.
Import extra.
Import QXE Qm9 QkZ QWD QVE QXq Qa7 QL9 Qdr QE3 QVS QUD QXX QaT QYk QPq Qtm Qh6 QrH QS1 Q4U Qtf Qsf Q1U Qcon Qab QET QI2 QFD Qcso QUE QDb Qcs8 Q6d Qcs3 Qcs6.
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
Import QZ QT QU Qcb QqC Qai QJ QN Qau QG.
Import HostMemory.
Import Qau Qa7 QZ QaP QaN QJ Qab Qa4 Qkg Qak Qw9 QiG QzE.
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
Import QZ QaN QbO Qbt QJ Qa4 QN QG Qak Q1Q Qh6 Qtm QVF QDb QPq Qns Qqx Qmi QrH Qrv QzZ Qsf QuX Qm9 QI2 QXZ QMq Qb2 Qcri QIC QVG Qcrg QDa QOk QPr Qcrt Qcrs QSE Qcsn Qcsh Que QFD QzS QbV QkH.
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
Import SourceSemantics Parameters.
Import panLang.
Import panSem panProps.
Import QG QN Qai QZ QaN Qb2 Qcb QcU Qak Qa4 Qbt QJ Qab Qkg QzE Q9y QEe QVT Q7T Qrv QcvD QcvE QAv QIC QUE Qh6 Qtm QVG QDa Qd2c QPr Qd2d Qd3E Q7A Qd2b Q81 Qd3I QHI Que QvO Qzg Qzh Qd2n QET QFD Q4H Q8B QBQ Qd3F Qd3a Qd96 Qd97 Qd98 Qd99 Qd9A Qd8v Qd9B QcXw Qcmu Qcms Qd9D QtL.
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
Import QZ Qai QJ QN QG Qak.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QzE Qdr QqC QJ Qai Qab QG QN QT QkZ Que Qw9 QZ Qcb QiG Qkg Qa7 Qau QaT Q1R QA1 Q2u.
Import lemmas.
Import SourceSemantics Parameters.
Import QeN QJ SiteTracker QU QG QN QT Qai.
Import QZ QbX Qak Qc4 Qgv QaN Qab QWS QaP.
Import QYu Qkg ProtectedGlobal Qbt Qcb.
Import HostMemory.
Import Q1o Q2I Qau QA1 QDa Q2t.
Import Qat QHn QbO Qbs Q1w QTd Q4n Qa4 ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3b QcF QjA Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import Q4A Q4G QD1 QVt Qdu QHI Q46 Q5s Q4x QbV Q22 Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq Qb2 QEe QYH QBQ QcsZ Qa4 QLp.
Import alist.
Import words alignment.
Import Qdr Qai QG QN QJ QaT Qau Qat QZ Qab QU QaP QT.
Import QaN ProtectedGlobal Qak QD1.
Import QHG QiG QbX Qcb QbV.
Import extra.
Import SiteTracker QbJ.
Import Qp8 QU QZ Qab QiG QaN Qa4 Qbt Qat QG QN QT QJ.
Import QHG Qak Qcb Qai QcEs QbX QbV Qcsa Que QBQ Qcsc QzE QEe QVT Qcsv QR1 QvO QYm.
Import FunctionalExtensionality PropExtensionality.
Import Q7T Qcsu Qcsw Q9y Qcsx QEe Qcsv QBQ QcvD QctC Qd61 Q8s Qzh QTR.
Import Qmi Qns Qd67 Qd68 Qfg Qrq Qrv Qux Qi6.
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
Import QZ Qai QJ QN QG Qak.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QzE Qdr QqC QJ Qai Qab QG QN QT QkZ Que Qw9 QZ Qcb QiG Qkg Qa7 Qau QaT Q1R QA1 Q2u.
Import lemmas.
Import SourceSemantics Parameters.
Import QeN QJ SiteTracker QU QG QN QT Qai.
Import QZ QbX Qak Qc4 Qgv QaN Qab QWS QaP.
Import QYu Qkg ProtectedGlobal Qbt Qcb.
Import HostMemory.
Import Q1o Q2I Qau QA1 QDa Q2t.
Import Qat QHn QbO Qbs Q1w QTd Q4n Qa4 ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3b QcF QjA Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import Q4A Q4G QD1 QVt Qdu QHI Q46 Q5s Q4x QbV Q22 Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq Qb2 QEe QYH QBQ QcsZ Qa4 QLp.
Import alist.
Import words alignment.
Import Qdr Qai QG QN QJ QaT Qau Qat QZ Qab QU QaP QT.
Import QaN ProtectedGlobal Qak QD1.
Import QHG QiG QbX Qcb QbV.
Import extra.
Import SiteTracker QbJ.
Import Qp8 QU QZ Qab QiG QaN Qa4 Qbt Qat QG QN QT QJ.
Import QHG Qak Qcb Qai QcEs QbX QbV Qcsa Que QBQ Qcsc QzE QEe QVT Qcsv QR1 QvO QYm.
Import FunctionalExtensionality PropExtensionality.
Import Q7T Qcsu Qcsw Q9y Qcsx QEe Qcsv QBQ QcvD QctC Qd61 Q8s Qzh QTR.
Import Qmi Qns Qd67 Qrv.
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
Import QZ Qai QJ QN QG Qak.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QzE Qdr QqC QJ Qai Qab QG QN QT QkZ Que Qw9 QZ Qcb QiG Qkg Qa7 Qau QaT Q1R QA1 Q2u.
Import lemmas.
Import SourceSemantics Parameters.
Import QeN QJ SiteTracker QU QG QN QT Qai.
Import QZ QbX Qak Qc4 Qgv QaN Qab QWS QaP.
Import QYu Qkg ProtectedGlobal Qbt Qcb.
Import HostMemory.
Import Q1o Q2I Qau QA1 QDa Q2t.
Import Qat QHn QbO Qbs Q1w QTd Q4n Qa4 ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3b QcF QjA Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import Q4A Q4G QD1 QVt Qdu QHI Q46 Q5s Q4x QbV Q22 Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq Qb2 QEe QYH QBQ QcsZ Qa4 QLp.
Import alist.
Import words alignment.
Import Qdr Qai QG QN QJ QaT Qau Qat QZ Qab QU QaP QT.
Import QaN ProtectedGlobal Qak QD1.
Import QHG QiG QbX Qcb QbV.
Import extra.
Import SiteTracker QbJ.
Import Qp8 QU QZ Qab QiG QaN Qa4 Qbt Qat QG QN QT QJ.
Import QHG Qak Qcb Qai QcEs QbX QbV Qcsa Que QBQ Qcsc QzE QEe QVT Qcsv QR1 QvO QYm.
Import FunctionalExtensionality PropExtensionality.
Import Q7T Qcsu Qcsw Q9y Qcsx QEe Qcsv QBQ QcvD QctC Qd61 Q8s Qzh QTR.
Import Qmi Qns.
Import Qd61 Q8s Qfg Qrq Qux Qi6 Qau QPr Qcso Q6d Qcs7 QaT Qcs3 Qcs6 Qkg Qa4 Qcb Qcmt Qciu Qcms Qcmu Qns Qmi Qak QDb QTu Q9G QOk QuX QcnT QcnU QMq Qsf Qtf QXg QLt QZ.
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
Import Qat QfA QT QU Qai QJ Qab Qqx QrH QQy QA8 QRy QBi QN Qau QG QAj QIH QJd QaX.
Import extra.
Import QXE Qm9 QkZ QWD QVE QXq Qa7 QL9 Qdr QE3 QVS QUD QXX QaT QYk QPq Qtm Qh6 QrH QS1 Q4U Qtf Qsf Q1U Qcon Qab QET QI2 QFD Qcso QUE QDb Qcs8 Q6d Qcs3 Qcs6.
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
Import QZ QT QU Qcb QqC Qai QJ QN Qau QG.
Import HostMemory.
Import Qau Qa7 QZ QaP QaN QJ Qab Qa4 Qkg Qak Qw9 QiG QzE.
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
Import QZ QaN QbO Qbt QJ Qa4 QN QG Qak Q1Q Qh6 Qtm QVF QDb QPq Qns Qqx Qmi QrH Qrv QzZ Qsf QuX Qm9 QI2 QXZ QMq Qb2 Qcri QIC QVG Qcrg QDa QOk QPr Qcrt Qcrs QSE Qcsn Qcsh Que QFD QzS QbV QkH.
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
Import SourceSemantics Parameters.
Import panLang.
Import panSem panProps.
Import QG QN Qai QZ QaN Qb2 Qcb QcU Qak Qa4 Qbt QJ Qab Qkg QzE QBQ Q9y QEe QVT QvO Q7T Qrv QcvD QcvE QAv QIC QUE Qh6 Qtm QVG QDa Q81 Qd2b QHI Qd2c QFD QET QPr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdr QqC QJ Qai Qab QG QN QT QkZ Que Qw9 Qb2 QZ Qcb QiG Qkg Qa7 Qau QaT Q1R QA1 Q2u.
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
Import QeN QJ SiteTracker QU QG QN QT Qai.
Import QZ QbX Qak Qc4 Qgv QaN Qab QWS QaP.
Import QYu Qkg ProtectedGlobal Qbt Qcb.
Import HostMemory.
Import Q1o Q2I Qau QA1 QDa Q2t.
Import Qat QHn QbO Qbs Q1w QTd Q4n Qa4 ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3b QcF QjA Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Import Q4A Q4G QD1 QVt Qdu QHI.
Import panLang.
Import alignment.
Import Q46.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import QbV Q22 Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QYH.
Import alist.
Import panLang.
Import Qzh QvO Qzg Qd3J.
Import Qd3Y QUF QPS QXm Qd3Z QBQ Que QYH Qd3K Qh6 QSE QbV Qtm Qrv Qcb.
Import QfA Qeg QaN Qc4 Qbt ProtectedGlobal QaX Qa4 QgU Qb2 Qfq Qbb Qm9 Qmi QJw QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8 QQE.
Import Qai.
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
Import QG.
Import SourceSemantics.
Import lemmas.
Import QZ.
Import alignment.
Import extra.
Import option.
Import Qcb Qat QtL.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKQ.
Import QYx QY3.
Import QZk.
Import QPI QZu QZJ QbX Qak Qdr Qab QaP QT QU Qcb QJ QN QEx Qau Qiq QZ Qat QG Qa7 Qai QaT QqC.
Import HostMemory.
Import QtL QPI QXl Qns QZD QU1 QQE QE3 QWL Q1r Q1N QzZ Qa7 QqC QQ1 QcqF QG QJ QN QT QU Qai Qak QbX Qcb QZ QiG.
Import QPS Qcb Qrv Q0r Qcq8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdr QqC QJ Qai Qab QG QN QT QkZ Que Qw9 Qb2 QZ Qcb QiG Qkg Qa7 Qau QaT Q1R QA1 Q2u.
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
Import QeN QJ SiteTracker QU QG QN QT Qai.
Import QZ QbX Qak Qc4 Qgv QaN Qab QWS QaP.
Import QYu Qkg ProtectedGlobal Qbt Qcb.
Import HostMemory.
Import Q1o Q2I Qau QA1 QDa Q2t.
Import Qat QHn QbO Qbs Q1w QTd Q4n Qa4 ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3b QcF QjA Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Import Q4A Q4G QD1 QVt Qdu QHI.
Import panLang.
Import alignment.
Import Q46.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import QbV Q22 Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QYH.
Import alist.
Import panLang.
Import Qd3F Q4H Q8B Qd2m Que QvO Qzg Qzh QkH Qd3b Qd3a Qd2d Q81 Qd3c QBQ QET Qh6 Qtm QFD QcU.
Import Qd2d Qd3d Qd67 Qd68 QkJ Q81.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdr QqC QJ Qai Qab QG QN QT QkZ Que Qw9 Qb2 QZ Qcb QiG Qkg Qa7 Qau QaT Q1R QA1 Q2u.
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
Import QeN QJ SiteTracker QU QG QN QT Qai.
Import QZ QbX Qak Qc4 Qgv QaN Qab QWS QaP.
Import QYu Qkg ProtectedGlobal Qbt Qcb.
Import HostMemory.
Import Q1o Q2I Qau QA1 QDa Q2t.
Import Qat QHn QbO Qbs Q1w QTd Q4n Qa4 ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3b QcF QjA Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Import Q4A Q4G QD1 QVt Qdu QHI.
Import panLang.
Import alignment.
Import Q46.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import QbV Q22 Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QYH.
Import alist.
Import panLang.
Import Qzh QvO Qzg Qd3J.
Import Qd3Y QUF QPS QXm Qd3Z QBQ Que QYH Qd3K Qh6 QSE QbV Qtm Qrv Qcb.
Import QfA Qeg QaN Qc4 Qbt ProtectedGlobal QaX Qa4 QgU Qb2 Qfq Qbb Qm9 Qmi QJw QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8 QQE.
Import Qai.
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
Import QG.
Import SourceSemantics.
Import lemmas.
Import QZ.
Import alignment.
Import extra.
Import option.
Import Qcb Qat QtL.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKQ.
Import QYx QY3.
Import QZk.
Import QPI QZu QZJ QbX Qak Qdr Qab QaP QT QU Qcb QJ QN QEx Qau Qiq QZ Qat QG Qa7 Qai QaT QqC.
Import HostMemory.
Import QtL QPI QXl Qns QZD QU1 QQE QE3 QWL Q1r Q1N QzZ Qa7 QqC QQ1 QcqF QG QJ QN QT QU Qai Qak QbX Qcb QZ QiG.
Import QPS Qcb Qrv Q0r Qcq8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdr QqC QJ Qai Qab QG QN QT QkZ Que Qw9 Qb2 QZ Qcb QiG Qkg Qa7 Qau QaT Q1R QA1 Q2u.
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
Import QeN QJ SiteTracker QU QG QN QT Qai.
Import QZ QbX Qak Qc4 Qgv QaN Qab QWS QaP.
Import QYu Qkg ProtectedGlobal Qbt Qcb.
Import HostMemory.
Import Q1o Q2I Qau QA1 QDa Q2t.
Import Qat QHn QbO Qbs Q1w QTd Q4n Qa4 ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3b QcF QjA Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Import Q4A Q4G QD1 QVt Qdu QHI.
Import panLang.
Import alignment.
Import Q46.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import QbV Q22 Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QYH.
Import alist.
Import panLang.
Import Qd3F Q4H Q8B Qd2m Que QvO Qzg Qzh QkH Qd3b Qd3a Qd2d Q81 Qd3c QBQ QET Qh6 Qtm QFD QcU Qcra Qau.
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
Import QZ QT QbO Qai QJ QN QG Qa4 Qkg QcmM QcmK QaT Qat Qau Qha QccS Qab QZQ.
Import Q8e Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Qcqf QU.
Import Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qcr0 Q9S Qcr2 Qcrb Q6W QcmS QaN.
Import Q6W Qcrc Qcrd QvH Qab Qd2f Qd2g Qd2h QvO Qzg Qzh Que QTR QcF QN Q4U QFD QHI QVT Qd2m QET Qd2n Q7A Qd3E Qau QPr Qcso Q6d Qcs7 QaT Qcs3 Qcs6 Qkg Qa4 Qcb Qcmt Qciu Qcms Qcmu Qns Qmi Qak QDb QTu Q9G QOk QuX QcnT QcnU QMq Qsf Qtf QXg QLt QZ.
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
Import Qat QfA QT QU Qai QJ Qab Qqx QrH QQy QA8 QRy QBi QN Qau QG QAj QIH QJd QaX.
Import extra.
Import QXE Qm9 QkZ QWD QVE QXq Qa7 QL9 Qdr QE3 QVS QUD QXX QaT QYk QPq Qtm Qh6 QrH QS1 Q4U Qtf Qsf Q1U Qcon Qab QET QI2 QFD Qcso QUE QDb Qcs8 Q6d Qcs3 Qcs6.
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
Import QZ QT QU Qcb QqC Qai QJ QN Qau QG.
Import HostMemory.
Import Qau Qa7 QZ QaP QaN QJ Qab Qa4 Qkg Qak Qw9 QiG QzE.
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
Import QZ QaN QbO Qbt QJ Qa4 QN QG Qak Q1Q Qh6 Qtm QVF QDb QPq Qns Qqx Qmi QrH Qrv QzZ Qsf QuX Qm9 QI2 QXZ QMq Qb2 Qcri QIC QVG Qcrg QDa QOk QPr Qcrt Qcrs QSE Qcsn Qcsh Que QFD QzS QbV QkH.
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
Import SourceSemantics Parameters.
Import panLang.
Import panSem panProps.
Import QG QN Qai QZ QaN Qb2 Qcb QcU Qak Qa4 Qbt QJ Qab Qkg QzE Q9y QEe QVT Q7T Qrv QcvD QcvE QAv QIC QUE Qh6 Qtm QVG QDa Qd2c QPr Qd3F Qd3E Q7A Qd2b Q4H Q8B Qd3I QHI QBQ Que QvO Qzg Qzh Qd2n QET QFD QkH QCf Qd69 Qd3a Qd3d Qd2d Q81 Qd9E Qd9F Qux Qi6 QdCD Qd3m Qd3l Qd9D QdCf QdBd QdDY Qd9G QkJ Qq4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdDZ QdTE QdzZ Qdzb.
Local Opaque evaluate Yi guestAst.
  Definition YlrJ(start:S)lower:=forall b en(site mid cut u:S)ls packet bo arr pl rows n bs c raw stable rcs,let caller:=set_var(strlit "out")(ValWord packet)(set_locals(locals site)mid)in YkX start bo pl bs c ->reached QG.entry_call start YaO b ->Qcb.YbR b bo arr pl rows n bs c ->Yj b bo 40=Word raw ->Yj b bo 72=Word stable ->Yj b bo 32=Word rcs ->reached QG.entry_call start Yag en ->count_state start en bo arr pl rows n bs c ->loop_state start bo arr pl rows n bs c raw stable rcs en ->reached Yag en YcO site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe ls One ->evaluate(Ybe,set_locals ls(dec_clock site))=(Some(panSem.Return(ValWord packet)),mid) ->reached Yag en Yd0 caller ->evaluate(Yb3,caller)=(None,cut) ->lower<=clock cut ->Yl cut=Yl u ->exists msg fence first,Ya(set_locals ls(dec_clock site))(strlit "msg")msg/\ YlrE packet msg fence first start en caller u bs pl rows n bo arr.
Theorem YlrK input ctxt s0 k low:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(low+1) ->YB QG.entry_call start(low+1) ->setter_tables_from start(low+1+1) ->YbO start(low+1) ->Yg8 start(low+1+1) ->YnE start(low+1) ->Yib start(low+1+1) ->YhY start(low+1) ->Yfx start(low+1+1+1) ->YlrJ start(low+6).
Proof.
intros D start U P Setters Seeds Rest History Transfers Auth Returns b en site mid cut u ls packet bo arr pl rows n bs c raw stable rcs caller Places Rb Cat Raw0 Stb0 Rcs0 Ren State Ls Hit Enter Body Visit Run Late Frame.
destruct(Ycn _ _ _ U P)as(U1&P1).
destruct(Ycn _ _ _ U1 P1)as(U2&P2).
assert(SeedsUp:forall c1,low+1<=c1 ->YbO start c1)by(intros c1 Lc h G;exact(Seeds h ltac:(lia))).
assert(Meter:YqO start(low+1+1+1)).
{ destruct(proj2 History(low+1+1)ltac:(lia)U2 P2)as(((_&_&Mt) &_) &_);exact Mt. }
destruct(Meter(low+1+1+1)ltac:(lia))as(Roots&Debits).
destruct(Yjww input ctxt s0 k low D U P Setters Seeds Rest History Transfers Auth Returns)as(Clears&Results).
pose proof(YjpT start(low+1+1)(low+1+1+1)ltac:(lia)Rest)as Rest1.
exact(YlrI input ctxt s0 k(low+1)b en site mid cut u ls packet bo arr pl rows n bs c raw stable rcs Yk30 D U1 P1(SeedsUp(low+1+1)ltac:(lia)) (YwP input ctxt s0 k(low+1+1)D U1 P1(SeedsUp(low+1+1)ltac:(lia)))Returns Rest1 Setters Auth Transfers Roots Debits Clears Results Places Rb Cat Raw0 Stb0 Rcs0 Ren State Ls Hit Enter Body Visit Run ltac:(lia)Frame).
Qed.
End Qdzc.
Module Qdzd.
Import Qcra Qau.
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
Import QT Qah QQ QbO Qai QJ QN Qar QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5h Qa4 Qkg QaN QcmM QcmK QaT Qat Qau Qha QccS Qab QZQ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8e Qcqa QMr Q86 QMa Qbs Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1d QbnH Qcqf.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qcr0 Q9S Qcr2 Qcrb Q6W QcmS QaN.
Import Q6W Qcrc Qcrd QvH Qab Qd2f Qd2g Qaw Qd2h Qcso QvO Qzg Qzh Que QTR QcF Qno Qbv QN Q4U QPr QFD QHI QVT Qd2m QET Q7A Qd3E.
Import Qd3F Qd2n.
  Lemma YlrL input ctxt s0 k lower(caller cut u:S)bs pl rows n bo arr tx log buf msg fence first Private Inner c raw rdata rn rcap stable sdata sn scap rcs log1 buf1 dir floor msg1 fence1 first1 packet stop owns held:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yd0 caller ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yb3,caller)=(None,cut) ->lower<=clock cut ->Yl cut=Yl u ->YY3 start caller bs pl rows n bo arr tx log buf msg fence first Private Inner ->YbD u msg ->settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log1 buf1 dir floor msg1 fence1 first1 packet stop owns held caller ->3<=rcap ->3<=scap ->w2n raw+24<=w2n stable -> (forall b len,YhX raw rdata rcap stable sdata scap b len ->w2n b+len<=w2n tx) ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n tx ->YbD caller msg.
Proof.
intros D start Root U P Run Time Frame(O&ws&item&be0&rcs0&skey&fee&j&raw1&rd&stb&sd&rn0&rc&sn0&sc&out&del&World&Lay&Stor&Pk&Gaps&Older&_)Warm((_&hp&_&VA&_) & (Rt1&_) &_& (hp2&H2&OwnL) &_)RCap SCap Heads Vtx BoArr ArrTx.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yab _ _ _ D)as Base.
set(V:=YhX raw rdata rcap stable sdata scap)in*.
pose proof VA as(Hh&_& (_&Sraw) & (_&Sstb) & ((Vr1&Vr2&Vr3) &PosR&SzR&HdR&EdR) & ((Vs1&Vs2&Vs3) &PosS&SzS&HdS&EdS) &_&_& (Low88&_) &_).
pose proof(proj1(proj2 Pk))as Own.
pose proof Own as(h&_&_&_&Hc&_&_&BsTx&TxF&FM&MF&Fh&_&_&_&_&_&_&_&Bounds).
pose proof(Yde caller hp h Hh Hc)as E0;subst h.
pose proof Stor as(_&Free&_& (((_&Tr) &_& (Wr1&Wr2&Wr3) &Pr&Zr&Hr&_) & ((_&Ts) &_& (Ws1&Ws2&Ws3) &Ps&Zs&Hs&_) &_) &_).
assert(raw1=raw)by(rewrite Sraw in Tr;congruence);subst raw1.
assert(stb=stable)by(rewrite Sstb in Ts;congruence);subst stb.
assert(rd=rdata)by(rewrite Vr1 in Wr1;congruence);subst rd.
assert(sd=sdata)by(rewrite Vs1 in Ws1;congruence);subst sd.
pose proof(w2n_lt hp)as Small.
assert(Cut:forall l m,Yhx bo rcs0 j raw rdata stable sdata rc sc l m ->w2n l+m<=w2n hp).
{ intros l m I;destruct(Free l m I)as((B&L&Ob&Fit) &_);pose proof(Bounds B L Ob);lia. }
assert(rc=rcap).
{ rewrite Vr3 in Wr3;assert(E:(n2w rcap:word 64)=n2w rc)by congruence;apply(f_equal w2n)in E;rewrite !w2n_n2w in E.
pose proof(Cut rdata(8*rc)ltac:(right;left;right;auto)).
rewrite !N.mod_small in E by(change(dimword 64)with 18446744073709551616 in*;lia);congruence. }
assert(sc=scap).
{ rewrite Vs3 in Ws3;assert(E:(n2w scap:word 64)=n2w sc)by congruence;apply(f_equal w2n)in E;rewrite !w2n_n2w in E.
pose proof(Cut sdata(8*sc)ltac:(right;right;right;auto)).
rewrite !N.mod_small in E by(change(dimword 64)with 18446744073709551616 in*;lia);congruence. }
subst rc sc.
destruct(count_extra O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs0 skey fee j raw rdata stable sdata rn0 rcap sn0 scap out del input ctxt s0 k lower caller cut D M0 Base Root U P World Lay Stor Pk Run Time u Frame O Own)as(_&Same).
pose proof Lay as((_&KeyEnd) &_&_&LogEnd&_&_&_&Sub).
assert(Fr:O fence(w2n first-w2n fence)).
{ apply Sub;left;right;split;reflexivity. }
assert(Field:forall o,o+8<=176 ->memory caller(msg+n2w o)%w=memory u(msg+n2w o)%w).
{ intros o Lt;symmetry;apply Same;assert(Eo:w2n(msg+n2w o)%w=w2n msg+o)by(apply Yo;pose proof(w2n_lt first);lia).
split;[exists fence,(w2n first-w2n fence);split;[exact Fr|split;[lia|split;[lia|unfold YA;lia]]]|].
intros b len I;right;pose proof(Older b len I);lia. }
unfold YbD,Y8 in*;rewrite !Field by lia;exact Warm.
Qed.
End Qdzd.
Module Qdze.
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
Import Parameters.
Import Qt4 QbbP Qat QZ QN Qar Qau Qae Qvp Qtr QJ Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qu0 ReceiptHistoryRelocationStep.
Import Stdlib.Logic.Classical.
Import Qd2o Qcv Qtr Qvp Qxr Qu0 QdzM QCv QIg.
  Theorem YlrM {F}(s t before:state 64 F)(V:word 64->N->Prop)packet bs pl rows n bo arr tx log buf msg fence first:Yoe t s tx packet ->Yoe s t tx packet ->YpC(w2n packet+96)t before bs pl rows n bo arr tx log buf msg fence first -> (forall p k,V p k ->Ylqb s tx p k) ->Yjix V(w2n packet+96)t before bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Back Forth(h0&outer&src&hp&old&fresh&warm&Ptr&Dir&Rows&Cache&Floor&Pair&Lay&Sep)Each.
assert(Off:forall p len,Ydd src p len ->YU p len packet 96).
{ intros p len(r&I&W&G).
pose proof(proj1(Sep r I W));pose proof(YnM t h0 r p len(proj1(Rows r I W))G);unfold YU;lia. }
destruct(Yiaj t s s tx packet h0 outer src Back eq_refl Dir Rows)as(DirS&RowsS).
specialize(RowsS Off).
set(good:=fun r=>forall p k,V p k ->forall h o q,Yn s h ->YhW s tx h o q ->YhC s h q(Ydd q) ->Ygm q(Yq r)).
destruct(Ylqa good src)as(keep&In0).
assert(Sub:forall c l,Ydd keep c l ->Ydd src c l).
{ intros c l(r&I&W&G);exists r;exact(conj(proj1(proj1(In0 r)I))(conj W G)). }
assert(RowsK:YhC s h0 keep(Ydd keep)).
{ intros r I W;split;[exact(proj1(RowsS r(proj1(proj1(In0 r)I))W))|].
intros b len G;exists r;exact(conj I(conj W G)). }
assert(DirK:YhW s tx h0 outer keep).
{ destruct DirS as(Ts&Slot&Tr&ns&nx&N0&H0&Occ).
split;[exact Ts|split;[exact Slot|split;[exact Tr|exists ns,nx;split;[exact N0|split;[exact H0|]]]]].
intros i v I Tag Value;destruct(Occ i v I Tag Value)as(r&Is&Ar&Wr).
exists r;split;[|exact(conj Ar Wr)];apply(In0 r);split;[exact Is|].
intros p k _ h o q Hq(_&Slotq&Trq&ns' &nx' &N1&H1&Occq)_.
assert(E1:Yq o=Yq outer).
{ destruct Slot as(_&C1),Slotq as(_&C2);cbv beta delta[Yj]in C1,C2;pose proof(eq_trans(eq_sym C2)C1)as Ec;now injection Ec. }
assert(o=outer)by exact(Ya8 s h h0 o outer(proj1 Trq)(proj1 Tr)E1).
subst o.
assert(ns'=ns)by(destruct N0 as(_&C1),N1 as(_&C2);cbv beta delta[Yj]in C1,C2;pose proof(eq_trans(eq_sym C2)C1)as Ec;now injection Ec).
assert(nx'=nx)by(destruct H0 as(_&C1),H1 as(_&C2);cbv beta delta[Yj]in C1,C2;pose proof(eq_trans(eq_sym C2)C1)as Ec;now injection Ec).
subst ns' nx';rewrite Ar;exact(Occq i v I Tag Value). }
destruct(Yiaj s t t tx packet h0 outer keep Forth eq_refl DirK RowsK)as(DirT&RowsT).
specialize(RowsT(fun p len G=>Off p len(Sub p len G))).
exists h0,outer,keep,hp,old,fresh,warm.
split;[|split;[exact Ptr|split;[exact DirT|split;[exact RowsT|split;[|split;[|split;[|split;[exact Lay|]]]]]]]].
- intros p k Vp c l(r&I&W&G).
destruct(proj1(In0 r)I)as(Is&Good).
destruct(Each p k Vp)as(h&o&q&Hq&Dq&Rq&Aq).
destruct(Good p k Vp h o q Hq Dq Rq)as(r' &I' &A' &W').
assert(r'=r)by exact(Ya8 s h h0 r' r(proj1(Rq r' I' W'))(proj1(RowsS r Is W))A').
subst r';exact(Aq c l(ex_intro _ r(conj I'(conj W' G)))).
- intros w q L b len c l G J;exact(Cache w q L b len c l(Sub b len G)J).
- intros r I;exact(Floor r(proj1(proj1(In0 r)I))).
- intros r q I J;exact(Pair r q(proj1(proj1(In0 r)I))(proj1(proj1(In0 q)J))).
- intros r I;exact(Sep r(proj1(proj1(In0 r)I))).
Qed.
End Qdze.
Module Qdzf.
Import Qcra Qau.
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
Import QcC QT QbO Qai QJ QnN QaQ QN Qar QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5h Qa4 Qkg QaN QcmM QcmK QaT Qat Qau QaC Qha QnN QjQ QccS Qab QZQ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8e Qcqa QMr Q86 QMa Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1d QbnH Qcqf.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qcr0 Q9S Qcr2 Qcrb Q6W QcmS QaN.
Import Q6W Qcrc Qcrd QvH QaQ Qab Qd2f Qd2g Qd2h Qcso QvO Qzg Qzh Que QTR QcF QaC Qno QN Qae Qd2j QIg Qew QbS Q4U QPr QX8 QFD Qu0 Qc5c QHI QVT Qd2m QET Q7A Qd3E Qtr.
Import Qd3F QeY QjQ Qd2n Qdzd Qd2o.
  Theorem YlrN(E New0:word 64->N->Prop)(packet0:word 64)input ctxt s0 k lower(sys caller cut u:S)bs pl rows n bo bx arr c raw rdata rn rcap stable sdata sn scap rcs tx0 log1 buf1 dir1 floor1 msg1 fence1 first1 packet1 stop1 owns1 held rdata1 rn1 rcap1 sdata1 sn1 scap1 buf0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yd0 caller ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yb3,caller)=(None,cut) ->lower<=clock cut ->Yl cut=Yl u ->Yn sys tx0 ->settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx0 log1 buf1 dir1 floor1 msg1 fence1 first1 packet1 stop1 owns1 held caller ->3<=rcap ->3<=scap ->w2n raw+24<=w2n stable -> (forall b len,YhX raw rdata rcap stable sdata scap b len ->w2n b+len<=w2n tx0) ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n tx0 ->w2n buf0+64<=w2n tx0 ->FLOOKUP(globals sys)Ybt=Some(ValWord buf0) ->Yjji(YhX raw rdata rcap stable sdata scap)arr buf0 ->YQ6 u bo raw rdata1 rn1 rcap1 stable sdata1 sn1 scap1 ->w2n bo<=w2n bx ->w2n bx+88<=w2n arr -> (exists mE fE iE,YZ caller bs tx0 mE fE iE E) ->(forall b len,E b len ->w2n b+len<=w2n tx0) ->Yjji E arr buf0 -> (forall b len,New0 b len ->w2n packet0+96<=w2n b) -> (forall w q,Yaz caller w q ->forall b len,New0 b len ->forall p k,YV q p k ->YU b len p k) ->let V:=YhX raw rdata rcap stable sdata scap in let V1:=YhX raw rdata1 rcap1 stable sdata1 scap1 in let W:=fun b len=>((V b len \/(E b len \/New0 b len)) \/V1 b len) /\w2n arr+128<=w2n b in forall buf Inner private tx log cell dir floor packet stop msg fence first,let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in FLOOKUP(globals sys)Ybt=Some(ValWord buf) ->Yn sys tx ->YY3 start caller bs pl rows n bo arr tx log buf msg fence first private Inner ->YbD u msg ->w2n msg+176<=w2n packet ->96<=w2n stop-w2n packet ->packet=packet0 ->Yjix New0(w2n packet+96)caller caller bs pl rows n bo arr tx log buf msg fence first ->YZ caller bs tx msg fence first New0 ->YZ caller bs tx msg fence first(YyZ sys bs tx arr owns) ->YpC(w2n packet+96)caller caller bs pl rows n bo arr tx log buf msg fence first ->YVm caller u tx ->(forall h top,Yn caller h ->Yn u top ->w2n h<=w2n top) -> (forall w q,Yaz u w q ->Yaz caller w q) ->YjFv(w2n packet+96)caller u bs pl rows n bo arr tx log buf msg fence first ->Yjjj W bs pl rows n bo bx arr u u u buf tx log cell dir floor packet stop msg fence first.
Proof.
intros D start Root U P Run Time Frame Pt0 World RCap SCap Heads Vtx0 BoArr ArrTx BLo Kb0 Sides New BX BXA(mE&fE&iE&RtE)Etx SidesE NewLo CacheN V V1 W buf Inner private tx log cell dir floor packet stop msg fence first owns Kb Pt Arch Warm FitP SizeP Same DirN OwnN Rt Hist0 Dirs Grow Live Move.
subst packet.
assert(tx=tx0)by(unfold Yn in Pt0,Pt;rewrite Pt0 in Pt;now injection Pt);subst tx0.
assert(buf=buf0)by(rewrite Kb0 in Kb;now injection Kb);subst buf0.
destruct DirN as(h0&outer&src&hp&old&fresh&warm&GapN&Ptr&Dir&Rows&Cache&Floor&Pair&Lay&Sep).
set(X0:=fun b len=>YyZ sys bs tx arr owns b len \/Ydd src b len).
set(X:=fun b len=>X0 b len \/(E b len \/New0 b len)).
assert(RtX0:YZ caller bs tx msg fence first X0).
{ refine(YhTr caller caller bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm src h0 _ _ Rt Lay eq_refl eq_refl eq_refl(fun r I Wd=>proj2(Sep r I Wd))Rows Ptr). }
assert(RtEm:YZ caller bs tx msg fence first(fun b len=>E b len \/New0 b len)).
{ pose proof(YlrL input ctxt s0 k lower caller cut u bs pl rows n bo arr tx log buf msg fence first private Inner c raw rdata rn rcap stable sdata sn scap rcs log1 buf1 dir1 floor1 msg1 fence1 first1 packet1 stop1 owns1 held D Root U P Run Time Frame Arch Warm World RCap SCap Heads Vtx0 BoArr ArrTx)as WarmC.
pose proof Arch as(O&ws&item&be0&rcs0&skey&fee&j&raw1&rd&stb&sd&rn0&rc&sn0&sc&out&del&_&_&_&Pk&_).
pose proof OwnN as RtN.
pose proof(runtime_low caller bs tx msg fence first mE fE iE O E(proj1(proj2 Pk))WarmC RtE Etx)as Y.
refine(YdZ caller bs tx msg fence first _ _ _(YH8 caller bs tx msg fence first E E New0(YdZ caller bs tx msg fence first _ _ _ Y)RtN)).
- intros b len[I|I];right;[now left|now right].
- intros b len[I|I];right;exact I. }
assert(RtX:YZ caller bs tx msg fence first X).
{ refine(YdZ caller bs tx msg fence first _ X _(YH8 caller bs tx msg fence first X0 X0(fun b len=>E b len \/New0 b len) (YdZ caller bs tx msg fence first _ _ _ RtX0)RtEm)).
- intros b len[I|I];[left;exact I|right;right;exact I].
- intros b len[I|I];exact I. }
destruct(vectors_after_prefix input ctxt s0 k lower caller cut u bs pl rows n bo arr tx log buf msg fence first private Inner c raw rdata rn rcap stable sdata sn scap rcs log1 buf1 dir1 floor1 msg1 fence1 first1 packet1 stop1 owns1 held X D Root U P Run Time Frame Arch Warm World RCap SCap Heads Vtx0 BoArr ArrTx RtX)as(rd2&rn2&rc2&sd2&sn2&sc2&lo&RGrow&SGrow&_&_&_&New2&XLo&FLo&VLo&CLo&RtU).
destruct(Yjjh u bo raw rdata1 raw rd2 _ _ _ _ stable sdata1 stable sd2 _ _ _ _ New New2)as(_& -> & -> &_& -> & ->).
fold V in VLo,RtU,Vtx0,Sides;fold V1 in VLo,RtU.
pose proof Rt as(_&_&_&_&_&_&_&BsTx&TxF&FM&MF&_).
assert(Base:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->X b len)by(intros b len I;left;left;left;left;exact I).
assert(PacketX:X packet0(w2n stop-w2n packet0))by(left;left;left;right;split;reflexivity).
pose proof(XLo packet0 _ PacketX)as PLo.
assert(LowU:YZ u bs tx msg fence first(low_region bo arr))by exact(Yet u bs tx msg fence first _ _ RtU(fun b len I=>or_intror(or_intror(or_intror I)))).
assert(Shift:forall Q:word 64->N->Prop,(forall b len,Q b len ->(X b len \/V b len \/V1 b len \/low_region bo arr b len) \/(b=bx/\len=72)) ->YZ u bs tx msg fence first Q)by(intros Q Sub;exact(Yjit bs bo bx arr tx msg fence first BX BXA u _ Q LowU RtU Sub)).
assert(BaseX:forall b len,YS bs pl rows n bx arr tx log(BuilderKeyBuffer buf)fence first b len ->X b len \/(b=bx/\len=72)).
{ intros b len I;destruct(Yjir bs pl rows n bo bx arr tx log buf fence first b len I)as[J|J];[left;exact(Base b len J)|now right]. }
assert(SrcLo:forall r p l,List.In r src ->Yav r=32 ->YV r p l ->w2n packet0+96<=w2n p).
{ intros r p l I Wd Seg;pose proof(proj1(Sep r I Wd));pose proof(YnM caller h0 r p l(proj1(Rows r I Wd))Seg);lia. }
assert(VEtx:forall b len,V b len \/(E b len \/New0 b len) ->w2n b+len<=w2n tx \/New0 b len)by(intros b len[I|[I|I]];[left;exact(Vtx0 b len I)|left;exact(Etx b len I)|right;exact I]).
assert(VEsides:Yjji(fun b len=>V b len \/(E b len \/New0 b len))arr buf)by(intros b len[I|[I|I]];[exact(Sides b len I)|exact(SidesE b len I)|pose proof(NewLo b len I);split;right;lia]).
split;[exact LowU|split;[exact LowU|split;[exact LowU|split]]].
- refine(Yjj0 W caller u(w2n packet0+96)bs pl rows n bo bx arr tx log buf msg fence first h0 outer src hp old fresh warm Ptr Dir Rows(fun w q L=>Cache w q L)Floor Pair Lay Sep Dirs _ _ Grow Live _ _ _ _).
+destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_);rewrite<-Dm;exact(f_equal memaddrs(eq_sym Frame)).
+destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Bm&_);rewrite<-Bm;exact(f_equal be(eq_sym Frame)).
+refine(proj2(Move h0 outer src Ptr Dir Rows(fun r I Wd=>proj1(Sep r I Wd))_)).
exact(Yet caller bs tx msg fence first _ _ RtX(fun b len I=>match I with or_introl J=>Base b len J|or_intror J=>or_introl(or_intror J)end)).
+apply Shift;intros b len[I|I];[destruct(BaseX b len I)as[J|J];[left;now left|now right]|left;left;left;now right].
+lia.
+intros p l(Vp&Hi)q m(r&I&Wd&Seg).
pose proof(SrcLo r q m I Wd Seg)as SLo.
assert(XLo2:w2n q+m<=w2n lo)by(apply XLo;left;right;exists r;auto).
unfold YU;destruct Vp as[J|J];[destruct(VEtx p l J)as[Jt|Jn];[lia|exact(GapN p l Jn q m(ex_intro _ r(conj I(conj Wd Seg))))]|].
destruct(VLo p l J)as[J1|J1];[pose proof(Vtx0 p l J1);lia|lia].
- intros p l(Vp&Hi).
assert(Cases:(V p l \/(E p l \/New0 p l)) \/V1 p l/\w2n lo<=w2n p).
{ destruct Vp as[J|J];[now left|destruct(VLo p l J)as[J1|J1];[left;now left|now right]]. }
split;[|split;[|split]].
+destruct RtU as(top2&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
enough(P0:X p l \/V p l \/V1 p l \/low_region bo arr p l)by exact(proj1(proj2(Fit p l P0)));destruct Vp as[[J|J]|J];[right;left;exact J|left;right;exact J|right;right;left;exact J].
+unfold YOS;split;[exact Hi|].
destruct Cases as[J|(J&Jl)];[split;[exact(proj2(VEsides p l J))|destruct(VEtx p l J)as[Jt|Jn];[left;exact Jt|right;pose proof(NewLo p l Jn);lia]]|].
split;[right;lia|right;lia].
+apply Shift;intros b len[[I|I]|(-> & ->)].
*destruct(BaseX b len I)as[J|J];[left;now left|now right].
*left;left;left;left;left;right;exact I.
*left;destruct Vp as[[J|J]|J];[right;left;exact J|left;right;exact J|right;right;left;exact J].
+intros Big w q Lq p1 k1 Seg;destruct Cases as[J|(J&Jl)];[destruct(VEtx p l J)as[Jt|Jn];[lia|exact(CacheN w q(Live w q Lq)p l Jn p1 k1 Seg)]|].
pose proof(CLo w q Lq p1 k1 Seg);unfold YU;lia.
Qed.
Import QdzP Qdze.
  Lemma YlrO {F}(t:state 64 F)bs tx msg f i fence first X Y:YZ t bs tx msg f i X ->YZ t bs tx msg fence first Y ->YZ t bs tx msg fence first X.
Proof.
intros(hp&old&fresh&warm&H&A&Cap&B1&_&_&_&_&Gb&Gt&R1&R2&R3&Gr&Nd&Fit) (h2&_&_&_&H2&_&_&_&B2&B3&B4&B5&_).
assert(h2=hp)by(unfold Yn in H,H2;rewrite H in H2;now injection H2);subst h2.
exists hp,old,fresh,warm.
exact(conj H(conj A(conj Cap(conj B1(conj B2(conj B3(conj B4(conj B5(conj Gb(conj Gt(conj R1(conj R2(conj R3(conj Gr(conj Nd Fit))))))))))))))).
Qed.
Lemma YlrP {F}low(t before:state 64 F)bs pl rows n bo arr tx log buf msg fence first:YpC low t before bs pl rows n bo arr tx log buf msg fence first ->Yjix(fun _ _=>False)low t before bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros(hp0&outer&sources&hp&old&fresh&warm&R);exists hp0,outer,sources,hp,old,fresh,warm.
split;[intros p k[]|exact R].
Qed.
Theorem YlrQ(t:S)logs msg packet bs pl rows n bo arr tx log buf fence first Y:Ylqg t logs msg packet ->YZ t bs tx msg fence first Y ->YpC(w2n packet+96)t t bs pl rows n bo arr tx log buf msg fence first ->Yjix(rows_of t logs) (w2n packet+96)t t bs pl rows n bo arr tx log buf msg fence first/\ YZ t bs tx msg fence first(rows_of t logs).
Proof.
intros(s&bs1&tx1&f&i&P1&P2&Own&_&_&Dir&_)Rt Hist.
assert(E:bs1=bs/\tx1=tx).
{ pose proof Own as(? & ? & ? & ? &_&_&_&_&_&_&_&_&A&B&_);pose proof Rt as(? & ? & ? & ? &_&_&_&_&_&_&_&_&C&D&_).
rewrite A in C;rewrite B in D;injection C as ->;injection D as ->;split;reflexivity. }
destruct E as(-> & ->).
split;[exact(YlrM s t t _ packet bs pl rows n bo arr tx log buf msg fence first P1 P2 Hist Dir)|exact(YlrO t bs tx msg f i fence first _ Y Own Rt)].
Qed.
End Qdzf.
Module Qdzg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdr QqC QJ Qae Qaw QaJ Qai Qab Qan QQ QG QN QT Qaf Qag Qay QkZ Que QfD Qw9 QeB Qar QZ.
Import QiG.
Import Qa7 Qau QaT Q1R QA1 QFP Q2u Qg2 Qlj.
Import lemmas.
Import SourceSemantics Parameters.
Import Qaf Qah QeN QJ SiteTracker QU QG QQ QN QT QY Qaw Qai Qae.
Import Qb7 QZ Qan Qgs Qag QbX Qak Qc4 Qgv QaN Qab QWS.
Import QFP QaP Qku.
Import QYu ProtectedGlobal.
Import HostMemory.
Import Qag.
Import Q1o Q2I Qar Qau QA1 QDa Q2t Qpb.
Import Qat QHn QjQ QbO Qbs Q1w QTd QnN Q4n ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Qa8 Q3b QjK QcF QjA Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import Q4A Q4G QD1 Q4z Q1b Q36 QVt Qdu QHI Q46 Qpl Qbg Q5s Q4x Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 QYH QBQ QcsZ QH9 QIW QjB Qc0.
Import alist.
Import Qo4 QRO.
Import words alignment.
Import QH9 Qdr Qan Qah Qai QQ QG QN QJ Qaf QY Qae QaT Qau Qar Qay Qat QZ Qab QU QcQ QaP Qaw QT QaJ QTL.
Import Q7R Q6X QRv QaN Qol ProtectedGlobal Qak QD1.
Import Qg2 Qku Q8y QHG QiG Qpl Q0d Q5N Qlj Qc0 QbX Q8z Qgs Qag QeB Qa8 QjB QcG5 Q69.
Import extra.
Import Qb30 Q47 SiteTracker QbJ Qb7.
Import QIY QXx Q8z Qag QeB Qa8 QRv Qp8 QU Qaw Qah QaJ QZ Qab QiG QaN Qat QG QN QT QJ Qaf QQ QY Qae.
Import QHG Qak Qol Qai QcFF QcFE QbX Qc0 QcEj Qgs QaV Qbg QcG5 Qg2 Qlj Q0d QTL.
Import Qcsa Qcsb QcGe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qcsc.
Local Opaque evaluate guestAst Yi.
Import Qcsa Qcsc QcsZ.
  Theorem regions_at_environment input ctxt s0 k first en m e lower bs pl rows n bo arr c rcs(V:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yag en ->evaluate(Qc0.fresh_tx_call,en)=(None,m) ->caller_path YeU Yee e(Ydm false)m ->lower<=clock e ->mapped first ->Yn0 start first bo arr ->Yj first bo 32=Word rcs ->w2n c+8<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YD bs)+64<=w2n arr+128 ->w2n(YD bs)+52<=w2n bo ->Ylp bo arr pl rows n bs(fun x=>x=c)en ->Yj en bo 24=Yj first bo 24 ->Ypz en bs bo arr -> (exists u,Yn en u/\forall b len,V b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n u) -> (forall b len,V b len ->w2n bo+88<=w2n b/\w2n rcs<=w2n b) ->YuI en bs(fun items=>forall r,List.In r items ->Yau V r) ->exists tx log buf he,Yn en tx/\FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) /\(forall b len,V b len ->w2n b+len<=w2n tx) /\YcH bs pl rows n bo arr tx log buf V e/\ Yn e he/\(forall b len,V b len ->w2n b+len<=w2n he) /\ forall b len a,V b len ->YA b len a ->memory e a=memory en a.
Proof.
intros D start U P At Fresh Path Time Mf Output Rcs Low Sponge Bo Arr Code CodeBo Inv Word Rows(u&Hu&Room)VLow0 VRows.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as B.
assert(Tm:lower<=clock m)by(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
assert(Te:lower<=clock en)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
set(cells:=fun x:word 64=>x=c)in*.
assert(RcsArr:w2n rcs<=w2n arr).
{ destruct Output as(pub&count&txs&rcs' &_&_&Fields&_&_&Hi).
destruct(proj2(proj2(proj2 Fields))32 rcs' (or_intror(or_introl eq_refl)))as(_&_&W2).
rewrite Rcs in W2;injection W2 as<-;lia. }
destruct(YUe start lower bo arr pl rows n bs cells en m M B U P At Fresh Tm ltac:(exists c;reflexivity)ltac:(intros x ->;exact Low)Inv)as(Im&Tabs).
assert(Seen:reached Yag en(Ydm false)m)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Mid.
assert(Site:reached QG.entry_call start Qc0.fresh_tx_call en)by(eapply reached_child;[exact At|apply seq_left_run]).
pose proof(proj2 Inv c eq_refl)as CatEn.
destruct(Yei2 start en m lower bs pl rows n bo arr c M B U P Te Site Fresh CatEn Rows)as(Old&Gap).
destruct(Y1g start en m false lower bo arr pl rows n bs c M B U P At Fresh Tm CatEn Low)as(ts&log&buf&dir&floor&J&_&_&Fl&Buf&Al&Size&G&Cat&_).
assert(VLow:forall b len,V b len ->w2n bo+88<=w2n b)by(intros b len I;exact(proj1(VLow0 b len I))).
destruct(YjKu start en m lower bs pl rows n bo arr c ts log buf V M B U P Te Site Fresh CatEn VRows ltac:(intros hp b len Hp O;unfold Yn in Hu,Hp;rewrite Hu in Hp;injection Hp as<-;exact(Room b len O))G)as(HenTs&Lv).
assert(u=ts)by(unfold Yn in Hu,HenTs;rewrite Hu in HenTs;now injection HenTs);subst u.
assert(Early:forall b len,V b len ->w2n b+len<=w2n ts)by(intros b len O;exact(proj2(proj2(Room b len O)))).
pose proof(YjKs m bs pl rows n bo arr ts log buf _ V(YekO m bs pl rows n bo arr ts log buf G)Lv)as Lm0.
pose proof(YhlX m bs pl rows n bo arr ts log buf _ Lm0 Arr(Gap ts log buf G))as Lm.
destruct(YwO(Yfu "price")YeU _ _ _ _ _ Path(ltac:(vm_compute;reflexivity):first_before(Yfu "price")YeU(Ydm false)=Some Yf1))as(p&Head&Tail).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct(ordinary_admission_route_layout input ctxt s0 k m p lower D U P Mid ltac:(lia)Head)as(alloc&key&Hd&Heap&Sender&Lift).
destruct(ordinary_sender_allocation_layout start first m alloc lower bs pl rows n bo arr cells ts log buf c dir floor M B U P Mid Hd ltac:(lia)Mf Output Im Fl Buf Size G Cat Bo(eq_trans Old Word)Gap)as(Ga&Ca&_&La).
pose proof(La _ Lm)as Lalloc.
destruct(Lift bs pl rows n bo arr ts log buf c dir floor _ Sponge ltac:(lia)Lalloc Ca)as(Fit&Q&L&C&Recover).
destruct(ordinary_admission_storage input ctxt s0 k first en m p lower bs pl rows n bo arr cells ts log buf c dir floor D U P Mid ltac:(lia)Head Mf Output Im Fl Buf Size G Cat Sponge Bo(eq_trans Old Word)Gap Site Fresh)as(other&storage&Sender2&_&Qsmall&Lsmall&_&Sl&Rt&Order).
unfold Ya in Sender,Sender2;rewrite Sender in Sender2;injection Sender2 as<-.
pose proof(cut_path_reaches _ _ _ _ _ Head)as R;pose proof(reached_trans _ _ _ _ _ _ Seen R)as FromPre.
pose proof(YJ _ _(proj1 M)_ _ At)as CodeAt.
pose proof Inv as((oh&sk&block&ref&_&_&_&_& (Ob&_) &_) &_).
assert(BoP:FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo))by(rewrite(proj2(Yaj _ _(proj1 block_output_name_checked)_ _ _ _ CodeAt(eq_refl:keeps_key(strlit "bo")YnT Yag=true)FromPre));exact Ob).
assert(Jp:FLOOKUP(globals p)(strlit "journal")=Some(ValWord log))by(rewrite(proj2(Yaj _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ CodeAt(eq_refl:keeps_key(strlit "journal")Ydu Yag=true)FromPre));exact J).
pose proof(reached_trans _ _ _ _ _ _ Mid R)as Rp.
destruct ProofBatch0117.QcEj.admission_after_output as(Closed&Allowed&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd&out&Marked&Ro&SiteOut).
pose proof(Yc3 Yig _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_&_&_&Only&_).
rewrite Only in I;destruct I as[<-|[]].
set(reg:=Ynn(YhlW(fun b len=>YpB bs pl rows n bo arr ts log buf b len \/V b len)bo arr)key)in*.
pose proof(proj1(proj1(proj2 Inv c eq_refl)))as BsEn.
pose proof(proj2 Lm)as(Bounds&_).
assert(InV:forall b len,V b len ->reg b len)by(intros b len O;left;left;right;exact O).
assert(InO:reg bo(Ydk bo arr))by(left;right;split;reflexivity).
destruct(Yhmq input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf c dir floor key storage reg D U P Ro SiteOut Tail Time BoP Jp Sponge Bo Arr Code Fl ltac:(lia)Low Size Fit Sender ltac:(intros b len[[[(_&O)|O]|(-> &_)]|(-> &_)];[exact O|pose proof(VLow b len O);lia|lia|lia])ltac:(intro Lo;left;left;left;split;[left;right;right;right;left;left;repeat(first[left;split;reflexivity|right])|exact Lo])Q L Qsmall Lsmall C Order(conj Sl Rt))as(Le&WordsE).
pose proof Le as(Ge&BoundE&_).
pose proof Ge as(he&_&_&He&_&LimE&_&_&_&TsE&_).
pose proof G as(hm&_&_&Hm&_&LimM&_&TsHm&_).
pose proof(proj1(proj2 Lalloc)key Heap)as BoundA.
exists ts,log,buf,he;split;[exact HenTs|split;[exact TsE|split;[exact Early|split;[exact(YjKt e bs pl rows n bo arr ts log buf reg V InV Le)|]]]].
split;[exact He|split;[intros b len O;exact(proj2(proj2(BoundE he He b len(InV b len O))))|]].
assert(BoM:FLOOKUP(globals m)(strlit "bo")=Some(ValWord bo))by(destruct Im as((? & ? & ? & ? &_&_&_&_& (Obo&_) &_) &_);exact Obo).
pose proof(YjKr start first m alloc lower bo arr rcs hm M B U P Mid Hd ltac:(lia)Mf Output BoM(eq_trans Old Word)Rcs Hm ltac:(lia))as WordsA.
intros b len a O A.
pose proof(VLow b len O)as L1;pose proof(Early b len O)as L2.
assert(L3:w2n b+len<=w2n key).
{ refine(proj2(proj2(BoundA b len _)));left;right;exact O. }
pose proof A as(A1&A2).
assert(A3:w2n bo<=w2n a)by lia.
assert(A4:w2n(YD bs)+52<=w2n a)by lia.
assert(A5:w2n rcs<=w2n a)by(pose proof(proj2(VLow0 b len O));lia).
transitivity(memory m a).
- rewrite(WordsE b len a(InV b len O)A ltac:(lia)(or_introl A3)A4),(Recover a ltac:(lia)ltac:(lia));apply WordsA;[right;exact A5|lia].
- destruct(Ytq start en m lower M B Site U P Te Fresh)as(top&Htop&_&_&_&_&FreshWords).
assert(top=ts)by(unfold Yn in Htop,HenTs;rewrite HenTs in Htop;now injection Htop);subst top.
assert(SpLow:sourceBase<=w2n bs)by(change(2701132496<=w2n bs)in Sponge;unfold sourceBase;lia).
apply FreshWords;lia.
Qed.
Theorem regions_to_message(start site e en:S)lower bs pl rows n bo arr tx log buf(V:word 64->N->Prop)he:Y0I start site e lower ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo -> (forall b len,V b len ->w2n bo+88<=w2n b) ->YcH bs pl rows n bo arr tx log buf V e ->Yn e he ->(forall b len,V b len ->w2n b+len<=w2n he) -> (forall b len a,V b len ->YA b len a ->memory e a=memory en a) ->YuI site bs(fun items=>forall r,List.In r items ->Yau V r) /\ forall b len a,V b len ->YA b len a ->memory site a=memory en a.
Proof.
intros(pre&mid&_&_&_&_&_&_&Frame&Keep)Sp Bo Low L H Fit Same.
destruct Frame as((eh&top&Eh&Top&Span) &_&Dom&Byte&_).
unfold Yn in Eh;pose proof H as H0;unfold Yn in H0;rewrite H0 in Eh;injection Eh as<-.
split.
- exact(YjKn e site bs pl rows n bo arr tx log buf V he L H Dom Byte(fun a A B=>Keep he a H(N.le_trans _ _ _ Sp A)B)).
- intros b len a I A;rewrite<-(Same b len a I A);apply(Keep he a H);pose proof(Low b len I);pose proof(Fit b len I);destruct A;lia.
Qed.
End Qdzg.
