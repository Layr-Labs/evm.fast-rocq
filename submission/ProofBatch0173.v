From Candidate Require Import ProofBatch0050 ProofBatch0003 ProofBatch0000 ProofBatch0013 ProofBatch0021 ProofBatch0005 ProofBatch0029 ProofBatch0047 ProofBatch0002 ProofBatch0012 ProofBatch0049 ProofBatch0034 ProofBatch0006 ProofBatch0001 ProofBatch0043 ProofBatch0035 ProofBatch0045 ProofBatch0032 ProofBatch0033 ProofBatch0011 ProofBatch0172 ProofBatch0044 ProofBatch0007 ProofBatch0036 ProofBatch0010 ProofBatch0026 ProofBatch0028 ProofBatch0039 ProofBatch0024 ProofBatch0004 ProofBatch0025 ProofBatch0030 ProofBatch0040 ProofBatch0023 ProofBatch0041 ProofBatch0037 ProofBatch0042 ProofBatch0048 ProofBatch0009 ProofBatch0014 ProofBatch0017 ProofBatch0051 ProofBatch0059 ProofBatch0060 ProofBatch0008 ProofBatch0018 ProofBatch0031 ProofBatch0027 ProofBatch0019 ProofBatch0119 ProofBatch0154 ProofBatch0120 ProofBatch0155 ProofBatch0162 ProofBatch0022 ProofBatch0163 ProofBatch0156 ProofBatch0020 ProofBatch0161 ProofBatch0058 ProofBatch0093 ProofBatch0083 ProofBatch0086 ProofBatch0071 ProofBatch0055 ProofBatch0068 ProofBatch0076 ProofBatch0046 ProofBatch0164 ProofBatch0061 ProofBatch0159 ProofBatch0075 ProofBatch0052 ProofBatch0070 ProofBatch0067 ProofBatch0166 ProofBatch0160 ProofBatch0171 ProofBatch0053 ProofBatch0150 ProofBatch0015 ProofBatch0063 ProofBatch0065 ProofBatch0152 ProofBatch0153 ProofBatch0151 ProofBatch0157 ProofBatch0170 ProofBatch0054 ProofBatch0080 ProofBatch0114 ProofBatch0104 ProofBatch0079 ProofBatch0085 ProofBatch0112 ProofBatch0105 ProofBatch0062 ProofBatch0137 ProofBatch0072 ProofBatch0135 ProofBatch0115 ProofBatch0132 ProofBatch0133 ProofBatch0113 ProofBatch0126 ProofBatch0057 ProofBatch0069 ProofBatch0074 ProofBatch0139 ProofBatch0103 ProofBatch0073 ProofBatch0077 ProofBatch0078 ProofBatch0128 ProofBatch0129 ProofBatch0125 ProofBatch0134 ProofBatch0138 ProofBatch0095 ProofBatch0090 ProofBatch0056 ProofBatch0038 ProofBatch0111 ProofBatch0130 ProofBatch0091 ProofBatch0089 ProofBatch0140 ProofBatch0118 ProofBatch0082 ProofBatch0081 ProofBatch0096 ProofBatch0102 ProofBatch0088 ProofBatch0098 ProofBatch0092 ProofBatch0141 ProofBatch0123 ProofBatch0097 ProofBatch0116 ProofBatch0106 ProofBatch0087 ProofBatch0131 ProofBatch0147 ProofBatch0146 ProofBatch0094 ProofBatch0142 ProofBatch0066 ProofBatch0145 ProofBatch0158 ProofBatch0064 ProofBatch0127 ProofBatch0168.
From Galette.HOL.src.finite_maps Require alist finite_map.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast GasLimit HostMemory Basic.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations.
From Stdlib Require Logic.FunctionalExtensionality Lia List Bool.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Stdlib.Sorting Require Permutation.
Module Qdrd.
Import QaTw.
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
Import QN QT QU Qbe Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIw.
Import QaTl QaSz QaSw QgL QaT0 QAr QaL9 QaQ Qsr QRE QdrW Qdr8 Qdr6 Qr9 Q0k Qhu QaU1.
Definition typed_returned_node {F}(s:state 64 F)h r:=exists hp live kinds,YdA s h hp live kinds/\indexed_node_data s h live kinds/\YfX live r.
Theorem tracked_publish_typed_indexed_root `{pair_check:DescriptorPairCheck} {F}(s t:state 64 F)h root ret arr n:Ya s(strlit "m")h ->Ya s(strlit "root")root ->typed_returned_node s h root ->Yhv s arr h n ->w2n arr+16*n<=w2n h ->evaluate(YcIn,s)=(Some(panSem.Return ret),t) ->indexed_root_fields t h/\Yhv t arr h n.
Proof.
intros Hm Root(hp&live&kinds& (_&_&_&H&_&_&Room0&_&_&High&_&Blocks&Graph&_) & (V&C&E) &In)Desc Size Run.
destruct(YcIo s t h root ret Hm Root Run)as(_&_&Mem).
assert(New:memory t h=Word root)by(rewrite Mem;destruct(decide _);congruence).
assert(Other:forall a,a<>h ->memory t a=memory s a)by(intros;rewrite Mem;destruct(decide _);congruence).
split.
2:{ intros j J;destruct(Desc j J)as(ptr&len&P&L&Range);exists ptr,len;unfold Ynm in*.
rewrite !Other;try assumption;try tauto;intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt h);lia);lia. }
assert(W:forall a,w2n h+16<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a)by(intros;apply Other;intro Eq;subst;lia).
clear Desc Size n.
pose proof(w2n_lt hp)as Limit.
assert(Fit:forall n off,live n ->off+8<=Yc6(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I B;pose proof(proj1 Blocks n I);pose proof(High n I);apply W;rewrite Yq by lia;lia. }
assert(G:forall a,Y4A kinds live a ->memory t a=memory s a).
{ intros a(n&I&Edge);pose proof(proj1 Blocks n I);pose proof(High n I);destruct(YcIu(kinds n)n a ltac:(lia)Edge);apply W;lia. }
exists root,live,kinds;split;[exact New|split;[exact In|split;[exact(holds_local(Ylx kinds live)(memory s)(memory t)G Graph)|]]].
split.
- apply(holds_local(YTG h kinds live)(memory s)(memory t));[|exact V];intros a Cell.
destruct(YcfG _ _ _ Cell)as(n&off&I& -> &Room&_);exact(Fit n off I Room).
- split.
+apply(holds_local(indexed_cache_nodes live)(memory s)(memory t));[|exact C];intros a(n&I& ->);apply Fit;[exact I|pose proof(YkQ(kinds n));lia].
+intros n I;specialize(E n I);destruct(kinds n)eqn:K;try exact E.
*rewrite G;[exact E|exists n;split;[exact I|right;rewrite K;reflexivity]].
*intros i B;unfold Ylm;rewrite G;[exact(E i B)|exists n;split;[exact I|right;rewrite K;exists i;auto]].
Qed.
End Qdrd.
Module Qdre.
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
Import QN QT Qbe Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIw.
Import QaTk QaTl QaSw QgL QaT0 QAr QaL9 QaQ Qsr Qae QdrU QdrW Qdr6 QaU2.
Theorem frame_window_root_fields {F}(s t:state 64 F)h base:typed_root_handle s h ->Yn s base ->(forall a,w2n h<=w2n a ->w2n a+8<=w2n base ->memory t a=memory s a) ->indexed_root_fields t h.
Proof.
intros(hp&root&live&kinds& (_&_&_&H&_&_&Room0&_&_&High&_&Blocks&Graph&_) & (V&C&E) &R&In)Hb W;unfold Yn in Hb;rewrite H in Hb;injection Hb as<-.
pose proof(w2n_lt hp)as Limit.
assert(Fit:forall n off,live n ->off+8<=Yc6(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I B;pose proof(proj1 Blocks n I);pose proof(High n I);apply W;rewrite Yq by lia;lia. }
assert(G:forall a,Y4A kinds live a ->memory t a=memory s a).
{ intros a(n&I&Edge);pose proof(proj1 Blocks n I);pose proof(High n I);destruct(YcIu(kinds n)n a ltac:(lia)Edge);apply W;lia. }
exists root,live,kinds;split;[rewrite W by lia;exact R|split;[exact In|split;[exact(holds_local(Ylx kinds live)(memory s)(memory t)G Graph)|]]].
split.
- apply(holds_local(YTG h kinds live)(memory s)(memory t));[|exact V];intros a Cell.
destruct(YcfG _ _ _ Cell)as(n&off&I& -> &Room&_);exact(Fit n off I Room).
- split.
+apply(holds_local(indexed_cache_nodes live)(memory s)(memory t));[|exact C];intros a(n&I& ->);apply Fit;[exact I|pose proof(YkQ(kinds n));lia].
+intros n I;specialize(E n I);destruct(kinds n)eqn:K;try exact E.
*rewrite G;[exact E|exists n;split;[exact I|right;rewrite K;reflexivity]].
*intros i B;unfold Ylm;rewrite G;[exact(E i B)|exists n;split;[exact I|right;rewrite K;exists i;auto]].
Qed.
End Qdre.
Module Qdrf.
Import QaTw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QvA QaQ Qaa QKX.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QvA QGF QAr.
Import alignment.
Local Opaque guestAst.
Import QaU2 QaTk QaTl Qhu Qdre QdrU QdrW QaU3.
Theorem tracked_setter_binding_fields `{pair_check:DescriptorPairCheck} {F}(start st before:state 64 F)h arr n out:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body st ->Ya st(strlit "m")h ->typed_root_handle st h ->Yhv st arr h n ->FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) ->Yg2 out<=w2n arr ->w2n arr+16*n<=w2n h ->child_run setter_body st YQ2 before ->indexed_root_fields before h/\Yhv before arr h n.
Proof.
intros M Base At H Typed V Out Low Size Edge.
destruct Typed as(hp&root&live&kinds&Pool&Data&R&I).
pose proof Pool as(_&_&_&Hp&_&_&Room&_).
pose proof(Ycgh start st before h hp out M Base At H Hp Out Edge)as W.
split.
- apply(frame_window_root_fields st before h hp);[exists hp,root,live,kinds;auto|exact Hp|intros;apply W;lia].
- intros j J;destruct(V j J)as(ptr&len&P&L&Range);exists ptr,len;unfold Ynm in*.
rewrite !W by(rewrite Yq;pose proof(w2n_lt hp);lia);auto.
Qed.
End Qdrf.
Module Qdrg.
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
Import QN QT Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIw.
Import QAr QaSz Qr9 QaQ Qdr8 QaTl QaU1 Q8T Qdrd QaU5.
Definition returned_node_fields {F}(s:state 64 F)h root:=exists nodes tags,YfX nodes root/\holds(Ylx tags nodes)(memory s) /\indexed_node_data s h nodes tags.
Lemma null_returned_node_fields {F}(s:state 64 F)h:returned_node_fields s h(n2w 0).
Proof.
exists(fun _:word64=>False),(fun _:word64=>leaf_block);split;[left;reflexivity|].
split;[intros n[]|split;[intros n off[]|split;intros n[]]].
Qed.
Theorem join_returned_node_fields {F}(s:state 64 F)h root:path_returned_root s h root ->returned_node_fields s h root ->typed_returned_node s h root.
Proof.
intros(hp&out&dst&sec&live&kinds&Hp&Out&Dst&Room&Low&Dlow&High&Sec&Blocks&Graph&Valid&Paths&Height) (nodes&tags&Vr&TypedGraph& (Value&Cache&Edges)).
set(both:=fun n=>live n/\nodes n).
assert(K:forall n,both n ->kinds n=tags n).
{ intros n(A&B);pose proof(proj1(Graph n A))as T;pose proof(proj1(TypedGraph n B))as U;rewrite T in U.
destruct(kinds n), (tags n);try reflexivity;discriminate. }
assert(G:holds(Ylx kinds both)(memory s)).
{ intros n I;destruct I as(A&B);destruct(Graph n A)as(Tag&L);destruct(TypedGraph n B)as(_&R).
split;[exact Tag|];rewrite<-(K n(conj A B))in R;unfold YET in*;destruct(kinds n);try exact Logic.I.
- apply YcgF;assumption.
- intros i LT;apply YcgF;auto. }
exists hp,both,kinds;split.
- exists out,dst,sec;split;[exact Hp|split;[exact Out|split;[exact Dst|split;[exact Room|split;[exact Low|split;[exact Dlow|split]]]]]].
+intros n I;apply High,I.
+split;[exact Sec|split].
*split;[intros n I;exact(proj1 Blocks n(proj1 I))|intros a b A B;exact(proj2 Blocks a b(proj1 A)(proj1 B))].
*split;[exact G|split].
-- intros n I P;destruct(Paths n(proj1 I)P)as(key&len&Ptr&Len&V&Apart).
exists key,len;split;[exact Ptr|split;[exact Len|split;[exact V|]]].
intros a Cell(c&C&Bound);apply(Apart a Cell);exists c;exact(conj(proj1 C)Bound).
-- intros n I;exact(Height n(proj1 I)).
- split;[|exact(YcgF live nodes root Valid Vr)].
split;[intros n off I Eq;rewrite(K n I)in Eq;exact(Value n off(proj2 I)Eq)|split].
+intros n I;exact(Cache n(proj2 I)).
+intros n I;rewrite(K n I);exact(Edges n(proj2 I)).
Qed.
End Qdrg.
Module Qdrh.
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
Import QN QT QQ Qbe Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ Qad QaIw.
Import QaSz QaSw QgL QAr QaQ QyY Qsr Qae Qdr8 Qdr6 QdS QaU7 QaKZ.
Import Parameters SourceSemantics.
Import alignment.
Import QaU8.
Theorem fresh_indexed_node_data {F}(s t:state 64 F)h hp live kinds k:YjO(w2n hp)live kinds ->indexed_node_data s h live kinds -> (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->holds(YTG h(Ygy kinds hp k)(fun x=>live x \/x=hp))(memory t) ->aligned 3 hp ->ordinaryDomain(hp+n2w 16)%w ->w2n(theWord(memory t(hp+n2w 16)%w))<=YldL -> (match k with hashed_block=>False|leaf_block=>True|extension_block=>theWord(memory t(hp+n2w 48)%w)<>hp|branch_block=>forall i,i<16 ->Ylm(memory t)hp i<>hp end) ->indexed_node_data t h(fun x=>live x \/x=hp)(Ygy kinds hp k).
Proof.
intros Blocks(_&Cache&Edges)W V Al D Len Fresh;split;[exact V|].
assert(Old:forall n,live n ->Ygy kinds hp k n=kinds n).
{ intros n I;unfold Ygy;destruct(decide _)as[->|];[pose proof(proj1 Blocks hp I);pose proof(YkQ(kinds hp));lia|reflexivity]. }
assert(Fit:forall n off,live n ->off+8<=Yc6(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I B;pose proof(proj1 Blocks n I);apply W;rewrite Yq;pose proof(w2n_lt hp);lia. }
split.
- intros n[I| ->];[|auto]. destruct(Cache n I)as(A&Dom&Bound).
rewrite Fit;[auto|exact I|pose proof(YkQ(kinds n));lia].
- intros n[I| ->];[|unfold Ygy;destruct(decide _);congruence].
rewrite Old by exact I;specialize(Edges n I);destruct(kinds n)eqn:K;try exact Edges.
+rewrite Fit;[exact Edges|exact I|rewrite K;cbn;lia].
+intros i B;unfold Ylm,QyY.slot_address;rewrite Fit;[exact(Edges i B)|exact I|rewrite K;change(32+i*8+8<=176);lia].
Qed.
Theorem fresh_indexed_branch_data {F}(s t:state 64 F)h hp live kinds ret:mapped s ->Yn s hp ->sourceBase<=w2n hp<=w2n Yy ->aligned 3 hp ->YjO(w2n hp)live kinds ->indexed_node_data s h live kinds ->evaluate(Yh guestFn_node_new_branch,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\indexed_node_data t h(fun x=>live x \/x=hp)(Ygy kinds hp branch_block).
Proof.
intros M H(Lo&Cap)Al Blocks Data Run.
destruct(Ycgn s t h hp live kinds ret M H(conj Lo Cap)Al Blocks(proj1 Data)Run)as(R&V).
destruct(YaGj s t hp ret(proj1 M)H Cap Al Run)as(_&Room&Fit&_&Keep).
destruct(YcER s t hp ret(proj1 M)H Cap Al Run)as(_&Zero).
split;[exact R|apply(fresh_indexed_node_data s t h hp live kinds branch_block Blocks Data);try assumption].
- intros;apply Keep;left;lia.
- apply fresh_cache_domain;[exact Lo|lia|exact Al].
- change 16 with(8*2);rewrite(Zero 2 ltac:(lia));vm_compute;discriminate.
- intros i B;unfold Ylm,QyY.slot_address;replace(32+i*8)with(8*(4+i))by lia;rewrite(Zero(4+i)ltac:(lia)).
change(n2w 0<>hp);intro Eq;subst hp;change(w2n(n2w 0:word64))with 0 in Lo;change sourceBase with 2701131776 in Lo;lia.
Qed.
End Qdrh.
Module Qdri.
Import QaTw.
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
Import QN QT QU QQ Qbe Qax.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QaIw.
Import QaSz QgL QAr QaQ Qae Qdr8 QaU7.
Import Parameters SourceSemantics.
Import alignment.
Import QaU8 QaU9 QaUA QgL Qdrh QaUB.
Theorem fresh_indexed_leaf_data {F}(s t:state 64 F)h hp live kinds nib nlen ptr len ret:mapped s ->Yn s hp ->sourceBase<=w2n hp<=w2n Yy ->aligned 3 hp ->w2n h<=w2n hp ->YjO(w2n hp)live kinds ->indexed_node_data s h live kinds ->Yni h ptr len ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->evaluate(Yh guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\indexed_node_data t h(fun x=>live x \/x=hp)(Ygy kinds hp leaf_block).
Proof.
intros M H(Lo&Cap)Al Low Blocks Data Range Ni Nl P L Run.
destruct(Ycgq s t h hp live kinds nib nlen ptr len ret M H Cap Low Blocks(proj1 Data)Range Ni Nl P L Run)as(R&V).
assert(Sc:YAw(List.map strlit["nib";"nlen";"vptr";"vlen"])s)by(intros k[<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
destruct(Y5G s t hp ret(proj1 M)H Cap Sc Run)as(_&Room&Fit&_&Keep).
pose proof(Ycgr s t hp nib nlen ptr len ret(proj1 M)H Ni Nl P L Run)as Z.
split;[exact R|apply(fresh_indexed_node_data s t h hp live kinds leaf_block Blocks Data);try assumption].
- intros;apply Keep;left;lia.
- apply fresh_cache_domain;[exact Lo|lia|exact Al].
- rewrite Z;vm_compute;discriminate.
- exact Logic.I.
Qed.
Theorem fresh_indexed_extension_data {F}(s t:state 64 F)h hp live kinds nib nlen child ret:mapped s ->Yn s hp ->sourceBase<=w2n hp<=w2n Yy ->aligned 3 hp ->YjO(w2n hp)live kinds ->indexed_node_data s h live kinds ->child<>hp ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "child")child ->evaluate(Yh guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\indexed_node_data t h(fun x=>live x \/x=hp)(Ygy kinds hp extension_block).
Proof.
intros M H(Lo&Cap)Al Blocks Data Old Ni Nl Ch Run.
destruct(Ycgo s t h hp live kinds nib nlen child ret M H Cap Blocks(proj1 Data)Ni Nl Ch Run)as(R&V).
assert(Sc:YAw(List.map strlit["nib";"nlen";"child"])s)by(intros k[<-|[<-|[<-|[]]]];eexists;eassumption).
destruct(YaAN s t hp ret(proj1 M)H Cap Sc Run)as(_&Room&Fit&_&Keep).
destruct(Ycgt s t hp nib nlen child ret(proj1 M)H Ni Nl Ch Run)as(Z&Edge).
split;[exact R|apply(fresh_indexed_node_data s t h hp live kinds extension_block Blocks Data);try assumption].
- intros;apply Keep;left;lia.
- apply fresh_cache_domain;[exact Lo|lia|exact Al].
- rewrite Z;vm_compute;discriminate.
- rewrite Edge;exact Old.
Qed.
End Qdri.
Module Qdrj.
Import QaTw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX Q0W Qax QAr QaM5 QaM7 QaU5 QaUB QgL QaSz QaU1 Q5A Qac Qdrg Qdri Qdr8 Qdrd.
Local Opaque guestAst evaluate Yi.
Import QaUC.
Theorem tracked_typed_path_leaf_result `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h nib nlen ptr len ret arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_node_new_leaf)s ->YcKq s h nib nlen ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->Yni h ptr len ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Yh guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\typed_returned_node t h r/\Yhv t arr h count.
Proof.
intros M B At Buf Ni Nl Ptr Len Range Descs Room Run.
destruct(YcKw start s t h nib nlen ptr len ret M B At Buf Ni Nl Ptr Len Run)as(r&R&Struct).
destruct(YN3 start s(Yh guestFn_node_new_leaf)M B eq_refl At)as(hp&H&Low&Cap&Al).
destruct Buf as(hp0&out&dst&old&sec&live&kinds& (P&_&_&Head&_) &_);rewrite H in P;injection P as<-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(empty:=fun _:word64=>False);set(tags:=fun _:word64=>leaf_block).
assert(Blocks:YjO(w2n hp)empty tags)by(split;[intros n[]|intros a b[]]).
assert(Data:indexed_node_data s h empty tags)by(split;[intros n off[]|split;intros n[]]).
destruct(fresh_indexed_leaf_data s t h hp empty tags nib nlen ptr len ret Ms H(conj Low Cap)Al ltac:(lia)Blocks Data Range Ni Nl Ptr Len Run)as(R' &More).
rewrite R in R';injection R' as<-.
assert(Sc:YAw(List.map strlit["nib";"nlen";"vptr";"vlen"])s)by(intros k[<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
pose proof(Y5G s t r ret(proj1 Ms)H Cap Sc Run)as Fresh.
exists r;split;[exact R|split;[apply(join_returned_node_fields t h r Struct)|exact(Ycgu s t h r arr count 64 ret Fresh Descs Room ltac:(lia))]].
exists(fun x=>empty x \/x=r),(Ygy tags r leaf_block);split;[right;right;reflexivity|split;[|exact More]].
intros x[[]| ->];unfold Ygy;destruct(decide(r=r))as[_|No];[|congruence].
split;[|exact Logic.I].
rewrite(YcIp s t r nib nlen ptr len ret(proj1 Ms)H Ni Nl Ptr Len Run);reflexivity.
Qed.
End Qdrj.
Module Qdrk.
Import QaTw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QR5 QgM QaM5.
Import asm.
Import QaUC QaM8 QaU1 QgL Qdrj Qdrd QaUD.
Theorem tracked_assigning_typed_path_leaf `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h dst vp vl arr n:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")YcKy)s ->YcKx s h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vl ->Yni h vp vl ->Yhv s arr h n ->w2n arr+16*n<=w2n h ->evaluate(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")YcKy,s)=(None,t) ->exists r,Ya t dst r/\typed_returned_node t h r/\Yhv t arr h n.
Proof.
intros M B Site(key&len&level&K&L&Lv&Bound&Buffer)P0 L0 Range V Room E;destruct(YqI _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Leaf& ->).
assert(At:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Site|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YB6;exact E]]]. }
unfold YcKy in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite K,Lv,L in Args.
rewrite P0,L0 in Args.
change(Some[ValWord(key+(level+n2w 0))%w;ValWord(len-level)%w;ValWord vp;ValWord vl]=Some vs)in Args.
rewrite(proj1 WORD_ADD_0)in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ Site),D in Look.
destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Leaf with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Sc:forall k,List.In k(List.map strlit["nib";"nlen";"vptr";"vlen"]) ->exists w,Ya entry k w).
{ intros k[<-|[<-|[<-|[<-|[]]]]];unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;eexists;reflexivity. }
assert(Ni:Ya entry(strlit "nib")(key+level)%w/\Ya entry(strlit "nlen")(len-level)%w)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
assert(Pt:Ya entry(strlit "vptr")vp/\Ya entry(strlit "vlen")vl)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
pose proof(YcKs s h key len(w2n level)Buffer Bound)as Suffix;rewrite n2w_w2n in Suffix.
rewrite<-(word_sub_w2n len level)in Suffix by(apply WORD_LS;exact Bound);rewrite n2w_w2n in Suffix.
destruct(tracked_typed_path_leaf_result start entry z h(key+level)%w(len-level)%w vp vl v arr n M B At Suffix(proj1 Ni) (proj2 Ni) (proj1 Pt) (proj2 Pt)Range V Room Leaf)as(r& -> &Ready).
exists r;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact Ready].
Qed.
End Qdrk.
Module Qdrl.
Import QaTw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaN QaC Qk6 QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgX QaC QaN QgM.
Import QaX QAT QaO QbX QgM QaFj Qa6F QgX Qns Qnm QdH QoM QbC Qaj Qdb QaM8 QaM9 QaUD QaU5 QaU1 QaSz Qdrk Qdrg Qdrd QaUE.
Lemma returned_field_snapshot {F}(s:state 64 F)h r:typed_returned_node s h r ->returned_node_fields s h r.
Proof.
intros(hp&live&kinds& (_&_&_&_&_&_&_&_&_&_&_&_&G&_) &Data&Ch).
exists live,kinds;auto.
Qed.
Lemma returned_fields_memory {F}(s t:state 64 F)h r:memory t=memory s ->returned_node_fields s h r ->returned_node_fields t h r.
Proof.
intros W(nodes&tags&Child&Graph&V&Cache&E);exists nodes,tags;split;[exact Child|split;[rewrite W;exact Graph|]].
split;[rewrite W;exact V|split;[rewrite W;exact Cache|unfold YcfE in*;rewrite W;exact E]].
Qed.
Definition tracked_typed_null_row_result `{pair_check:DescriptorPairCheck} {F}(t:state 64 F)h arr count:=exists r,Ya t(strlit "result")r/\(returned_node_fields t h r/\Yhv t arr h count) /\inactive(strlit "go")t.
Lemma tracked_typed_null_relink `{pair_check:DescriptorPairCheck} {F}(s t:state 64 F)h arr count r:code s=Yi ->Ya s(strlit "slot")(n2w 0) ->Ya s(strlit "r")r -> (returned_node_fields s h r/\Yhv s arr h count) ->inactive(strlit "go")s ->evaluate(YUl,s)=(None,t) ->tracked_typed_null_row_result t h arr count.
Proof.
intros C Slot R Ready Z E;rewrite insertion_tail_shape in E;destruct(Ya5 _ _ _ _ E)as(u&Write&Rotate).
unfold Y02 in Write;pose proof(branch_guard s _(n2w 0)(n2w 0)Slot)as G.
rewrite(Yrw _ _ _ _ G)in Write;rewrite(YMR _ _ _ _ _ R Write)in Rotate.
lazymatch type of Rotate with evaluate(_,?entry)=_=>set(en:=entry)in*end.
pose proof(YgH no_reads(@Yh3 F)Y6w eq_refl en t None C Rotate)as Obs.
exists r;split;[unfold Ya;rewrite(Ybg(strlit "result")Y6w eq_refl _ _ _ Rotate I);unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split.
{ destruct Ready as(Fields&V);split;[exact(returned_fields_memory en t h r(f_equal fst Obs)Fields)|].
unfold Yhv in*;assert(W:memory t=memory en)by exact(f_equal fst Obs);rewrite W;exact V. }
unfold inactive,Ya;rewrite(Ybg(strlit "go")Y6w eq_refl _ _ _ Rotate I);unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Z.
Qed.
Definition tracked_typed_null_row_step `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)h arr count p:=forall s t,reached QG.entry_call start p s ->Ya s(strlit "node")(n2w 0) ->Ya s(strlit "slot")(n2w 0) ->YcKx s h ->Ycgv s h arr count ->evaluate(p,s)=(None,t) ->tracked_typed_null_row_result t h arr count.
Lemma tracked_typed_null_row_decl `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)h arr count k sh e p:k<>strlit "node" ->k<>strlit "slot" ->k<>strlit "go" ->k<>strlit "result" ->k<>strlit "key" ->k<>strlit "klen" ->k<>strlit "level" ->k<>strlit "vptr" ->k<>strlit "vlen" ->tracked_typed_null_row_step start h arr count p ->tracked_typed_null_row_step start h arr count(Dec k sh e p).
Proof.
intros N S G R K L V A B Next s t At Node Slot Own Source E;destruct(YwI _ _ _ _ _ _ _ _ At E)as(v&z&_&Site&Run& ->).
destruct(Next _ _ Site ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence)ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence) (YcL0 _ _ _ v K L V Own) (Ycgw _ _ _ _ _ v A B Source)Run)as(r&Res&Ready&Off).
exists r;split;[now apply YcJ|split;[exact Ready|apply YcJ;assumption]].
Qed.
Theorem tracked_typed_null_indexed_row `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)h arr count:mapped start ->base_addr start=n2w sourceBase ->tracked_typed_null_row_step start h arr count Ydi.
Proof.
intros M B;unfold Ydi,outer_step;cbn[first_loop Yh guestFn__mpt_insert_node body].
do 4(apply tracked_typed_null_row_decl;[discriminate|discriminate|discriminate|discriminate|discriminate|discriminate|discriminate|discriminate|discriminate|]).
intros s t Site Node Slot Own Source E;destruct(Ya5 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya5 _ _ _ _ Rest)as(last&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as ChoSite.
destruct(Yc5 _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Nd:Ya en(strlit "node")(n2w 0))by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
pose proof(branch_guard en _(n2w 0)(n2w 0)Nd)as Test;rewrite(Yrw _ _ _ _ Test)in Choice.
pose proof(reached_child _ _ _ _ _ _ ChoSite(branch_run _ _ _ en _ Test))as Leaf.
assert(Ref:YcKx en h)by(eapply YcL0;[discriminate|discriminate|discriminate|exact Own]).
assert(Src:Ycgv en h arr count)by(unfold en;apply Ycgw;[discriminate|discriminate|exact Source]).
destruct Src as(ptr&len&Ptr&Len&Good&V&Room).
destruct(tracked_assigning_typed_path_leaf start en last h(strlit "r")ptr len arr count M B Leaf Ref Ptr Len Good V Room Choice)as(r&R&Typed&Vlast).
pose proof(conj(returned_field_snapshot last h r Typed)Vlast)as Ready.
pose proof(evaluate_code_invariant _ _ _ _ Choice)as Code.
apply(tracked_typed_null_relink last t h arr count r);[rewrite Code;exact(YN _ _(proj1 M)_ _ Leaf)| |exact R|exact Ready| |exact Tail].
- unfold Ya;lazymatch type of Choice with evaluate(?p,_)=_=>rewrite(Ybg(strlit "slot")p eq_refl _ _ _ Choice I)end;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Slot.
- unfold inactive,Ya;lazymatch type of Choice with evaluate(?p,_)=_=>rewrite(Ybg(strlit "go")p eq_refl _ _ _ Choice I)end;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qdrl.
Module Qdrm.
Import QaTw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qd0 QoR Qjb.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QgM Qns QdH QoM Qa6Q Qd0 Qa1 Qgh QaM8 QaM9 QaUE QaU5 Qdrl Qdrg QaUF.
Lemma tracked_one_typed_insertion_row `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(While Yd1 Ydi)s ->Ya s(strlit "node")(n2w 0) ->Ya s(strlit "slot")(n2w 0) ->Ya s(strlit "go")(n2w 1) ->YcKx s h ->Ycgv s h arr count ->evaluate(While Yd1 Ydi,s)=(None,t) ->tracked_typed_null_row_result t h arr count.
Proof.
intros M B At Nd Slot Go Own Source E;assert(G:eval s Yd1=Some(ValWord(n2w 1)))by(cbn[Yd1 Yvt eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(Ydi,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(YfU Ydi eq_refl _ _ _ Row)as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start Ydi(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(tracked_typed_null_indexed_row start h arr count M B(dec_clock s)u Site Nd Slot Own Source Row)as(r&R&Ready&Off).
assert(Stop:eval u Yd1=Some(ValWord(n2w 0)))by(unfold inactive,Ya in Off;cbn[Yd1 Yvt eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as<-;exists r;auto.
Qed.
Theorem tracked_typed_empty_insertion `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h arr count ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn__mpt_insert_node)s ->Ya s(strlit "node")(n2w 0) ->YcKx s h ->Ycgv s h arr count ->evaluate(Yh guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\returned_node_fields t h r/\Yhv t arr h count.
Proof.
intros M B At Nd Own Source Run;rewrite insertion_prologue_checked in Run,At;unfold Yb2B,Yb2A in Run,At.
do 3(lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_=>let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&Read&BodyRun& ->);injection Read as<-;pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl))as Next;clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
unfold Yb29 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While Yd1 Ydi,entry))as[[o|]u]eqn:Loop.
- injection Run as ->_;exact(False_rect _(YfU(While Yd1 Ydi)eq_refl _ _ _ Loop)).
- pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Site.
assert(N:Ya entry(strlit "node")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd).
assert(Buf:YcKx entry h)by(unfold entry;apply YcL0;[discriminate|discriminate|discriminate|];apply YcL0;[discriminate|discriminate|discriminate|];apply YcL0;[discriminate|discriminate|discriminate|exact Own]).
assert(Src:Ycgv entry h arr count)by(unfold entry;repeat(apply Ycgw;[discriminate|discriminate|]);exact Source).
destruct(tracked_one_typed_insertion_row start entry u h arr count M B Site N ltac:(reflexivity)ltac:(reflexivity)Buf Src Loop)as(r&R&Ready&Off).
destruct(YmR u _(Var Local(strlit "result"))r ret R Run)as(-> & ->);exists r;auto.
Qed.
End Qdrm.
Module Qdrn.
Import QaTw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR Qpt.
Import Parameters.
Import QoR QvA Qpt QaQ.
Import Parameters.
Import Qpt QoR QgM.
Import QaX QAT QbX QvA QR5 QgM QdH QZr QaL8.
Import QaM0 QaM5 QaM8 QaM3 QaMC QaUF QaUE QaU5 QaU1 Qdrm Qdrg Qdrd QaUG.
Lemma tracked_typed_empty_insert_update `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ys5 s ->Ya s(strlit "m")h ->Ya s(strlit "root")(n2w 0) ->YL7 s h ->Ycgv s h arr count ->evaluate(Ys5,s)=(None,t) ->exists r,Ya t(strlit "m")h/\Ya t(strlit "root")r/\returned_node_fields t h r/\Yhv t arr h count.
Proof.
intros M B At H Old Own(vp&vl&P&L&Good&V&Room)E;destruct(YqI _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YB6;exact E]]]. }
assert(D:FLOOKUP Yi(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn__mpt_insert_node,One)))by(vm_compute;reflexivity).
destruct(YcKr s h Own)as(key&len&Pair&Buffer).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;rewrite Old,Pair in Args.
rewrite P,L in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")(n2w 0))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Key:YcKx entry h).
{ exists key,len,(n2w 0);unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST.
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[apply N.le_0_l|exact Buffer]]]]. }
assert(Src:Ycgv entry h arr count).
{ exists vp,vl;split;[|split;[|exact(conj Good(conj V Room))]];unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
destruct(tracked_typed_empty_insertion start entry z h arr count v M B Visit N Key Src Run)as(r& -> &Fields&Keep).
exists r;split;[|split;[|exact(conj Fields Keep)]];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact H|reflexivity].
Qed.
Lemma tracked_typed_empty_delete_update `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YzH s ->Ya s(strlit "m")h ->Ya s(strlit "root")(n2w 0) ->Yhv s arr h count ->evaluate(YzH,s)=(None,t) ->exists r,Ya t(strlit "m")h/\Ya t(strlit "root")r/\returned_node_fields t h r/\Yhv t arr h count.
Proof.
intros M B At H Old Own E;destruct(YqI _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YB6;exact E]]]. }
change(OPT_MMAP(eval s)Y49=Some vs)in Args;unfold Y49 in Args.
lazymatch type of Args with OPT_MMAP _[?r;?a;?b;?c]=_=>cbn[OPT_MMAP]in Args;change(eval s r)with(FLOOKUP(locals s)(strlit "root"))in Args;rewrite Old in Args;destruct(eval s a),(eval s b),(eval s c);try discriminate Args;injection Args as<- end.
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),delete_wrapper_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")(n2w 0))by(unfold entry,Ya;cbn[YPB set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcKn entry z v(YN _ _(proj1 M)_ _ Visit)N Run)as(-> &Mem&G).
exists(n2w 0);split;[|split];try solve[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact H|reflexivity] ||assumption||reflexivity].
split;[apply null_returned_node_fields|change(Yhv z arr h count);unfold Yhv;rewrite Mem;exact Own].
Qed.
Lemma tracked_typed_empty_path_arm `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YxP s ->Ya s(strlit "m")h ->Ya s(strlit "root")(n2w 0) ->YL7 s h ->Ycgv s h arr count ->evaluate(YxP,s)=(None,t) ->exists r,Ya t(strlit "m")h/\Ya t(strlit "root")r/\typed_returned_node t h r/\Yhv t arr h count.
Proof.
intros M B Site Handle Root Forest Src E.
pose proof(YcLA start s t h M B Site Handle Root Forest E)as(q&Hw&Q&Tree).
let g:=eval hnf in YxP in lazymatch g with If ?guard _ _=>change(evaluate(If guard YzH Ys5,s)=(None,t))in E end.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of E with context[eval s ?g]=>set(guard:=g)in*end.
destruct(eval s guard)as[[[w]| |]|]eqn:G;try discriminate E.
assert(Parent:reached QG.entry_call start(If guard YzH Ys5)s)by(exact Site).
pose proof(reached_child _ _ _ _ _ _ Parent(branch_run guard YzH Ys5 s w G))as At.
assert(Fields:exists r,Ya t(strlit "m")h/\Ya t(strlit "root")r/\returned_node_fields t h r/\Yhv t arr h count).
{ destruct(negb _)eqn:Side.
- destruct Src as(ptr&len&_&_&_&V&_);exact(tracked_typed_empty_delete_update start s t h arr count M B At Handle Root V E).
- exact(tracked_typed_empty_insert_update start s t h arr count M B At Handle Root Forest Src E). }
destruct Fields as(r&_&R&Data&V);unfold Ya in R,Q;rewrite Q in R;injection R as<-.
exists q;exact(conj Hw(conj Q(conj(join_returned_node_fields t h q Tree Data)V))).
Qed.
End Qdrn.
Module Qdro.
Import QaTw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qr9.
Import Parameters.
Import Qr9 QoR QgM.
Import QaX QAT QbX Q0W Qax QAr QRE QgV.
Import QaLa QaQG QaUB QaSw QaSz Qac Qdri Qdr8 QaUH.
Definition tracked_retained_typed_root `{pair_check:DescriptorPairCheck} {F}(s t:state 64 F)h hp live kinds r kind arr count:=exists next more ks,YdA t h next more ks/\indexed_node_data t h more ks/\Yhv t arr h count/\more r/\ks r=kind/\ (forall n,live n ->more n/\ks n=kinds n) /\(forall key len,YeC s h hp live kinds key len ->YeC t h next more ks key len).
Theorem tracked_tail_typed_extension `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds x y z nib len child arr count ret:let args:=[x;y;z]in let call:=panLang.Call None(strlit "node_new_ext")args in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start call s ->YdA s h hp live kinds ->YeC s h hp live kinds nib len ->YfX live child ->eval s x=Some(ValWord nib) ->eval s y=Some(ValWord len) ->eval s z=Some(ValWord child) ->indexed_node_data s h live kinds ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->evaluate(call,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\tracked_retained_typed_root s t h hp live kinds hp extension_block arr count.
Proof.
intros args call M B At Pool Buf Valid X Y Z Data Descs RoomD E.
destruct(YcJx s t _ args ret E)as(vs&pc&ls&rt&u&A&L&Run&MG).
assert(Tick:clock s<>0).
{ intro Zero;unfold call in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L,Zero in E;discriminate. }
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;tauto]. }
assert(End:t=set_locals(locals t)u).
{ unfold call in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L,(proj2(N.eqb_neq _ _)Tick),fix_clock_evaluate,Run in E.
destruct(negb _)in E;[discriminate|];injection E as<-;reflexivity. }
unfold args in A;cbn[extra.OPT_MMAP]in A;rewrite X,Y,Z in A;injection A as<-.
assert(D:FLOOKUP Yi(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(Yh guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YN _ _(proj1 M)_ _ At),D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(N:Ya entry(strlit "nib")nib/\Ya entry(strlit "nlen")len/\Ya entry(strlit "child")child).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct N as(N&Len&Ch).
pose proof Pool as(_&_&_&Heap&_&_&Room&_&_&_&_&Blocks&_).
destruct(YN3 start entry(Yh guestFn_node_new_ext)M B eq_refl Site)as(base&PH&Lo&Cap&Al).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in PH;rewrite Heap in PH;injection PH as<-.
pose proof(path_mapped _ _ _ _ M Site)as Me.
assert(Ne:child<>hp).
{ intro Eq;subst child;destruct Valid as[Zero|In];[subst hp;change(2701131776<=0)in Lo;lia|pose proof(proj1 Blocks hp In);pose proof(YkQ(kinds hp));lia]. }
destruct(fresh_indexed_extension_data entry u h hp live kinds nib len child ret Me Heap(conj Lo Cap)Al Blocks Data Ne N Len Ch Run)as(_&More).
assert(Sc:YAw(List.map strlit["nib";"nlen";"child"])entry)by(intros k[<-|[<-|[<-|[]]]];eexists;eassumption).
pose proof(YaAN entry u hp ret(proj1 Me)Heap Cap Sc Run)as Fresh.
pose proof(Ycgu entry u h hp arr count 56 ret Fresh Descs RoomD ltac:(lia))as Ds.
destruct(YcZB start entry u h hp live kinds nib len child ret M B Site Pool Buf N Len Ch Valid Run)as(R&P&Buf1).
rewrite End;split;[exact R|exists(Yac hp(n2w 56)),(fun x=>live x \/x=hp),(Ygy kinds hp extension_block)].
split;[exact P|split;[exact More|split;[exact Ds|split;[right;reflexivity|split]]]].
- unfold Ygy;destruct(decide _);congruence.
- split;[|exact Buf1];intros n In;split;[left;exact In|unfold Ygy;destruct(decide _)as[->|_];[pose proof(proj1 Blocks hp In);pose proof(YkQ(kinds hp));lia|reflexivity]].
Qed.
End Qdro.
Module Qdrp.
Import QaTw.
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
Import QN QT Qbe Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIw.
Import QaSz QaSw QAr QaQ QyY Qsr Qdr8.
Import Parameters SourceSemantics.
Import alignment.
Import QaUI Qhu QaUJ.
Theorem tracked_write_indexed_child `{pair_check:DescriptorPairCheck} {F}(s t:state 64 F)h(hp:word64)live kinds owner off child arr count:YjO(w2n hp)live kinds ->live owner ->32<=off ->off+8<=Yc6(kinds owner) ->Y4A kinds live(owner+n2w off)%w ->child<>owner -> (forall a,memory t a=if decide(a=(owner+n2w off)%w)then Word child else memory s a) ->indexed_node_data s h live kinds ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->w2n h<=w2n owner ->indexed_node_data t h live kinds/\Yhv t arr h count.
Proof.
intros Blocks I Lo B Link Ne W(V&Cache&E)Descs Size Low.
pose proof(w2n_lt hp)as Dim;pose proof(proj1 Blocks owner I)as Fo.
assert(Other:forall a,a<>(owner+n2w off)%w ->memory t a=memory s a)by(intros;rewrite W;destruct(decide _);congruence).
assert(Same:forall n k,live n ->k+8<=Yc6(kinds n) ->(n+n2w k)%w=(owner+n2w off)%w ->n=owner/\k=off).
{ intros n k J Bound Eq;pose proof(proj1 Blocks n J);apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia.
destruct(decide(n=owner))as[->|Away];[split;[reflexivity|lia]|destruct(proj2 Blocks n owner J I Away);lia]. }
split.
- split;[exact(Ycgy s t hp h(owner+n2w off)%w live kinds Blocks Link Other V)|split].
+intros n J;destruct(Cache n J)as(A&D&Bound);split;[exact A|split;[exact D|]];rewrite Other;[exact Bound|].
intro Eq;destruct(Same n 16 J ltac:(pose proof(YkQ(kinds n));lia)Eq);lia.
+intros n J;specialize(E n J);destruct(kinds n)eqn:K;try exact E.
*rewrite W;destruct(decide _)as[Eq|_];[destruct(Same n 48 J ltac:(rewrite K;cbn;lia)Eq)as[->_];exact Ne|exact E].
*intros i Small;unfold Ylm,QyY.slot_address;rewrite W;destruct(decide _)as[Eq|_];[|exact(E i Small)].
destruct(Same n(32+i*8)J ltac:(rewrite K;change(32+i*8+8<=176);lia)Eq)as[->_];exact Ne.
- assert(Older:forall a,w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Bound;apply Other;intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia. }
intros j J;destruct(Descs j J)as(p&l&P&L&R);exists p,l;unfold Ynm in*.
rewrite !Older by(rewrite Yq;pose proof(w2n_lt h);lia);auto.
Qed.
End Qdrp.
Module Qdrq.
Import QaTw.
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
Import QN QT QU Qbe Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIw.
Import QaSz QgL QaT0 QAr QaQ Qsr Qdr8.
Import Parameters SourceSemantics.
Import alignment.
Import QaUK Qmh Qhu QaUL.
Theorem tracked_replace_indexed_node_data `{pair_check:DescriptorPairCheck} {F}(s u t:state 64 F)h(hp:word64)live kinds node off key vk lk ptr len arr count:YjO(w2n hp)live kinds ->live node ->YU3(kinds node)=Some off ->indexed_node_data s h live kinds ->Yni h ptr len ->Ya s key node ->Ya s vk ptr ->Ya s lk len ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->w2n h<=w2n node ->evaluate(panLang.Store(increment key(n2w off))(Var Local vk),s)=(None,u) ->evaluate(panLang.Store(increment key(n2w(off+8)))(Var Local lk),u)=(None,t) ->indexed_node_data t h live kinds/\Yhv t arr h count.
Proof.
intros Blocks I Kind(V&Cache&E)Range Node P L Descs Size Low A B.
pose proof(Ych0 s u t h hp live kinds node off key vk lk ptr len Blocks I Kind V Range Node P L A B)as New.
destruct(header_store s u key node off(Var Local vk)ptr Node P A)as(Lu&_&W1).
assert(Nu:Ya u key node)by(unfold Ya;rewrite Lu;exact Node).
assert(Lu':Ya u lk len)by(unfold Ya;rewrite Lu;exact L).
destruct(header_store u t key node(off+8)(Var Local lk)len Nu Lu' B)as(_&_&W2).
assert(W:forall a,~YceL kinds live a ->memory t a=memory s a).
{ intros a No;rewrite W2;destruct(decide _)as[->|_];[exfalso;apply No;exists node,off;auto|].
rewrite W1;destruct(decide _)as[->|_];[exfalso;apply No;exists node,off;auto|reflexivity]. }
assert(G:forall a,Y4A kinds live a ->memory t a=memory s a)by(intros a Cell;apply W;exact(YcfH hp live kinds h Blocks a Cell)).
split.
- split;[exact New|split].
+intros n In;destruct(Cache n In)as(Al&D&Sz);rewrite W;[auto|exact(Ych1 hp live kinds Blocks n In)].
+intros n In;specialize(E n In);destruct(kinds n)eqn:K;try exact E.
*rewrite G;[exact E|exists n;split;[exact In|right;rewrite K;reflexivity]].
*intros i Lim;unfold Ylm;rewrite G;[exact(E i Lim)|exists n;split;[exact In|right;rewrite K;exists i;auto]].
- assert(Older:forall a,w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Hi;pose proof(proj1 Blocks node I);pose proof(Ycgz _ _ Kind);pose proof(w2n_lt hp).
rewrite W2;destruct(decide _)as[Eq|_];[apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia|].
rewrite W1;destruct(decide _)as[Eq|_];[apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia|reflexivity]. }
intros j J;destruct(Descs j J)as(p&l&Pj&Lj&Good);exists p,l;unfold Ynm in*.
rewrite !Older by(rewrite Yq;pose proof(w2n_lt h);lia);auto.
Qed.
End Qdrq.
Module Qdrr.
Import QaTw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaC QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ QyY.
Import Parameters.
Import QoR QgX QaC QaK QgM.
Import QaX QAT QaO QbX Q0W Qax QAr Q61 QRE QaMJ QaMK QaLd QaKX QaKY QaKW QaKV QaML QF0 QVU QYh QaUB QaUJ QaUL QaK QgL QaSz Qac Qdri Qdrp Qdrq Qdr8 QaUM.
Definition tracked_typed_attachment_post `{pair_check:DescriptorPairCheck} {F}(s t:state 64 F)h hp live kinds br arr count:=exists next more ks,YdA t h next more ks/\indexed_node_data t h more ks/\Yhv t arr h count/\more br/\ks br=branch_block/\locals t=locals s/\ (forall n,live n ->more n/\ks n=kinds n) /\ forall k l,YeC s h hp live kinds k l ->YeC t h next more ks k l.
Theorem tracked_typed_terminal_post `{pair_check:DescriptorPairCheck} {F}(s t:state 64 F)h hp live kinds br v vl ptr size arr count:YdA s h hp live kinds ->live br ->kinds br=branch_block ->Ya s(strlit "br")br ->Ya s v ptr ->Ya s vl size ->indexed_node_data s h live kinds ->Yni h ptr size ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YcEM(strlit "br")v vl,s)=(None,t) ->tracked_typed_attachment_post s t h hp live kinds br arr count.
Proof.
intros Pool In Kind Br V L Data Range Descs Size Run;pose proof Pool as(out&dst&sec&_&_&_&_&_&_&Above&_&Blocks&Graph&_).
destruct(Ya5 _ _ _ _ Run)as(u&A&B).
destruct(YcK1 s u t(w2n hp)kinds live br(strlit "br")v vl ptr size ltac:(pose proof(w2n_lt hp);lia)Blocks In Kind Graph Br V L A B)as(Post&G&Loc&Away).
assert(W:QaQ.Ywz(QaMG.YcLJ br[160;168])(memory s)(memory t)).
{ intros a No;apply Away;intro Eq;apply No;[exists 160|exists 168];split;try exact Eq;cbn;tauto. }
assert(Off:forall off,List.In off[160;168] ->off+8<=Yc6(kinds br) /\(Yu4(kinds br)->off<>32/\off<>40)).
{ intros off[<-|[<-|[]]];rewrite Kind;split;[cbn;lia|intros;split;discriminate|cbn;lia|intros;split;discriminate]. }
destruct(YcLP s t h hp live kinds br[160;168]_ Pool In Off Run G Post W)as(End&Keep).
destruct(tracked_replace_indexed_node_data s u t h hp live kinds br 160(strlit "br")v vl ptr size arr count Blocks In ltac:(rewrite Kind;reflexivity)Data Range Br V L Descs Size ltac:(specialize(Above br In);lia)A B)as(New&KeepD).
exists hp,live,kinds;split;[exact End|split;[exact New|split;[exact KeepD|]]];split;[exact In|split;[exact Kind|split;[exact Loc|split;[auto|exact Keep]]]].
Qed.
Theorem tracked_typed_attached_paths `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds br lf k l v vl key len ptr size arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(YcEL lf k l v vl)s ->YdA s h hp live kinds ->live br ->kinds br=branch_block ->Ya s(strlit "br")br ->Ya s k key ->Ya s l len ->Ya s v ptr ->Ya s vl size ->lf<>strlit "br" ->lf<>k ->len<>n2w 0 ->YeC s h hp live kinds key len ->indexed_node_data s h live kinds ->Yni h ptr size ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YcEL lf k l v vl,s)=(None,t) ->tracked_typed_attachment_post s t h hp live kinds br arr count.
Proof.
intros M B At Pool In Kind Br K L V VL FB FK Nz Buf Data Range Descs Size Run.
destruct(YCz _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&ret&z&u&Args&Look&Enter&Alloc&_&Site&Write& ->).
cbn[YcEK extra.OPT_MMAP eval]in Args;rewrite K,L,V,VL in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some(List.map(fun k=>(strlit k,One))["nib";"nlen";"vptr";"vlen"],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(A:Ya en(strlit "nib")(key+n2w 1)%w/\Ya en(strlit "nlen")(len-n2w 1)%w/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;f_equal;try word_ring. }
destruct A as(Ni&Ln&Pt&Sz).
pose proof Pool as(_&_&_&H&_&_&Room&_&_&Above&_&Blocks&_).
destruct(YN3 start en(Yh guestFn_node_new_leaf)M B eq_refl Enter)as(base&H0&Lo&Cap&Al).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in H0;rewrite H in H0;injection H0 as<-.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(fresh_indexed_leaf_data en z h hp live kinds _ _ ptr size ret Me H(conj Lo Cap)Al ltac:(lia)Blocks Data Range Ni Ln Pt Sz Alloc)as(_&More).
assert(Sc:YAw(List.map strlit["nib";"nlen";"vptr";"vlen"])en)by(intros name[<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
pose proof(Y5G en z hp ret(proj1 Me)H Cap Sc Alloc)as Fresh.
pose proof(Ycgu en z h hp arr count 64 ret Fresh Descs Size ltac:(lia))as Dz.
destruct(YcLO start en z h hp live kinds _ _ ptr size ret M B Enter Pool(YcLT s h hp live kinds key len Nz Buf)Ni Ln Pt Sz Alloc)as(-> &New&Keep).
lazymatch type of Write with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Keys:Ya after lf hp/\Ya after(strlit "br")br/\Ya after k key).
{ unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence. }
destruct Keys as(Leaf&N&Key).
destruct(Keep key len Buf)as((Alt&_) &_);destruct Alt as[Bad|(Fit&Bytes)];[contradiction|].
assert(Pos:0<w2n len)by(destruct(N.eq_dec(w2n len)0)as[Z|];[exfalso;apply Nz;rewrite<-(n2w_w2n len),Z;reflexivity|lia]).
specialize(Bytes 0 Pos);rewrite(proj1 WORD_ADD_0)in Bytes.
destruct(Ybp6 after key Bytes)as(i&I&Byte).
pose proof(YcEI after _ _ br key i N Key Byte)as Addr.
pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_& (FitOld&_) &_).
assert(Old:forall n,live n ->Ygy kinds hp leaf_block n=kinds n).
{ intros n Hn;unfold Ygy;destruct(decide _)as[->|];[|reflexivity];specialize(FitOld _ Hn);destruct(kinds hp);cbn in FitOld;lia. }
destruct(YcLQ after u h(Yac hp(n2w 64))(fun x=>live x \/x=hp)(Ygy kinds hp leaf_block)br i hp _(Var Local lf)New(or_introl In) (eq_trans(Old br In)Kind)I(or_intror(or_intror eq_refl))Addr Leaf Write)as(Post&Frame).
pose proof New as(_&_&_&_&_&_&_&_&_&_&_&Blocks' &_).
pose proof(YbT after u _(Var Local lf)_ hp Addr Leaf Write)as(_&Stored&Else).
assert(Cells:forall a,memory u a=if decide(a=QyY.slot_address br i)then Word hp else memory after a)by(intros;destruct(decide _)as[->|Ne];[exact Stored|apply Else;exact Ne]).
pose proof(Old br In)as BrKind;rewrite Kind in BrKind.
destruct(tracked_write_indexed_child after u h(Yac hp(n2w 64))(fun x=>live x \/x=hp)(Ygy kinds hp leaf_block)br(32+i*8)hp arr count Blocks' (or_introl In)ltac:(lia)ltac:(rewrite BrKind;change(32+i*8+8<=176);lia)ltac:(exists br;split;[left;exact In|right;rewrite BrKind;exists i;auto])ltac:(intro Eq;subst br;specialize(FitOld hp In);rewrite Kind in FitOld;change(w2n hp+176<=w2n hp)in FitOld;lia)Cells More Dz Size ltac:(specialize(Above br In);lia))as(Final&Dend).
exists(Yac hp(n2w 64)),(fun x=>live x \/x=hp),(Ygy kinds hp leaf_block).
split;[exact Post|split;[exact Final|split;[exact Dend|]]];split;[left;exact In|split;[rewrite Old by exact In;exact Kind|split]].
- destruct(Ybr _ _ _ _ Write)as(Loc&_);unfold YcX;cbn[locals set_locals];rewrite Loc;unfold after;cbn[set_var set_locals locals];apply YbUw.
- split;[intros n Hn;split;[left|apply Old];exact Hn|intros k' l' Buffer;exact(Frame k' l'(Keep k' l' Buffer))].
Qed.
Theorem tracked_typed_split_step `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds br lf k l v vl key len ptr size arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(YZx lf k l v vl)s ->YdA s h hp live kinds ->live br ->kinds br=branch_block ->Ya s(strlit "br")br ->Ya s k key ->Ya s l len ->Ya s v ptr ->Ya s vl size ->lf<>strlit "br" ->lf<>k ->YeC s h hp live kinds key len ->indexed_node_data s h live kinds ->Yni h ptr size ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YZx lf k l v vl,s)=(None,t) ->tracked_typed_attachment_post s t h hp live kinds br arr count.
Proof.
intros M B At Pool In Kind Br K L V VL FB FK Buf Data Range Descs Size Run.
pose proof(branch_guard s l len(n2w 0)L)as G;unfold YZx in At,Run.
destruct(bool_decide(len=n2w 0))eqn:Z.
- rewrite(Yrw _ _ _ _ G)in Run;exact(tracked_typed_terminal_post s t h hp live kinds br v vl ptr size arr count Pool In Kind Br V VL Data Range Descs Size Run).
- rewrite(Ynk _ _ _ _ G)in Run;pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Side.
eapply(tracked_typed_attached_paths start s t h hp live kinds br lf k l v vl key len ptr size arr count);try eassumption.
intro E;assert(T:bool_decide(len=n2w 0)=true)by(apply bool_decide_spec;exact E);congruence.
Qed.
End Qdrr.
Module Qdrs.
Import QaTw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX Q0W QAr QRE QdS QaMJ QaKY QLW QaB QaKa QaUM QaSz QaUB QaU8 Qac Qdrr Qdr8 Qdrh QaUN.
Lemma tracked_typed_named_step `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds br lf k l v vl arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(YZx lf k l v vl)s ->YdA s h hp live kinds ->live br ->kinds br=branch_block ->Ya s(strlit "br")br ->lf<>strlit "br" ->lf<>k ->Ych2 s h hp live kinds k l v vl ->indexed_node_data s h live kinds ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YZx lf k l v vl,s)=(None,t) ->tracked_typed_attachment_post s t h hp live kinds br arr count.
Proof.
intros M B Site P In Kind Br FB FK(key&len&ptr&size&K&L&V&VL&Buf&Range)Data Desc Size Run.
exact(tracked_typed_split_step start s t h hp live kinds br lf k l v vl key len ptr size arr count M B Site P In Kind Br K L V VL FB FK Buf Data Range Desc Size Run).
Qed.
Theorem tracked_two_leaf_typed_paths `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds arr count ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start split_body s ->YdA s h hp live kinds ->Ych2 s h hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1") ->Ych2 s h hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2") ->indexed_node_data s h live kinds ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->evaluate(split_body,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\exists next more ks,YdA t h next more ks/\indexed_node_data t h more ks/\Yhv t arr h count/\more hp/\ks hp=branch_block/\ (forall n,live n ->more n/\ks n=kinds n) /\forall key len,YeC s h hp live kinds key len ->YeC t h next more ks key len.
Proof.
intros M B At Pool First Second Data Descs Size Run.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&val&z&u&Args&Look&Enter&Alloc&_&Site&Tail& ->).
assert(D:FLOOKUP Yi(strlit "node_new_branch")=Some([],(Yh guestFn_node_new_branch,One)))by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "node_new_branch")vs=Some(pc,(ls,rt)))in Look.
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof Pool as(_&_&_&Heap&_&_&Room&_&_&_&_&Blocks&_).
destruct(YN3 start en(Yh guestFn_node_new_branch)M B eq_refl Enter)as(base&PH&Lo&Cap&Al).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in PH;rewrite Heap in PH;injection PH as<-.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(fresh_indexed_branch_data en z h hp live kinds val Me Heap(conj Lo Cap)Al Blocks Data Alloc)as(_&NewData).
pose proof(YaGj en z hp val(proj1 Me)Heap Cap Al Alloc)as Fresh.
pose proof(Ycgu en z h hp arr count 176 val Fresh Descs Size ltac:(lia))as Dz.
destruct(YcLN start en z h hp live kinds val M B Enter Pool Alloc)as(-> &New&Keep).
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Loc:forall name w,name<>strlit "br" ->Ya s name w ->Ya entry name w).
{ intros name w Ne W;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Br:Ya entry(strlit "br")hp)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(one:=YZx(strlit "lf1")(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
set(two:=YZx(strlit "lf2")(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
change(evaluate(Seq one(Seq two(panLang.Return(Var Local(strlit "br")))),entry)=(Some(panSem.Return ret),u))in Tail.
change(reached QG.entry_call start(Seq one(Seq two(panLang.Return(Var Local(strlit "br")))))entry)in Site.
destruct(YaG one _ entry u ret eq_refl Tail)as(x&A&T1).
destruct(YaG two _ x u ret eq_refl T1)as(y&B2&End).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as At1.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ A))as Rest.
pose proof(reached_child _ _ _ _ _ _ Rest(seq_left_run _ _ _))as At2.
set(h0:=Yac hp(n2w 176));set(live0:=fun n=>live n \/n=hp);set(ks0:=Ygy kinds hp branch_block).
assert(R:live0 hp)by(right;reflexivity).
assert(T:ks0 hp=branch_block)by(unfold ks0,Ygy;destruct(decide _);congruence).
assert(F1:Ych2 entry h h0 live0 ks0(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
{ eapply Ych3;[exact First| |exact Keep];intros name w[<-|[<-|[<-|[<-|[]]]]];apply Loc;discriminate. }
assert(F2:Ych2 entry h h0 live0 ks0(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ eapply Ych3;[exact Second| |exact Keep];intros name w[<-|[<-|[<-|[<-|[]]]]];apply Loc;discriminate. }
destruct(tracked_typed_named_step start entry x h h0 live0 ks0 hp _ _ _ _ _ arr count M B At1 New R T Br ltac:(discriminate)ltac:(discriminate)F1 NewData Dz Size A)as(h1&live1&ks1&P1&Data1&Desc1&R1&T1' &L1&Old1&Keep1).
assert(Bx:Ya x(strlit "br")hp)by(unfold Ya;rewrite L1;exact Br).
assert(X2:Ych2 x h h1 live1 ks1(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ eapply Ych3;[exact F2| |exact Keep1];intros name w _ W;unfold Ya;rewrite L1;exact W. }
destruct(tracked_typed_named_step start x y h h1 live1 ks1 hp _ _ _ _ _ arr count M B At2 P1 R1 T1' Bx ltac:(discriminate)ltac:(discriminate)X2 Data1 Desc1 Size B2)as(h2&live2&ks2&P2&Data2&Desc2&R2&T2&L2&Old2&Keep2).
assert(By:Ya y(strlit "br")hp)by(unfold Ya;rewrite L2;exact Bx).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite By in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate].
split;[reflexivity|exists h2,live2,ks2;split;[exact P2|split;[exact Data2|split;[exact Desc2|]]];split;[exact R2|split;[exact T2|split]]].
- intros n H;destruct(Old1 n(or_introl H))as(I&K);destruct(Old2 n I)as(J&L);split;[exact J|rewrite L,K].
unfold ks0,Ygy;destruct(decide _)as[->|];[|reflexivity].
destruct Pool as(out&dst&sec&_&_&_&_&_&_&_&_& (Fit&_) &_);specialize(Fit _ H);destruct(kinds hp);cbn in Fit;lia.
- intros key len Buf;exact(Keep2 key len(Keep1 key len(Keep key len Buf))).
Qed.
End Qdrs.
Module Qdrt.
Import QaTw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import lemmas.
Import Quu QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr QRE QLW QaKa QaLc QaLb Qdd QaMP Qa7R Qgh QaUH QaUN QgL QaSz Qdro Qdrs Qdr8 QaUO.
Theorem tracked_typed_leaf_split_end `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds nib pl child arr count ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y0h s ->YdA s h hp live kinds ->YeC s h hp live kinds nib pl ->live child ->Ya s(strlit "ek")nib ->Ya s(strlit "pl")pl ->Ya s(strlit "br")child ->indexed_node_data s h live kinds ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Y0h,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r/\(r=child \/r=hp) /\tracked_retained_typed_root s t h hp live kinds r k arr count.
Proof.
intros M B At Pool Buf Valid X Y Z Data Descs Room E.
let p:=eval hnf in Y0h in lazymatch p with Seq(If ?g ?c panLang.Skip)?k=>set(guard:=g);set(call:=c);set(last:=k)end.
change(evaluate(Seq(If guard call panLang.Skip)last,s)=(Some(panSem.Return ret),t))in E.
assert(Direct:evaluate(last,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r/\(r=child \/r=hp) /\tracked_retained_typed_root s t h hp live kinds r k arr count).
{ intro R;destruct(YmR s t(Var Local(strlit "br"))child ret Z R)as(-> & ->);exists child,(kinds child);split;[reflexivity|split;[left;reflexivity|]];exists hp,live,kinds;split;[exact Pool|split;[exact Data|split;[exact Descs|split;[exact Valid|auto 6]]]]. }
pose proof E as Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Choice;cbn[evaluate_body]in Choice.
destruct(eval s guard)as[[[w]| |]|]eqn:G;try discriminate Choice.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run(If guard call panLang.Skip)last s))as AtIf.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run guard call panLang.Skip s w G))as Side.
destruct(negb _)eqn:Sel in Choice,Side.
- destruct(Yb9O s t guard(strlit "node_new_ext")_ last ret E)as[Tail|R];[|now apply Direct].
destruct(tracked_tail_typed_extension start s t h hp live kinds _ _ _ nib pl child arr count ret M B Side Pool Buf(or_intror Valid)X Y Z Data Descs Room Tail)as(R&P);exists hp,extension_block;exact(conj R(conj(or_intror eq_refl)P)).
- rewrite(evaluate_eqn panLang.Skip)in Choice;exact(Direct Choice).
Qed.
Theorem tracked_typed_leaf_split_binding `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds ek el rk rl pl ptr size node arr count ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJz s ->YdA s h hp live kinds ->YeC s h hp live kinds ek el ->YeC s h hp live kinds rk rl ->Ya s(strlit "ek")ek ->Ya s(strlit "el")el ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "pl")pl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->w2n pl<=w2n el ->w2n pl<=w2n rl ->live node ->kinds node=leaf_block ->Ya s(strlit "node")node ->indexed_node_data s h live kinds ->Yni h ptr size ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YcJz,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r/\w2n hp<=w2n r/\tracked_retained_typed_root s t h hp live kinds r k arr count.
Proof.
intros M B At Pool Old Incoming Ek El Rk Rl Pl V VL B1 B2 In Kind Node Data Range Desc Room E.
let p:=eval hnf in YcJz in lazymatch p with DecCall _ _ _ ?args _=>set(es:=args)end.
change(evaluate(DecCall(strlit "br")One(strlit "_create_branch_from_two_leaves")es Y0h,s)=(Some(panSem.Return ret),t))in E.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&u&Args&Look&Enter&Run&_&Site&End& ->).
let a:=eval hnf in es in lazymatch a with[?k;?l;?v;?vl;?k2;?l2;?v2;?vl2]=>change(extra.OPT_MMAP(eval s)[k;l;v;vl;k2;l2;v2;vl2]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;destruct(eval s v)as[vp|]eqn:P;[|repeat destruct(eval s _)in Args;discriminate Args];destruct(eval s vl)as[vn|]eqn:Sz;[|repeat destruct(eval s _)in Args;discriminate Args]end.
destruct(YgT _ _ _ P)as(oldp& ->);destruct(YgT _ _ _ Sz)as(oldsz& ->).
assert(LoadedValue:forall off val,eval s(panLang.Load One(increment(strlit "node")(n2w off)))=Some(ValWord val) ->val=theWord(memory s(node+n2w off)%w)).
{ intros off word Read;destruct(memory s(node+n2w off)%w)as[w]eqn:Cell;pose proof(YxK s node off w(ValWord word)Node Cell Read)as Eq;injection Eq as<-;reflexivity. }
pose proof(LoadedValue 48 oldp P)as OldP;pose proof(LoadedValue 56 oldsz Sz)as OldL.
assert(OldRange:Yni h oldp oldsz).
{ rewrite OldP,OldL;exact(proj2(proj2(proj1 Data node 48 In ltac:(rewrite Kind;reflexivity)))). }
cbn[eval extra.OPT_MMAP]in Args;rewrite Ek,El,Rk,Rl,Pl,V,VL in Args.
change(Some[ValWord(ek+(pl+n2w 0))%w;ValWord(el-pl)%w;ValWord oldp;ValWord oldsz;ValWord(rk+(pl+n2w 0))%w;ValWord(rl-pl)%w;ValWord ptr;ValWord size]=Some vs)in Args;rewrite(proj1 WORD_ADD_0)in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "_create_branch_from_two_leaves")=Some(List.map(fun k=>(strlit k,One))["k1";"l1";"v1";"vl1";"k2";"l2";"v2";"vl2"],(split_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(F1:Ych2 en h hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
{ exists(ek+pl)%w,(el-pl)%w,oldp,oldsz;unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exact(conj(YcLe s h hp live kinds ek el pl Old B1)OldRange)]]]]. }
assert(F2:Ych2 en h hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ exists(rk+pl)%w,(rl-pl)%w,ptr,size;unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exact(conj(YcLe s h hp live kinds rk rl pl Incoming B2)Range)]]]]. }
destruct(tracked_two_leaf_typed_paths start en z h hp live kinds arr count val M B Enter Pool F1 F2 Data Desc Room Run)as(-> &next&more&ks&Post&MoreData&MoreDesc&Live&ChildKind&Grow&Keep).
lazymatch type of End with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Loc:Ya after(strlit "ek")ek/\Ya after(strlit "pl")pl/\Ya after(strlit "br")hp).
{ unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Loc as(X&Y&Z).
destruct(tracked_typed_leaf_split_end start after u h next more ks ek pl hp arr count ret M B Site Post(Keep ek pl(YcLd s h hp live kinds ek el pl Old B1))Live X Y Z MoreData MoreDesc Room End)as(r&k&R&Age&nh&final&tags&Pf&Df&Vf&Member&Kr&Grow2&Keep2).
assert(Bound:w2n hp<=w2n r)by(destruct Age as[->| ->];[lia|destruct Post as(_&_&_&_&_&_&_&_&_&_&_&Blocks&_);pose proof(proj1 Blocks hp Live);lia]).
exists r,k;split;[exact R|split;[exact Bound|]];exists nh,final,tags;split;[exact Pf|split;[exact Df|split;[exact Vf|]]];split;[exact Member|split;[exact Kr|split]].
- intros n Member0;destruct(Grow n Member0)as(V1&K1);destruct(Grow2 n V1)as(V2&K2);split;[exact V2|congruence].
- intros a l Buf;exact(Keep2 _ _(Keep _ _ Buf)).
Qed.
End Qdrt.
Module Qdru.
Import QaTw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque guestAst evaluate Yi.
Import QaZ.
Import lemmas.
Import Qs0 QoR.
Import Parameters.
Import QoR Qvb QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr QaB QaL9 Qs0 Qax QaLC Qwu QaMG QaRJ QRE QaUL QaUH QaSz QgL Qdrq Qdro Qdr8 QaUP.
Lemma tracked_indexed_memory_frame `{pair_check:DescriptorPairCheck} {F}(s t:state 64 F)h live kinds arr count:memory t=memory s ->indexed_node_data s h live kinds ->Yhv s arr h count ->indexed_node_data t h live kinds/\Yhv t arr h count.
Proof.
intros W(V&Cache&E)D;split;[split;[rewrite W;exact V|split;[rewrite W;exact Cache|unfold YcfE in*;rewrite W;exact E]]|unfold Yhv;rewrite W;exact D].
Qed.
Theorem tracked_returning_leaf_types `{pair_check:DescriptorPairCheck} {F}(s t:state 64 F)h(hp:word64)live kinds n ptr len arr count ret:code s=Yi ->Ya s(strlit "node")n ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->YjO(w2n hp)live kinds ->live n ->kinds n=leaf_block ->indexed_node_data s h live kinds ->Yni h ptr len ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->w2n h<=w2n n ->evaluate(YQI,s)=(Some(panSem.Return ret),t) ->indexed_node_data t h live kinds/\Yhv t arr h count.
Proof.
intros C Nd P L Blocks In Kind Data Range Descs Room Low Run;apply YcJ2 in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&v&z&u&Args&Look&Compare&Tail& ->).
apply YcJ2 in Tail;rewrite C in Look.
pose proof(YPG(strlit "memeq")eq_refl vs pc ls rt Look(set_locals ls(dec_clock s))z _ C Compare)as Obs.
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Gz:memory entry=memory s)by(exact(f_equal fst Obs)).
assert(V:forall k w,k<>strlit "eq" ->Ya s k w ->Ya entry k w).
{ intros k w Ne W;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(tracked_indexed_memory_frame s entry h live kinds arr count Gz Data Descs)as(De&Ve).
unfold YcIw in Tail.
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(YaG p q entry u ret eq_refl Tail)as(m&A&Rest)end.
lazymatch type of Rest with evaluate(Seq ?p ?q,_)=_=>destruct(YaG p q m u ret eq_refl Rest)as(fin&B&End)end.
apply return_state in End;subst u.
exact(tracked_replace_indexed_node_data entry m fin h hp live kinds n 48(strlit "node")(strlit "vptr")(strlit "vlen")ptr len arr count Blocks In ltac:(rewrite Kind;reflexivity)De Range(V(strlit "node")n ltac:(discriminate)Nd)(V(strlit "vptr")ptr ltac:(discriminate)P)(V(strlit "vlen")len ltac:(discriminate)L)Ve Room Low A B).
Qed.
Theorem tracked_typed_matched_leaf `{pair_check:DescriptorPairCheck} {F}(s t:state 64 F)h hp live kinds n ptr len arr count ret:code s=Yi ->YdA s h hp live kinds ->live n ->kinds n=leaf_block ->Ya s(strlit "node")n ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->indexed_node_data s h live kinds ->Yni h ptr len ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YQI,s)=(Some(panSem.Return ret),t) ->ret=ValWord n/\tracked_retained_typed_root s t h hp live kinds n leaf_block arr count.
Proof.
intros C Pool In K Nd P L Data Range Descs Room E;pose proof Pool as(_&_&_&_&_&_&_&_&_&Above&_&Blocks&Graph&_).
pose proof(w2n_lt hp)as Limit;pose proof(proj1 Blocks n In)as Fit;rewrite K in Fit;cbn[Yc6]in Fit.
destruct(YcJ3 s t(w2n hp)kinds live n ptr len ret C ltac:(lia)Blocks In K Graph Nd P L E)as(R&G&Post).
destruct(YcJ4 s t n ptr len ret C Nd P L E)as(_&_&Frame).
assert(Offs:forall off,List.In off[48;56] ->off+8<=Yc6(kinds n) /\(Q61.Yu4(kinds n) ->off<>32/\off<>40)).
{ intros off[<-|[<-|[]]];rewrite K;split;[cbn;lia|intros;split;discriminate|cbn;lia|intros;split;discriminate]. }
assert(W:QaQ.Ywz(YcLJ n[48;56])(memory s)(memory t)).
{ intros a No;apply Frame;intro Eq;apply No;[exists 48|exists 56];split;[cbn;tauto|exact Eq|cbn;tauto|exact Eq]. }
destruct(Ycb0 s t h hp live kinds n[48;56]YQI _ Pool In Offs E G Post W)as(Pt&Keep).
destruct(tracked_returning_leaf_types s t h hp live kinds n ptr len arr count ret C Nd P L Blocks In K Data Range Descs Room ltac:(specialize(Above n In);lia)E)as(New&Ds).
split;[exact R|exists hp,live,kinds;split;[exact Pt|split;[exact New|split;[exact Ds|]]];split;[exact In|split;[exact K|auto]]].
Qed.
End Qdru.
Module Qdrv.
Import QaTw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Quu Qs0 QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr Q61 QaLx QRE QLW QaMQ Qa6H Qa6G QaMR QB3 QaMX Qwu QaUO QaUH QaUP QaSz QgL Qdrt Qdro Qdru Qdr8 QaUQ.
Theorem tracked_typed_leaf_prefix `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds ek el rk rl ptr size node arr count ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y3A s ->YdA s h hp live kinds ->YeC s h hp live kinds ek el ->YeC s h hp live kinds rk rl ->Ya s(strlit "ek")ek ->Ya s(strlit "el")el ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->live node ->kinds node=leaf_block ->Ya s(strlit "node")node ->indexed_node_data s h live kinds ->Yni h ptr size ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Y3A,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r/\w2n hp<=w2n r/\tracked_retained_typed_root s t h hp live kinds r k arr count.
Proof.
intros M B At Pool Old Incoming Ek El Rk Rl V VL Live Knd Node Data Range Descs Room E.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&u&Args&Look&Enter&Run&_&Site&End& ->).
pose proof(YN _ _(proj1 M)_ _ At)as C;rewrite C in Look.
pose proof(YPG(strlit "common_prefix_length")eq_refl vs pc ls rt Look(set_locals ls(dec_clock s))z _ C Run)as Obs.
change(extra.OPT_MMAP(eval s)[Var Local(strlit "ek");Var Local(strlit "el");Var Local(strlit "rk");Var Local(strlit "rl")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Ek,El,Rk,Rl in Args;injection Args as<-.
unfold lookup_code in Look;rewrite Qa6H.prefix_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Al:Ya en(strlit "al")el/\Ya en(strlit "bl")rl)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct(Yb1O en z el rl val C(proj1 Al)(proj2 Al)Run)as(pl& -> &B1&B2).
lazymatch type of End with evaluate(_,?st)=_=>set(after:=st)in*end.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&BE&_).
destruct(YSo s after h hp live kinds(f_equal fst Obs)(f_equal snd Obs)D BE)as(P&K).
assert(Params:Ya after(strlit "ek")ek/\Ya after(strlit "el")el/\Ya after(strlit "rk")rk/\Ya after(strlit "rl")rl/\Ya after(strlit "pl")pl/\Ya after(strlit "vptr")ptr/\Ya after(strlit "vlen")size)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8).
destruct Params as(X&Y&U&V0&Z&P0&L0).
assert(Nd:Ya after(strlit "node")node)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
destruct(tracked_indexed_memory_frame s after h live kinds arr count(f_equal fst Obs)Data Descs)as(Da&Va).
destruct(tracked_typed_leaf_split_binding start after u h hp live kinds ek el rk rl pl ptr size node arr count ret M B Site(P Pool)(K _ _ Old)(K _ _ Incoming)X Y U V0 Z P0 L0 B1 B2 Live Knd Nd Da Range Va Room End)as(r&kind&R&Age&nh&more&ks&Pf&Df&Vf&In&Kind&Grow&Keep).
exists r,kind;split;[exact R|split;[exact Age|]];exists nh,more,ks;split;[exact Pf|split;[exact Df|split;[exact Vf|]]];split;[exact In|split;[exact Kind|split;[exact Grow|intros a l Buf;exact(Keep _ _(K _ _ Buf))]]].
Qed.
Theorem tracked_insert_typed_leaf `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds node rk rl ptr size arr count ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn__insert_into_leaf)s ->YdA s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->YeC s h hp live kinds rk rl ->Ya s(strlit "node")node ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->indexed_node_data s h live kinds ->Yni h ptr size ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Yh guestFn__insert_into_leaf,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r/\(r=node \/w2n hp<=w2n r) /\tracked_retained_typed_root s t h hp live kinds r k arr count.
Proof.
intros M B At Pool In Kind Nz Incoming N Rk Rl V VL Data Range Descs Room E.
pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&Paths&High).
pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag.
destruct(memory s(node+n2w 32)%w)as[ek]eqn:K;destruct(memory s(node+n2w 40)%w)as[el]eqn:L.
assert(Path:Yu4(kinds node))by(left;exact Kind).
assert(Old:YeC s h hp live kinds ek el)by(split;[eapply YcKa;eassumption|exact(High node In Path ek el K L)]).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v&u&A&_&At1&E1& ->).
pose proof(YxK s node 32 ek v N K A)as ->.
set(a:=set_var(strlit "ek")(ValWord ek)s)in*.
assert(Na:Ya a(strlit "node")node)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 E1)as(v&z&A2&_&Site&Run& ->).
pose proof(YxK a node 40 el v Na L A2)as ->.
lazymatch type of Run with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Ls:Ya en(strlit "node")node/\Ya en(strlit "ek")ek/\Ya en(strlit "el")el/\Ya en(strlit "rk")rk/\Ya en(strlit "rl")rl/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size).
{ unfold en,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 9. }
destruct Ls as(Nd&Ek&El&X&Y&P&Ln).
change(evaluate(Seq YQI Y3A,en)=(Some(panSem.Return ret),z))in Run.
change(reached QG.entry_call start(Seq YQI Y3A)en)in Site.
pose proof(YN _ _(proj1 M)_ _ Site)as C.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YQI,en))as[[r|]mid]eqn:Probe.
- injection Run as -> <-;exists node,leaf_block;destruct(tracked_typed_matched_leaf en mid h hp live kinds node ptr size arr count ret C Pool In Kind Nd P Ln Data Range Descs Room Probe)as(R&New);exact(conj R(conj(or_introl eq_refl)New)).
- destruct(YcLx en mid C Probe)as(Mem&G&Loc).
pose proof(evaluate_invariants _ _ _ _ Probe)as(D&_&BE&_).
destruct(YSo en mid h hp live kinds Mem G D BE)as(PoolAfter&KeyAfter).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Probe))as Next.
assert(Args:Ya mid(strlit "ek")ek/\Ya mid(strlit "el")el/\Ya mid(strlit "rk")rk/\Ya mid(strlit "rl")rl/\Ya mid(strlit "vptr")ptr/\Ya mid(strlit "vlen")size)by(unfold Ya;rewrite Loc;auto 7).
destruct Args as(X1&Y1&X2&Y2&V1&V2).
assert(Nm:Ya mid(strlit "node")node)by(unfold Ya;rewrite Loc;exact Nd).
destruct(tracked_indexed_memory_frame en mid h live kinds arr count Mem Data Descs)as(Dm&Vm).
destruct(tracked_typed_leaf_prefix start mid z h hp live kinds ek el rk rl ptr size node arr count ret M B Next(PoolAfter Pool)(KeyAfter _ _ Old)(KeyAfter _ _ Incoming)X1 Y1 X2 Y2 V1 V2 In Kind Nm Dm Range Vm Room Run)as(r&tag&R&Age&nh&more&ks&Pf&Df&Vf&Member&Kr&Grow&Keep).
exists r,tag;split;[exact R|split;[right;exact Age|]];exists nh,more,ks;split;[exact Pf|split;[exact Df|split;[exact Vf|]]];split;[exact Member|split;[exact Kr|split;[exact Grow|intros a0 l Buf;exact(Keep _ _(KeyAfter _ _ Buf))]]].
Qed.
End Qdrv.
Module Qdrw.
Import QaTw.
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
Import QN QT QU Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIw.
Import QaSz QaSw QAr QaQ QyY Qsr Qdr8.
Import Parameters SourceSemantics.
Import alignment.
Import QaUI QaKR QOv QI2 QaCq QaUR.
Theorem invalidate_indexed_node {F}(s t:state 64 F)h(hp:word64)live kinds node:code s=Yi ->YjO(w2n hp)live kinds ->live node ->Ya s(strlit "node")node ->indexed_node_data s h live kinds ->evaluate(Y0c,s)=(None,t) ->indexed_node_data t h live kinds.
Proof.
intros C Blocks In N(Val&Cache&Edges)Run;split;[exact(Ycgx s t hp h node live kinds C Blocks In N Val Run)|].
split.
- intros n I;destruct(Cache n I)as(A&D&Len);split;[exact A|split;[exact D|]].
rewrite(proj2(Ybiw s t node C N Run));destruct(decide _);[vm_compute;discriminate|exact Len].
- assert(W:forall n off,live n ->32<=off ->off+8<=Yc6(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I Lo Hi;pose proof(proj1 Blocks node In);pose proof(proj1 Blocks n I);pose proof(YkQ(kinds node));pose proof(w2n_lt hp).
apply(YcEA s t node n(Yc6(kinds n))off C N Run);try lia.
destruct(decide(node=n))as[Eq|Ne];[left;exact Eq|right;unfold Ybez;destruct(proj2 Blocks node n In I Ne);lia]. }
intros n I;specialize(Edges n I);destruct(kinds n)eqn:K;try exact Edges.
+rewrite W;[exact Edges|exact I|lia|rewrite K;cbn;lia].
+intros i B;unfold Ylm,QyY.slot_address;rewrite W;[exact(Edges i B)|exact I|lia|rewrite K;change(32+i*8+8<=176);lia].
Qed.
End Qdrw.
Module Qdrx.
Import QaTw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaC Qk6 QQ.
Import lemmas.
Import Quu QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgX QaC QgM.
Import QaX QAT QbX QAr QRE QR5 QgM Qa6E QSg Quu QaMZ QaUQ QaUR QaUH QaSz QgL QaSw Qdrv Qdrw Qdro Qdr8 QaUS.
Lemma tracked_assign_typed_leaf `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds node dst x y vp vl rk rl ptr size arr count:let args:=[Var Local(strlit "node");x;y;vp;vl]in let call:=panLang.Call(Some(Some(Local,dst),None))(strlit "_insert_into_leaf")args in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start call s ->YdA s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Ya s(strlit "node")node ->YeC s h hp live kinds rk rl ->eval s x=Some(ValWord rk) ->eval s y=Some(ValWord rl) ->eval s vp=Some(ValWord ptr) ->eval s vl=Some(ValWord size) ->indexed_node_data s h live kinds ->Yni h ptr size ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->evaluate(call,s)=(None,t) ->exists r tag,Ya t dst r/\(r=node \/w2n hp<=w2n r) /\tracked_retained_typed_root s t h hp live kinds r tag arr count.
Proof.
intros args call M B At Pool In Kind Nz N Buf X Y V VL Data Range Descs Room E.
destruct(YqI _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&L&Run& ->).
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact L|eapply YB6;exact E]]]. }
unfold args in Args;cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "node")))with(FLOOKUP(locals s)(strlit "node"))in Args;rewrite N in Args.
rewrite X,Y,V,VL in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "_insert_into_leaf")=Some(List.map(fun k=>(strlit k,One))["node";"rk";"rl";"vptr";"vlen"],(Yh guestFn__insert_into_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YN _ _(proj1 M)_ _ At),D in L;destruct(_&&_)%bool eqn:Sh in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Params:Ya en(strlit "node")node/\Ya en(strlit "rk")rk/\Ya en(strlit "rl")rl/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct Params as(Nd&K&Ln&P&Sz).
destruct(tracked_insert_typed_leaf start en z h hp live kinds node rk rl ptr size arr count v M B Site Pool In Kind Nz Buf Nd K Ln P Sz Data Range Descs Room Run)as(r&tag& -> &Age&Post).
exists r,tag;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact(conj Age Post)].
Qed.
Theorem tracked_typed_leaf_dispatch `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds node key len level ptr size arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yqt s ->YdA s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Ya s(strlit "node")node ->YeC s h hp live kinds(key+level)%w(len-level)%w ->Yk0 s key len level ptr size ->indexed_node_data s h live kinds ->Yni h ptr size ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Yqt,s)=(None,t) ->exists r tag,Ya t(strlit "r")r/\(r=node \/w2n hp<=w2n r) /\tracked_retained_typed_root s t h hp live kinds r tag arr count/\ (forall k w,k<>strlit "r" ->k<>strlit "k" ->Ya s k w ->Ya t k w).
Proof.
intros M B At Pool In Kind Nz N Buf(Ky&Ln&Le&V&VL)Data Range Descs Room E;pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&_);pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag;change(theWord(memory s node)=n2w 1)in Tag;pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof(branch_guard s _ node(n2w 0)N)as G;destruct(bool_decide(node=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
let p:=eval hnf in Yqt in lazymatch p with If ?g ?yes ?no=>change(evaluate(If g yes no,s)=(None,t))in E;pose proof(reached_child _ _ _ _ _ _ At(branch_run g yes no s _ G))as AtK end.
rewrite(Ynk _ _ _ _ G)in E;destruct(YwI _ _ _ _ _ _ _ _ AtK E)as(val&z&Read&Inner&Run& ->).
assert(Cell:memory s(node+n2w 0)%w=Word(n2w 1)).
{ rewrite(proj1 WORD_ADD_0),<-Tag;destruct(memory s node);reflexivity. }
pose proof(YxK s node 0(n2w 1)val N Cell Read)as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ya5 _ _ _ _ Run)as(x&Reject&Rest).
assert(K:Ya en(strlit "k")(n2w 1))by reflexivity.
destruct(YcHD en x(n2w 1)C K Reject)as(_& ->).
pose proof(reached_child _ _ _ _ _ _ Inner(seq_right_run _ _ _ _ Reject))as AtSeq.
destruct(Ya5 _ _ _ _ Rest)as(u&W&Choice).
pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ W))as AtIf.
assert(Ne:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(YcLz en u h hp live kinds node C Pool In Ne W)as(Post&Loc&KeepBuf).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Loc;exact Ne).
assert(Ku:Ya u(strlit "k")(n2w 1))by(unfold Ya;rewrite Loc;exact K).
pose proof(branch_guard u _(n2w 1)(n2w 1)Ku)as Test;rewrite(Yrw _ _ _ _ Test)in Choice.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run _ _ _ u _ Test))as Call.
assert(Args:Yk0 u key len level ptr size).
{ unfold Yk0,Ya;rewrite Loc;unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(Uk&Ul&Ue&Uv&Uvl).
assert(X:eval u(Op asm.Add[Var Local(strlit "key");Var Local(strlit "level")])=Some(ValWord(key+level)%w))by(cbn[eval extra.OPT_MMAP];rewrite Uk,Ue;cbn;rewrite(proj1 WORD_ADD_0);reflexivity).
assert(Y:eval u(Op asm.Sub[Var Local(strlit "klen");Var Local(strlit "level")])=Some(ValWord(len-level)%w))by(cbn[eval extra.OPT_MMAP];rewrite Ul,Ue;reflexivity).
pose proof Pool as(_&_&_&_&_&_&_&_&_&Above&_&Blocks&_).
pose proof(invalidate_indexed_node en u h hp live kinds node C Blocks In Ne Data W)as Du.
pose proof(proj1 Blocks node In)as Fit;pose proof(YkQ(kinds node))as Minimum;pose proof(w2n_lt hp)as Limit.
pose proof(Ych4 en u h arr count node C Ne Descs Room ltac:(specialize(Above node In);lia)ltac:(lia)W)as Vu.
destruct(tracked_assign_typed_leaf start u z h hp live kinds node(strlit "r")_ _ _ _ _ _ ptr size arr count M B Call Post In Kind Nz Nu(KeepBuf _ _ Buf)X Y Uv Uvl Du Range Vu Room Choice)as(r&tag&R&Age&nh&more&ks&Pf&Df&Vf&Member&KindR&Grow&Bf).
exists r,tag;split;[apply YcJ;[discriminate|exact R]|split;[exact Age|split]].
{ exists nh,more,ks;split;[exact Pf|split;[exact Df|split;[exact Vf|]]];split;[exact Member|split;[exact KindR|split;[exact Grow|intros a l H;exact(Bf _ _(KeepBuf _ _ H))]]]. }
intros k w Kr Kk H;apply YcJ;[congruence|].
destruct(YqI _ _ _ _ _ Choice)as(vs&pc&ls&rt&v&fin&_&_&_& ->).
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
End Qdrx.
Module Qdry.
Import QaTw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaC Qk6 QQ.
Import lemmas.
Import Qd0 QoR Qjb.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QaC QgM.
Import QaX QAT QbX QAr QRE QgM QaMZ Qns Qnm QdH QoM QbC Qa6Q Qd0 Qa1 Qgh QaUS QaUE QaU5 QaSz QgL Qdrx Qdrl Qdrg Qdr8 QaUT.
Theorem tracked_typed_leaf_root_row `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds node key len level ptr size arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ydi s ->Ya s(strlit "node")node ->Ya s(strlit "slot")(n2w 0) ->YdA s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->YeC s h hp live kinds(key+level)%w(len-level)%w ->Yk0 s key len level ptr size ->indexed_node_data s h live kinds ->Yni h ptr size ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Ydi,s)=(None,t) ->tracked_typed_null_row_result t h arr count.
Proof.
intros M B At N Sl Pool In Kind Nz Buf(K&L&Lv&V&VL)Data Range Descs Room E.
unfold Ydi,outer_step in At,E;cbn[first_loop Yh guestFn__mpt_insert_node body]in At,E.
do 4(let v:=fresh "v" in let u:=fresh "u" in let Next:=fresh "Next" in let Body:=fresh "Body" in destruct(YwI _ _ _ _ _ _ _ _ At E)as(v&u&_&Next&Body& ->);clear At E;rename Next into At;rename Body into E).
destruct(Ya5 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya5 _ _ _ _ Rest)as(last&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as ChoSite.
destruct(Yc5 _ _ _ _ Reset)as(vr& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Params:Ya en(strlit "node")node/\Ya en(strlit "slot")(n2w 0) /\Yk0 en key len level ptr size).
{ unfold en,Yk0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Params as(Nd&Slot&Keys).
destruct(tracked_typed_leaf_dispatch start en last h hp live kinds node key len level ptr size arr count M B ChoSite Pool In Kind Nz Nd Buf Keys Data Range Descs Room Choice)as(r&tag&R&_& (next&more&ks&Pnew&Dnew&Vnew&Member&_) &Keep).
pose proof(evaluate_code_invariant _ _ _ _ Choice)as Code.
assert(Ready:returned_node_fields last h r/\Yhv last arr h count)by(split;[apply returned_field_snapshot;exists next,more,ks;exact(conj Pnew(conj Dnew(or_intror Member)))|exact Vnew]).
destruct(tracked_typed_null_relink last _ h arr count r ltac:(rewrite Code;exact(YN _ _(proj1 M)_ _ ChoSite)) (Keep(strlit "slot") (n2w 0)ltac:(discriminate)ltac:(discriminate)Slot)R Ready(Keep(strlit "go") (n2w 0)ltac:(discriminate)ltac:(discriminate)eq_refl)Tail)as(root&Res&Post&Off).
exists root;split;[repeat apply YcJ;try discriminate;exact Res|split;[exact Post|unfold inactive in*;repeat apply YcJ;try discriminate;exact Off]].
Qed.
Lemma tracked_one_typed_leaf_row `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds node key len level ptr size arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(While Yd1 Ydi)s ->Ya s(strlit "node")node ->Ya s(strlit "slot")(n2w 0) ->Ya s(strlit "go")(n2w 1) ->YdA s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->YeC s h hp live kinds(key+level)%w(len-level)%w ->Yk0 s key len level ptr size ->indexed_node_data s h live kinds ->Yni h ptr size ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->evaluate(While Yd1 Ydi,s)=(None,t) ->tracked_typed_null_row_result t h arr count.
Proof.
intros M B At Nd Slot Go Pool In Kind Nz Buf Keys Data Range Descs Room E;assert(G:eval s Yd1=Some(ValWord(n2w 1)))by(cbn[Yd1 Yvt eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(Ydi,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(YfU Ydi eq_refl _ _ _ Row)as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start Ydi(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(tracked_typed_leaf_root_row start(dec_clock s)u h hp live kinds node key len level ptr size arr count M B Site Nd Slot Pool In Kind Nz Buf Keys Data Range Descs Room Row)as(r&R&Ready&Off).
assert(Stop:eval u Yd1=Some(ValWord(n2w 0)))by(unfold inactive,Ya in Off;cbn[Yd1 Yvt eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as<-;exists r;auto.
Qed.
Theorem tracked_typed_leaf_root_insertion `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds node key len level ptr size arr count ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn__mpt_insert_node)s ->Ya s(strlit "node")node ->YdA s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->YeC s h hp live kinds(key+level)%w(len-level)%w ->Yk0 s key len level ptr size ->indexed_node_data s h live kinds ->Yni h ptr size ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Yh guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\returned_node_fields t h r/\Yhv t arr h count.
Proof.
intros M B At Nd Pool In Kind Nz Buf Keys Data Range Descs Room Run;rewrite insertion_prologue_checked in Run,At;unfold Yb2B,Yb2A in Run,At.
do 3(lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_=>let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&Read&BodyRun& ->);injection Read as<-;pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl))as Next;clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
unfold Yb29 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While Yd1 Ydi,entry))as[[o|]u]eqn:Loop.
- injection Run as ->_;exact(False_rect _(YfU(While Yd1 Ydi)eq_refl _ _ _ Loop)).
- pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Site.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd).
assert(Args:Yk0 entry key len level ptr size)by(unfold entry,Yk0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
destruct(tracked_one_typed_leaf_row start entry u h hp live kinds node key len level ptr size arr count M B Site N ltac:(reflexivity)ltac:(reflexivity)Pool In Kind Nz Buf Args Data Range Descs Room Loop)as(r&R&Ready&Off).
destruct(YmR u _(Var Local(strlit "result"))r ret R Run)as(-> & ->);exists r;auto.
Qed.
End Qdry.
Module Qdrz.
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
Import QN QT Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIw.
Import QaTk QAr Qr9 QaQ QdrU QaM5 QaM0 QRE QaSz QaTl Qdr8 QaUU.
Theorem buffered_typed_root {F}(s:state 64 F)h root:YL7 s h ->typed_root_handle s h ->memory s h=Word root ->exists key len hp live kinds,FLOOKUP(locals s)(strlit "nk")=Some(RStruct[ValWord key;ValWord len]) /\ YdA s h hp live kinds/\(indexed_node_data s h live kinds/\YfX live root) /\YeC s h hp live kinds key len.
Proof.
intros Enc(hp1&r1&nodes&tags& (_&_&_&_&_&_&_&_&_&_&_&_&TypedGraph&_) & (Value&Cache&Edges) &Cell1&Vr)Cell.
destruct(YcKr s h Enc)as(key&len&Pair&hp&out&dst&r&sec&live&kinds& (Hp&Out&Dst&Room&Low&Dlow&High& (Cr&Sec) &Blocks&Graph&Valid&Paths&Height) & (Slice&Away) &Upper).
rewrite Cell in Cr,Cell1;injection Cr as<-;injection Cell1 as<-;clear Cell.
set(both:=fun n=>live n/\nodes n).
assert(K:forall n,both n ->kinds n=tags n).
{ intros n(A&B);pose proof(proj1(Graph n A))as T;pose proof(proj1(TypedGraph n B))as U;rewrite T in U.
destruct(kinds n), (tags n);try reflexivity;discriminate. }
assert(G:holds(Ylx kinds both)(memory s)).
{ intros n I;destruct I as(A&B);destruct(Graph n A)as(Tag&L);destruct(TypedGraph n B)as(_&R).
split;[exact Tag|];rewrite<-(K n(conj A B))in R;unfold YET in*;destruct(kinds n);try exact Logic.I.
- apply YcgF;assumption.
- intros i LT;apply YcgF;auto. }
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
+exact(YcgF live nodes root Valid Vr).
- split;[split;[exact Slice|]|exact Upper].
intros a Cell(n&I&Bound);apply(Away a Cell);exists n;exact(conj(proj1 I)Bound).
Qed.
End Qdrz.
Module Qds0.
Import QaOO QaTw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ Qk6 QQ.
Import lemmas.
Import Quu QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgX QgM.
Import QaX QAT QbX QAr Q8T QRE Qaj QgM Qa6E QSg Quu QaP3 QaMZ Qa6I QaLf Qdb QbC QaUP QaUL QaUR QaSz QaSw QgL Qdru Qdrq Qdrw Qdr8 QaUW.
Lemma tracked_typed_branch_choice `{pair_check:DescriptorPairCheck} {F}(s t:state 64 F)h hp live kinds node key len level ptr size arr count:code s=Yi ->YdA s h hp live kinds ->live node ->kinds node=branch_block ->Ya s(strlit "node")node ->Yk0 s key len level ptr size ->indexed_node_data s h live kinds ->Yni h ptr size ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Yb1T,s)=(None,t) ->indexed_node_data t h live kinds/\Yhv t arr h count.
Proof.
intros C Pool In Kind N(K&Len&Lv&P&V)Data Range Desc Room E.
let p:=eval hnf in Yb1T in change(evaluate(p,s)=(None,t))in E.
pose proof(Yb1Y s _ _ level len Lv Len)as G;destruct(bool_decide(level=len))eqn:Side.
- rewrite(Yrw _ _ _ _ G)in E;destruct(Ya5 _ _ _ _ E)as(u&A&Tail);destruct(Ya5 _ _ _ _ Tail)as(z&B&Save).
destruct Pool as(_&_&_&_&_&_&_&_&_&Above&_&Blocks&_).
destruct(Yc5 _ _ _ _ Save)as(x&_& ->).
exact(tracked_replace_indexed_node_data s u z h hp live kinds node 160(strlit "node")(strlit "vptr")(strlit "vlen")ptr size arr count Blocks In ltac:(rewrite Kind;reflexivity)Data Range N P V Desc Room ltac:(specialize(Above node In);lia)A B).
- rewrite(Ynk _ _ _ _ G)in E;change(evaluate(YcK4,s)=(None,t))in E.
pose proof(YgH no_reads(@Yh3 F)YcK4 eq_refl s t None C E)as Obs.
exact(tracked_indexed_memory_frame s t h live kinds arr count(f_equal fst Obs)Data Desc).
Qed.
Theorem framed_tracked_typed_branch_dispatch(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds node key len level ptr size hdr arr count:mapped start ->reached QG.entry_call start Yqt s ->YdA s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->Ya s(strlit "node")node ->YeC s h hp live kinds key len ->Yk0 s key len level ptr size ->w2n level<=w2n len ->Ya s(strlit "go")(n2w 0) ->w2n hdr<=w2n h ->(YkA track)s hdr ->indexed_node_data s h live kinds ->Yni h ptr size ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Yqt,s)=(None,t) ->indexed_node_data t h live kinds/\Yhv t arr h count.
Proof.
intros M At Pool In Kind Nz N Buf(Ky&Ln&Le&V&VL)Bound Go Low Table Data Range Descs Room E;pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&_);pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag;change(theWord(memory s node)=n2w 3)in Tag;pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof(branch_guard s _ node(n2w 0)N)as G;destruct(bool_decide(node=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
let p:=eval hnf in Yqt in lazymatch p with If ?g ?yes ?no=>change(evaluate(If g yes no,s)=(None,t))in E;pose proof(reached_child _ _ _ _ _ _ At(branch_run g yes no s _ G))as AtK end.
rewrite(Ynk _ _ _ _ G)in E;destruct(YwI _ _ _ _ _ _ _ _ AtK E)as(val&z&Read&Inner&Run& ->).
assert(Cell:memory s(node+n2w 0)%w=Word(n2w 3)).
{ rewrite(proj1 WORD_ADD_0),<-Tag;destruct(memory s node);reflexivity. }
pose proof(YxK s node 0(n2w 3)val N Cell Read)as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ya5 _ _ _ _ Run)as(x&Reject&Rest).
assert(K:Ya en(strlit "k")(n2w 3))by reflexivity.
destruct(YcHD en x(n2w 3)C K Reject)as(_& ->).
pose proof(reached_child _ _ _ _ _ _ Inner(seq_right_run _ _ _ _ Reject))as AtSeq.
destruct(Ya5 _ _ _ _ Rest)as(u&W&Choice).
pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ W))as AtIf.
assert(Ne:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
assert(Own:path_returned_root en h node)by(apply Y3Y;exists hp,live,kinds;exact(conj Pool(or_intror In))).
pose proof((YcX4 track)en u hdr h node C Own Nz Ne Low Table W)as Tu.
destruct(YcLz en u h hp live kinds node C Pool In Ne W)as(Post&Loc&KeepBuf).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Loc;exact Ne).
assert(Ku:Ya u(strlit "k")(n2w 3))by(unfold Ya;rewrite Loc;exact K).
pose proof(branch_guard u _(n2w 3)(n2w 1)Ku)as T1;pose proof(branch_guard u _(n2w 3)(n2w 2)Ku)as T2.
rewrite(Ynk _ _ _ _ T1),(Ynk _ _ _ _ T2)in Choice.
assert(Args:Yk0 u key len level ptr size)by(unfold Yk0,Ya;rewrite Loc;unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(Off:Ya u(strlit "go")(n2w 0))by(unfold Ya;rewrite Loc;exact Go).
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ W);exact C).
pose proof Pool as(_&_&_&_&_&_&_&_&_&Above&_&Blocks&_).
pose proof(invalidate_indexed_node en u h hp live kinds node C Blocks In Ne Data W)as Du.
pose proof(proj1 Blocks node In)as Fit;pose proof(YkQ(kinds node))as Min;pose proof(w2n_lt hp)as Lim.
pose proof(Ych4 en u h arr count node C Ne Descs Room ltac:(specialize(Above node In);lia)ltac:(lia)W)as Vu.
exact(tracked_typed_branch_choice u z h hp live kinds node key len level ptr size arr count Cu Post In Kind Nu Args Du Range Vu Room Choice).
Qed.
End Qds0.
Module Qds1.
Import QaOO QaTw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaN Qk6 QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QaN QgM.
Import QaX QAT QbX QgM Qa6E Qns QdH QbC QaQx QaQy QaMZ QRE QAr QaUW QaUP QgL QaSz Qds0 Qdru Qdr8 QaUX.
Theorem framed_tracked_typed_root_branch_row(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr node key len level ptr size arr count:mapped start ->reached QG.entry_call start Ydi s ->YdA s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Ya s(strlit "slot")(n2w 0) ->YeC s h hp live kinds key len ->Yk0 s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(YkA track)s hdr ->indexed_node_data s h live kinds ->Yni h ptr size ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Ydi,s)=(None,t) ->indexed_node_data t h live kinds/\Yhv t arr h count.
Proof.
intros M At Pool In Kind Nz Node Slot Buf Keys Bound Low Table Data Range Descs Room E.
do 4(let val:=fresh "value" in let fin:=fresh "after" in destruct(YwI _ _ _ _ _ _ _ _ At E)as(val&fin&_&Next&Inner& ->);clear E At;rename Inner into E;rename Next into At).
destruct(Ya5 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya5 _ _ _ _ Rest)as(z&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as Site.
destruct(Yc5 _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:Yk0 en key len level ptr size)by(unfold en,Yk0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
destruct((Yca2 track)start en z h hp live kinds node key len level ptr size hdr M Site Pool In Kind Nz Nd Buf Args Bound eq_refl Low Table Choice)as(Pz&Tz&Bz&R&Action).
assert(Zero:Ya z(strlit "slot")(n2w 0)).
{ unfold Ya;rewrite(Ybg(strlit "slot")Yqt eq_refl _ _ _ Choice I);unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Slot. }
assert(C:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(YN _ _(proj1 M)_ _ Site)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in*end.
destruct(Yca3 z fin node C Zero R Tail)as(Res&Mem&Gl&Select).
destruct((framed_tracked_typed_branch_dispatch track)start en z h hp live kinds node key len level ptr size hdr arr count M Site Pool In Kind Nz Nd Buf Args Bound eq_refl Low Table Data Range Descs Room Choice)as(Dz&Vz).
exact(tracked_indexed_memory_frame z fin h live kinds arr count Mem Dz Vz).
Qed.
End Qds1.
Module Qds2.
Import QaOO QaTw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qr9.
Import Parameters.
Import Qr9 QoR QgM.
Import QaX QAT QbX QAr QRE QgV.
Import QaPm QaPn QaR0 Qa6F QaUJ QaSz QaRA Qdrp Qdr8 QaUY.
Theorem framed_tracked_typed_interior_tail(track:bool) `{pair_check:DescriptorPairCheck} {F}(s t:state 64 F)h hp live kinds hdr parent slot r arr count:code s=Yi ->YdA s h hp live kinds ->(YkA track)s hdr ->w2n hdr<=w2n h ->live parent ->Ych5(kinds parent)parent slot ->YfX live r ->r<>parent ->Ya s(strlit "slot")slot ->Ya s(strlit "r")r ->indexed_node_data s h live kinds ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YUl,s)=(None,t) ->YdA t h hp live kinds/\indexed_node_data t h live kinds/\Yhv t arr h count/\(YkA track)t hdr/\ (forall k l,YeC s h hp live kinds k l ->YeC t h hp live kinds k l) /\ (forall root,Ya s(strlit "result")root ->Ya t(strlit "result")root) /\memory t slot=Word r/\ forall next child,Ya s(strlit "next_slot")next ->Ya s(strlit "next_node")child ->Ya t(strlit "slot")next/\Ya t(strlit "node")child.
Proof.
intros C P T Low In Link Child Ne Sl R Data Descs Size E.
assert(Slot:YZ8 live kinds slot)by(exists parent;exact(conj In Link)).
destruct((Ycam track)s t h hp live kinds hdr slot r C P T Low Slot Child Sl R E)as(Pt&Tt&Buf&Res&Cell&Away&Next).
assert(W:forall a,memory t a=if decide(a=slot)then Word r else memory s a)by(intros;destruct(decide _)as[->|D];[exact Cell|exact(Away _ D)]).
destruct P as(_&_&_&_&_&_&_&_&_&Above&_&Blocks&_).
assert(Off:exists off,slot=(parent+n2w off)%w/\32<=off/\off+8<=Yc6(kinds parent)).
{ destruct Link as[(K& ->)|(K&i&L& ->)];[exists 48;split;[reflexivity|rewrite K;change(32<=48/\48+8<=56);lia]|exists(32+i*8);split;[reflexivity|rewrite K;change(32<=32+i*8/\32+i*8+8<=176);lia]]. }
destruct Off as(off&Eq&Lo&Hi);assert(S:Y4A kinds live slot).
{ exists parent;split;[exact In|right];destruct Link as[(K&L)|(K&i&Lim&L)];rewrite K;[exact L|exists i;auto]. }
rewrite Eq in S,W.
destruct(tracked_write_indexed_child s t h hp live kinds parent off r arr count Blocks In Lo Hi S Ne W Data Descs Size ltac:(specialize(Above parent In);lia))as(Dt&Vt).
exact(conj Pt(conj Dt(conj Vt(conj Tt(conj Buf(conj Res(conj Cell Next))))))).
Qed.
End Qds2.
Module Qds3.
Import QaOO QaTw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaN Qk6 QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QaN QgM.
Import QaX QAT QbX QgM Qa6E Qns QdH QbC QaQx QaMZ QRE QAr QaR0 Qsr QaUY QaUW QaSz QgL Qds2 Qds0 Qdr8 QaUZ.
Lemma loaded_child_apart {F}(s:state 64 F)h live kinds parent slot child:indexed_node_data s h live kinds ->live parent ->Ych5(kinds parent)parent slot ->memory s slot=Word child ->child<>parent.
Proof.
intros(_&_&E)In[(K& ->)|(K&i&B& ->)]Cell;specialize(E parent In);rewrite K in E.
- rewrite Cell in E;exact E.
- specialize(E i B);unfold Ylm in E;rewrite Cell in E;exact E.
Qed.
Theorem framed_tracked_typed_interior_branch_row(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr root oldslot node key len level ptr size arr count:mapped start ->reached QG.entry_call start Ydi s ->YdA s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Ya s(strlit "slot")oldslot ->Ya s(strlit "result")root ->YZ8 live kinds oldslot ->memory s oldslot=Word node ->YeC s h hp live kinds key len ->Yk0 s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(YkA track)s hdr ->indexed_node_data s h live kinds ->Yni h ptr size ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Ydi,s)=(None,t) ->indexed_node_data t h live kinds/\Yhv t arr h count.
Proof.
intros M At Pool In Kind Nz Node Slot Root Parent Old Buf Keys Bound Low Table Data Range Desc Room E.
do 4(let val:=fresh "value" in let fin:=fresh "after" in destruct(YwI _ _ _ _ _ _ _ _ At E)as(val&fin&_&Next&Inner& ->);clear E At;rename Inner into E;rename Next into At).
destruct(Ya5 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya5 _ _ _ _ Rest)as(z&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as Site.
destruct(Yc5 _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:Yk0 en key len level ptr size)by(unfold en,Yk0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
destruct((Yca2 track)start en z h hp live kinds node key len level ptr size hdr M Site Pool In Kind Nz Nd Buf Args Bound eq_refl Low Table Choice)as(Pz&Tz&Bz&R&Action).
destruct((framed_tracked_typed_branch_dispatch track)start en z h hp live kinds node key len level ptr size hdr arr count M Site Pool In Kind Nz Nd Buf Args Bound eq_refl Low Table Data Range Desc Room Choice)as(Dz&Vz).
assert(Sz:Ya z(strlit "slot")oldslot/\Ya z(strlit "result")root).
{ split;unfold Ya;[rewrite(Ybg(strlit "slot")Yqt eq_refl _ _ _ Choice I)|rewrite(Ybg(strlit "result")Yqt eq_refl _ _ _ Choice I)];unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption. }
assert(C:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(YN _ _(proj1 M)_ _ Site)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in*end.
destruct Parent as(parent&Ip&Link).
pose proof(loaded_child_apart s h live kinds parent oldslot node Data Ip Link Old)as Ne.
destruct((framed_tracked_typed_interior_tail track)z fin h hp live kinds hdr parent oldslot node arr count C Pz Tz Low Ip Link(or_intror In)Ne(proj1 Sz)R Dz Vz Room Tail)as(_&Df&Vf&_).
exact(conj Df Vf).
Qed.
End Qds3.
Module Qds4.
Import QaOO QaTw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX Q0W Qax QR5 QgM.
Import asm.
Import QaM8 QAr QaPd QaMP QaMJ QRE QaUB QaSz QgL QaUH Qac Qdri Qdr8 Qdro QaUa.
Theorem framed_tracked_assigning_typed_index_leaf(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr key len level dst p l arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")YcKy)s ->YdA s h hp live kinds ->YeC s h hp live kinds key len ->w2n hdr<=w2n h ->(YkA track)s hdr ->Ya s(strlit "key")key ->Ya s(strlit "klen")len ->Ya s(strlit "level")level ->w2n level<=w2n len ->Ya s(strlit "vptr")p ->Ya s(strlit "vlen")l ->Yni h p l ->indexed_node_data s h live kinds ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->evaluate(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")YcKy,s)=(None,t) ->Ya t dst hp/\tracked_retained_typed_root s t h hp live kinds hp leaf_block arr count/\(YkA track)t hdr.
Proof.
intros M B Site Pool Buffer Low Table K L Lv Bound Pt0 Vl0 Range Data Descs Room E;destruct(YqI _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Leaf& ->).
assert(At:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Site|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YB6;exact E]]]. }
unfold YcKy in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite K,Lv,L in Args.
rewrite Pt0,Vl0 in Args.
change(Some[ValWord(key+(level+n2w 0))%w;ValWord(len-level)%w;ValWord p;ValWord l]=Some vs)in Args.
rewrite(proj1 WORD_ADD_0)in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ Site),D in Look.
destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Leaf with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Sc:forall k,List.In k(List.map strlit["nib";"nlen";"vptr";"vlen"]) ->exists w,Ya entry k w).
{ intros k[<-|[<-|[<-|[<-|[]]]]];unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;eexists;reflexivity. }
assert(Ni:Ya entry(strlit "nib")(key+level)%w/\Ya entry(strlit "nlen")(len-level)%w)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
assert(P2:Ya entry(strlit "vptr")p/\Ya entry(strlit "vlen")l)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct P2 as(Pt&Vl).
pose proof(YcLe s h hp live kinds key len level Buffer Bound)as Suffix.
destruct((YcY2 track)start entry z h hp live kinds hdr(key+level)%w(len-level)%w p l v M B At Pool Suffix Low Table(proj1 Ni)(proj2 Ni)Pt Vl Leaf)as(R&_&Tab&_).
destruct(YcLO start entry z h hp live kinds(key+level)%w(len-level)%w p l v M B At Pool Suffix(proj1 Ni)(proj2 Ni)Pt Vl Leaf)as(_&Pz&Bz).
pose proof Pool as(_&_&_&Heap&_&_&Fit&_&_&_&_&Blocks&_).
destruct(YN3 start entry(Yh guestFn_node_new_leaf)M B eq_refl At)as(base&PH&Lo&Cap&Al).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in PH;rewrite Heap in PH;injection PH as<-.
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(fresh_indexed_leaf_data entry z h hp live kinds _ _ p l v Me Heap(conj Lo Cap)Al ltac:(lia)Blocks Data Range(proj1 Ni)(proj2 Ni)Pt Vl Leaf)as(_&New).
assert(SC:YAw(List.map strlit["nib";"nlen";"vptr";"vlen"])entry)by(intros name Hit;destruct(Sc name Hit)as(w&Val);eexists;exact Val).
pose proof(Y5G entry z hp v(proj1 Me)Heap Cap SC Leaf)as Fresh.
pose proof(Ycgu entry z h hp arr count 64 v Fresh Descs Room ltac:(lia))as Dz.
subst v;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|split;[|exact Tab]].
exists(Yac hp(n2w 64)),(fun x=>live x \/x=hp),(Ygy kinds hp leaf_block).
split;[exact Pz|split;[exact New|split;[exact Dz|split;[right;reflexivity|split]]]].
- unfold Ygy;destruct(decide _);congruence.
- split;[|exact Bz];intros n In;split;[left;exact In|unfold Ygy;destruct(decide _)as[->|_];[pose proof(proj1 Blocks hp In);destruct(kinds hp);cbn[Yc6]in*;lia|reflexivity]].
Qed.
End Qds4.
Module Qds5.
Import QaOO QaTw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaN QaC Qk6 QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgX QaC QaN QgM.
Import QaX QAT QbX QgM Qa6F QgX Qns QdH QbC QaMZ QRE QAr QaR0 QaM8 QaU1 QaUY QaUa QaSz QgL QaSw Qdrd Qds2 Qds4 Qdr8 QaUb.
Theorem framed_tracked_typed_interior_null_row(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr root slot key len level ptr size arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ydi s ->YdA s h hp live kinds ->live root ->Ya s(strlit "node")(n2w 0) ->Ya s(strlit "slot")slot ->Ya s(strlit "result")root ->YZ8 live kinds slot ->YeC s h hp live kinds key len ->Yk0 s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(YkA track)s hdr ->indexed_node_data s h live kinds ->Yni h ptr size ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Ydi,s)=(None,t) ->Ya t(strlit "go")(n2w 0) /\Ya t(strlit "result")root/\typed_returned_node t h root/\Yhv t arr h count/\(YkA track)t hdr.
Proof.
intros M Base At Pool In Node Slot Root Parent Buf Keys Bound Low Table Data Range Descs Room E.
do 4(let val:=fresh "value" in let fin:=fresh "after" in destruct(YwI _ _ _ _ _ _ _ _ At E)as(val&fin&_&Next&Inner& ->);clear E At;rename Inner into E;rename Next into At).
destruct(Ya5 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya5 _ _ _ _ Rest)as(z&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as Site.
destruct(Yc5 _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Nd:Ya en(strlit "node")(n2w 0))by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:Yk0 en key len level ptr size)by(unfold en,Yk0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
pose proof(branch_guard en _(n2w 0)(n2w 0)Nd)as Test;rewrite(Yrw _ _ _ _ Test)in Choice.
pose proof(reached_child _ _ _ _ _ _ Site(branch_run _ _ _ en _ Test))as Leaf.
destruct Args as(K&Len&Lv&V&VL).
destruct((framed_tracked_assigning_typed_index_leaf track)start en z h hp live kinds hdr key len level(strlit "r")ptr size arr count M Base Leaf Pool Buf Low Table K Len Lv Bound V VL Range Data Descs Room Choice)as(R& (nh&more&ks&Pz&Dz&Vz&Fresh&_&Grow&_) &Tz).
assert(Kept:forall k w,framed k(panLang.Call(Some(Some(Local,strlit "r"),None))(strlit "node_new_leaf")YcKy)=true ->Ya en k w ->Ya z k w).
{ intros k w Fr H;unfold Ya;rewrite(Ybg k _ Fr _ _ _ Choice I);exact H. }
assert(Sz:Ya z(strlit "slot")slot/\Ya z(strlit "result")root/\Ya z(strlit "go")(n2w 0)).
{ split;[apply Kept;[reflexivity|]|split;apply Kept;[reflexivity| |reflexivity|]];unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Sz as(Sl&Rs&Off).
assert(C:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(YN _ _(proj1 M)_ _ Leaf)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in*end.
destruct Parent as(parent&ParentIn&Cases).
assert(Link:Ych5(ks parent)parent slot)by(unfold Ych5;rewrite(proj2(Grow parent ParentIn));exact Cases).
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&Blocks&_).
assert(Ne:hp<>parent)by(intro Eq;subst parent;pose proof(proj1 Blocks hp ParentIn);pose proof(YkQ(kinds hp));lia).
destruct((framed_tracked_typed_interior_tail track)z fin h nh more ks hdr parent slot hp arr count C Pz Tz Low(proj1(Grow parent ParentIn))Link(or_intror Fresh)Ne Sl R Dz Vz Room Tail)as(Pf&Df&Vf&Tf&_&Result&_).
assert(Done:Ya fin(strlit "go")(n2w 0))by(unfold Ya;rewrite(Ybg(strlit "go")YUl eq_refl _ _ _ Tail I);exact Off).
split;[repeat(apply YcJ;[discriminate|]);exact Done|split;[repeat(apply YcJ;[discriminate|]);exact(Result _ Rs)|split;[exists nh,more,ks;exact(conj Pf(conj Df(or_intror(proj1(Grow root In)))))|exact(conj Vf Tf)]]].
Qed.
End Qds5.
Module Qds6.
Import QaOO QaTw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaN QaC Qk6 QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QaC QaN QgM.
Import QaX QAT QbX QgM Qa6F Qns QdH QbC QaMZ QRE QAr QaR0 QaPM QaMP QaUY QaUS QaSz QgL QaSw QaU1 Qds2 Qdrx Qdr8 Qdrd QaUc.
Theorem framed_tracked_typed_interior_leaf_row(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr root slot node key len level ptr size arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ydi s ->YdA s h hp live kinds ->live root ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Ya s(strlit "slot")slot ->Ya s(strlit "result")root ->YZ8 live kinds slot ->YeC s h hp live kinds key len ->Yk0 s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(YkA track)s hdr ->indexed_node_data s h live kinds ->Yni h ptr size ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Ydi,s)=(None,t) ->Ya t(strlit "go")(n2w 0) /\Ya t(strlit "result")root/\typed_returned_node t h root/\Yhv t arr h count/\(YkA track)t hdr.
Proof.
intros M Base At Pool In Member Kind Nz Node Slot Root Parent Buf Keys Bound Low Table Data Range Desc Room E.
do 4(let val:=fresh "value" in let fin:=fresh "after" in destruct(YwI _ _ _ _ _ _ _ _ At E)as(val&fin&_&Next&Inner& ->);clear E At;rename Inner into E;rename Next into At).
destruct(Ya5 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya5 _ _ _ _ Rest)as(z&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as Site.
destruct(Yc5 _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:Yk0 en key len level ptr size)by(unfold en,Yk0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
pose proof(YcLe s h hp live kinds key len level Buf Bound)as Suffix.
destruct(tracked_typed_leaf_dispatch start en z h hp live kinds node key len level ptr size arr count M Base Site Pool Member Kind Nz Nd Suffix Args Data Range Desc Room Choice)as(r&tag&R&Age& (nh&more&ks&Pz&Dz&Vz&Fresh&_&Grow&_) &Loc).
pose proof((YcXa track)start en z h hp live kinds node key len level ptr size hdr M Base Site Pool Member Kind Nz Nd Suffix Args Low Table Choice)as Tz.
assert(Sz:Ya z(strlit "slot")slot/\Ya z(strlit "result")root/\Ya z(strlit "go")(n2w 0)).
{ split;[apply Loc;[discriminate|discriminate|]|split;apply Loc;[discriminate|discriminate| |discriminate|discriminate|]];unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Sz as(Sl&Rs&Off).
assert(C:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(YN _ _(proj1 M)_ _ Site)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in*end.
destruct Parent as(parent&ParentIn&Cases).
assert(Link:Ych5(ks parent)parent slot)by(unfold Ych5;rewrite(proj2(Grow parent ParentIn));exact Cases).
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&Blocks&_).
assert(Ne:r<>parent).
{ intro Eq;subst parent;destruct Age as[->|Age].
- destruct Cases as[(Bad&_)|(Bad&_)];congruence.
- pose proof(proj1 Blocks r ParentIn);pose proof(YkQ(kinds r));lia. }
destruct((framed_tracked_typed_interior_tail track)z fin h nh more ks hdr parent slot r arr count C Pz Tz Low(proj1(Grow parent ParentIn))Link(or_intror Fresh)Ne Sl R Dz Vz Room Tail)as(Pf&Df&Vf&Tf&_&Result&_).
assert(Done:Ya fin(strlit "go")(n2w 0))by(unfold Ya;rewrite(Ybg(strlit "go")YUl eq_refl _ _ _ Tail I);exact Off).
split;[repeat(apply YcJ;[discriminate|]);exact Done|split;[repeat(apply YcJ;[discriminate|]);exact(Result _ Rs)|split;[exists nh,more,ks;exact(conj Pf(conj Df(or_intror(proj1(Grow root In)))))|exact(conj Vf Tf)]]].
Qed.
End Qds6.
Module Qds7.
Import QaOO QaTw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qr9 QyY.
Import Parameters.
Import Qr9 QoR QgM.
Import QaX QAT QbX QgM Qns QdH QaMZ QRE QAr QyY QaR0 QaRC QaUX QaUZ QaS2 QaQz QaRO QaU1 QaSz QgL Qds1 Qds3 Qdrd Qdr8 QaUd.
Definition framed_tracked_typed_insert_exit(track:bool) `{pair_check:DescriptorPairCheck} {F}(s:state 64 F)h hdr arr count:=exists r,Ya s(strlit "go")(n2w 0) /\Ya s(strlit "result")r/\typed_returned_node s h r/\Yhv s arr h count/\(YkA track)s hdr.
Definition framed_tracked_typed_row_outcome(track:bool) `{pair_check:DescriptorPairCheck} {F}(s:state 64 F)h hp live kinds hdr key len arr count:= (framed_tracked_typed_insert_exit track)s h hdr arr count \/((Ycct track)s h hp live kinds hdr key len/\indexed_node_data s h live kinds/\Yhv s arr h count).
Definition framed_tracked_typed_extension_row(track:bool) `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)h hdr arr count:=forall s t hp live kinds root slot node key len level ptr size,reached QG.entry_call start Ydi s ->YdA s h hp live kinds ->live node ->kinds node=extension_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Ya s(strlit "slot")slot ->Ya s(strlit "result")root ->insertion_parent live kinds root slot ->(slot=n2w 0 \/memory s slot=Word node) ->YeC s h hp live kinds key len ->Yk0 s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(YkA track)s hdr ->indexed_node_data s h live kinds ->Yni h ptr size ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Ydi,s)=(None,t) ->(framed_tracked_typed_row_outcome track)t h hp live kinds hdr key len arr count.
Theorem framed_tracked_typed_branch_outcome(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr root slot node key len level ptr size arr count:mapped start ->reached QG.entry_call start Ydi s ->YdA s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Ya s(strlit "slot")slot ->Ya s(strlit "result")root -> (slot=n2w 0 \/(live root/\YZ8 live kinds slot/\memory s slot=Word node)) ->YeC s h hp live kinds key len ->Yk0 s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(YkA track)s hdr ->indexed_node_data s h live kinds ->Yni h ptr size ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Ydi,s)=(None,t) ->(framed_tracked_typed_row_outcome track)t h hp live kinds hdr key len arr count.
Proof.
intros M At Pool In Kind Nz N Sl R Parent Buf Keys Bound Low T Data Range V Room E.
assert(Result:exists pub,live pub/\YdA t h hp live kinds/\(YkA track)t hdr/\YeC t h hp live kinds key len/\Ya t(strlit "result")pub/\ (Ya t(strlit "go")(n2w 0) \/exists i,i<16/\let slot:=slot_address node i in let child:=theWord(memory t slot)in Ya t(strlit "go")(n2w 1) /\Ya t(strlit "slot")slot/\Ya t(strlit "node")child/\YfX live child) /\indexed_node_data t h live kinds/\Yhv t arr h count).
{ destruct Parent as[->|(Live&Par&Cell)].
- destruct((Yca4 track)start s t h hp live kinds hdr node key len level ptr size M At Pool In Kind Nz N Sl Buf Keys Bound Low T E)as(Pf&Tf&Bf&Rf&Act).
pose proof((framed_tracked_typed_root_branch_row track)start s t h hp live kinds hdr node key len level ptr size arr count M At Pool In Kind Nz N Sl Buf Keys Bound Low T Data Range V Room E)as(Df&Vf).
exists node;auto 9.
- destruct((Ycaq track)start s t h hp live kinds hdr root slot node key len level ptr size M At Pool In Kind Nz N Sl R Par Cell Buf Keys Bound Low T E)as(Pf&Tf&Bf&Rf&Act).
pose proof((framed_tracked_typed_interior_branch_row track)start s t h hp live kinds hdr root slot node key len level ptr size arr count M At Pool In Kind Nz N Sl R Par Cell Buf Keys Bound Low T Data Range V Room E)as(Df&Vf).
exists root;auto 9. }
destruct Result as(pub&Live&Pf&Tf&Bf&Rf& [Off|(i&I&On&Slot&Nd&Ch)] &Dt&Vt).
- left;exists pub;split;[exact Off|split;[exact Rf|split;[exists hp,live,kinds;exact(conj Pf(conj Dt(or_intror Live)))|auto]]].
- right;split;[|auto];set(next:=slot_address node i)in*;set(child:=theWord(memory t next))in*;exists pub,next,child.
split;[exact Live|split;[exact Rf|split;[exists node;split;[exact In|right;split;[exact Kind|exists i;auto]]|split;[exact Slot|split;[exact Ch|split;[exact Nd|split;[unfold child;destruct(memory t next);reflexivity|exact(conj On(conj Pf(conj Tf Bf)))]]]]]]].
Qed.
End Qds7.
Module Qds8.
Import QaOO QaTw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qr9 QyY.
Import Parameters.
Import Qr9 QoR QaK QgM.
Import QaX QAT QbX Q0W Qax QAr QRE QgV.
Import QaMJ QaQG QaUB QaSw QaSz Qac Qdri Qdr8 QaLp QaUH QaUJ QgL Qdro Qdrp QaUe.
Theorem tracked_allocating_typed_leaf `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds nib len vp vl arr count ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_node_new_leaf)s ->YdA s h hp live kinds ->YeC s h hp live kinds nib len ->Yni h vp vl ->indexed_node_data s h live kinds ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")len ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vl ->evaluate(Yh guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\tracked_retained_typed_root s t h hp live kinds hp leaf_block arr count.
Proof.
intros M B Site Pool Buf Range Data Descs RoomD N Len Ptr Size Run.
pose proof Pool as(_&_&_&Heap&_&_&Room&_&_&_&_&Blocks&_).
destruct(YN3 start s(Yh guestFn_node_new_leaf)M B eq_refl Site)as(base&PH&Lo&Cap&Al).
rewrite Heap in PH;injection PH as<-.
pose proof(path_mapped _ _ _ _ M Site)as Me.
destruct(fresh_indexed_leaf_data s t h hp live kinds nib len vp vl ret Me Heap(conj Lo Cap)Al ltac:(lia)Blocks Data Range N Len Ptr Size Run)as(_&More).
assert(Sc:YAw(List.map strlit["nib";"nlen";"vptr";"vlen"])s)by(intros k[<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
pose proof(Y5G s t hp ret(proj1 Me)Heap Cap Sc Run)as Fresh.
pose proof(Ycgu s t h hp arr count 64 ret Fresh Descs RoomD ltac:(lia))as Ds.
destruct(YcLO start s t h hp live kinds nib len vp vl ret M B Site Pool Buf N Len Ptr Size Run)as(R&P&Buf1).
split;[exact R|exists(Yac hp(n2w 64)),(fun x=>live x \/x=hp),(Ygy kinds hp leaf_block)].
split;[exact P|split;[exact More|split;[exact Ds|split;[right;reflexivity|split]]]].
- unfold Ygy;destruct(decide _);congruence.
- split;[|exact Buf1];intros n In;split;[left;exact In|unfold Ygy;destruct(decide _)as[->|_];[pose proof(proj1 Blocks hp In);pose proof(YkQ(kinds hp));lia|reflexivity]].
Qed.
Theorem tracked_allocating_typed_extension `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds nib len child arr count ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_node_new_ext)s ->YdA s h hp live kinds ->YeC s h hp live kinds nib len ->YfX live child ->indexed_node_data s h live kinds ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")len ->Ya s(strlit "child")child ->evaluate(Yh guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\tracked_retained_typed_root s t h hp live kinds hp extension_block arr count.
Proof.
intros M B Site Pool Buf Valid Data Descs RoomD N Len Ch Run.
pose proof Pool as(_&_&_&Heap&_&_&Room&_&_&_&_&Blocks&_).
destruct(YN3 start s(Yh guestFn_node_new_ext)M B eq_refl Site)as(base&PH&Lo&Cap&Al).
rewrite Heap in PH;injection PH as<-.
pose proof(path_mapped _ _ _ _ M Site)as Me.
assert(Ne:child<>hp).
{ intro Eq;subst child;destruct Valid as[Zero|In];[subst hp;change(2701131776<=0)in Lo;lia|pose proof(proj1 Blocks hp In);pose proof(YkQ(kinds hp));lia]. }
destruct(fresh_indexed_extension_data s t h hp live kinds nib len child ret Me Heap(conj Lo Cap)Al Blocks Data Ne N Len Ch Run)as(_&More).
assert(Sc:YAw(List.map strlit["nib";"nlen";"child"])s)by(intros k[<-|[<-|[<-|[]]]];eexists;eassumption).
pose proof(YaAN s t hp ret(proj1 Me)Heap Cap Sc Run)as Fresh.
pose proof(Ycgu s t h hp arr count 56 ret Fresh Descs RoomD ltac:(lia))as Ds.
destruct(YcZB start s t h hp live kinds nib len child ret M B Site Pool Buf N Len Ch Valid Run)as(R&P&Buf1).
split;[exact R|exists(Yac hp(n2w 56)),(fun x=>live x \/x=hp),(Ygy kinds hp extension_block)].
split;[exact P|split;[exact More|split;[exact Ds|split;[right;reflexivity|split]]]].
- unfold Ygy;destruct(decide _);congruence.
- split;[|exact Buf1];intros n In;split;[left;exact In|unfold Ygy;destruct(decide _)as[->|_];[pose proof(proj1 Blocks hp In);pose proof(YkQ(kinds hp));lia|reflexivity]].
Qed.
Theorem framed_tracked_typed_split_edge(track:bool) `{pair_check:DescriptorPairCheck} {F}(s t:state 64 F)h hp live kinds hdr br child i idx name arr count:YdA s h hp live kinds ->live br ->kinds br=branch_block ->YfX live child ->(YkA track)s hdr ->w2n hdr<=w2n h ->i<16 ->eval s idx=Some(ValWord(n2w i)) ->Ya s(strlit "br")br ->Ya s name child ->child<>br ->indexed_node_data s h live kinds ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Ybcc idx name,s)=(None,t) ->indexed_node_data t h live kinds/\Yhv t arr h count.
Proof.
intros P In Kind V T Low Small I Br Ch Ne Data Desc Room E.
set(addr:=Op asm.Add[Var Local(strlit "br");panLang.Const(n2w 32);Panop Mul[idx;panLang.Const(n2w 8)]]).
assert(A:eval s addr=Some(ValWord(slot_address br i))).
{ unfold addr;cbn[eval extra.OPT_MMAP];rewrite Br,I;change(Some(ValWord(br+(n2w 32+((n2w i*n2w 8)+n2w 0)))%w)=Some(ValWord(slot_address br i)));rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. }
destruct(YbT s t addr(Var Local name)(slot_address br i)child A Ch E)as(_&Cell&Away).
destruct P as(_&_&_&_&_&_&_&_&_&Above&_&Blocks&_).
assert(W:forall a,memory t a=if decide(a=slot_address br i)then Word child else memory s a)by(intros;destruct(decide _)as[->|N];[exact Cell|exact(Away _ N)]).
exact(tracked_write_indexed_child s t h hp live kinds br(32+i*8)child arr count Blocks In ltac:(lia)ltac:(rewrite Kind;change(32+i*8+8<=176);lia)ltac:(exists br;split;[exact In|right;rewrite Kind;exists i;auto])Ne W Data Desc Room ltac:(specialize(Above br In);lia)).
Qed.
End Qds8.
Module Qds9.
Import QaOO QaTw Qgh QgX QaRv QZH QaB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaN Qk6 QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qr9 Qaa.
Import Parameters.
Import Qr9 QoR QgX QaN QgM.
Import QaX QAT QbX QgM.
Import asm.
Import QB3 QAT QaLp QF0 QaRv QaOT QaMP QAr QRE QaPd QaUe QaUM QaUH QgL QaSz QaSw QaOQ Qds8 Qdrr Qdro Qdr8 QaUf.
Theorem framed_tracked_typed_old_suffix_wrap(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr br child seg sl pl arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcKL s ->YdA s h hp live kinds ->live br ->kinds br=branch_block ->YfX live child ->YeC s h hp live kinds seg sl ->w2n pl<w2n sl ->w2n hdr<=w2n h ->(YkA track)s hdr ->Ya s(strlit "br")br ->Ya s(strlit "child")child ->Ya s(strlit "seg")seg ->Ya s(strlit "sal")(sl-pl)%w ->Ya s(strlit "pl")pl ->indexed_node_data s h live kinds ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YcKL,s)=(None,t) ->tracked_retained_typed_root s t h hp live kinds br branch_block arr count/\(YkA track)t hdr.
Proof.
intros M B At Pool Live Kind Valid Buf Fit Low Tab Br Ch Seg Sal Pl Data Desc Room Run.
let q:=eval hnf in YcKL in lazymatch q with DecCall _ _ _ ?es _=>set(args:=es)end.
change(evaluate(DecCall(strlit "ex")One(strlit "node_new_ext")args(Ybcc(YcKJ(strlit "seg"))(strlit "ex")),s)=(None,t))in Run.
destruct(YCz _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&val&u&fin&Args&Look&Enter&Alloc&_&Site&Store& ->).
unfold args in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Seg,Pl,Sal,Ch in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "node_new_ext")=Some(List.map(fun k=>(strlit k,One))["nib";"nlen";"child"],(Yh guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in*end.
set(off:=(pl+n2w 1)%w).
assert(Suf:YeC s h hp live kinds(seg+off)%w(sl-off)%w).
{ apply(YcLe _ _ _ _ _ _ _ _ Buf);unfold off;rewrite Yq by(pose proof(w2n_lt sl);lia);lia. }
assert(Args':Ya en(strlit "nib")(seg+off)%w/\Ya en(strlit "nlen")(sl-off)%w/\Ya en(strlit "child")child).
{ unfold en,off,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;rewrite ?(proj1 WORD_ADD_0);replace(sl-(pl+n2w 1))%w with((sl-pl)-n2w 1)%w by word_ring;repeat split. }
destruct Args' as(N&L&C).
pose proof((YcWD track)start en u h hp live kinds(seg+off)%w(sl-off)%w child val hdr M B Enter Pool Suf N L C Valid Low Tab Alloc)as Tu.
destruct(tracked_allocating_typed_extension start en u h hp live kinds(seg+off)%w(sl-off)%w child arr count val M B Enter Pool Suf Valid Data Desc Room N L C Alloc)as(-> &nh&more&ks&P2&Du&Vu&Fresh&_&Grow&Keep).
lazymatch type of Store with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Loc:Ya after(strlit "br")br/\Ya after(strlit "ex")hp/\Ya after(strlit "seg")seg/\Ya after(strlit "pl")pl)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Loc as(Br2&Ex&Seg2&Pl2);destruct(Grow br Live)as(B2&K2);rewrite Kind in K2.
destruct(Yccj after h nh more ks seg sl pl(strlit "seg")(Keep _ _ Buf)Fit Seg2 Pl2)as(i&Small&Idx).
destruct((Ycck track)after fin h nh more ks hdr br hp i(YcKJ(strlit "seg"))(strlit "ex")P2 B2 K2(or_intror Fresh)Tu Low Small Idx Br2 Ex Store)as(Pf&Tf&Last&_).
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&Blocks&_).
assert(Ne:hp<>br)by(intro Eq;subst br;pose proof(proj1 Blocks hp Live);pose proof(YkQ(kinds hp));lia).
destruct((framed_tracked_typed_split_edge track)after fin h nh more ks hdr br hp i(YcKJ(strlit "seg"))(strlit "ex")arr count P2 B2 K2(or_intror Fresh)Tu Low Small Idx Br2 Ex Ne Du Vu Room Store)as(Df&Vf).
split;[exists nh,more,ks;split;[exact Pf|split;[exact Df|split;[exact Vf|]]];split;[exact B2|split;[exact K2|split;[exact Grow|intros a l W;exact(Last _ _(Keep _ _ W))]]]|exact Tf].
Qed.
Theorem framed_tracked_typed_new_suffix_leaf(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr br rk rl pl i ptr size arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcKM s ->YdA s h hp live kinds ->live br ->kinds br=branch_block ->YeC s h hp live kinds rk rl ->w2n pl<w2n rl ->i<16 ->w2n hdr<=w2n h ->(YkA track)s hdr ->Ya s(strlit "br")br ->Ya s(strlit "idx")(n2w i) ->Ya s(strlit "rk")rk ->Ya s(strlit "kal")(rl-pl)%w ->Ya s(strlit "pl")pl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->indexed_node_data s h live kinds ->Yni h ptr size ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YcKM,s)=(None,t) ->tracked_retained_typed_root s t h hp live kinds br branch_block arr count/\(YkA track)t hdr.
Proof.
intros M B At Pool Live Kind Buf Fit Small Low Tab Br Idx RK Kal Pl V Sz Data Range Desc Room Run.
let q:=eval hnf in YcKM in lazymatch q with DecCall _ _ _ ?es _=>set(args:=es)end.
change(evaluate(DecCall(strlit "lf")One(strlit "node_new_leaf")args(Ybcc(Var Local(strlit "idx"))(strlit "lf")),s)=(None,t))in Run.
destruct(YCz _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&val&u&fin&Args&Look&Enter&Alloc&_&Site&Store& ->).
unfold args in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite RK,Pl,Kal,V,Sz in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some(List.map(fun k=>(strlit k,One))["nib";"nlen";"vptr";"vlen"],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in*end.
set(off:=(pl+n2w 1)%w).
assert(Suf:YeC s h hp live kinds(rk+off)%w(rl-off)%w)by(apply(YcLe _ _ _ _ _ _ _ _ Buf);unfold off;rewrite Yq by(pose proof(w2n_lt rl);lia);lia).
assert(Args':Ya en(strlit "nib")(rk+off)%w/\Ya en(strlit "nlen")(rl-off)%w/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size).
{ unfold en,off,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;rewrite ?(proj1 WORD_ADD_0);replace(rl-(pl+n2w 1))%w with((rl-pl)-n2w 1)%w by word_ring;repeat split. }
destruct Args' as(N&L&P&Len).
destruct((YcY2 track)start en u h hp live kinds hdr(rk+off)%w(rl-off)%w ptr size val M B Enter Pool Suf Low Tab N L P Len Alloc)as(_&_&Tu&_).
destruct(tracked_allocating_typed_leaf start en u h hp live kinds(rk+off)%w(rl-off)%w ptr size arr count val M B Enter Pool Suf Range Data Desc Room N L P Len Alloc)as(-> &nh&more&ks&P2&Du&Vu&Fresh&_&Grow&Keep).
lazymatch type of Store with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Loc:Ya after(strlit "br")br/\Ya after(strlit "lf")hp/\Ya after(strlit "idx")(n2w i))by(unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Loc as(Br2&Lf&Id);destruct(Grow br Live)as(B2&K2);rewrite Kind in K2.
destruct((Ycck track)after fin h nh more ks hdr br hp i(Var Local(strlit "idx"))(strlit "lf")P2 B2 K2(or_intror Fresh)Tu Low Small Id Br2 Lf Store)as(Pf&Tf&Last&_).
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&Blocks&_).
assert(Ne:hp<>br)by(intro Eq;subst br;pose proof(proj1 Blocks hp Live);pose proof(YkQ(kinds hp));lia).
destruct((framed_tracked_typed_split_edge track)after fin h nh more ks hdr br hp i(Var Local(strlit "idx"))(strlit "lf")arr count P2 B2 K2(or_intror Fresh)Tu Low Small Id Br2 Lf Ne Du Vu Room Store)as(Df&Vf).
split;[exists nh,more,ks;split;[exact Pf|split;[exact Df|split;[exact Vf|]]];split;[exact B2|split;[exact K2|split;[exact Grow|intros a l W;exact(Last _ _(Keep _ _ W))]]]|exact Tf].
Qed.
Theorem framed_tracked_typed_new_split_side(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr br rk rl pl ptr size arr count ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcKK s ->YdA s h hp live kinds ->live br ->kinds br=branch_block ->YeC s h hp live kinds rk rl ->w2n pl<=w2n rl ->w2n hdr<=w2n h ->(YkA track)s hdr ->Ya s(strlit "br")br ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "pl")pl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->indexed_node_data s h live kinds ->Yni h ptr size ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YcKK,s)=(Some(panSem.Return ret),t) ->ret=ValWord br/\tracked_retained_typed_root s t h hp live kinds br branch_block arr count/\(YkA track)t hdr.
Proof.
intros M B At Pool In Kind Buf Fit Low Tab Br RK RL Pl P V Data Range Descs Room E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(kal&fin&Read&Sh&SeqAt&Body& ->).
change(eval s(Op asm.Sub[Var Local(strlit "rl");Var Local(strlit "pl")])=Some kal)in Read;cbn[eval extra.OPT_MMAP]in Read;rewrite RL,Pl in Read;injection Read as<-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Body with evaluate(Seq ?p ?q,_)=_=>destruct(YaG p q _ _ _ eq_refl Body)as(u&Choice&Return)end.
pose proof(reached_child _ _ _ _ _ _ SeqAt(seq_left_run _ _ _))as Site.
assert(L:Ya en(strlit "br")br/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct L as(BrE&Pe&Ve).
assert(BrU:Ya u(strlit "br")br).
{ unfold Ya;lazymatch type of Choice with evaluate(?p,_)=_=>rewrite(Ybg(strlit "br")p eq_refl _ _ _ Choice I)end;exact BrE. }
destruct(YmR u _(Var Local(strlit "br"))br ret BrU Return)as(-> & ->);split;[reflexivity|].
assert(Args:Ya en(strlit "rk")rk/\Ya en(strlit "pl")pl/\Ya en(strlit "kal")(rl-pl)%w)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Args as(K&PlE&Kal);pose proof(branch_guard en _(rl-pl)%w(n2w 0)Kal)as G;destruct(bool_decide((rl-pl)%w=n2w 0))eqn:Side.
- rewrite(Yrw _ _ _ _ G)in Choice.
destruct(tracked_typed_terminal_post en u h hp live kinds br(strlit "vptr")(strlit "vlen")ptr size arr count Pool In Kind BrE Pe Ve Data Range Descs Room Choice)as(nh&more&ks&Pf&Du&Vu&Member&Kbr&_&Grow&Keep).
split;[exists nh,more,ks;auto 9|exact((YcW8 track)en u h hp live kinds br _ _ ptr size hdr Pool In Kind BrE Pe Ve Low Tab Choice)].
- lazymatch type of Choice with evaluate(If ?g ?p ?q,_)=_=>pose proof(reached_child _ _ _ _ _ _ Site(branch_run g p q en _ G))as AtDec end.
rewrite(Ynk _ _ _ _ G)in Choice.
assert(Less:w2n pl<w2n rl).
{ assert(Ne:(rl-pl)%w<>n2w 0)by(intro Eq;rewrite Eq in Side;discriminate).
assert(w2n(rl-pl)%w<>0)by(intro Eq;apply Ne;rewrite<-(n2w_w2n(rl-pl)%w),Eq;reflexivity).
rewrite word_sub_w2n in H by(apply WORD_LS;exact Fit);lia. }
destruct(YwI _ _ _ _ _ _ _ _ AtDec Choice)as(iw&last&ReadI&AtSeq&Run& ->).
destruct(Yccj en h hp live kinds rk rl pl(strlit "rk")Buf Less K PlE)as(i&Small&I);change(eval en(YcKJ(strlit "rk"))=Some iw)in ReadI;rewrite I in ReadI;injection ReadI as<-.
destruct(Ya5 _ _ _ _ Run)as(z&Check&Alloc);pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ Check))as AllocAt.
lazymatch type of Check with evaluate(_,?st)=_=>set(inner:=st)in*end.
pose proof(YIy _ _ inner z(YN _ _(proj1 M)_ _ AtSeq)Check)as ->.
assert(Ops:Ya inner(strlit "br")br/\Ya inner(strlit "idx")(n2w i) /\Ya inner(strlit "rk")rk/\Ya inner(strlit "kal")(rl-pl)%w/\Ya inner(strlit "pl")pl/\Ya inner(strlit "vptr")ptr/\Ya inner(strlit "vlen")size)by(unfold inner,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8).
destruct Ops as(BrI&Id&Ki&Ka&PlI&Pi&Vi);exact((framed_tracked_typed_new_suffix_leaf track)start inner last h hp live kinds hdr br rk rl pl i ptr size arr count M B AllocAt Pool In Kind Buf Less Small Low Tab BrI Id Ki Ka PlI Pi Vi Data Range Descs Room Alloc).
Qed.
End Qds9.
Module QdsA.
Import QaOO QaTw QaPg QaMJ.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN QQ.
Import lemmas.
Import Quu QoR.
Import Parameters.
Import QoR QaQ Qr9.
Import Parameters.
Import Qr9 QoR QaN QgM.
Import QaX QAT QbX Q0W QgM.
Import asm.
Import QaLn QLW QB3 Q0W QdS QAT QaLo QaLp QZH QaB QaLr QaRv QAr QRE QaUe QaUf QaUH QaSz QgL QaSw QaUB QaU8 Qac Qds8 Qds9 Qdro Qdr8 Qdrh QaUg.
Definition framed_tracked_typed_suffix_update(track:bool) `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)h hdr arr count:=forall s t hp live kinds br child rk rl seg sl pl ptr size ret,reached QG.entry_call start YcKI s ->YdA s h hp live kinds ->live br ->kinds br=branch_block ->YfX live child ->YeC s h hp live kinds seg sl ->YeC s h hp live kinds rk rl ->(YkA track)s hdr ->Ya s(strlit "br")br ->Ya s(strlit "child")child ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "pl")pl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->w2n pl<w2n sl ->w2n pl<=w2n rl ->child<>br ->indexed_node_data s h live kinds ->Yni h ptr size ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YcKI,s)=(Some(panSem.Return ret),t) ->ret=ValWord br/\tracked_retained_typed_root s t h hp live kinds br branch_block arr count/\(YkA track)t hdr.
Theorem framed_tracked_typed_suffix_update_closed(track:bool) `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)h hdr arr count:mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->(framed_tracked_typed_suffix_update track)start h hdr arr count.
Proof.
intros M B Low s t hp live kinds br child rk rl seg sl pl ptr size ret At Pool Live Kind Valid Old Buf Tab Br Ch Se Sl Rk Rl Pl P V Short Rem Ne Data Range Desc Room E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(sal&fin&Read&Sh&SeqAt&Body& ->).
change(eval s(Op asm.Sub[Var Local(strlit "sl");Var Local(strlit "pl")])=Some sal)in Read;cbn[eval extra.OPT_MMAP]in Read;rewrite Sl,Pl in Read;injection Read as<-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Body with evaluate(Seq ?p ?q,_)=_=>destruct(YaG p q _ _ _ eq_refl Body)as(u&Direct&Rest)end.
lazymatch type of Rest with evaluate(Seq ?p ?q,_)=_=>destruct(YaG p q _ _ _ eq_refl Rest)as(z&Wrap&Last)end.
pose proof(reached_child _ _ _ _ _ _ SeqAt(seq_left_run _ _ _))as DirAt.
pose proof(reached_child _ _ _ _ _ _ SeqAt(seq_right_run _ _ _ _ Direct))as RestAt.
pose proof(reached_child _ _ _ _ _ _ RestAt(seq_left_run _ _ _))as WrapAt.
pose proof(reached_child _ _ _ _ _ _ RestAt(seq_right_run _ _ _ _ Wrap))as LastAt.
assert(L:Ya en(strlit "br")br/\Ya en(strlit "child")child/\Ya en(strlit "seg")seg/\Ya en(strlit "pl")pl/\Ya en(strlit "sal")(sl-pl)%w)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 6).
destruct L as(Be&Ce&Seg&PlE&Sal).
assert(First:YdA u h hp live kinds/\indexed_node_data u h live kinds/\Yhv u arr h count/\(YkA track)u hdr/\forall k l,YeC s h hp live kinds k l ->YeC u h hp live kinds k l).
{ destruct(YcKP start en u _ _ _ DirAt Direct)as[(_&Put)|(_&Skip)].
- destruct(Yccj en h hp live kinds seg sl pl(strlit "seg")Old Short Seg PlE)as(i&Small&Id).
destruct((Ycck track)en u h hp live kinds hdr br child i(YcKJ(strlit "seg"))(strlit "child")Pool Live Kind Valid Tab Low Small Id Be Ce Put)as(Pu&Tu&Keep&_).
destruct((framed_tracked_typed_split_edge track)en u h hp live kinds hdr br child i(YcKJ(strlit "seg"))(strlit "child")arr count Pool Live Kind Valid Tab Low Small Id Be Ce Ne Data Desc Room Put)as(Du&Vu);auto 6.
- rewrite evaluate_eqn in Skip;injection Skip as<-;auto 6. }
destruct First as(Pu&Du&Vu&Tu&KeepU).
lazymatch type of Direct with evaluate(?p,_)=_=>set(direct:=p)in*end.
lazymatch type of Wrap with evaluate(?p,_)=_=>set(wrap:=p)in*end.
assert(Ku:forall k w,framed k direct=true ->Ya en k w ->Ya u k w)by(intros k w Fd H;unfold Ya;rewrite(Ybg k direct Fd _ _ _ Direct I);exact H).
assert(Second:tracked_retained_typed_root u z h hp live kinds br branch_block arr count/\(YkA track)z hdr).
{ destruct(YcKP start u z _ _ _ WrapAt Wrap)as[(Act&Alloc)|(_&Skip)].
- exact((framed_tracked_typed_old_suffix_wrap track)start u z h hp live kinds hdr br child seg sl pl arr count M B Act Pu Live Kind Valid(KeepU _ _ Old)Short Low Tu(Ku(strlit "br")_ eq_refl Be)(Ku(strlit "child")_ eq_refl Ce)(Ku(strlit "seg")_ eq_refl Seg)(Ku(strlit "sal")_ eq_refl Sal)(Ku(strlit "pl")_ eq_refl PlE)Du Vu Room Alloc).
- rewrite evaluate_eqn in Skip;injection Skip as<-;split;[exists hp,live,kinds;auto 9|exact Tu]. }
destruct Second as((nh&more&ks&Pz&Dz&Vz&Bz&Kz&Grow&KeepZ) &Tz).
assert(K:forall k w,framed k direct=true ->framed k wrap=true ->k<>strlit "sal" ->Ya s k w ->Ya z k w).
{ intros k w Fd Fw Different H;unfold Ya;rewrite(Ybg k wrap Fw _ _ _ Wrap I),(Ybg k direct Fd _ _ _ Direct I);unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct((framed_tracked_typed_new_split_side track)start z fin h nh more ks hdr br rk rl pl ptr size arr count ret M B LastAt Pz Bz Kz(KeepZ _ _(KeepU _ _ Buf))Rem Low Tz(K(strlit "br")_ eq_refl eq_refl ltac:(discriminate)Br)(K(strlit "rk")_ eq_refl eq_refl ltac:(discriminate)Rk)(K(strlit "rl")_ eq_refl eq_refl ltac:(discriminate)Rl)(K(strlit "pl")_ eq_refl eq_refl ltac:(discriminate)Pl)(K(strlit "vptr")_ eq_refl eq_refl ltac:(discriminate)P)(K(strlit "vlen")_ eq_refl eq_refl ltac:(discriminate)V)Dz Range Vz Room Last)as(R& (nh2&final&tags&Pf&Df&Vf&Bf&Kf&Grow2&KeepF) &Tf).
split;[exact R|split;[exists nh2,final,tags;split;[exact Pf|split;[exact Df|split;[exact Vf|]]];split;[exact Bf|split;[exact Kf|split]]|exact Tf]].
- intros n H;destruct(Grow n H)as(H1&X);destruct(Grow2 n H1)as(H2&Y);split;[exact H2|congruence].
- intros a l H;exact(KeepF _ _(KeepZ _ _(KeepU _ _ H))).
Qed.
Theorem framed_tracked_typed_extension_split_body(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr node rk rl seg sl pl ptr size arr count ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcKH s ->YdA s h hp live kinds ->live node ->kinds node=extension_block ->YeC s h hp live kinds rk rl ->(YkA track)s hdr ->w2n hdr<=w2n h ->Ya s(strlit "node")node ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->Ya s(strlit "pl")pl ->memory s(node+n2w 32)%w=Word seg ->memory s(node+n2w 40)%w=Word sl ->w2n pl<w2n sl ->w2n pl<=w2n rl ->indexed_node_data s h live kinds ->Yni h ptr size ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YcKH,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\tracked_retained_typed_root s t h hp live kinds hp branch_block arr count/\(YkA track)t hdr.
Proof.
intros M B At Pool In Kind Buf Table Low N Rk Rl P V Pl Seg Size Short Rem Data Range Desc RoomD E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(x&last&Read&_&At1&Run1& ->).
pose proof(YxK s node 32 seg x N Seg Read)as ->.
set(a:=set_var(strlit "seg")(ValWord seg)s)in*.
assert(Na:Ya a(strlit "node")node)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 Run1)as(y&end2&Read2&_&At2&Run2& ->).
pose proof(YxK a node 40 sl y Na Size Read2)as ->.
set(b:=set_var(strlit "sl")(ValWord sl)a)in*.
assert(Nb:Ya b(strlit "node")node)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Na).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At2 Run2)as(z&end3&Read3&_&At3&Run3& ->).
destruct(memory s(node+n2w 48)%w)as[child]eqn:Cell;pose proof(YxK b node 48 child z Nb Cell Read3)as ->.
set(c:=set_var(strlit "child")(ValWord child)b)in*.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ At3 Run3)as(vs&pc&ls&rt&val&u&fin&Args&Look&Enter&Alloc&Shape&Site&Tail& ->).
assert(D:FLOOKUP Yi(strlit "node_new_branch")=Some([],(Yh guestFn_node_new_branch,One)))by(vm_compute;reflexivity).
change(lookup_code(code c)(strlit "node_new_branch")vs=Some(pc,(ls,rt)))in Look.
pose proof(YN _ _(proj1 M)_ _ At3)as Code;unfold lookup_code in Look;rewrite Code,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof Pool as(_&_&_&H0&_&_&Room&_&_&_&_&Blocks&Graph&_).
destruct(YN3 start en(Yh guestFn_node_new_branch)M B eq_refl Enter)as(base&Ptr&Lo&Cap&Al);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Ptr;rewrite H0 in Ptr;injection Ptr as<-.
destruct(fresh_indexed_branch_data en u h hp live kinds val(path_mapped _ _ _ _ M Enter)H0(conj Lo Cap)Al Blocks Data Alloc)as(_&Du).
pose proof(YaGj en u hp val Code H0 Cap Al Alloc)as Fresh0.
pose proof(Ycgu en u h hp arr count 176 val Fresh0 Desc RoomD ltac:(lia))as Vu.
destruct(YaGj en u hp val Code H0 Cap Al Alloc)as(_&_&_&Gl&Away).
assert(Tu:(YkA track)u hdr)by(apply((Y84 track)en u hdr hdr Table(N.le_refl _));[rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Alloc))|intros addr _ H;apply Away;left;lia]).
destruct(YcLN start en u h hp live kinds val M B Enter Pool Alloc)as(-> &New&Keep).
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Loc:Ya after(strlit "br")hp/\Ya after(strlit "child")child/\Ya after(strlit "seg")seg/\Ya after(strlit "sl")sl/\Ya after(strlit "rk")rk/\Ya after(strlit "rl")rl/\Ya after(strlit "pl")pl/\Ya after(strlit "vptr")ptr/\Ya after(strlit "vlen")size).
{ unfold after,c,b,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 10. }
destruct Loc as(Br&Ch&Se&Sl&K&L&Pf&Pt&Sz).
pose proof(YcY8 s h hp live kinds node seg sl Pool In(or_intror Kind)Seg Size)as SegB.
pose proof(proj2(Graph node In))as Edge;rewrite Kind in Edge;change(YfX live(theWord(memory s(node+n2w 48)%w)))in Edge;rewrite Cell in Edge;change(YfX live child)in Edge.
set(nh:=Yac hp(n2w 176));set(more:=fun x=>live x \/x=hp);set(ks:=Ygy kinds hp branch_block).
assert(Pu:YdA after h nh more ks)by exact New.
assert(BrLive:more hp)by(right;reflexivity).
assert(BrKind:ks hp=branch_block)by(unfold ks,Ygy;destruct(decide _);congruence).
assert(Grow:forall x,live x ->more x/\ks x=kinds x).
{ intros x X;split;[left;exact X|unfold ks,Ygy;destruct(decide _)as[->|_];[pose proof(proj1 Blocks hp X);pose proof(YkQ(kinds hp));lia|reflexivity]]. }
pose proof Keep as Preserve.
assert(Ne:child<>hp)by(intro Eq;subst child;destruct Edge as[Z0|I0];[subst hp;change(2701131776<=0)in Lo;lia|pose proof(proj1 Blocks hp I0);pose proof(YkQ(kinds hp));lia]).
assert(NewChild:YfX more child)by(destruct Edge as[Z|V1];[left;exact Z|right;exact(proj1(Grow child V1))]).
destruct((framed_tracked_typed_suffix_update_closed track)start h hdr arr count M B Low after fin nh more ks hp child rk rl seg sl pl ptr size ret Site Pu BrLive BrKind NewChild(Preserve _ _ SegB)(Preserve _ _ Buf)Tu Br Ch Se Sl K L Pf Pt Sz Short Rem Ne Du Range Vu RoomD Tail)as(R& (endhp&finlive&finks&Pfin&Dfin&Vfin&Mem&Rkind&Grow2&Last) &Tab).
split;[exact R|split;[exists endhp,finlive,finks;split;[exact Pfin|split;[exact Dfin|split;[exact Vfin|]]];split;[exact Mem|split;[exact Rkind|split]]|exact Tab]].
- intros n V1;destruct(Grow n V1)as(V2&K2);destruct(Grow2 n V2)as(V3&K3);split;[exact V3|congruence].
- intros k l Buffer;exact(Last _ _(Preserve _ _ Buffer)).
Qed.
End QdsA.
Module QdsB.
Import QaOO QaTw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QaO QbX QR5 QgM.
Import QaLl QaOT QAr QRE QaUe QaUH QaSz Qds8 Qdro Qdr8 QaUh.
Theorem framed_tracked_typed_split_wrap(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr seg pl br arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcKF s ->YdA s h hp live kinds ->YeC s h hp live kinds seg pl ->live br ->(YkA track)s hdr ->w2n hdr<=w2n h ->Ya s(strlit "seg")seg ->Ya s(strlit "pl")pl ->Ya s(strlit "br")br ->indexed_node_data s h live kinds ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YcKF,s)=(None,t) ->exists r k,Ya t(strlit "r")r/\(r=br \/r=hp) /\tracked_retained_typed_root s t h hp live kinds r k arr count/\(YkA track)t hdr.
Proof.
intros M B At Pool Buf In Tab Low Se Pl Br Data Desc Room E.
let p:=eval hnf in YcKF in lazymatch p with If ?g ?yes ?no=>set(test:=g);set(alloc:=yes);set(direct:=no)end.
change(evaluate(If test alloc direct,s)=(None,t))in E.
pose proof E as Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice.
destruct(eval s test)as[[[w]| |]|]eqn:G;try discriminate Choice.
pose proof(reached_child _ _ _ _ _ _ At(branch_run test alloc direct s w G))as Side.
destruct(negb _)eqn:T in Choice,Side.
- destruct(YqI _ _ _ _ _ Choice)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Enter:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Side|eapply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YB6;exact Choice]]]. }
change(extra.OPT_MMAP(eval s)[Var Local(strlit "seg");Var Local(strlit "pl");Var Local(strlit "br")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Se,Pl,Br in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(Yh guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(A:Ya en(strlit "nib")seg/\Ya en(strlit "nlen")pl/\Ya en(strlit "child")br).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct A as(N&L&C).
pose proof((YcWD track)start en z h hp live kinds seg pl br v hdr M B Enter Pool Buf N L C(or_intror In)Low Tab Run)as Tz.
destruct(tracked_allocating_typed_extension start en z h hp live kinds seg pl br arr count v M B Enter Pool Buf(or_intror In)Data Desc Room N L C Run)as(-> &Post).
exists hp,extension_block;split;[reflexivity|split;[right;reflexivity|exact(conj Post Tz)]].
- change(evaluate(Assign Local(strlit "r")(Var Local(strlit "br")),s)=(None,t))in Choice.
rewrite(YMR _ _ _ _ _ Br Choice);exists br,(kinds br);split;[reflexivity|split;[left;reflexivity|split;[exists hp,live,kinds;auto 9|exact Tab]]].
Qed.
End QdsB.
Module QdsC.
Import QaOO QaTw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaC QQ.
Import lemmas.
Import Quu QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QaC QgM.
Import QaX QAT QbX QgM.
Import QaLk QaLl.
Import asm.
Import QaLn QaMP QaPg QRE QAr QaUg QaUh QaUH QaSz QgL QdsA QdsB Qdro Qdr8 QaUi.
Theorem framed_tracked_typed_extension_mismatch(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr node key len level seg sl pl ptr size arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcKB s ->YdA s h hp live kinds ->live node ->kinds node=extension_block ->YeC s h hp live kinds key len ->(YkA track)s hdr ->w2n hdr<=w2n h ->Ya s(strlit "node")node ->Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")len ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->Ya s(strlit "pl")pl ->memory s(node+n2w 32)%w=Word seg ->memory s(node+n2w 40)%w=Word sl ->w2n level<=w2n len ->w2n pl<w2n sl ->w2n pl<=w2n len-w2n level ->indexed_node_data s h live kinds ->Yni h ptr size ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->evaluate(YcKB,s)=(None,t) ->exists r tag,Ya t(strlit "r")r/\w2n hp<=w2n r/\tracked_retained_typed_root s t h hp live kinds r tag arr count/\(YkA track)t hdr.
Proof.
intros M B At Pool In Kind Buf Tab Low N K L Kl P V Se Sl Pl Seg Size Bound Prefix Remaining Data Range Desc Room E.
let p:=eval hnf in YcKB in lazymatch p with DecCall _ _ _ ?args _=>set(es:=args)end.
change(evaluate(DecCall(strlit "br")One(strlit "_split_extension")es YcKF,s)=(None,t))in E.
pose proof(YHU _ _ _ _ _ s t E)as Tick.
destruct(Yhn _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&fin&Args&Look&Run&Wrap& ->).
assert(Call:QJ.entry_call s(strlit "_split_extension")es pc ls rt)by(exists vs;auto).
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s)))by(eapply reached_child;[exact At|apply bound_run with(rt:=rt);exact Call]).
unfold es in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite N,K,L,Kl,P,V,Pl in Args.
change(Some[ValWord node;ValWord(key+(level+n2w 0))%w;ValWord(len-level)%w;ValWord ptr;ValWord size;ValWord pl]=Some vs)in Args.
rewrite(proj1 WORD_ADD_0)in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "_split_extension")=Some(List.map(fun k=>(strlit k,One))["node";"rk";"rl";"vptr";"vlen";"pl"],(YcKH,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(A:Ya en(strlit "node")node/\Ya en(strlit "rk")(key+level)%w/\Ya en(strlit "rl")(len-level)%w/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size/\Ya en(strlit "pl")pl).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct A as(Nd&Rk&Rl&Pt&Sz&Pf).
assert(Fit:w2n pl<=w2n(len-level)%w)by(rewrite word_sub_w2n by(apply WORD_LS;exact Bound);exact Remaining).
destruct((framed_tracked_typed_extension_split_body track)start en z h hp live kinds hdr node(key+level)%w(len-level)%w seg sl pl ptr size arr count v M B Site Pool In Kind(YcLe s h hp live kinds key len level Buf Bound)Tab Low Nd Rk Rl Pt Sz Pf Seg Size Prefix Fit Data Range Desc Room Run)as(-> & (nh&more&ks&Pz&Dz&Vz&BrIn&BrK&Grow&Keep) &Tz).
lazymatch type of Wrap with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(End:reached QG.entry_call start YcKF after)by(eapply reached_child;[exact At|eapply continuation_run;[exact Call|exact Run|reflexivity|reflexivity]]).
assert(Loc:Ya after(strlit "seg")seg/\Ya after(strlit "pl")pl/\Ya after(strlit "br")hp).
{ unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Loc as(SegW&PlW&BrW);pose proof(YcY8 s h hp live kinds node seg sl Pool In(or_intror Kind)Seg Size)as Old.
destruct((framed_tracked_typed_split_wrap track)start after fin h nh more ks hdr seg pl hp arr count M B End Pz(Keep _ _(YcLd s h hp live kinds seg sl pl Old ltac:(lia)))BrIn Tz Low SegW PlW BrW Dz Vz Room Wrap)as(r&tag&R&Age& (endhp&final&tags&Pfin&Dfin&Vfin&Mem&Kr&G2&K2) &Tfin).
exists r,tag;split;[apply YcJ;[discriminate|exact R]|split;[destruct Age as[->| ->];[lia|pose proof Pz as(_&_&_&_&_&_&_&_&_&_&_&Blocks&_);pose proof(proj1 Blocks hp BrIn);lia]|split;[exists endhp,final,tags;split;[exact Pfin|split;[exact Dfin|split;[exact Vfin|split;[exact Mem|split;[exact Kr|split]]]]]|exact Tfin]]].
- intros n Hit;destruct(Grow n Hit)as(A1&Eq);destruct(G2 n A1)as(A2&Eq2);split;[exact A2|congruence].
- intros a l Buf0;exact(K2 _ _(Keep _ _ Buf0)).
Qed.
End QdsC.
Module QdsD.
Import QaOO QaTw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qr9.
Import Parameters.
Import Qr9 QoR QaN QgM.
Import QaX QAT QbX QAr QRE QgV.
Import QaMR QaPm QaPn QaRP QaMZ QaLk Qy0 Qbb Qa6I QaUi QaUH QaUP QgL QaSz QdsC Qdro Qdru Qdr8 QaUj.
Theorem framed_tracked_typed_insert_extension(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr node key len level ptr size arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yb1S s ->YdA s h hp live kinds ->live node ->kinds node=extension_block ->YeC s h hp live kinds key len ->Ya s(strlit "node")node ->Yk0 s key len level ptr size ->Ya s(strlit "go")(n2w 0) ->w2n level<=w2n len ->w2n hdr<=w2n h ->(YkA track)s hdr ->indexed_node_data s h live kinds ->Yni h ptr size ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Yb1S,s)=(None,t) -> (exists r tag,Ya t(strlit "r")r/\Ya t(strlit "go")(n2w 0) /\w2n hp<=w2n r/\tracked_retained_typed_root s t h hp live kinds r tag arr count/\(YkA track)t hdr) \/ (let slot:=(node+n2w 48)%w in let child:=theWord(memory s slot)in Ya t(strlit "r")node/\Ya t(strlit "go")(n2w 1) /\Ya t(strlit "next_slot")slot/\Ya t(strlit "next_node")child/\YfX live child/\memory t=memory s/\globals t=globals s).
Proof.
intros M B At Pool In Kind Buf N(K&Len&Lv&P&V)Off Bound Low T Data Range Desc Room E.
destruct(YcKE start s t node key level len M At N K Lv Len Bound E)as(en&fin&seg&sl&pl&Site&Run&_&Mem&Gl&RetMem&RetGl&Keep&Exit&Se&Sl&Pl&Seg&Size&A&Blen).
assert(D:memaddrs en=memaddrs s)by(rewrite(YbH _ _ _ _ Site),(YbH _ _ _ _ At);reflexivity).
assert(BE:be en=be s)by(rewrite(Qy0.reached_byte_order _ _ _ _ Site),(Qy0.reached_byte_order _ _ _ _ At);reflexivity).
destruct(YSo s en h hp live kinds Mem Gl D BE)as(Pen&Ben).
assert(Te:(YkA track)en hdr)by(apply((Y84 track)s en hdr hdr T(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]).
assert(Ne:Ya en(strlit "node")node)by(apply Keep;[repeat split;discriminate|exact N]).
pose proof(evaluate_invariants _ _ _ _ E)as(Dt&_&Bt&_);pose proof(evaluate_invariants _ _ _ _ Run)as(Df&_&Bf&_).
assert(D2:memaddrs t=memaddrs fin)by(congruence);assert(B2:be t=be fin)by(congruence).
destruct(bool_decide(pl=sl))eqn:Choice in Site,Run.
- destruct((Ycb9 track)en fin h hp live kinds hdr node(YN _ _(proj1 M)_ _ Site)(Pen Pool)Te In Kind Ne Run)as(_&_&_&R&On&Ns&Nc&Valid&_&M1&G1).
rewrite Mem in Nc,Valid;right;cbv zeta;split;[apply Exit;[repeat split;discriminate|exact R]|split;[apply Exit;[repeat split;discriminate|exact On]|split;[apply Exit;[repeat split;discriminate|exact Ns]|split;[apply Exit;[repeat split;discriminate|exact Nc]|split;[exact Valid|split;congruence]]]]].
- assert(Short:w2n pl<w2n sl)by(destruct(N.eq_dec(w2n pl)(w2n sl))as[Eq|Diff];[assert(pl=sl)by(rewrite<-(n2w_w2n pl),<-(n2w_w2n sl),Eq;reflexivity);subst pl;assert(bool_decide(sl=sl)=true)by(apply bool_decide_spec;reflexivity);congruence|lia]).
destruct(tracked_indexed_memory_frame s en h live kinds arr count Mem Data Desc)as(De&Ve).
destruct((framed_tracked_typed_extension_mismatch track)start en fin h hp live kinds hdr node key len level seg sl pl ptr size arr count M B Site(Pen Pool)In Kind(Ben _ _ Buf)Te Low Ne(Keep(strlit "key")_ ltac:(repeat split;discriminate)K)(Keep(strlit "level")_ ltac:(repeat split;discriminate)Lv)(Keep(strlit "klen")_ ltac:(repeat split;discriminate)Len) (Keep(strlit "vptr")_ ltac:(repeat split;discriminate)P)(Keep(strlit "vlen")_ ltac:(repeat split;discriminate)V)Se Sl Pl ltac:(rewrite Mem;exact Seg)ltac:(rewrite Mem;exact Size)Bound Short Blen De Range Ve Room Run)as(r&tag&R&Age& (nh&more&ks&Pf&Dfin&Vfin&Hit&Kr&Grow&Buff) &Tf).
destruct(YSo fin t h nh more ks RetMem RetGl D2 B2)as(Pt&Bt2).
left;exists r,tag;split;[apply Exit;[repeat split;discriminate|exact R]|split;[apply Exit;[repeat split;discriminate|unfold Ya;rewrite(Ybg(strlit "go")YcKB eq_refl _ _ _ Run I);apply Keep;[repeat split;discriminate|exact Off]]|split;[exact Age|split]]].
+destruct(tracked_indexed_memory_frame fin t h more ks arr count RetMem Dfin Vfin)as(Dend&Vend).
exists nh,more,ks;split;[exact(Pt Pf)|split;[exact Dend|split;[exact Vend|split;[exact Hit|split;[exact Kr|split;[exact Grow|intros a l H;exact(Bt2 _ _(Buff _ _(Ben _ _ H)))]]]]]].
+apply((Y84 track)fin t hdr hdr Tf(N.le_refl _));[rewrite RetGl;reflexivity|exact D2|intros;rewrite RetMem;reflexivity].
Qed.
End QdsD.
Module QdsE.
Import QaOO QaTw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaC Qk6 QQ.
Import lemmas.
Import Quu QoR.
Import Parameters.
Import QoR QaQ Qr9.
Import Parameters.
Import Qr9 QoR QgX QaC QI2 QgM.
Import QaX QAT QbX Q8T QRE QaMR QgM Qa6E QSg Quu QaP3 QaMZ QI2 QaRB QaR0 QaLj QaFn QaUj QaUH QaUP QgL QaSz QaUR QAr QdsD Qdro Qdru Qdr8 Qdrw QaUk.
Theorem framed_tracked_typed_extension_dispatch(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds node key len level ptr size hdr arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yqt s ->YdA s h hp live kinds ->live node ->kinds node=extension_block ->node<>n2w 0 ->Ya s(strlit "node")node ->YeC s h hp live kinds key len ->Yk0 s key len level ptr size ->w2n level<=w2n len ->Ya s(strlit "go")(n2w 0) ->w2n hdr<=w2n h ->(YkA track)s hdr ->indexed_node_data s h live kinds ->Yni h ptr size ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Yqt,s)=(None,t) -> (exists r tag,Ya t(strlit "r")r/\Ya t(strlit "go")(n2w 0) /\w2n hp<=w2n r/\tracked_retained_typed_root s t h hp live kinds r tag arr count/\(YkA track)t hdr) \/ (let slot:=(node+n2w 48)%w in let child:=theWord(memory t slot)in YdA t h hp live kinds/\(YkA track)t hdr/\YeC t h hp live kinds key len/\Ya t(strlit "r")node/\Ya t(strlit "go")(n2w 1) /\Ya t(strlit "next_slot")slot/\Ya t(strlit "next_node")child/\YfX live child/\ indexed_node_data t h live kinds/\Yhv t arr h count/\forall a,YZ8 live kinds a ->memory t a=memory s a).
Proof.
intros M B At Pool In Kind Nz N Buf(Ky&Ln&Le&V&VL)Bound Go Low Table Data Range Desc Room E;pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&_);pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag;change(theWord(memory s node)=n2w 2)in Tag;pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof(branch_guard s _ node(n2w 0)N)as G;destruct(bool_decide(node=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
let p:=eval hnf in Yqt in lazymatch p with If ?g ?yes ?no=>change(evaluate(If g yes no,s)=(None,t))in E;pose proof(reached_child _ _ _ _ _ _ At(branch_run g yes no s _ G))as AtK end.
rewrite(Ynk _ _ _ _ G)in E;destruct(YwI _ _ _ _ _ _ _ _ AtK E)as(val&z&Read&Inner&Run& ->).
assert(Cell:memory s(node+n2w 0)%w=Word(n2w 2)).
{ rewrite(proj1 WORD_ADD_0),<-Tag;destruct(memory s node);reflexivity. }
pose proof(YxK s node 0(n2w 2)val N Cell Read)as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ya5 _ _ _ _ Run)as(x&Reject&Rest).
assert(K:Ya en(strlit "k")(n2w 2))by reflexivity.
destruct(YcHD en x(n2w 2)C K Reject)as(_& ->).
pose proof(reached_child _ _ _ _ _ _ Inner(seq_right_run _ _ _ _ Reject))as AtSeq.
destruct(Ya5 _ _ _ _ Rest)as(u&W&Choice).
pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ W))as AtIf.
assert(Ne:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
assert(Own:path_returned_root en h node)by(apply Y3Y;exists hp,live,kinds;exact(conj Pool(or_intror In))).
pose proof((YcX4 track)en u hdr h node C Own Nz Ne Low Table W)as Tu.
destruct(YcLz en u h hp live kinds node C Pool In Ne W)as(Post&Loc&KeepBuf).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Loc;exact Ne).
assert(Ku:Ya u(strlit "k")(n2w 2))by(unfold Ya;rewrite Loc;exact K).
pose proof(branch_guard u _(n2w 2)(n2w 1)Ku)as T1;pose proof(branch_guard u _(n2w 2)(n2w 2)Ku)as T2.
rewrite(Ynk _ _ _ _ T1),(Yrw _ _ _ _ T2)in Choice.
assert(Args:Yk0 u key len level ptr size)by(unfold Yk0,Ya;rewrite Loc;unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(Off:Ya u(strlit "go")(n2w 0))by(unfold Ya;rewrite Loc;exact Go).
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ W);exact C).
lazymatch type of AtIf with reached _ _(If ?g ?yes(If ?f ?m ?n))_=>pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run g yes(If f m n)u _ T1))as Second;pose proof(reached_child _ _ _ _ _ _ Second(branch_run f m n u _ T2))as Ext end.
pose proof Pool as(_&_&_&_&_&_&_&_&_&Above&_&Blocks&_).
pose proof(invalidate_indexed_node en u h hp live kinds node C Blocks In Ne Data W)as Du.
pose proof(proj1 Blocks node In)as Hi;pose proof(w2n_lt hp)as Cap.
pose proof(Ych4 en u h arr count node C Ne Desc Room ltac:(specialize(Above node In);lia)ltac:(rewrite Kind in Hi;change(w2n node+56<=w2n hp)in Hi;lia)W)as Vu.
destruct((framed_tracked_typed_insert_extension track)start u z h hp live kinds hdr node key len level ptr size arr count M B Ext Post In Kind(KeepBuf _ _ Buf)Nu Args Off Bound Low Tu Du Range Vu Room Choice)as[(r&tag&R&Done&Age& (nh&more&ks&Pf&Dz&Vz&Hit&Kr&Grow&Bf) &Tf)|(R&On&Ns&Nc&Valid&Mem&Gl)].
- left;exists r,tag;split;[apply YcJ;[discriminate|exact R]|split;[apply YcJ;[discriminate|exact Done]|split;[exact Age|split;[exists nh,more,ks;split;[exact Pf|split;[exact Dz|split;[exact Vz|split;[exact Hit|split;[exact Kr|split;[exact Grow|intros a l H;exact(Bf _ _(KeepBuf _ _ H))]]]]]]|exact Tf]]]].
- pose proof(evaluate_invariants _ _ _ _ Choice)as(D&_&BE&_);destruct(YSo u z h hp live kinds Mem Gl D BE)as(Pz&Bz).
assert(Tz:(YkA track)z hdr)by(apply((Y84 track)u z hdr hdr Tu(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]).
destruct(tracked_indexed_memory_frame u z h live kinds arr count Mem Du Vu)as(Dz&Vz).
right;cbv zeta;change(memory(YcX s z(strlit "k")))with(memory z);rewrite Mem.
split;[exact(Pz Post)|split;[exact Tz|split;[exact(Bz _ _(KeepBuf _ _ Buf))|split;[apply YcJ;[discriminate|exact R]|split;[apply YcJ;[discriminate|exact On]|split;[apply YcJ;[discriminate|exact Ns]|split;[apply YcJ;[discriminate|exact Nc]|split;[exact Valid|split;[exact Dz|split;[exact Vz|]]]]]]]]]].
intros a Hit;destruct(Ybiu en u node C Ne W)as(_&Away).
pose proof(YcKA(w2n hp)kinds live node a ltac:(pose proof(w2n_lt hp);lia)Blocks In(Ycao _ _ _ Hit))as Out;apply Away;unfold Ybv1 in Out;tauto.
Qed.
End QdsE.
Module QdsF.
Import QaOO QaTw QaSw QAr.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaN QaC Qk6 QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QaC QaN QgM.
Import QaX QAT QbX QgM Qa6E Qa6F QdH QbC QaQy QaMZ QAr QaRO.
Import Logic.FunctionalExtensionality.
Import QaUd QaUk QaUY QaUP QaQy QaSz Qds7 QdsE Qds2 Qdru Qdr8 QaUl.
Theorem framed_tracked_typed_extension_rows_closed(track:bool) `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)h hdr arr count:mapped start ->base_addr start=n2w sourceBase ->(framed_tracked_typed_extension_row track)start h hdr arr count.
Proof.
intros M Base s t hp live kinds root oldslot node key len level ptr size At Pool In Kind Nz Node Slot Root Parent Old Buf Keys Bound Low Table Data Range Desc Room E.
do 4(let val:=fresh "value" in let fin:=fresh "after" in destruct(YwI _ _ _ _ _ _ _ _ At E)as(val&fin&_&Next&Inner& ->);clear E At;rename Inner into E;rename Next into At).
destruct(Ya5 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya5 _ _ _ _ Rest)as(z&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as Site.
destruct(Yc5 _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:Yk0 en key len level ptr size)by(unfold en,Yk0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
pose proof((framed_tracked_typed_extension_dispatch track)start en z h hp live kinds node key len level ptr size hdr arr count M Base Site Pool In Kind Nz Nd Buf Args Bound eq_refl Low Table Data Range Desc Room Choice)as Act.
assert(Sz:Ya z(strlit "slot")oldslot/\Ya z(strlit "result")root).
{ split;unfold Ya;[rewrite(Ybg(strlit "slot")Yqt eq_refl _ _ _ Choice I)|rewrite(Ybg(strlit "result")Yqt eq_refl _ _ _ Choice I)];unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption. }
assert(C:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(YN _ _(proj1 M)_ _ Site)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in*end.
assert(Go:forall w,Ya z(strlit "go")w ->Ya fin(strlit "go")w)by(intros w H;unfold Ya;rewrite(Ybg(strlit "go")YUl eq_refl _ _ _ Tail I);exact H).
destruct Act as[(r&tag&R&Off&Age& (nh&more&ks&Pz&Dz&Vz&Hit&Kr&Grow&Bz) &Tz)|(Pz&Tz&Bz&R&On&Ns&Nc&Valid&Dz&Vz&OldCells)].
- destruct((Ycb7 track)z fin h nh more ks hdr root oldslot r C Pz Tz Low(Ycb6 _ _ _ _ _ _ Grow Parent)Hit(proj1 Sz)(proj2 Sz)R Tail)as(pub&Live&Res&Pf&Tf&_).
assert(EndData:indexed_node_data fin h more ks/\ Yhv fin arr h count).
{ destruct Parent as[Zero|(_&parent&Pin&Link)].
- subst oldslot;destruct(Yca3 z fin r C(proj1 Sz)R Tail)as(_&Mem&_);exact(tracked_indexed_memory_frame z fin h more ks arr count Mem Dz Vz).
- destruct(Grow parent Pin)as(LiveP&Kp);assert(Apart:r<>parent).
{ intro Eq;subst r;pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&Blocks&_);pose proof(proj1 Blocks parent Pin);pose proof(YkQ(kinds parent));lia. }
assert(Link2:Ych5(ks parent)parent oldslot)by(rewrite Kp;exact Link).
destruct((framed_tracked_typed_interior_tail track)z fin h nh more ks hdr parent oldslot r arr count C Pz Tz Low LiveP Link2(or_intror Hit)Apart(proj1 Sz)R Dz Vz Room Tail)as(_&Df&Vf&_);exact(conj Df Vf). }
destruct EndData as(Df&Vf).
left;exists pub;split;[repeat(apply YcJ;[discriminate|]);exact(Go _ Off)|split;[repeat(apply YcJ;[discriminate|]);exact Res|split;[exists nh,more,ks;exact(conj Pf(conj Df(or_intror Live)))|exact(conj Vf Tf)]]].
- destruct((Ycb7 track)z fin h hp live kinds hdr root oldslot node C Pz Tz Low Parent In(proj1 Sz)(proj2 Sz)R Tail)as(pub&Live&Res&Pf&Tf&Bf&Mem&Select).
assert(Same:forall a,memory fin a=memory z a).
{ apply Mem;destruct Parent as[Zero|(_&Par)];[right;exact Zero|destruct Old as[Zero|Cell];[right;exact Zero|left;rewrite(OldCells oldslot Par);exact Cell]]. }
destruct(Select _ _ Ns Nc)as(Sf&Cf).
assert(EqMem:memory fin=memory z)by(apply functional_extensionality;exact Same).
destruct(tracked_indexed_memory_frame z fin h live kinds arr count EqMem Dz Vz)as(Df&Vf).
right;split;[|exact(conj Df Vf)];set(next:=(node+n2w 48)%w)in*;set(child:=theWord(memory z next))in*.
exists pub,next,child;split;[exact Live|split;[repeat(apply YcJ;[discriminate|]);exact Res|split;[exists node;split;[exact In|left;auto]|split;[repeat(apply YcJ;[discriminate|]);exact Sf|split;[exact Valid|split;[repeat(apply YcJ;[discriminate|]);exact Cf|split]]]]]].
+change(memory fin next=Word child);rewrite Same;unfold child;destruct(memory z next);reflexivity.
+split;[repeat(apply YcJ;[discriminate|]);exact(Go _ On)|exact(conj Pf(conj Tf(Bf _ _ Bz)))].
Qed.
Definition tracked_typed_extension_rows_closed `{pair_check:DescriptorPairCheck} {F} := @framed_tracked_typed_extension_rows_closed true pair_check F.
End QdsF.
Module QdsG.
Import QaTw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr QRE QaMZ QR5 QgM QdH QaL8 QaM0 QaUT QaUU QaMc QgL QaTk QaU5 QaU1 Qdry Qdrz QdrU Qdrg Qdrd.
Local Opaque guestAst Yi evaluate.
Import QaUm.
Theorem tracked_typed_leaf_insert_update `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h node vp vl arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ys5 s ->Ya s(strlit "m")h ->Ya s(strlit "root")node ->YL7 s h ->memory s h=Word node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->typed_root_handle s h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vl ->Yni h vp vl ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Ys5,s)=(None,t) ->exists r,Ya t(strlit "m")h/\Ya t(strlit "root")r/\typed_returned_node t h r/\Yhv t arr h count.
Proof.
intros M B At H Old Own Cell Nz Tag Typed P0 L0 Range Descs Room E.
pose proof(YcM5 start s t h node M B At H Old Own Cell Nz Tag E)as(q&Hq&Q&Tree).
destruct(YqI _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YB6;exact E]]]. }
assert(D:FLOOKUP Yi(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn__mpt_insert_node,One)))by(vm_compute;reflexivity).
destruct(buffered_typed_root s h node Own Typed Cell)as(key&len&hp&live&kinds&Pair&Pool& (Data& [Z|In]) &Buf);[contradiction|].
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&_&Graph&_).
assert(Kind:kinds node=leaf_block)by(pose proof(proj1(Graph node In))as T;rewrite Tag in T;destruct(kinds node);first[reflexivity|discriminate T]).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;rewrite Old,Pair in Args.
rewrite P0,L0 in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Keys:Yk0 entry key len(n2w 0)vp vl)by(unfold entry,Yk0,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
assert(Buf0:YeC entry h hp live kinds(key+n2w 0)%w(len-n2w 0)%w)by(rewrite(proj1 WORD_ADD_0);replace(len-n2w 0)%w with len by word_ring;exact Buf).
destruct(tracked_typed_leaf_root_insertion start entry z h hp live kinds node key len(n2w 0)vp vl arr count v M B Visit N Pool In Kind Nz Buf0 Keys Data Range Descs Room Run)as(r& -> &Flds&Vz).
assert(R:Ya(set_var(strlit "root")(ValWord r)(set_locals(locals s)z))(strlit "root")r)by reflexivity.
unfold Ya in Q,R;rewrite R in Q;injection Q as<-.
exists r;exact(conj Hq(conj R(conj(join_returned_node_fields _ h r Tree Flds)Vz))).
Qed.
End QdsG.
Module QdsH.
Import QaOO QaTw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN QQ.
Import lemmas.
Import Qd0 QoR Qjb.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QaN QgM.
Import QaX QAT QbX QgM Qns QdH Qd0.
Import QaR0 QaMZ QRE QaR8 QAr QaUd QaUb QaUc QaU1 QaSz QgL QaRO Qds7 Qds5 Qds6 Qdrd Qdr8 QaUn.
Theorem framed_tracked_typed_cursor_row(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr root slot node key len level ptr size arr count:mapped start ->base_addr start=n2w sourceBase ->(framed_tracked_typed_extension_row track)start h hdr arr count ->reached QG.entry_call start Ydi s ->YdA s h hp live kinds ->Ych6 s live kinds root slot node ->Ya s(strlit "node")node ->Ya s(strlit "slot")slot ->Ya s(strlit "result")root ->YeC s h hp live kinds key len ->Yk0 s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(YkA track)s hdr ->indexed_node_data s h live kinds ->Yni h ptr size ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Ydi,s)=(None,t) ->(framed_tracked_typed_row_outcome track)t h hp live kinds hdr key len arr count.
Proof.
intros M B Ext At Pool Cursor N Sl R Buf Keys Bound Low T Data Range V Room E.
assert(Par:slot=n2w 0 \/(live root/\YZ8 live kinds slot/\memory s slot=Word node))by(destruct Cursor as[(Z&_)|(Live&P&Cell&_)];auto).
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
Theorem framed_tracked_typed_insert_loop(track:bool) `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)h hdr arr count:mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->(framed_tracked_typed_extension_row track)start h hdr arr count ->forall s t hp live kinds root slot node key len level ptr size,reached QG.entry_call start(While Yd1 Ydi)s ->Ya s(strlit "go")(n2w 1) ->Ya s(strlit "result")root ->Ya s(strlit "slot")slot ->Ya s(strlit "node")node ->YdA s h hp live kinds ->(YkA track)s hdr ->Ych6 s live kinds root slot node ->YeC s h hp live kinds key len ->Yk0 s key len level ptr size ->w2n level<=w2n len ->indexed_node_data s h live kinds ->Yni h ptr size ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->evaluate(While Yd1 Ydi,s)=(None,t) ->exists r,Ya t(strlit "result")r/\typed_returned_node t h r/\Yhv t arr h count/\(YkA track)t hdr.
Proof.
intros M B Low Ext s;remember(clock s)as fuel eqn:Clock;revert s Clock;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t hp live kinds root slot node key len level ptr size At Go Res Sl N Pool Table Cursor Buf Keys Bound Data Range Desc Room E.
assert(G:eval s Yd1=Some(ValWord(n2w 1)))by(cbn[Yd1 Yvt eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(Ydi,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(YfU Ydi eq_refl _ _ _ Row)as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start Ydi(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct((framed_tracked_typed_cursor_row track)start(dec_clock s)u h hp live kinds hdr root slot node key len level ptr size arr count M B Ext Site Pool Cursor N Sl Res Buf Keys Bound Low Table Data Range Desc Room Row)as[(r&Off&R&Pr&Du&Tt)|((pub&next&child&Vpub&Result&Slot&Sl0&Ch&Nd&Link&On&P&T&KeyB) &Du&Vu)].
+assert(Stop:eval u Yd1=Some(ValWord(n2w 0)))by(cbn[Yd1 Yvt eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as<-;exists r;auto.
+assert(Next:reached QG.entry_call start(While Yd1 Ydi)u)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact C|exact Row|auto]]).
destruct(Ycaj start u M B Next On)as(k&l&lev&floor&v&n&K&Lv&L&V&Size&Slice&Fit).
assert(Keep:forall name w,framed name Ydi=true ->Ya s name w ->Ya u name w)by(intros name w Fr H;unfold Ya;rewrite(Ybg name Ydi Fr _ _ _ Row I);exact H).
destruct Keys as(K0&L0&_&V0&S0).
assert(KU:=Keep(strlit "key")key eq_refl K0);assert(LU:=Keep(strlit "klen")len eq_refl L0).
unfold Ya in KU,K,LU,L;rewrite K in KU;injection KU as<-;rewrite L in LU;injection LU as<-.
pose proof(evaluate_clock _ _ _ _ Row)as Drop;change(clock u<=clock s-1)in Drop.
assert(PU:=Keep(strlit "vptr")ptr eq_refl V0);assert(SU:=Keep(strlit "vlen")size eq_refl S0).
unfold Ya in PU,V,SU,Size;rewrite V in PU;injection PU as<-;rewrite Size in SU;injection SU as<-.
exact(IH(clock u)ltac:(lia)u eq_refl t hp live kinds pub next child k l lev v n Next On Result Sl0 Nd P T(or_intror(conj Vpub(conj Slot(conj Link Ch))))KeyB(conj K(conj L(conj Lv(conj V Size))))Fit Du Range Vu Room E).
Qed.
End QdsH.
Module QdsI.
Import QaOO QaTw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qd0 QoR Qjb.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr QaM0 QRE QR5 QgM QaMZ Qns QdH Qa6Q Qd0 Qa1 Qgh QaUn QaUd QaU1 QaSz QgL QaUU QaTk QdsH Qds7 Qdrd Qdr8 Qdrz QdrU QaUo.
Theorem framed_tracked_typed_internal_insert_body(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds node key len ptr size arr count ret hdr:mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->(framed_tracked_typed_extension_row track)start h hdr arr count ->reached QG.entry_call start(Yh guestFn__mpt_insert_node)s ->Ya s(strlit "node")node ->YdA s h hp live kinds ->live node ->node<>n2w 0 ->(kinds node=extension_block \/kinds node=branch_block) ->YeC s h hp live kinds key len ->Yk0 s key len(n2w 0)ptr size ->(YkA track)s hdr ->indexed_node_data s h live kinds ->Yni h ptr size ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Yh guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\typed_returned_node t h r/\Yhv t arr h count/\(YkA track)t hdr.
Proof.
intros M B Low Ext At Nd Pool In Nz Kind Buf Keys Table Data Range Desc Room Run;rewrite insertion_prologue_checked in Run,At;unfold Yb2B,Yb2A in Run,At.
do 3(lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_=>let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&Read&BodyRun& ->);injection Read as<-;pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl))as Next;clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
unfold Yb29 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While Yd1 Ydi,entry))as[[o|]u]eqn:Loop.
- injection Run as ->_;exact(False_rect _(YfU(While Yd1 Ydi)eq_refl _ _ _ Loop)).
- pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Site.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd).
assert(Args:Yk0 entry key len(n2w 0)ptr size)by(unfold entry,Yk0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
destruct((framed_tracked_typed_insert_loop track)start h hdr arr count M B Low Ext entry u hp live kinds(n2w 0)(n2w 0)node key len(n2w 0)ptr size Site eq_refl eq_refl eq_refl N Pool Table(or_introl(conj eq_refl(conj In(conj Nz Kind))))Buf Args(N.le_0_l _)Data Range Desc Room Loop)as(r&R&Ready&Vz&Tab).
destruct(YmR u _(Var Local(strlit "result"))r ret R Run)as(-> & ->);exists r;auto.
Qed.
Import QaL8 QaM0.
Local Opaque guestAst Yi evaluate.
Theorem framed_tracked_typed_internal_insert_update(track:bool) `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h node vp vl arr count hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ys5 s ->Ya s(strlit "m")h ->Ya s(strlit "root")node ->YL7 s h ->memory s h=Word node ->node<>n2w 0 ->(theWord(memory s node)=n2w 2 \/theWord(memory s node)=n2w 3) ->typed_root_handle s h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vl ->Yni h vp vl ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->w2n hdr<=w2n h ->(YkA track)s hdr ->(framed_tracked_typed_extension_row track)start h hdr arr count ->evaluate(Ys5,s)=(None,t) ->exists r,Ya t(strlit "m")h/\Ya t(strlit "root")r/\typed_returned_node t h r/\Yhv t arr h count.
Proof.
intros M B At H Old Own Cell Nz Tag Typed P0 L0 Range Descs Room Low Table Ext E.
destruct(YqI _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YB6;exact E]]]. }
assert(D:FLOOKUP Yi(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn__mpt_insert_node,One)))by(vm_compute;reflexivity).
destruct(buffered_typed_root s h node Own Typed Cell)as(key&len&hp&live&kinds&Pair&Pool& (Data& [Z|In]) &Buf);[contradiction|].
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&_&Graph&_).
assert(Kind:kinds node=extension_block \/kinds node=branch_block)by(pose proof(proj1(Graph node In))as T;destruct Tag as[Z|Z];rewrite Z in T;destruct(kinds node);try discriminate T;auto).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;rewrite Old,Pair in Args.
rewrite P0,L0 in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Keys:Yk0 entry key len(n2w 0)vp vl)by(unfold entry,Yk0,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
assert(Buf0:YeC entry h hp live kinds(key+n2w 0)%w(len-n2w 0)%w)by(rewrite(proj1 WORD_ADD_0);replace(len-n2w 0)%w with len by word_ring;exact Buf).
destruct((framed_tracked_typed_internal_insert_body track)start entry z h hp live kinds node key len vp vl arr count v hdr M B Low Ext Visit N Pool In Nz Kind Buf Keys Table Data Range Descs Room Run)as(r& -> &TypedR&Vz&_).
exists r;split;[|split;[|exact(conj TypedR Vz)]];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact H|reflexivity].
Qed.
Definition tracked_typed_internal_insert_update `{pair_check:DescriptorPairCheck} {F} := @framed_tracked_typed_internal_insert_update true pair_check F.
End QdsI.
Module QdsJ.
Import QaTw QaUG Qdrn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QvA Qan QaQ.
Import Parameters.
Import QoR QgX QgM.
Import QaX QAT QbX QvA QAr QgM QgX QdH QZr QaL8 QaM0 QcN QgL QaTk QaU1 QdrU Qdrd.
Local Opaque guestAst Yi evaluate.
Import QaUl QaUo QaUm QdsF QdsI QdsG QaUp.
Theorem tracked_positive_typed_setter_arm `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h hdr arr n old ptr len:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YxP s ->Ya s(strlit "m")h ->Ya s(strlit "root")old ->memory s h=Word old ->YL7 s h ->typed_root_handle s h ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->Yni h ptr len ->len<>n2w 0 ->Yhv s arr h n ->w2n arr+16*n<=w2n h ->w2n hdr<=w2n h ->YcO s hdr ->evaluate(YxP,s)=(None,t) ->exists r,Ya t(strlit "m")h/\Ya t(strlit "root")r/\typed_returned_node t h r/\Yhv t arr h n.
Proof.
intros M B At H R Cell Paths Typed P L Range Nonzero V Room Low Table Run.
destruct(decide(old=n2w 0))as[->|Nz].
{ apply(tracked_typed_empty_path_arm start s t h arr n M B At H R Paths);[exists ptr,len;auto|exact Run]. }
assert(Pos:(n2w 0<+len)%w=true).
{ apply WORD_LO;change(0<w2n len);destruct(N.eq_dec(w2n len)0)as[Eq|Ne];[exfalso;apply Nonzero;rewrite<-(n2w_w2n len),Eq;reflexivity|lia]. }
assert(Ptr:ptr<>n2w 0).
{ intro Eq;subst ptr;destruct(proj2 Range Pos)as(_&Lo&_);change(w2n YG<=0)in Lo;vm_compute in Lo;lia. }
let g:=eval hnf in YxP in lazymatch g with If ?guard _ _=>change(evaluate(If guard YzH Ys5,s)=(None,t))in Run;assert(G:eval s guard=Some(ValWord(n2w 0)))end.
{ cbn[eval extra.OPT_MMAP asm.word_cmp];rewrite P,L;cbn[ValWord];assert(X:bool_decide(ptr=n2w 0)=false)by(destruct(bool_decide(ptr=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]);assert(Y:bool_decide(len=n2w 0)=false)by(destruct(bool_decide(len=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]);rewrite X,Y;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ G))as Visit;rewrite(Ynk _ _ _ _ G)in Run.
destruct(decide(theWord(memory s old)=n2w 1))as[Tag|Other].
- exact(tracked_typed_leaf_insert_update start s t h old ptr len arr n M B Visit H R Paths Cell Nz Tag Typed P L Range V Room Run).
- assert(Tags:theWord(memory s old)=n2w 2 \/theWord(memory s old)=n2w 3).
{ destruct Typed as(hp&r&live&kinds& (_&_&_&_&_&_&_&_&_&_&_&_&Graph&_) & (_&_&Edges) &Stored&Member).
rewrite Cell in Stored;injection Stored as<-;destruct Member as[Z|In];[contradiction|].
pose proof(proj1(Graph old In))as Tag;specialize(Edges old In);destruct(kinds old);cbn[Ynl]in Tag;intuition congruence. }
exact(tracked_typed_internal_insert_update start s t h old ptr len arr n hdr M B Visit H R Paths Cell Nz Tags Typed P L Range V Room Low Table(tracked_typed_extension_rows_closed start h hdr arr n M B)Run).
Qed.
End QdsJ.
Module QdsK.
Import QaTw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QN QT QU QbX QJ QaX QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QvA QMe QaQ QaS QKX.
Import Parameters.
Import Qwi QoR QgM.
Import QaX QAT QbX Qwi QvA.
Import Qa1 QaB QaM QZr QAr QWU QaM0.
Import QaOy QaOt QaS QaU0 QaTk QaTl QaU1 QaU3 QaU4 QGF Qdrc QdrU QdrW Qdrd Qdrf.
Local Opaque guestAst Yi evaluate.
Import QaUq.
Lemma structural_typed_handle {F}(s:state 64 F)h:typed_root_handle s h ->Y98 s h.
Proof.
intros(hp&root&live&kinds& (out&dst&sec&Hp&O&D&Room&Low&Key&Above&Sec&Blocks&Graph&Paths&High) &_&Cell&In).
exists hp,out,dst,root,sec,live,kinds;repeat first[assumption|split].
Qed.
Import QaUp QdsJ.
Theorem tracked_positive_descriptor_setter `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->tracked_descriptor_setter_effect start lower.
Proof.
intros M B s t h hdr arr n ptr len ret At H Typed Ptr Len(Valid&Nz)V Size Below(out&dst&O&D&OL&DL)Order Table E Time.
pose proof(structural_typed_handle s h Typed)as Own.
destruct(YcIr _ _ _ _ _ _ _ _ E)as(en&last&Edge&Tail& ->).
pose proof(YcKi start s en h M B At H Own Edge)as(Hm&Data).
pose proof(Ycgj start s setter_body M B eq_refl At out O)as Sponge.
assert(WS:Yg2 out<=w2n arr)by(unfold Yg2;apply N.max_lub;lia).
destruct(tracked_setter_binding_fields start s en h arr n out M B At H Typed V O WS Size Edge)as(Fields&Ven).
assert(Args:Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")len).
{ destruct(Ymq _ _ _ _ _ _ _ _ _ _ setter_binding_path(YN _ _(proj1 M)_ _ At)Edge)as(pc&ls&rt&val&z&_&_& ->).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct(YcFV start s M B At)as(hp&argn&P&Cap&_).
assert(Credit:YaJ(w2n hdr)(globals s)).
{ destruct Own as(p&o0&d0&root&sec&live&kinds&Ptr0&_&_&Room&_);rewrite P in Ptr0;injection Ptr0 as<-;exists hp;split;[exact P|lia]. }
pose proof(YcX2 start s en h hdr M B At H Order Credit Table Edge)as T.
pose proof(YcWw start s en h hdr M B At H Credit Edge)as Floor.
pose proof(reached_child _ _ _ _ _ _ At Edge)as RootSite.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&end_&Read&Rest& ->).
destruct(YDA _ _ _ _ _ _ _ _ _ RootSite Tail)as(v2&z&Read2&_&Parent&_).
rewrite Read in Read2;injection Read2 as<-.
destruct(YcGL en v Read)as(handle&old&Handle&Cell& ->).
unfold Ya in Handle;rewrite Hm in Handle;injection Handle as<-.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>destruct(YaG p q st end_ ret eq_refl Rest)as(before&Step&Store)end.
pose proof(reached_child _ _ _ _ _ _ Parent(seq_left_run _ _ _))as Site.
assert(Data':YL7(set_var(strlit "root")(ValWord old)en)h).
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
destruct(tracked_positive_typed_setter_arm start row before h hdr arr n old ptr len M B Site HH RR Cell Data' (join_indexed_root_fields row h(YcKh row h Data')Fields) (proj1 Args') (proj2 Args')Valid Nz Ven Size Below T Step)as(r&Hafter&Rafter&Node&Vafter).
exact(tracked_publish_typed_indexed_root before end_ h r ret arr n Hafter Rafter Node Vafter Size Store).
Qed.
Definition positive_descriptor_setter {F} := @tracked_positive_descriptor_setter Ycgd F.
End QdsK.
Module QdsL.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qai.
Import Qaw Qah QaM QaTt QAr QdrY QaTv QaU0 QaUq QdrZ Qdrc QdsK QaUr.
Theorem validated_descriptor_builder input ctxt s0 k hdr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->descriptor_builder_results start hdr lower.
Proof.
intros D start Prior Saved;apply(descriptor_rows_build input ctxt s0 k hdr lower D Prior Saved).
apply(descriptor_rows_via_setter input ctxt s0 k hdr lower D);apply positive_descriptor_setter.
- split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)].
- exact(Yaa _ _ _ D).
Qed.
End QdsL.
Module QdsM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QafH QaS8 QaUr Qis Qii QaTl QaTk QaP1 QWU QcN QaL1 Qex Qwp Qgh Qak QG QJ Qe0 Qaf QY Qaq SiteTracker QU QT QN Qah Qaw Qai QQ Qad.
Import QdsL QdrW QdrU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QafI.
Local Lemma binding_values {F} k sh name xs tail(s t:state 64 F):lchild(DecCall k sh name xs tail)s tail t ->exists b ls rt val z,QJ.entry_call s name xs b ls rt/\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\t=set_var k val(set_locals(locals s)z).
Proof. intro E;inversion E;subst;do 5 eexists;split;[eassumption|split;[eassumption|reflexivity]]. Qed.
Theorem indexed_root_caller_handle input ctxt s0 k entry site caller args hdr mark arr n lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry ->lreach(Yh guestFn_build_mpt_indexed)entry site caller ->YJ site(strlit "mpt_root")args ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Y7Q entry mark arr n ->(0<n ->YyM start hdr arr) ->w2n hdr<=w2n mark ->w2n mark<=w2n Yy ->YcO entry hdr ->lower<=clock caller ->Ya caller(strlit "m")mark/\typed_root_handle caller mark.
Proof.
intros D start At Lex Here Prior Saved Call Order Low Fit Tab Cut.
pose proof Call as(Hp&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YdPc entry caller site args Lex Here)as(en&init&Mark&New&Head&Loop&Tail).
assert(Init:reached QG.entry_call start YcIW init).
{ exact(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ At(Ys6 _ _ _ _ Mark)) (Ys6 _ _ _ _ New)). }
destruct(binding_values _ _ _ _ _ _ _ Mark)as(pc&ls&rt&val&z& (vs&A&Look&Tick) &Run& ->).
pose proof(Yal _ _ _ _ _ _ _ _ _ C YPK Look)as ->.
destruct(YmR(set_locals ls(dec_clock entry))z(Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
destruct(binding_values _ _ _ _ _ _ _ New)as(b&ps&sh&v&fin&Enter&Build& ->).
assert(Fn:FLOOKUP Yi(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yh guestFn_mpt_new,One)))by(vm_compute;reflexivity).
lazymatch type of Enter with QJ.entry_call ?st ?name ?xs ?body ?ls ?rt=>destruct(Yo1 st name xs body ls rt _ _ _[ValWord(n2w 0);ValWord(n2w 0)]C Fn Enter eq_refl)as(-> & ->)end.
lazymatch type of Build with evaluate(_,?st)=_=>set(inside:=st)in*end.
assert(R:Ya inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:Ya inside(strlit "secured")(n2w 0))by reflexivity.
destruct(YcGH inside fin mark _ _ v C Hp Fit R S Build)as((-> &Room&Cap&G&Mem) &_).
lazymatch type of Init with reached _ _ _ ?st=>set(u:=st)in*end.
set(head:=set_var(strlit "i")(ValWord(n2w 0))u)in*.
destruct(YcIY start u M(Yaa _ _ _ D)Init)as(h&Key&Owned).
assert(H:Ya u(strlit "m")mark)by reflexivity;unfold Ya in Key;rewrite H in Key;injection Key as<-.
assert(Tu:YcO u hdr).
{ apply(YqT entry u hdr hdr Tab(N.le_refl _)).
- change(FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals entry)(strlit "bs"));rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(proj1(evaluate_invariants _ _ _ _ Build)).
- intros a _ Small;apply Mem;left;lia. }
assert(Inv:YcX3 head hdr mark).
{ split;[exact(YcKc u mark Owned)|split;[exact Tu|unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H]]. }
pose proof(reached_trans _ _ _ _ _ _ At Head)as Actual.
destruct(Ycd2 input ctxt s0 k head caller hdr mark lower D Prior Saved Low Actual Inv Loop Cut)as(Graph&_&Handle).
split;[exact Handle|apply(join_indexed_root_fields caller mark Graph)].
apply(validated_descriptor_builder input ctxt s0 k hdr lower D Prior Saved entry mark arr n At Call Order mark head caller Hp Low Owned Inv Head);try assumption.
- intros key[<-|[<-|[]]];unfold head,u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros a Small;change(memory fin a=memory entry a);apply Mem;left;lia.
Qed.
End QdsM.
Module QdsN.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN QQ.
Import lemmas.
Import Qd0 QoR.
Import Parameters.
Import QoR QaQ Qd4.
Import Parameters.
Import QoR QaN QgM.
Import QaX QAT QbX QY Qd4 Quz QaL3 QaKz.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qd0.
Import QaM QfN QAr QcQ QaTk QaKz QQ QdrU QafT.
Definition separated_index_rows {F}(start:state 64 F):=forall row t h arr n i,reached QG.entry_call start YhA row ->Ya row(strlit "m")h ->typed_root_handle row h ->Ya row(strlit "slice_arr")arr ->Ya row(strlit "n")(n2w n) ->Ya row(strlit "i")(n2w i) ->i<n ->n<=2^32 ->w2n arr+16*n<=w2n h ->YoT row arr h n -> (exists key,FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n key+16<=w2n arr) ->evaluate(YhA,row)=(None,t) ->typed_root_handle t h/\YoT t arr h n.
Theorem separated_index_loop {F}(start head t:state 64 F)mark arr n:mapped start ->base_addr start=n2w sourceBase ->separated_index_rows start ->reached QG.entry_call start YtR head ->Ya head(strlit "m")mark ->typed_root_handle head mark ->Ya head(strlit "slice_arr")arr ->Ya head(strlit "n")(n2w n) ->n<=2^32 ->w2n arr+16*n<=w2n mark ->YoT head arr mark n -> (0<n ->forall key,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr) ->evaluate(YtR,head)=(None,t) ->typed_root_handle t mark.
Proof.
intros M Base RowResult Site Hm Initial Arr Count Bound Room V Order Loop.
assert(All:forall fuel s,clock s=fuel ->reached YtR head YtR s ->Ya s(strlit "m")mark ->typed_root_handle s mark ->Ya s(strlit "slice_arr")arr ->Ya s(strlit "n")(n2w n) ->YoT s arr mark n ->evaluate(YtR,s)=(None,t) ->typed_root_handle t mark).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s<- Path Tree Typed A N Values E.
change(evaluate(While(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))YhA,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n"))))as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On in E;[|injection E as<-;exact Typed].
destruct(clock s=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
pose proof(reached_child _ _ _ _ _ _ Path(while_body_run _ _ _ _ G Nz Tick))as Visit;pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Row.
rewrite fix_clock_evaluate in E;destruct(evaluate(YhA,dec_clock s))as[[r|]u]eqn:B in E.
- pose proof(YfU YhA eq_refl _ _ _ B)as Exit;destruct r;discriminate||contradiction.
- destruct(lower_true s _ _ _ G Nz)as(ix&up&Ix&U&Lt);change(FLOOKUP(locals s)(strlit "n")=Some(ValWord up))in U;rewrite N in U;injection U as<-.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
assert(Iw:Ya s(strlit "i")(n2w(w2n ix)))by(now rewrite n2w_w2n).
destruct(YcIS start(dec_clock s)YhA M Base eq_refl Row)as(key&K&Kr&_).
destruct(RowResult(dec_clock s)u mark arr n(w2n ix)Row Tree Typed A N Iw Lt Bound Room Values(ex_intro _ key(conj Kr(Order ltac:(lia)key K)))B)as(Tu&Vu).
assert(TreeU:Ya u(strlit "m")mark)by(unfold Ya;rewrite(Ybg(strlit "m")YhA eq_refl _ _ _ B Logic.I);exact Tree).
pose proof(evaluate_clock _ _ _ _ B)as Drop;change(clock u<=clock s-1)in Drop.
apply(IH(clock u)ltac:(lia)u eq_refl(reached_child _ _ _ _ _ _ Path(while_next_run _ _ _ _ _ _ G Nz Tick B(or_introl eq_refl)))TreeU Tu);try assumption.
+unfold Ya;rewrite(Ybg(strlit "slice_arr")YhA eq_refl _ _ _ B Logic.I);exact A.
+unfold Ya;rewrite(Ybg(strlit "n")YhA eq_refl _ _ _ B Logic.I);exact N. }
exact(All _ head eq_refl(reached_root _ _)Hm Initial Arr Count V Loop).
Qed.
End QdsN.
Module QdsO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QafH Qis QaTl QaTk QWU QaL1 Qex Qwp Qgh Qak QG QJ Qe0 Qaf QY Qaq SiteTracker QU QT QN Qah Qaw QQ QaN QaL3 Qad.
Import QdrW QdrU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QTl.
Local Lemma binding_values {F} k sh name xs tail(s t:state 64 F):lchild(DecCall k sh name xs tail)s tail t ->exists b ls rt val z,QJ.entry_call s name xs b ls rt/\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\t=set_var k val(set_locals(locals s)z).
Proof. intro E;inversion E;subst;do 5 eexists;split;[eassumption|split;[eassumption|reflexivity]]. Qed.
Import QafT QaTv Qgh QdsN QdrZ.
Theorem execution_root_caller_handle input ctxt s0 k entry site caller args mark arr n:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry ->lreach(Yh guestFn_build_mpt_indexed)entry site caller ->YJ site(strlit "mpt_root")args ->separated_index_rows start ->Y7Q entry mark arr n ->(0<n ->Y2w start arr) ->w2n mark<=w2n Yy ->Ya caller(strlit "m")mark/\typed_root_handle caller mark.
Proof.
intros D start At Lex Here Rows Call Order Fit.
pose proof Call as(Hp&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YdPc entry caller site args Lex Here)as(en&init&Mark&New&Head&Loop&Tail).
assert(Init:reached QG.entry_call start YcIW init).
{ exact(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ At(Ys6 _ _ _ _ Mark)) (Ys6 _ _ _ _ New)). }
destruct(binding_values _ _ _ _ _ _ _ Mark)as(pc&ls&rt&val&z& (vs&A&Look&Tick) &Run& ->).
pose proof(Yal _ _ _ _ _ _ _ _ _ C YPK Look)as ->.
destruct(YmR(set_locals ls(dec_clock entry))z(Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
destruct(binding_values _ _ _ _ _ _ _ New)as(b&ps&sh&v&fin&Enter&Build& ->).
assert(Fn:FLOOKUP Yi(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yh guestFn_mpt_new,One)))by(vm_compute;reflexivity).
lazymatch type of Enter with QJ.entry_call ?st ?name ?xs ?body ?ls ?rt=>destruct(Yo1 st name xs body ls rt _ _ _[ValWord(n2w 0);ValWord(n2w 0)]C Fn Enter eq_refl)as(-> & ->)end.
lazymatch type of Build with evaluate(_,?st)=_=>set(inside:=st)in*end.
assert(R:Ya inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:Ya inside(strlit "secured")(n2w 0))by reflexivity.
destruct(YcGH inside fin mark _ _ v C Hp Fit R S Build)as((-> &Room&Cap&G&Mem) &_).
lazymatch type of Init with reached _ _ _ ?st=>set(u:=st)in*end.
set(head:=set_var(strlit "i")(ValWord(n2w 0))u)in*.
destruct(YcIY start u M(Yaa _ _ _ D)Init)as(h&Key&Owned).
assert(H:Ya u(strlit "m")mark)by reflexivity;unfold Ya in Key;rewrite H in Key;injection Key as<-.
assert(Handle:Ya head(strlit "m")mark)by(unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H).
assert(Typed:typed_root_handle head mark).
{ apply(join_indexed_root_fields head mark(YcKc u mark Owned));exact(empty_index_root_fields head mark Owned). }
assert(Keys:forall key,In key[strlit "slice_arr";strlit "n"] ->FLOOKUP(locals head)key=FLOOKUP(locals entry)key).
{ intros key[<-|[<-|[]]];unfold head,u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Old:forall a,w2n a+8<=w2n mark ->memory head a=memory entry a).
{ intros a Small;change(memory fin a=memory entry a);apply Mem;left;lia. }
destruct(YcgX entry head mark arr n Call Keys Old)as(Ar&Count&V).
pose proof Call as(_&_&_&Bound&Space&_).
assert(Inv:=separated_index_loop start head caller mark arr n M(Yaa _ _ _ D)Rows(reached_trans _ _ _ _ _ _ At Head)Handle Typed Ar Count Bound Space V Order Loop).
split;[unfold Ya;rewrite(Ybg(strlit "m")YtR eq_refl _ _ _ Loop Logic.I);exact Handle|exact Inv].
Qed.
End QdsO.
Module QdsP.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QafF QafG QafI QaTk QaTi QG SiteTracker QJ Qaq Qaf QT QN QU Qaw Qah Qab QafC Qe0.
Import QdrV QdsM QdrU QdrM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qafk.
Local Lemma root_handle_argument {F}(s:state 64 F)key dst ls h:code s=Yi ->QJ.entry_call s(strlit "mpt_root")[Var Local key;Var Local dst](Yh guestFn_mpt_root)ls One ->Ya(set_locals ls(dec_clock s))(strlit "m")h ->Ya s key h.
Proof.
intros C Enter H;pose proof Enter as(vs&A&_).
cbn[extra.OPT_MMAP eval]in A.
destruct(FLOOKUP(locals s)key)as[v|]eqn:V;[|discriminate A].
destruct(FLOOKUP(locals s)dst)as[out|]eqn:O;[|discriminate A];injection A as<-.
destruct(Yo1 s _ _ _ _ _ _ _ _[v;out]C(proj2(proj2 wrapper_decls))Enter ltac:(cbn[extra.OPT_MMAP eval];rewrite V,O;reflexivity))as(_& ->).
unfold Ya in H;cbn[set_locals locals list.ZIP list.MAP List.map]in H;rewrite FLOOKUP_FUPDATE_LIST in H.
injection H as ->;exact V.
Qed.
Import QTl QafT QS9 Qafj Qafe QafJ Qcy Qb6 QQ QdsO QdsN.
Theorem reached_builder_root_handle input ctxt s0 k entry site caller args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->separated_index_rows start ->Y7y start ->reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry ->lreach(Yh guestFn_build_mpt_indexed)entry site caller ->YJ site(strlit "mpt_root")args ->exists mark,Ya caller(strlit "m")mark/\typed_root_handle caller mark.
Proof.
intros D start Sites Rows Exec At Path Call.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YdQT start entry(proj1 M)At)as(body0&u&q&c&xs&ls&To&Lex&Here&Enter&Eq&Cases).
destruct Cases as[(-> &Args)|(-> &A)].
- assert(Facts:YdQU start c xs).
{ destruct Args as[<-|[<-|[]]].
- exact(YdQy input ctxt s0 k u c q ls D To Lex Here Enter).
- exact(YdR9 input ctxt s0 k u c q ls D Sites To Lex Here Enter). }
pose proof(YdQV start c xs ls(Ydb _ _ _ _(YN _ _(proj1 M)_ _ To)Lex)Enter Facts)as F.
rewrite<-Eq in F;destruct F as(hdr&mark&arr&n&Fields&Order&Low&Cap&Table).
destruct(Yfa start M(Yaa _ _ _ D)(Yfb _(proj1 M)Sites))as[Prior Saved].
exists mark;exact(indexed_root_caller_handle input ctxt s0 k entry site caller args hdr mark arr n 0 D At Path Call Prior Saved Fields Order Low Cap Table(N.le_0_l _)).
- pose proof(Exec u q c xs ls To Lex Here Enter A)as F;rewrite<-Eq in F.
destruct F as(mark&arr&n&Fields&Order&Cap);exists mark.
exact(execution_root_caller_handle input ctxt s0 k entry site caller args mark arr n D At Path Call Rows Fields Order Cap).
Qed.
Theorem mixed_fill_layout_cases input ctxt s0 k fill:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->separated_index_rows start ->Y7y start ->reached QG.entry_call start(Yh guestFn__node_rlp_fill)fill ->exists h node,Ya fill(strlit "node")node/\node<>n2w 0/\ (typed_encoding_root fill h node \/exists en site caller args,reached QG.entry_call start(Yh guestFn_compute_state_root)en/\ lreach(Yh guestFn_compute_state_root)en site caller/\YJ site(strlit "mpt_root")args/\ ((args=[Var Local(strlit "mpt");Var Local(strlit "root")] /\Ya caller(strlit "mpt")h) \/(args=[Var Local(strlit "state_mpt");Var Local(strlit "out")] /\Ya caller(strlit "state_mpt")h)) /\ Yj caller=Yj fill/\memory caller h=panSem.Word node).
Proof.
intros D start Sites Rows Inputs Visit;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(fill_origin_layout start fill C Visit)as(root&h&node&Root&H&Dom&LoadNode&N&Nd&Frame&Typed).
exists h,node;split;[exact Nd|split;[exact N|]].
destruct(YdPa start root C Root)as(body&en&site&caller&args&ls&At&Path&Call&Enter& -> &Cases).
destruct Cases as[(-> & ->)|(-> &Cases)].
- left;apply Typed;destruct(reached_builder_root_handle input ctxt s0 k en site caller _ D Sites Rows Inputs At Path Call)as(mark&Mark&Handle).
pose proof(Ydb _ _ _ _(YN _ _ C _ _ At)Path)as Code.
pose proof(root_handle_argument caller _ _ ls h Code Enter H)as Bound.
unfold Ya in Bound;rewrite Mark in Bound;injection Bound as<-;exact Handle.
- right;exists en,site,caller,args;refine(conj At(conj Path(conj Call(conj _(conj(eq_sym Frame)LoadNode))))).
pose proof(Ydb _ _ _ _(YN _ _ C _ _ At)Path)as Code.
destruct Cases as[->| ->];[left|right];split;[reflexivity| |reflexivity|];exact(root_handle_argument caller _ _ ls h Code Enter H).
Qed.
End QdsP.
Module QdsQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN QU.
Import panLang.
Import QkU QQ QT Qms QJ Qjb Qrh QoO Qao Qbn QaA.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import QgX.
Import asm.
Import Qap Qbe Qms Qa7 QgM.
Import Parameters.
Import ProtectedGlobal Qo6 QgS.
Import Qsw QafB QJ QaSc QsV Qp0 QQ QY QaSd Qar QG Qtr QvY QaSu QaTC QaT8 QAr Qan.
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
Import QY QN QT QU QQ Qbe Qad QaIw QaSv QaT1 QaT2 QaSz Qar Qo6 Qsw Qtr QJ Qbb QUd QGF QaSu Qan QdrA Qdr8.
Import Parameters.
Import QaTD QaTK QaT8 QAr QsV Qsw QaTC QaT3 QaSc Qp0 QaTg QaT2 QaT1 QaSz Qmf QJ QG Qe0 QaTB Qbb QdrA Qdr8 Qaf9 QafA QdrL.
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
Import QT QU QN Qbe QaA Qar QQ QgS QgX Qad.
Import alist.
Import QJ QU QgM Qaf Qjb Qbn Qrh QQ Qao QoO Qay QoR QbT QbM Qbx Qms QG Qfl QdKF QdKK Qo6 QeC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN QU.
Import panLang.
Import QkU QQ QT Qms QJ Qjb Qrh QoO Qao Qbn QaA.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import QgX.
Import asm.
Import Qaf QaM.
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
Import QY QN QT QU Qbe Qan Qad QaIw.
Import QaTK QaT8 QaSz Qjb Qtr Qo6 Qar QgX QgS QAr QQ Qdr8.
Import ProtectedGlobal Qp0 QoO.
Import QG Qms QJ Qaf9.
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
Import QN QT QY QU QaM QJ QQ Qbb.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 Qar QaA QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH Qp0 Qar QU.
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN QU.
Import panLang.
Import QkU QQ QT Qms QJ Qjb Qrh QoO Qao Qbn QaA.
Import Ast.
Import lemmas.
Import alist.
Import extra.
Import option.
Import panSem panProps.
Import QN QT QY QU QaM QJ QQ Qbb.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 Qar QaA QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH Qp0 Qar QU.
Import SourceSemantics.
Import Qo6 Qjb QgS.
Import QdYk.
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
Import QN QT QY QU QaM QJ QQ Qbb.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 Qar QaA QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH Qp0 Qar QU.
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
Import QN QT QY QU QaM QJ QQ Qbb.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 Qar QaA QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH Qp0 Qar QU.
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
Import QN QT QY QU QaM QJ QQ Qbb.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 Qar QaA QtU QbX QbY Qbe Qr7.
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
Import QN QT QY QU QaM QJ QQ Qbb.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 Qar QaA QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH Qp0 Qar QU.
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
Import QN QT QY QU QaM QJ QQ Qbb.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 Qar QaA QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH Qp0 Qar QU.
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
Import QN QT QY QU QaM QJ QQ Qbb.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 Qar QaA QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH Qp0 Qar QU.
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
Import Qbn Qao QN QT QU QQ Qbx Qds QeC Qhc Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import QbT QaP QeQ QU Qay QbM Qao QT QN QQ Qds Qbn QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1.
Import Qbx QrN Q8A QdIx.
Import IRBackCapDecoderItems Qab Q7t.
Import Qad QaQ Q23 QAr QAT.
Import alist finite_map.
Import QdYX QnR Qqj Qbe.
Import Qad QbIt Qbe QAT Q23 QdYX QJe QQ Q9R QdYa Qat Qan QdYb QbX.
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
Import Qbn Qao QN QT QU QQ Qbx QbT Qay.
Import List Lia Bool.
Import QZH Qad QdYd QdYc QJe Q9R QdYf.
Import QdrN QdrO.
Import QdrN QdrO QdrP.
Import QdrN QdrO QdrP QdrQ.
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
Import QN QT QY QU QaM QJ QQ Qbb.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 Qar QaA QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH Qp0 Qar QU.
Import SourceSemantics.
Import Qo6 Qjb QgS.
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
Import QN QT QY QU QaM QJ QQ Qbb.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 Qar QaA QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH Qp0 Qar QU.
Import SourceSemantics.
Import Qo6 Qjb QgS.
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
Import QN QT QY QU QaM QJ QQ Qbb.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 Qar QaA QtU QbX QbY Qbe Qr7.
Import alignment.
Import Qo6 Qjb QgS QAr Qp0 Qtr Qms Qdr8 QdrL QdrN QdrO QdrP QdrQ QdrR.
Import Qbn QafA QsV Qo6 Qsw QdrS QdrT.
Import ListNotations.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Local Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Theorem Yle3 {F}(x8 zm x7 za x6 x5 x4 x3 x2:state 64 F)bm lm rm vm ba la ra va vt:QJ.entry_call x8(strlit "scratch_mark")[]bm lm rm ->evaluate(bm,set_locals lm(dec_clock x8))=(Some(panSem.Return vm),zm) ->shape_of vm=One ->shape_of vm=rm ->x7=set_var(strlit "mark")vm(set_locals(locals x8)zm) ->QJ.entry_call x7(strlit "scratch_alloc")[panLang.Const(n2w 48)]ba la ra ->evaluate(ba,set_locals la(dec_clock x7))=(Some(panSem.Return va),za) ->shape_of va=One ->shape_of va=ra ->x6=set_var(strlit "fr")va(set_locals(locals x7)za) ->evaluate(st0,x6)=(None,x5) ->evaluate(st8,x5)=(None,x4) ->evaluate(st16,x4)=(None,x3) ->evaluate(beg,x3)=(None,x2) ->eval x2(Var Local(strlit "fr"))=Some vt ->typed_fill_entry x8 ->reached FB x8 YSr(set_var(strlit "top")vt x2) /\exists h live kinds,loop_inv(set_var(strlit "top")vt x2)h live kinds.
Proof.
intros EnM EvM ShM RtM E7e EnA EvA ShA RtA E6e E0 E8 E16 Ebeg Et Entry.
assert(E8c:child_run FB x8 fr_dec x7)by(rewrite fb_eq,E7e;exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ EnM EvM ShM RtM)).
assert(E7c:child_run fr_dec x7 YbHO x6)by(rewrite YdP7,E6e;exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ EnA EvA ShA RtA)).
assert(E6c:child_run YbHO x6 rb1 x5)by(rewrite rb_eq;apply seq_right_run;exact E0).
assert(E5c:child_run rb1 x5 rb2 x4)by(rewrite rb1_eq;apply seq_right_run;exact E8).
assert(E4c:child_run rb2 x4 rb3 x3)by(rewrite rb2_eq;apply seq_right_run;exact E16).
assert(E3c:child_run rb3 x3 YdKJ x2)by(rewrite rb3_eq;apply seq_right_run;exact Ebeg).
subst x6 x7.
destruct Entry as(h&node&M&Arena&Node& (hp&live&kinds&Pool&Typed&In) &Lay).
pose proof(proj1 M)as Cx;pose proof Arena as(orig&fp&sp& (Hp&Fp&Sp) &_&Fit&Low&Order&High&Alh&_).
pose proof Pool as(out&dst&sec&HpP&_&_&_&Work&_&_&_&Blocks&Graph&_).
rewrite HpP in Hp;injection Hp as<-.
assert(Floor:w2n YG<=w2n h)by(unfold Yg2 in Work;pose proof(N.le_max_l(w2n YG)(w2n out+40));lia).
assert(Floor':w2n YG<=w2n hp)by(pose proof Pool as(_&_&_&_&_&_&Rm&_);lia).
pose proof(indexed_node_begin _ h hp live kinds node M Pool Typed In Floor Fit Lay)as Input.
pose proof(proj1(Graph node In))as Tag;destruct(memory x8 node)as[tg]eqn:Mem0;change(tg=Ynl(kinds node))in Tag;subst tg.
  pose proof EnM as(vsm&Avm&Lm&_);cbn[extra.OPT_MMAP]in Avm;injection Avm;intros;subst.
rewrite Cx in Lm;destruct(mark_result _ _ _ x8 zm sp vm Lm Sp EvM)as[-> ->].
  pose proof EnA as(vsa&Ava&La&_);cbn[extra.OPT_MMAP eval]in Ava;injection Ava;intros;subst.
lazymatch type of La with lookup_code(code ?st)_ _=_=>assert(Cst:code st=Yi)by exact Cx end.
unfold lookup_code in La;rewrite Cst,YAx in La;destruct(_&&_)%bool in La;[injection La as<- <- RtE|discriminate La].
pose proof(evaluate_code_invariant _ _ _ _ EvA)as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ EvA))as Dom.
lazymatch type of EvA with evaluate(_,?st)=_=>assert(Az:YZ za)by(exact(YaBg st za(n2w 48)va Arena Cx eq_refl EvA))end.
pose proof(evaluate_invariants _ _ _ _ EvA)as(_&_&Be&_).
apply(YzG(n2w 48)_ _ _)in EvA;[|exact Cx|reflexivity].
destruct EvA as(p0&low&Gp&Gf&Above&Room& -> &MemA&Gl).
change(FLOOKUP(globals x8)(strlit "scratch_ptr")=Some(ValWord p0))in Gp;rewrite Sp in Gp;injection Gp as<-.
change(FLOOKUP(globals x8)(strlit "frame_mem_ptr")=Some(ValWord low))in Gf;rewrite Fp in Gf;injection Gf as<-.
set(q:=Yp9(n2w 48)sp)in*;specialize(Room Order);change(w2n q+48<=w2n sp)in Room.
lazymatch type of E0 with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Q:Ya entry(strlit "fr")q/\Ya entry(strlit "node")node).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(Sq:FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord q)).
{ change(FLOOKUP(globals za)(strlit "scratch_ptr")=Some(ValWord q));rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(H0:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp)).
{ change(FLOOKUP(globals za)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,FLOOKUP_UPDATE;exact HpP. }
assert(Me:mapped entry)by(split;[exact(eq_trans Cz Cx)|exact(eq_trans Dom(proj2 M))]).
assert(Ie:Y64 entry node hp).
{ apply(YbL0 x8 entry node hp Input Dom Be).
- intros key[<-|[<-|[]]];change(globals entry)with(globals za);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros a _;exact(f_equal(fun m=>m a)MemA). }
assert(Ae:YZ entry)by exact Az;pose proof Ae as(hp' &fp' &sp' & (Ap&Af&As) &Ordered).
rewrite H0 in Ap;injection Ap as<-;rewrite Sq in As;injection As as<-.
assert(TagE:memory entry node=Word(Ynl(kinds node)))by(change(memory za node=Word(Ynl(kinds node)));rewrite MemA;exact Mem0).
  assert(Setup:evaluate(YbHF,entry)=(None,x2)).
{ rewrite YdP8;exact(Qmf.normal_sequence _ _ _ _ _ E0(Qmf.normal_sequence _ _ _ _ _ E8(Qmf.normal_sequence _ _ _ _ _ E16 Ebeg))). }
pose proof Ordered as(_&Fit' &Low' &_).
destruct(YbHG entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)Sq H0 ltac:(change(w2n Yy)with scratchStart;exact Fit')ltac:(lia)ltac:(change scratchEnd with 2965299200 in High;change scratchEnd with 2965299200;lia)Setup)as(Stack&Child&LocalFr).
cbn[eval]in Et;rewrite LocalFr in Et;injection Et as<-.
destruct(YcfX entry x2 q node hp fp' live kinds Me(conj H0(conj Af Sq))Ordered(proj1 Q)(proj2 Q)ltac:(change scratchEnd with 2965299200 in High;change scratchEnd with 2965299200;lia)Ie Blocks In TagE Floor' Setup)as(next&Next&Grow&Data).
set(head:=set_var(strlit "top")(ValWord q)x2).
assert(Cur:memory head(q+n2w 16)%w=Word(n2w 0)).
{ exact(YcfM entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)H0 ltac:(change(w2n Yy)with scratchStart;exact Fit')ltac:(change(w2n Yy)with scratchStart;lia)ltac:(change scratchEnd with 2965299200 in High;change(dimword 64)with 18446744073709551616;lia)Setup). }
assert(Old:forall a,w2n a+8<=w2n hp ->memory head a=memory x8 a).
{ intros a A;change(memory x2 a=memory x8 a).
rewrite(Ycek entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)H0 ltac:(change(w2n Yy)with scratchStart;exact Fit')ltac:(change scratchStart with 2952790016 in*;lia)ltac:(change scratchEnd with 2965299200 in High;change(dimword 64)with 18446744073709551616;lia)Setup a A).
change(memory za a=memory x8 a);rewrite MemA;reflexivity. }
assert(Ah:YZ head)by exact(YbHL entry x2 None Me Ae Setup Logic.I).
  assert(E2c:child_run YdKJ x2 YC5 head)by(rewrite top_eq;refine(dec_run(strlit "top")One(Var Local(strlit "fr"))YC5 x2(ValWord q)LocalFr _);reflexivity).
assert(At:reached FB x8 fill_encoding_loop head).
{ rewrite YdP9.
eapply reached_child;[|apply seq_left_run].
change YC5 with YC5.
eapply reached_child;[|exact E2c].
eapply reached_child;[|exact E3c].
eapply reached_child;[|exact E4c].
eapply reached_child;[|exact E5c].
eapply reached_child;[|exact E6c].
eapply reached_child;[|exact E7c].
eapply reached_child;[apply reached_root|exact E8c]. }
destruct(frame_indexed_pool x8 head h hp next live kinds Pool Typed Alh(proj1 Grow)Next(fun k K=>YcfK x8 head _ k Cx At K) (YbH _ _ _ _ At)(QUd.reached_byte_order _ _ _ _ At)Old)as(PH&DH).
assert(Frames:Y7R head[q]next live kinds).
{ pose proof Stack as(_&Lo&_&_&_&_&End);change(w2n q+48<=scratchEnd)in End.
split;[|intros pp I;contradiction];split;[exact Lo|split;[unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia|]].
exists node,0;split;[exact In|split;[lia|split;[exact Child|split;[exact Cur|unfold YMc in*;destruct(kinds node);exact Data]]]]. }
split;[exact At|].
exists h,live,kinds;split;[exact(YI _ _ _ _ Setup Me)|split;[exact Ah|split;[exact(Ycg4 x8 head _ Cx At Lay)|]]].
exists q,[q],next;exact(conj Stack(conj PH(conj DH Frames))).
Qed.
Definition Yle4:N:=Eval vm_compute in 4+(4+short_row)*YbGH.
Print Yle4.
Definition Yle5:N:=Eval vm_compute in match QdKK.cell_body QdYP.YMX YbHF with Some n=>n|None=>0 end.
Print Yle5.
Definition Yle6:N:=Eval vm_compute in Yle4+4*Yle5+10000.
Print Yle6.
Definition Yle7:N:=Eval vm_compute in call_price(strlit "scratch_mark").
Definition slot_price:N:=Eval vm_compute in call_price(strlit "scratch_alloc").
Lemma Yle8:YaI QdYP.YMX(strlit "scratch_mark")=Some Yle7/\YaI QdYP.YMX(strlit "scratch_alloc")=Some slot_price/\Yle7<=100/\slot_price<=1000.
Proof. vm_compute;repeat split;first[reflexivity|discriminate]. Qed.
Section Fill.
Context {F:Type}.
Local Abbreviation work:=(@QbT.Ybq F).
Theorem Yle9 root(start s:state 64 F)h live kinds:YbGL root start ->reached root start YSr s ->loop_inv s h live kinds ->work s YSr Yle4.
Proof.
intros(Entry&Step)Site I r t k Run Good Work;pose proof I as(M&_);destruct(Entry s Site M)as(sp&frames&Layout).
set(inv:=fun st:state 64 F=>fun j:N=>reached root start YSr st/\(exists h live kinds,loop_inv st h live kinds) /\ ((~Yb0q Yig st/\j=0) \/exists ptr chain,YkH st ptr chain/\j=walk_rank ptr chain)).
eapply N.le_trans with(m:=4+(4+short_row)*walk_rank sp frames).
2:{ change Yle4 with(4+(4+short_row)*YbGH);pose proof(YbGI _ _ _ Layout)as B.
apply N.add_le_mono_l,N.mul_le_mono_l;lia. }
eapply(Yos YA Yig YhW inv short_row); [|split;[exact Site|split;[exists h,live,kinds;exact I|right;exists sp,frames;auto]]|exact Run|exact Good|exact Work].
intros st j w res u(Here& (h1&live1&kinds1&I1) &View)Guard NZ Clock Body NT.
assert(Map:mapped st)by exact(proj1 I1).
assert(On:Yb0q Yig st)by(exists w;auto).
destruct View as[(Off&_)|(ptr&chain&Stack& ->)];[contradiction|].
split.
{ intros q Q;destruct chain as[|fr rest].
- exfalso;pose proof Stack as(_&_&Top&_);cbn[YAV]in Top;unfold Yig,Yvt in Guard;cbn[eval]in Guard;unfold Ya,YbB in Top;rewrite Top in Guard.
vm_compute in Guard;injection Guard as<-;apply NZ;reflexivity.
- exact(row_work st h1 live1 kinds1 ptr fr rest I1 Stack res u q Body NT Q). }
pose proof(YbGI _ _ _ Stack)as B;destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(Yb1l YhW eq_refl F _ _ Body).
- assert(Edge:child_run YSr st YSr u)by(eapply while_next_run;[exact Guard|exact NZ|lia|exact Body|auto]).
assert(Next:reached root start YSr u)by(eapply reached_child;[exact Here|exact Edge]).
pose proof(loop_inv_step st u h1 live1 kinds1 I1 Edge)as Iu.
destruct(classical_dec(Yb0q Yig u))as[Active|Off].
+destruct(Step st u ptr chain Here Map Stack On ltac:(lia)Body Active)as(next&after&Packed&Move).
exists(walk_rank next after);split;[apply YbGK;[exact(proj1(proj2 Packed))|exact Move]|].
split;[exact Next|split;[exists h1,live1,kinds1;exact Iu|right;exists next,after;auto]].
+exists 0;split;[lia|split;[exact Next|split;[exists h1,live1,kinds1;exact Iu|left;auto]]].
Qed.
Lemma reached_trans root(start x:state 64 F)p:reached root start p x ->forall q u,reached p x q u ->reached root start q u.
Proof. intros A q u B;induction B as[|a s b u _ IH Step];[exact A|exact(reached_child _ _ _ _ _ _ IH Step)]. Qed.
Theorem YleA root(start x:state 64 F):YbGL root start ->reached root start FB x ->typed_fill_entry x ->work x FB Yle6.
Proof.
destruct Yle8 as(Pm&Pl&Bm&Bl);intros Sites At Entry;pose proof Entry as(h0&n0&M&Ar&_).
pose proof Ar as(hp&fp&sp& (Hp&Fp&Sp) &Ord).
refine(Q9R.work_most x _(Yle4+4*Yle5+9000)_ _ _);[|vm_compute;discriminate].
rewrite fb_eq.
refine(Q9R.work_most x _ _ _(QJe.flat_bind x _ _ _ _ _ 100(Yle4+4*Yle5+8000)_ _)_);[| |match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
{ intros b l r En;exact(Q9R.work_most _ _ _ _(QdYf.body_at _(QdYP.YlAq F)x _ _ b l r _ M Pm En)Bm). }
intros bm lm rm vm zm EnM EvM.
assert(Tm:shape_of vm=One/\shape_of vm=rm).
{ pose proof EnM as(vs&A&Lk&_);cbn[extra.OPT_MMAP]in A;injection A as<-;rewrite(proj1 M)in Lk.
destruct(mark_result _ _ _ x zm sp vm Lk Sp EvM)as[->_].
assert(K:exists b,FLOOKUP Yi(strlit "scratch_mark")=Some([],(b,One)))by(eexists;vm_compute;reflexivity).
destruct K as(b&K);unfold lookup_code in Lk;rewrite K in Lk;destruct(_&&_)%bool in Lk;[injection Lk as _ _<-;split;reflexivity|discriminate Lk]. }
destruct Tm as(ShM&RtM).
match goal with|-QbT.Ybq ?st _ _=>remember st as x7 eqn:E7e end.
assert(M7:mapped x7)by(rewrite E7e;exact(YI _ _ _ _ EvM M)).
rewrite YdP7.
refine(Q9R.work_most x7 _ _ _(QJe.flat_bind x7 _ _ _ _ _ 1000(Yle4+4*Yle5+6000)_ _)_);[| |match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
{ intros b l r En;exact(Q9R.work_most _ _ _ _(QdYf.body_at _(QdYP.YlAq F)x7 _ _ b l r _ M7 Pl En)Bl). }
intros ba la ra va za EnA EvA.
assert(Ta:shape_of va=One/\shape_of va=ra).
{ pose proof EnA as(vs&A&Lk&_);cbn[extra.OPT_MMAP eval]in A;injection A as<-;rewrite(proj1 M7)in Lk.
unfold lookup_code in Lk;rewrite YAx in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <- <-|discriminate Lk].
apply(YzG(n2w 48)_ _ _)in EvA;[|exact(proj1 M7)|reflexivity].
destruct EvA as(p0&low&_&_&_&_& -> &_);split;reflexivity. }
destruct Ta as(ShA&RtA).
match goal with|-QbT.Ybq ?st _ _=>remember st as x6 eqn:E6e end.
assert(M6:mapped x6)by(rewrite E6e;exact(YI _ _ _ _ EvA M7)).
rewrite rb_eq.
refine(Q9R.work_most x6 _ _ _(QJe.flat_seq x6 _ _ Yle5(Yle4+3*Yle5+5000)_ _)_);[apply piece;[exact M6|vm_compute;reflexivity]| |lia].
intros x5 E0;pose proof(YI _ _ _ _ E0 M6)as M5;rewrite rb1_eq.
refine(Q9R.work_most x5 _ _ _(QJe.flat_seq x5 _ _ Yle5(Yle4+2*Yle5+4000)_ _)_);[apply piece;[exact M5|vm_compute;reflexivity]| |lia].
intros x4 E8;pose proof(YI _ _ _ _ E8 M5)as M4;rewrite rb2_eq.
refine(Q9R.work_most x4 _ _ _(QJe.flat_seq x4 _ _ Yle5(Yle4+Yle5+3000)_ _)_);[apply piece;[exact M4|vm_compute;reflexivity]| |lia].
intros x3 E16;pose proof(YI _ _ _ _ E16 M4)as M3;rewrite rb3_eq.
refine(Q9R.work_most x3 _ _ _(QJe.flat_seq x3 _ _ Yle5(Yle4+2000)_ _)_);[apply piece;[exact M3|vm_compute;reflexivity]| |lia].
intros x2 Ebeg;pose proof(YI _ _ _ _ Ebeg M3)as M2;rewrite top_eq.
refine(Q9R.work_most x2 _ _ _(QdYd.YOP x2 _ _ _ _(Yle4+1000)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros vt Et.
destruct(Yle3 x zm x7 za x6 x5 x4 x3 x2 _ _ _ _ _ _ _ _ vt EnM EvM ShM RtM E7e EnA EvA ShA RtA E6e E0 E8 E16 Ebeg Et Entry)as(Here&h&live&kinds&I).
rewrite lt_eq.
refine(Q9R.work_most _ _ _ _(QJe.flat_seq _ _ _ Yle4 800(Yle9 root start _ h live kinds Sites(reached_trans root start x FB At _ _ Here)I)_)_);[|lia].
intros u U;apply piece;[exact(YI _ _ _ _ U(proj1 I))|vm_compute;reflexivity].
Qed.
End Fill.
End QdsQ.
Module QdsR.
Import QaTw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QvA QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT Qao QbX QvA Quz QaL3 QaOn Qah QG Qaw QaKu.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qdi QaA Qa6P Qak QaOl QaL5 QaZ.
Local Opaque guestAst Yi evaluate.
Import QaP0.
Import QaTx QaTz QaTl QaTk QfN QaOw QaUq.
Local Opaque guestAst.
Import Qdap QbM Qay.
Definition row_tail:=match YhA with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition priced_rows {F}(start:state 64 F) (a:N):=forall row t h arr n i,reached QG.entry_call start YhA row ->Ya row(strlit "m")h ->typed_root_handle row h ->Ya row(strlit "slice_arr")arr ->Ya row(strlit "n")(n2w n) ->Ya row(strlit "i")(n2w i) ->i<n ->n<=2^32 ->w2n arr+16*n<=w2n h ->YoT row arr h n -> (exists key,FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n key+16<=w2n arr) ->evaluate(YhA,row)=(None,t) ->exists st done_,child_run YhA row row_tail st/\evaluate(indexed_set_call,st)=(None,done_) /\ forall j,source_work YA indexed_set_call st=Some j ->j<=YA indexed_set_call+setter_fee a.
Theorem priced_rows_via_setter input ctxt s0 k a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in @setter_returns_at Ycgd _ start a ->priced_rows start a.
Proof.
intros D start Effect row t h arr n i Seen Hr Typed Ar Count Ix LT Bound Room Values(key&Key&Safe)Run.
pose proof(structural_typed_handle row h Typed)as Graph.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
destruct(YcIg _ _ _ _ _ _ _ Run)as(st&last&Bind&Tail& ->).
destruct(Ya5 _ _ _ _ Tail)as(done_&Step&Inc).
assert(Path:follows_route[binding_tail;seq_first]YhA row indexed_set_call st).
{ do 2 eexists;split;[reflexivity|split;[exact Bind|]];do 2 eexists;split;[reflexivity|split;[apply seq_left_run|split;reflexivity]]. }
pose proof(YcIE _ _ _ _ _ _ _ Seen Path)as At.
destruct(YcWi start row st h(n2w i)M Base Seen Hr Ix Graph Path)as(H&Owned).
destruct(YbP _ _ _ _ _ Step Logic.I)as(vs&pc&ls&rt&v&mid&Args&Look&Call&_&EndState).
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof(Yal _ _ _ _ _ _ _ _ _ C Yb27 Look)as ->.
assert(Enter:QJ.entry_call st(strlit "mpt_set")YcIa setter_body ls rt)by(exists vs;split;[exact Args|split;[exact Look|eapply YkD;exact Step]]).
assert(Visit:reached QG.entry_call start setter_body(set_locals ls(dec_clock st)))by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
assert(ArgLocal:forall k,k<>strlit "klen" ->FLOOKUP(locals st)k=FLOOKUP(locals row)k).
{ destruct Path as(b&en& [= <-] &Bind0&b2&en2& [= <-] &Edge&_& <-);inversion Edge;subst.
destruct(Ymq _ _ _ _ _ _ _ _ _ _ index_encoder_path(YN _ _(proj1 M)_ _ Seen)Bind0)as(pc0&ls0&rt0&val&z&_&_& ->).
intros name N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Ast:Ya st(strlit "slice_arr")arr)by(unfold Ya;rewrite ArgLocal by discriminate;exact Ar).
assert(Ist:Ya st(strlit "i")(n2w i))by(unfold Ya;rewrite ArgLocal by discriminate;exact Ix).
destruct(indexed_row_descriptor_frame row st h arr key(n2w i)n(YN _ _(proj1 M)_ _ Seen)Ix Key Safe Room Values Typed Path)as(Fst&Vst&Gl).
destruct(YcWz start row YhA M Base eq_refl Seen)as(out&dst&Hash&Dst&Range);rewrite Key in Dst;injection Dst as<-.
assert(Ord:exists out key,FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals st)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n arr)by(exists out,key;rewrite Gl;auto).
destruct(Ycgg st arr h n i ls rt C Ast Ist Vst LT Enter)as(ptr&len&Ptr&Len&Good).
pose proof(YcWk st h(strlit "m")_ _ _ _ ls rt C H Enter)as Hin.
exists st,done_;split;[exact Bind|split;[exact Step|]].
intros j W;let p:=eval hnf in indexed_set_call in change(source_work YA p st=Some j)in W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite Args,Look,(proj2(N.eqb_neq _ _)(YkD _ _ _ _ Step)),Call in W.
destruct(Yaz YA setter_body(set_locals ls(dec_clock st)))as[b B].
pose proof(Effect(set_locals ls(dec_clock st))mid h arr n ptr len v b Visit Hin(join_indexed_root_fields st h Owned Fst)Ptr Len Good Vst Room Ord Call B)as Cost.
change(Yix(YA indexed_set_call)(Yn4(source_work YA setter_body(set_locals ls(dec_clock st)))(Some 0))=Some j)in W.
rewrite B in W;change(Some(YA indexed_set_call+(b+0))=Some j)in W;rewrite N.add_0_r in W.
assert(Eq:YA indexed_set_call+b=j)by congruence;rewrite<-Eq;exact(N.add_le_mono _ _ _ _(N.le_refl _)Cost).
Qed.
End QdsR.
Module QdsS.
Import QaTw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT Qao QbX Quz QFS QaL3 QG.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qak.
Local Opaque guestAst Yi evaluate.
Import QaP0.
Import QaKz.
Local Opaque guestAst.
Import Qdap QbM Qay QdsR Qdr1 QaJM QFS QdZi QdaW QcQ.
Definition row_fee a:=YA YhA+(YcAR+(1+((YA indexed_set_call+setter_fee a)+10))).
Lemma continuing_cost {F} (start:state 64 F)a:mapped start ->base_addr start=n2w sourceBase ->priced_rows start a ->YldK QG.entry_call start(row_fee a).
Proof.
intros M Base Prices s u v j At Map Arena(h&arr&n&H&Tree&Arr&Nn&Small&Space&Values&Order)G Nz Tick B W.
assert(Seen:reached QG.entry_call start YhA(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;eassumption||lia]).
destruct(lower_true s(strlit "i") (Var Local(strlit "n"))v G Nz)as(i&upper&I&U&Lt).
change(Ya s(strlit "n")upper)in U;unfold Ya in U;rewrite Nn in U;injection U as<-.
change(2^32)with 4294967296 in Small.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
assert(Iw:Ya s(strlit "i")(n2w(w2n i)))by(now rewrite n2w_w2n).
destruct(YcIS start(dec_clock s)YhA M Base eq_refl Seen)as(key&K&Kr&_).
destruct(Prices(dec_clock s)u h arr n(w2n i)Seen H Tree Arr Nn Iw Lt Small Space Values(ex_intro _ key(conj Kr(Order ltac:(lia)key K)))B)as(st&done_&Bind&Step&Pay).
destruct(Ymq _ _ _ _ _ _ _ _ _ _ index_encoder_path(YN _ _(proj1 M)_ _ Seen)Bind)as(pc&ls&rt&val&z& (vs&Args&Look&Clock) &Run& ->).
let p:=eval hnf in YhA in change(source_work YA p(dec_clock s)=Some j)in W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite Args,Look,(proj2(N.eqb_neq _ _)Clock),Run in W.
assert(D:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Y01,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(YN _ _(proj1 M)_ _ Seen)D Look)as ->.
lazymatch type of Run with evaluate(_,?y)=_=>destruct(Yaz YA Y01 y)as[x X];pose proof(YcAS y _ _ x Map Run ltac:(discriminate)X)as Cost end.
rewrite X in W.
lazymatch type of Step with evaluate(_,?ms)=_=>set(mid:=ms)in*end.
destruct(Yaz YA indexed_set_call mid)as[b P];specialize(Pay b P).
unfold row_fee;destruct(_&&_)%bool in W.
- change(Yix(YA YhA)(Yn4(Some x)(source_work YA row_tail mid))=Some j)in W.
let p:=eval hnf in row_tail in change(Yix(YA YhA)(Yn4(Some x)(source_work YA p mid))=Some j)in W.
rewrite YaO in W;cbn[work_layer]in W.
let p:=eval hnf in indexed_set_call in change(evaluate(p,mid)=(None,done_))in Step;change(source_work YA p mid=Some b)in P.
rewrite Step in W;rewrite YaO in P;cbn[work_layer]in P;rewrite P in W.
change(Some(YA YhA+(x+(1+(b+4))))=Some j)in W.
assert(Eq:YA YhA+(x+(1+(b+4)))=j)by congruence;rewrite<-Eq;lia.
- change(Some(YA YhA+(x+0))=Some j)in W.
assert(Eq:YA YhA+(x+0)=j)by congruence;rewrite<-Eq;lia.
Qed.
End QdsS.
Module QdsT.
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
Import QT Qa8 Qao QN QbA QbM.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import list.
Import QJ Quz Qsx QwD Qaht Qar QdZi Qdr1.
Section VariableRoom.
Let limit:N:=10485760.
Definition ridge_extra row last(g:exp 64)(body:prog 64):=Some(last+(YA(While g body)+row)*(1+limit)).
Definition ridge_work(update digest cheap:N):=(127+4*(1+limit))+(1+limit)*cheap+(340+update)+digest.
Lemma ridge_reflects update digest cheap:normal_quote_using(ridge_extra cheap(340+update))(Y4s update digest)(Yh guestFn_build_mpt_indexed)=Some(ridge_work update digest cheap).
Proof.
unfold Yh;cbn[guestFn_build_mpt_indexed body normal_quote_using].
reduce_sized_trie_calls update digest;cbn[ridge_extra Yix Yn4 YyZ option_map].
f_equal;repeat match goal with|-context[YA ?p]=>let n:=eval vm_compute in(YA p)in change(YA p)with n end;unfold ridge_work;nia.
Qed.
Lemma ridge_loop {F} root(start:state 64 F)b last:YldK root start b -> (forall s,reached root start ridge s->YZ s/\YdYN start s)->YbZ root start YhA last ->reached_loops root start(ridge_extra b last)(Yh guestFn_build_mpt_indexed).
Proof.
intros Cheap Lim Row;unfold Yh;cbn[guestFn_build_mpt_indexed body reached_loops];split;[|repeat split].
intros extra H;unfold ridge_extra in H;injection H as<-;rewrite N.add_assoc,(N.add_comm _ last);exact(ridge_return_budget root start b last Cheap Lim Row).
Qed.
Local Opaque YhA Y4s ridge_extra YanM guestFn_build_mpt_indexed.
Theorem ridge_trie_budget {F} root(start:state 64 F)update digest cheap:YldK root start cheap -> (forall s,reached root start ridge s->YZ s/\YdYN start s)->YbZ root start(Yh guestFn_mpt_set)update ->YbZ root start(Yh guestFn_mpt_root)digest ->YbZ root start(Yh guestFn_build_mpt_indexed)(ridge_work update digest cheap).
Proof.
intros Cheap Lim U R;pose proof(YcAT _ _ _ _ U R)as Env.
apply(YUL root start(ridge_extra cheap(340+update))(Y4s update digest)Env); [apply ridge_loop;[exact Cheap|exact Lim|];exact(YMu root start _ _ Env YhA _(YSG _) (YcAW update digest))|exact(ridge_reflects update digest cheap)].
Qed.
End VariableRoom.
End QdsT.
Module QdsU.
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
Import QaP QeQ Qay QbM Qao QT QN Qbn Qds Qg3 QrN QA0 QBr QCE QDr QdJK QdJJ.
Import QnR Q8A IRBackCapDecoderItems QdIy QdJX.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdJY.
  Local Opaque item_cost.
Lemma scalar_item_decl:Yky(strlit "hdr_uint_field") [(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)] (Yh guestFn_hdr_uint_field) (Comb[One;One]).
Proof. look_up. Qed.
Theorem scalar_item_ok F:@spec_ok F(strlit "hdr_uint_field") (scalar_field(item_cost+3000)2500).
Proof.
apply(body_ok F item_specs 60 _ _ _ _ _(item_specs_ok F)scalar_item_decl eq_refl);intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[a]|?|? ?] [|[[i]|?|? ?] [|[[c]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
unfold guestFn_hdr_uint_field,item_specs;cbn[Yh body].
iwalk;kinds;unfold after in*;first[apply Hx;lia|apply Hr;[lia|split;assumption]].
Qed.
Definition scalar_specs:specs:=[(strlit "hdr_uint_field",scalar_field(item_cost+3000)2500);(strlit "u256_from_be",priced YST(fun _ _=>True))].
Lemma scalar_specs_ok F:@specs_ok F scalar_specs.
Proof. apply specs_cons;[apply scalar_item_ok|apply specs_cons;[apply YhxN|apply specs_nil]]. Qed.
Theorem wide_work F:@Yb1 F YA(Yh guestFn_hdr_u256_field)field_cost.
Proof.
refine(Ypa F scalar_specs 60 _(List.map strlit["arr";"i";"maxb"])_(scalar_specs_ok F)_).
intros vs w L;destruct vs as[|a0[|i0[|c0[|? ?]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=field_cost).
assert(Hx:forall k,k<=field_cost ->kx k)by(intros z H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=field_cost)with(fun(_:env) (_:world)=>kx).
change(fun(_:panSem.v 64) (_:world) (k:N)=>k<=field_cost)with(fun(_:panSem.v 64) (_:world)=>kx).
clearbody kx.
destruct a0 as[[a]|?|? ?];destruct i0 as[[i]|?|? ?];destruct c0 as[[c]|?|? ?].
all:unfold guestFn_hdr_u256_field,scalar_specs;cbn[Yh body].
all:repeat first[progress iwalk|progress unfold scalar_field,priced].
all:try match goal with H:(if word_cmp Lower(n2w 32) ?n then _ else _)=n2w 0|- _=>apply YyW in H;cbn[word_cmp]in H;rewrite YpD in H;apply N.ltb_ge in H;change(w2n(n2w 32:word 64))with 32 in H end.
all:cbn[YST]in*;unfold after,field_cost in*;apply Hx;lia.
Qed.
Theorem word_work F:@Yb1 F YA(Yh guestFn_hdr_word_field)field_cost.
Proof.
refine(Ypa F scalar_specs 60 _(List.map strlit["arr";"i"])_(scalar_specs_ok F)_).
intros vs w L;destruct vs as[|a0[|i0[|? ?]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=field_cost).
assert(Hx:forall k,k<=field_cost ->kx k)by(intros z H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=field_cost)with(fun(_:env) (_:world)=>kx).
change(fun(_:panSem.v 64) (_:world) (k:N)=>k<=field_cost)with(fun(_:panSem.v 64) (_:world)=>kx).
clearbody kx.
destruct a0 as[[a]|?|? ?];destruct i0 as[[i]|?|? ?].
all:unfold guestFn_hdr_word_field,scalar_specs;cbn[Yh body].
all:repeat first[progress iwalk|progress unfold scalar_field];try solve[unfold after,field_cost in*;apply Hx;lia].
all:match goal with H:(if word_cmp Lower(n2w 8) ?n then _ else _)=n2w 0|- _=>apply YyW in H;cbn[word_cmp]in H;rewrite YpD in H;apply N.ltb_ge in H;change(w2n(n2w 8:word 64))with 8 in H;rewrite<-(n2w_w2n n);set(len8:=w2n n)in*;clearbody len8;rename H into M8 end.
all:match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Ye2(up_with l(strlit "j") (strlit "v")len8 60 4000))end; [exists 0;eexists;split;[lia|split;[reflexivity|unfold after in*;lia]]|].
all:intros l' u b(j&x&Lj& -> &Pay);apply kept_turn;[let z:=fresh in set(z:=pcost _);vm_compute in z;subst z;unfold after,field_cost in*;apply Hx;lia|reduce;split;intro G]; [apply more_up in G;[|unfold wrap;lia|unfold wrap;lia]|];lwalk;try solve[unfold after,field_cost in*;apply Hx;lia].
all:exists(j+1);eexists;split;[lia|split;[rewrite(plus_one j);reflexivity|unfold after in*;lia]].
Qed.
End QdsU.
Module QdsV.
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
Import QaP QeQ QU Qay QbM Qao QT QN QQ Qbn Qds QrN QA0 QBr QCE QDr QdJK Q7t Qbx QJ Qhj Qqj QaHd QaHc Qbg QaHZ QaN QaHf QaHe QaHg QaHa Qu6 Qlw QaHS QbT Qa8 Qpk.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Import QdJp QdJX QdsU.
Lemma YleB:Yky(strlit "hdr_word_field") [(strlit "arr",One);(strlit "i",One)] (Yh guestFn_hdr_word_field)One.
Proof. look_up. Qed.
Lemma YleC:Yky(strlit "hdr_u256_field") [(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)] (Yh guestFn_hdr_u256_field)quad.
Proof. look_up. Qed.
Definition small_table:=YkO1(header_table|+ (strlit "hdr_word_field",field_cost) |+ (strlit "hdr_u256_field",field_cost)) (strlit "decode_header").
Lemma YleD F:@Ydq F(YaI small_table).
Proof.
unfold small_table;apply YkO3.
exact(YlX _ _ _ _ _ _(YlX _ _ _ _ _ _(YkYC F)YleB(word_work F))YleC(wide_work F)).
Qed.
Definition step_price:N:=Eval vm_compute in match Yda(YaI small_table)Yc2h with Some n=>n|None=>0 end.
Print step_price.
Lemma YleE F:@Yb1 F YA Yc2h step_price.
Proof. refine(YdY _(YleD F)_ _ _);vm_compute;reflexivity. Qed.
Definition parse_grade:N:=(1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+(Yc39 Yc2h step_price 256+YkYE)).
Lemma parse_work {F}(s:state 64 F)n:mapped s ->Ya s(strlit "n")(n2w n) ->n<=256 ->QbT.Ybq s Yc2e parse_grade.
Proof.
intros M N Cap;rewrite(proj1 header_passes);intros r t k E Nt W.
eapply Ypt;[|exact E|exact Nt|exact W];intros v V;injection V as<-.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s).
assert(Nen:Ya en(strlit "n")(n2w n))by(apply Yat;[discriminate|exact N]).
intros z0 out0 j0 Run0 Good0 Work0;refine(Yxw Yc2g Yc30 en _ _ _ _ out0 z0 j0 Run0 Good0 Work0).
- intros out z j Run Good Work;rewrite Yc2x in Run,Work;destruct header_step_counters as(Inc&Stay&_).
eapply N.le_trans;[exact(Yc3A _ _ Inc Stay(YleE F)en z 0 n out j M(YaS _ _ _)Nen ltac:(lia)Cap Run Good Work)|].
unfold Yc39;apply N.add_le_mono_l,N.mul_le_mono_l;lia.
- intros z Pass;apply(YkYF z n(YI _ en _ _ Pass M));[|exact Cap].
unfold Ya;rewrite(QaN.Ybg(strlit "n")Yc2g eq_refl _ _ _ Pass Logic.I);exact Nen.
Qed.
Definition headers_grade:N:=1+(Yc3G Yc3L+Yc3P(strlit "hs")8 Yc3M(Yc3P(strlit "hashes")32 Yc2e parse_grade)).
Theorem headers_work F:@Yb1 F YA headers_body headers_grade.
Proof.
intros s r t k M E Nt W;change headers_body with(Seq Yc3L Yc3N)in E,W.
refine(Yxw Yc3L Yc3N s _ _ _ _ r t k E Nt W).
- exact(fun r t k=>@Yc3F F Yc3L(Yc3G Yc3L)eq_refl s r t k M).
- intros u G;destruct(Yc3R _ _ G)as(n& -> &N&Cap).
apply(Yc3Q _ _ _ _ _ n);[discriminate|exact M|exact N|].
intros a Ma Na;apply(Yc3Q _ _ _ _ _ n);[discriminate|exact Ma|exact Na|].
intros b Mb Nb;exact(parse_work b n Mb Nb Cap).
Qed.
Definition headers_price:=Eval vm_compute in headers_grade.
Example headers_checked:headers_grade=headers_price.
Proof. vm_compute;reflexivity. Qed.
Print headers_price.
End QdsV.
Module QdsW.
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
Import QaP QeQ Qay QbM Qao QT QN Qbn Qfj Qds QrN QA0 QBr QCE QDr QdJK QdJM Q7t Qa0B QJ Qhj QdJo Qqj QaEd QaEe QaHh Qa8.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdJp QdVR.
Definition row_env f:=if bool_decide(f=strlit "htab_set")then Some YJ9 else if bool_decide(f=strlit "keccak256")then Some sharp_most else None.
Lemma YleF F:@Ydq F row_env.
Proof.
intros f ps p sh n D;unfold row_env.
destruct(bool_decide _)eqn:B.
{ apply bool_decide_spec in B;subst f;intros[= <-].
assert(S:Yky(strlit "htab_set") [(strlit "t",One);(strlit "key",One);(strlit "value",One)] (Yh guestFn_htab_set)One)by look_up.
rewrite S in D;injection D as _<- _;exact(YWs F). }
destruct(bool_decide(f=strlit "keccak256"))eqn:A;[|intros Bad;discriminate Bad].
apply bool_decide_spec in A;subst f;intros[= <-];rewrite YkYB in D;injection D as _<- _;exact(YkW8 F).
Qed.
Definition row_price:=Eval vm_compute in match Yda row_env(snd YAj)with Some n=>n|None=>0 end.
Lemma row_work F:@Yb1 F YA(snd YAj)row_price.
Proof. refine(YdY _(YleF F)_ _ _);vm_compute;reflexivity. Qed.
Definition rows_extra(g:exp 64)(b:prog 64):=match g with Cmp _(Var Local k)_=>Some(if bool_decide(k=strlit "cap")then Yc3V else(YA(While g b)+row_price)*Yko 16)|_=>None end.
Definition database_quote:=normal_quote_using rows_extra YkYG(Yh guestFn_nodedb_build).
Definition database_price:N:=Eval vm_compute in match database_quote with Some v=>v|None=>0 end.
Example database_checked:database_quote=Some database_price.
Proof. vm_compute;reflexivity. Qed.
Lemma rows_work F:let g:=fst YAj in let b:=snd YAj in @Yb1 F YA(While g b) (YA(While g b)+(YA(While g b)+row_price)*Yko 16).
Proof.
apply(Ybnm _ _(strlit "slice_arr")(strlit "i")16 1 false row_price); [apply Ybnn|reflexivity|reflexivity|split;reflexivity||discriminate|exact(row_work F)].
Qed.
Lemma database_from F n:database_quote=Some n ->@Yb1 F YA(Yh guestFn_nodedb_build)n.
Proof.
intro Q;refine(@YCj F rows_extra YkYG(YkYH F)_ n _ Q).
unfold Yh;cbn[guestFn_nodedb_build body loop_obligations];split.
- intros extra E;apply some_value' in E;subst extra;intros s r t k M E Nt W;pose proof(@Yc3W F s r t k M E Nt W)as Cost.
eapply N.le_trans;[exact Cost|apply N.le_add_l].
- split;[|exact Logic.I];intros extra E;apply some_value' in E;subst extra;exact(rows_work F).
Qed.
Theorem database_work F:@Yb1 F YA(Yh guestFn_nodedb_build)database_price.
Proof. exact(database_from F _ database_checked). Qed.
Print database_price.
End QdsW.
Module QdsX.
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
Import Qao QaEd.
Import Parameters SourceSemantics.
Import QcQ QQ Qdo Qfj Qbn Qay Qaa.
Definition row_loop:=While(fst YAj)(snd YAj).
Definition counted_database_work n:=YA row_loop+(YA row_loop+QdsW.row_price)*N.min n(Yko 16).
Theorem counted_database_rows {F}(s t:state 64 F)total r k:mapped s ->Ya s(strlit "n")total ->evaluate(row_loop,s)=(r,t) ->r<>Some panSem.TimeOut ->source_work YA row_loop s=Some k ->k<=counted_database_work(w2n total).
Proof.
intros M Len E Nt W.
set(rank:=fun st:state 64 F=>w2n total-YvP w2n st(strlit "i")).
assert(P:k<=YA row_loop+(YA row_loop+QdsW.row_price)*rank s).
{ refine(Yos YA _ _(fun st j=>mapped st/\Ya st(strlit "n")total/\j=rank st)QdsW.row_price _ _ s r t(conj M(conj Len eq_refl))E Nt k W).
intros st j v res u(Map&Size& ->)Test NZ Fuel Run Ok;split;[intros h;apply(QdsW.row_work F(dec_clock st)res u h Map Run Ok)|].
destruct(lower_true st(strlit "i")(Var Local(strlit "n"))v Test NZ)as(i&top&Ix&Top&Lt).
change(FLOOKUP(locals st)(strlit "n")=Some(ValWord top))in Top;rewrite Size in Top;injection Top as<-.
pose proof(YhI(strlit "n")(snd YAj)0 eq_refl(dec_clock st)total Size)as Same.
pose proof(YhI(strlit "i")(snd YAj)1 eq_refl(dec_clock st)i Ix)as Step.
rewrite Run,(proj1 WORD_ADD_0)in Same;rewrite Run in Step.
unfold rank;rewrite(YxL _ _ _ _ Ix).
destruct res as[res|];[destruct res|];try solve[lia|contradiction].
exists(w2n total-w2n(i+n2w 1)%w);split.
- rewrite Yq by(pose proof(w2n_lt total);lia);lia.
- split;[exact(YI _ _ _ _ Run Map)|];split;[exact Same|rewrite(YxL _ _ _ _ Step);reflexivity]. }
pose proof(QdsW.rows_work F s r t k M E Nt W)as Window.
unfold counted_database_work;destruct(N.min_spec(w2n total)(Yko 16))as[(_& ->)|(_& ->)];[|exact Window].
eapply N.le_trans;[exact P|];apply N.add_le_mono_l,N.mul_le_mono_l;unfold rank;lia.
Qed.
End QdsX.
Module QdsY.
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
Import QT QU QN Qbg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao Qa8 Qa09.
Import Parameters SourceSemantics.
Import QQ Qay QdsX QaHh QaHi Qlw QbT Qu6.
Definition db_result:=panLang.Return(Var Local(strlit "t")):prog 64.
Definition db_iter:=Dec(strlit "i")One(panLang.Const(n2w 0))(Seq row_loop db_result).
Definition db_iter_price n:=2+(1+(counted_database_work n+2)).
Definition db_count_price n:=2+(1+(Yc3V+(YA Ya6F+(163065+db_iter_price n)))).
Lemma counted_database_iter {F}(s:state 64 F)total:mapped s ->Ya s(strlit "n")total ->Ybq s db_iter(db_iter_price(w2n total)).
Proof.
intros M N r t k E Nt W;unfold db_iter_price;apply(Ypt(strlit "i")One(panLang.Const(n2w 0)) (Seq row_loop db_result)s t r k _);[|exact E|exact Nt|exact W].
intros v Eq;injection Eq as<-.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s).
intros fin0 out0 k0;refine(Yxw row_loop db_result en _ _ _ _ out0 fin0 k0).
- intros o u h;apply(counted_database_rows en u total o h M);apply Yat;[discriminate|exact N].
- intros u Pass;intros o t0 h;apply(@YdY F Yc3Y Yc3b db_result 2 eq_refl u o t0 h(YI _ en _ _ Pass M)).
Qed.
Definition returning_price:=Eval vm_compute in db_count_price 1048575.
Print returning_price.
End QdsY.
Module QdsZ.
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
Import QaP QeQ Qay QbM QT QN Qds QrN QA0 QBr QCE QDr QdJK Q7t Qbx Qa4x Qk5 Qa0B QrR QJ Qhj Qqj QaHS Qa8 QdJJ QdJp QdJY.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import Qcn Qfl QdQn.
Definition fast_static f:=if bool_decide(f=strlit "validate_headers")then Some QdsV.headers_price else if bool_decide(f=strlit "header_hash")then YaI header_table f else if bool_decide(f=strlit "nodedb_build")then Some QdsW.database_price else Yky4 f.
Definition fast_phase_prices vh si ph eb f:=if bool_decide(f=strlit "is_valid_versioned_hashes")then Some vh else if bool_decide(f=strlit "execute_block")then Some eb else if bool_decide(f=strlit "payload_header")then Some ph else if bool_decide(f=strlit "state_init")then Some si else fast_static f.
Definition fast_phase_open f:=if bool_decide(f=strlit "is_valid_versioned_hashes") || (bool_decide(f=strlit "execute_block") ||bool_decide(f=strlit "payload_header") ||bool_decide(f=strlit "state_init"))then Some(0,[f])else option_map Y4y(fast_static f).
Definition fast_pending vh si ph eb(f:funname):N:=if bool_decide(f=strlit "is_valid_versioned_hashes")then vh else Yamw si ph eb f.
  Definition fast_attempt_rest:N:=1510889110705567744965936-1275040161062873765617921+QdsV.headers_price-2*QdJp.database_price+2*QdsW.database_price.
Example fast_attempt_structure:fine_open_quote fast_phase_open(Yh guestFn_run_attempt)=Some(fast_attempt_rest,List.map strlit["state_init";"payload_header";"is_valid_versioned_hashes";"execute_block"]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque fast_static.
Lemma fast_phase_agree vh si ph eb f:YWb(fast_pending vh si ph eb) (fast_phase_open f) (fast_phase_prices vh si ph eb f).
Proof.
unfold fast_phase_open,fast_phase_prices;destruct(bool_decide(f=strlit "is_valid_versioned_hashes"))eqn:V,(bool_decide(f=strlit "execute_block"))eqn:E, (bool_decide(f=strlit "payload_header"))eqn:P,(bool_decide(f=strlit "state_init"))eqn:S;try apply Yamh;intros t[= <-];unfold open_value,fast_pending,Yamw;cbn[fst snd map fold_right];rewrite ?V,?E,?P,!N.add_0_r;reflexivity.
Qed.
Theorem fast_phase_affine vh si ph eb:Yda(fast_phase_prices vh si ph eb) (Yh guestFn_run_attempt)=Some(fast_attempt_rest+vh+si+ph+eb).
Proof.
pose proof(Yamm _ _ _(fast_phase_agree vh si ph eb)_ _ fast_attempt_structure)as Eq.
rewrite Eq;change(Some(fast_attempt_rest+(si+(ph+(vh+(eb+0)))))=Some(fast_attempt_rest+vh+si+ph+eb));f_equal;lia.
Qed.
Local Transparent fast_static.
Lemma fast_static_sound F:@Ydq F fast_static.
Proof.
intros f args p sh n D;unfold fast_static;destruct(bool_decide(f=strlit "validate_headers"))eqn:C.
{ apply bool_decide_spec in C;subst f;intros[= <-].
assert(L:FLOOKUP Yi(strlit "validate_headers")=Some([(strlit "arr",One);(strlit "n",One)],(headers_body,Comb[One;One])))by(vm_compute;reflexivity).
rewrite L in D;injection D as _<- _;pose proof(QdsV.headers_work F)as H;rewrite QdsV.headers_checked in H;exact H. }
destruct(bool_decide(f=strlit "header_hash")).
- exact(YkYC F _ _ _ _ _ D).
- destruct(bool_decide(f=strlit "nodedb_build"))eqn:G.
{ apply bool_decide_spec in G;subst f;intros[= <-];rewrite(proj2(proj2 database_declarations))in D;injection D as _<- _;exact(QdsW.database_work F). }
exact(YkyB F _ _ _ _ _ D).
Qed.
Local Opaque fast_static fast_attempt_rest.
Theorem fast_reached_attempt {F} root(start:state 64 F)vh si ph eb:YbZ root start YAb vh ->YbZ root start(Yh guestFn_state_init)si ->YbZ root start(Yh guestFn_payload_header)ph ->YbZ root start(Yh guestFn_execute_block)eb ->YbZ root start(Yh guestFn_run_attempt) (fast_attempt_rest+vh+si+ph+eb).
Proof.
intros Vh Si Ph Eb;refine(YMu root start _(fast_phase_prices vh si ph eb)_ _ _(YSG _) (fast_phase_affine vh si ph eb)).
intros f ps p sh n D;unfold fast_phase_prices;destruct attempt_decls as(S&P&E&V).
destruct(bool_decide(f=strlit "is_valid_versioned_hashes"))eqn:B9.
{ apply bool_decide_spec in B9;subst f;intros[= <-];rewrite V in D;injection D as _<- _;exact Vh. }
destruct(bool_decide(f=strlit "execute_block"))eqn:B0.
{ apply bool_decide_spec in B0;subst f;intros[= <-];rewrite E in D;injection D as _<- _;exact Eb. }
destruct(bool_decide(f=strlit "payload_header"))eqn:B1.
{ apply bool_decide_spec in B1;subst f;intros[= <-];rewrite P in D;injection D as _<- _;exact Ph. }
destruct(bool_decide(f=strlit "state_init"))eqn:B2.
{ apply bool_decide_spec in B2;subst f;intros[= <-];rewrite S in D;injection D as _<- _;exact Si. }
intros Price;apply Ydr;exact(fast_static_sound _ _ _ _ _ _ D Price).
Qed.
Theorem YleG vh:YjL YAb vh ->phase_ok Attempt(fast_attempt_rest+vh).
Proof. intro V;refine(Ya8 _ _ _(Yab _ _ Ye5 V));intros input ctxt s0 k(_&Vh);cbv zeta;intros a b c A B C;exact(fast_reached_attempt _ _ vh a b c Vh A B C). Qed.
End QdsZ.
Module Qdsa.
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
Import QaP QeQ Qay QbM QT QN Qds QrN QA0 QBr QCE QDr QdJK Q7t Qbx QJ Qhj Qqj Qa8 Qpk QdJJ QdJY.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import Qfl QdQm QdQn.
Definition YleH:=Qwb.sharp_table|+ (strlit "rlp_put_u256",QcJq.Yhxw) |+ (strlit "calculate_blob_gas_price",QdQn.blob_price).
Definition recalc:=List.map strlit["encode_header";"header_hash";"calculate_excess_blob_gas";"validate_header"].
Definition enc_table:=List.fold_left YkO1 recalc YleH.
Eval vm_compute in List.map(YaI enc_table)recalc.
Lemma YleI F:@Ydq F(YaI enc_table).
Proof.
unfold enc_table;apply YkO4;unfold YleH.
eapply YlX;[|exact QdQn.Yky1|exact(QdQm.sharp_blob_price F)].
refine(YlX _ _ _ _ _ _(Qwb.YkZx F)_(QcJq.Yhy2 F)).
unfold Yky;vm_compute;reflexivity.
Qed.
End Qdsa.
Module Qdsb.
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
Import QaP QeQ Qay QbM Qao QT QN QQ Qbn.
Import Parameters.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import ListNotations.
Fixpoint loops(p:prog 64):list(exp 64*prog 64):=match p with|Dec _ _ _ q|DecCall _ _ _ _ q=>loops q|Seq a b|If _ a b=>loops a++loops b|While e q=>(e,q)::loops q|_=>[]end.
Definition tx_row:=Eval cbv[loops Yh guestFn_block_rlp_length body Datatypes.app List.nth snd]in snd(List.nth 0(loops(Yh guestFn_block_rlp_length)) (Const(n2w 0),Skip)).
Definition wd_row:=Eval cbv[loops Yh guestFn_block_rlp_length body Datatypes.app List.nth snd Datatypes.app]in snd(List.nth 1(loops(Yh guestFn_block_rlp_length)) (Const(n2w 0),Skip)).
Definition YleJ {F}(s:state 64 F) (e:exp 64):N:=match eval s e with Some(Val(Word w))=>heapEnd-w2n w|_=>0 end.
Lemma YleK {F}(s t:state 64 F)e w d:eval s e=Some(ValWord w)->eval t e=Some(ValWord(w+n2w d)%w)->w2n w<heapEnd->0<d<=64->YleJ t e<YleJ s e.
Proof.
intros A B H D;unfold YleJ;rewrite A,B;cbn[ValWord].
unfold word_add;rewrite !w2n_n2w.
change(dimword 64)with 18446744073709551616.
assert(heapEnd<1099511627776)by(vm_compute;reflexivity).
rewrite(N.mod_small d)by lia;rewrite N.mod_small by lia;lia.
Qed.
Theorem YleL {F} g b e n: @Yb1 F YA b n-> (forall(s t:state 64 F)r,mapped s->evaluate(b,s)=(r,t)->(r=None \/r=Some panSem.Continue)->YleJ t e<YleJ s e)-> @Yb1 F YA(While g b) (YA(While g b)+(YA(While g b)+n)*(1+heapEnd)).
Proof.
intros Fee Step s r t k M E Nt W.
set(inv:=fun(u:state 64 F)j=>mapped u/\ j=1+YleJ u e).
eapply N.le_trans.
- refine(Yos YA g b inv n _ _ s r t(conj M eq_refl)E Nt k W).
intros u l v o z(Map& ->)G Nz Cl B Good;split.
+exact(fun j=>Fee(dec_clock u)o z j Map B Good).
+assert(Q:o=None \/o=Some panSem.Continue ->exists m,m<1+YleJ u e/\ inv z m).
{ intro Active;exists(1+YleJ z e);split;[|exact(conj(YI _ _ _ _ B Map)eq_refl)].
pose proof(Step(dec_clock u)z o Map B Active)as D;unfold YleJ,dec_clock in D;rewrite eval_set_clock in D;apply N.add_lt_mono_l;exact D. }
destruct o as[o|];[destruct o;try lia|];apply Q;auto.
- apply N.add_le_mono_l,N.mul_le_mono_l,N.add_le_mono_l;unfold YleJ;destruct(eval s e)as[[[w]|fs|nm fs]|];lia.
Qed.
Print tx_row. Print wd_row.
End Qdsb.
Module Qdsc.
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
Import QaP QeQ QU Qay QbM QT QN QQ.
Import Parameters.
Import QhC QJP Qdo.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import ListNotations.
Import Qdsb.
Definition YleM:exp 64:=Op Add[Var Local(strlit "txs");Panop Mul[Var Local(strlit "i");Const(n2w 16)];Const(n2w 8)].
Lemma YleN {F}(s t:state 64 F)r:mapped s->evaluate(tx_row,s)=(r,t)->(r=None \/r=Some panSem.Continue)->YleJ t YleM<YleJ s YleM.
Proof.
intros M E Active.
destruct(Ya9e tx_row YleM false s t r eq_refl E Active)as(v&V).
destruct(Ya7I _ _ s _(proj2 M)V)as(w&A&_&H).
refine(YleK s t YleM w 16 A _ H ltac:(lia)).
unfold YleM in*;cbn[eval extra.OPT_MMAP]in A|-*.
destruct(FLOOKUP(locals s)(strlit "txs"))as[[[p]|fs|nm fs]|]eqn:P;destruct(FLOOKUP(locals s)(strlit "i"))as[[[i]|fs1|nm1 fs1]|]eqn:I;try discriminate A.
pose proof(YhI(strlit "txs")tx_row 0 eq_refl s p P)as P'.
pose proof(YhI(strlit "i")tx_row 1 eq_refl s i I)as I'.
rewrite E in P',I';destruct Active as[->| ->];[|contradiction].
unfold Ya in P',I';rewrite P',I'.
injection A as<-.
change(Some(ValWord((p+n2w 0)+(((i+n2w 1)*n2w 16)+(n2w 8+n2w 0)))%w)=Some(ValWord((p+((i*n2w 16)+(n2w 8+n2w 0)))+n2w 16)%w)).
f_equal;unfold ValWord;f_equal;f_equal;stack_removeProof.wring.
all:try discriminate A. Show. Qed.
End Qdsc.
Module Qdsd.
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
Import QaP QeQ QU Qay QbM QT QN QQ.
Import Parameters.
Import QhC.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import ListNotations.
Lemma YkUI {F} name sh f op es tail(s t:state 64 F)ret w:memaddrs s=ordinaryDomain->Ya s(strlit "wd")w->evaluate(DecCall name sh f[Op op(LoadByte(Var Local(strlit "wd"))::es)]tail,s)=(Some(panSem.Return ret),t)->w2n w<heapEnd.
Proof.
intros M H;rewrite evaluate_eqn;cbn[evaluate_body extra.OPT_MMAP].
destruct(eval s(Op _ _))as[v|]eqn:V;[|discriminate].
intro E;cbn[eval extra.OPT_MMAP]in V.
destruct(eval s(LoadByte(Var Local(strlit "wd"))))as[x|]eqn:X.
- destruct(Ya7I true(Var Local(strlit "wd"))s x M X)as(y&A&_&Y).
change(FLOOKUP(locals s)(strlit "wd")=Some(ValWord y))in A;unfold Ya in H;rewrite H in A;injection A as ->;exact Y.
- cbn[eval]in X;rewrite X in V;discriminate.
Qed.
Lemma YleO:FLOOKUP Yi(strlit "withdrawal_rlp_len")=Some([(strlit "wd",One)],(Yh guestFn_withdrawal_rlp_len,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ykyj {F}(s t:state 64 F)pc ls rt w ret:mapped s->lookup_code(code s)(strlit "withdrawal_rlp_len")[ValWord w]=Some(pc,(ls,rt))->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t)->w2n w<heapEnd.
Proof.
intros(C&M)L E;unfold lookup_code in L;rewrite C,YleO in L.
destruct(_&&_)%bool;[injection L as<- <- <-|discriminate].
unfold Yh in E;cbn[guestFn_withdrawal_rlp_len body]in E.
eapply YkUI;[ | |exact E].
- exact M.
- reflexivity.
Qed.
End Qdsd.
Module Qdse.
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
Import QaP QeQ QU Qay QbM QT QN QQ.
Import Parameters.
Import Qdo.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import ListNotations.
Import Qdsb.
Import Qbf.
Definition fld:=panLang.Load One(Op Add[Var Local(strlit "pl");Const(n2w 48)]) :exp 64.
Definition YleP:=Op Add[fld;Panop Mul[Var Local(strlit "i");Const(n2w 44)]].
Lemma YleQ {F}(s t:state 64 F)r p:Ya s(strlit "pl")p->mapped s->evaluate(wd_row,s)=(r,t)->(r=None \/r=Some panSem.Continue)->eval t fld=eval s fld.
Proof.
intros P M E Active.
pose proof(YdJ _(Yb3 8)wd_row ltac:(vm_compute;reflexivity)s t _(proj1 M)E)as Data.
pose proof(f_equal fst Data)as Mem;change(memory t=memory s)in Mem.
pose proof(YI _ _ _ _ E M)as Mt.
unfold fld;cbn[eval extra.OPT_MMAP];unfold mem_load;cbn[mem_load_f];rewrite Mem,(proj2 Mt),(proj2 M).
unfold Ya in P;rewrite P.
pose proof(YhI(strlit "pl")wd_row 0 eq_refl s p P)as P'.
rewrite E in P';destruct Active as[->| ->];[|contradiction].
unfold Ya in P';rewrite P',(proj1 WORD_ADD_0);reflexivity.
Qed.
End Qdse.
Module Qdsf.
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
Import QaP QeQ QU Qay QbM QT QN QQ.
Import Parameters.
Import QhC QJP Qdo.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import ListNotations.
Import Qdsb.
Import Qdsd Qdse QaC Qd0.
Lemma YleR {F}(s:state 64 F)e v:eval s(Op Add[e;Panop Mul[Var Local(strlit "i");Const(n2w 44)]])=Some v ->exists p i,eval s e=Some(ValWord p) /\ Ya s(strlit "i")i/\ v=ValWord(Yg1 p i 44).
Proof.
cbn[eval extra.OPT_MMAP];destruct(eval s e)as[[[p]|fs|nm fs]|];destruct(FLOOKUP(locals s)(strlit "i"))as[[[i]|xs|nx xs]|]eqn:I;try discriminate.
intro H;change(Some(ValWord(p+((i*n2w 44)+n2w 0))%w)=Some v)in H;injection H as<-.
exists p,i;split;[reflexivity|split;[exact I|unfold Yg1;rewrite(proj1 WORD_ADD_0);reflexivity]].
Qed.
Lemma YleS {F}(s:state 64 F)e p i:eval s e=Some(ValWord p)->Ya s(strlit "i")i->eval s(Op Add[e;Panop Mul[Var Local(strlit "i");Const(n2w 44)]])=Some(ValWord(Yg1 p i 44)).
Proof.
intros P I;unfold Ya in I;cbn[eval extra.OPT_MMAP];rewrite P,I.
change(Some(ValWord(p+((i*n2w 44)+n2w 0))%w)=Some(ValWord(Yg1 p i 44))).
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma YleT {F}(s t:state 64 F)r:mapped s->evaluate(wd_row,s)=(r,t)->(r=None \/r=Some panSem.Continue)->YleJ t YleP<YleJ s YleP.
Proof.
intros M E Active;pose proof(YfU wd_row eq_refl _ _ _ E)as Exit.
destruct Active as[->| ->];[|contradiction].
destruct(Yhn _ _ _ _ _ s t E)as(vs&b&ls&rt&val&z&u&Args&L&Run&_).
change(extra.OPT_MMAP(eval s)[YleP]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s YleP)as[v|]eqn:A;[injection Args as<-|discriminate].
destruct(YleR s fld v A)as(p&i&P&I&->).
pose proof(Ykyj s z _ _ _ _ _ M L Run)as H.
refine(YleK s t _ _ 44 A _ H ltac:(lia)).
pose proof(YhI(strlit "i")wd_row 1 eq_refl s i I)as I';rewrite E in I'.
assert(Pt:eval t fld=Some(ValWord p)).
{ assert(Pl:exists a,Ya s(strlit "pl")a).
{ unfold fld in P;cbn[eval extra.OPT_MMAP]in P;destruct(FLOOKUP(locals s)(strlit "pl"))as[[[a]|fs|nm fs]|]eqn:X;try discriminate;exists a;exact X. }
destruct Pl as(a&Pa);rewrite(YleQ s t _ a Pa M E(or_introl eq_refl));exact P. }
pose proof(YleS t fld _ _ Pt I')as X;rewrite Ya9f in X;exact X.
Qed.
End Qdsf.
Module Qdsg.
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
Import QaP QeQ Qay QbM Qao QT QN Qbn.
Import Parameters.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import ListNotations.
Import Qdsb.
Import Qdsc Qdsf Qbx Qa8.
Definition prices:=YaI Qdsa.enc_table.
Definition YleU(_:exp 64)(_:prog 64):=Some 100000000000000.
Definition length_price:=Eval vm_compute in match normal_quote_using YleU prices(Yh guestFn_block_rlp_length)with Some k=>k|None=>0 end.
Print length_price.
Definition YleV:=Eval vm_compute in match Yda prices tx_row with Some k=>k|None=>0 end.
Definition YleW:=Eval vm_compute in match Yda prices wd_row with Some k=>k|None=>0 end.
Print YleV. Print YleW.
Lemma YleX F:@Yb1 F YA(Yh guestFn_block_rlp_length)length_price.
Proof.
refine(YCj YleU prices(Qdsa.YleI F)_ _ _ _).
- unfold Yh;cbn[guestFn_block_rlp_length body loop_obligations].
repeat split;intros extra Q;injection Q as<-;intros s r t k M E Nt W.
+eapply N.le_trans.
*refine(YleL _ tx_row _ YleV _ YleN s r t k M E Nt W).
refine(YdY prices(Qdsa.YleI F)_ _ _);vm_compute;reflexivity.
*vm_compute;discriminate.
+eapply N.le_trans.
*refine(YleL _ wd_row _ YleW _ YleT s r t k M E Nt W).
refine(YdY prices(Qdsa.YleI F)_ _ _);vm_compute;reflexivity.
*vm_compute;discriminate.
- vm_compute;reflexivity.
Qed.
End Qdsg.
Module Qdsh.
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
Import QaP QeQ Qay QbM QT QN Qds QrN QA0 QBr QdJJ Qjc QoT Q7t Qa8 Qbx QdJL QbY QJ Qhj Qcn Qfl Qwh QdZf QdPp QdKK QwD.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Import Qaw Qcy Qb6 QcR QdZn QdZi QdZq QdZs QdZu QdaP QdaV QdsR QdsS QdsT Qdb0.
  Definition trie_price:N:=Eval vm_compute in ridge_work set_price root_price(row_fee nibble_price).
Lemma trie_price_checked:ridge_work set_price root_price(row_fee nibble_price)=trie_price.
Proof. vm_compute;reflexivity. Qed.
Definition trie_params:=match FLOOKUP Yi(strlit "build_mpt_indexed")with Some(ps,_)=>ps|None=>[]end.
Definition with_trie:list(mlstring*N):=(strlit "build_mpt_indexed",trie_price)::trie_tops++trie_layers.
Theorem sharp_trie_phase:phase_ok PayloadTrie trie_price.
Proof. rewrite<-trie_price_checked;refine(Ya8 _ _ _(Yab _ _(Yab _ _ Ye5(Yab _ _ Ycn live_inputs)) (Yab _ _ covered_setter_returns(Yab _ _ sharp_set sharp_root)))).
intros input ctxt s0 k((D&Facts&Live)&Setter&U&R).
refine(ridge_trie_budget _ _ _ _ _ _ _ U R). all:unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
all:pose proof(Yaa _ _ _ D)as B.
- exact(continuing_cost _ _ M B(priced_rows_via_setter _ _ _ _ _ D Setter)).
- destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(Un&P).
intros st At;split;[exact(YlDN _ _ 0 M B Un P(N.le_0_l _)At)|exact(Live st At)]. Qed.
Definition header_layers:=(strlit "compute_requests_hash",QdZp.requests_hash_price)::(strlit "encode_execution_requests",requests_cost)::(strlit "encode_withdrawal_rlp",withdrawal_cost)::with_trie.
Definition YleY:=Qdsa.enc_table|+ (strlit "block_rlp_length",Qdsg.length_price).
Definition YleZ f:=if bool_decide(f=strlit "block_rlp_length")then YaI YleY f else if bool_decide(f=strlit "compute_requests_hash")then Some req_limit else over header_layers f.
Definition payload_price:=Eval vm_compute in match normal_quote_using YlDa YleZ(Yh guestFn_payload_header)with Some k=>k|None=>0 end.
Print payload_price.
Lemma payload_checked:normal_quote_using YlDa YleZ(Yh guestFn_payload_header)=Some payload_price.
Proof. vm_compute;reflexivity. Qed.
Print payload_price.
End Qdsh.
Module Qdsi.
Import Base.
Import words.
Import mlstring.
Import string.
Import panSem.
Import QaTw QaU1 QaTl QaTk Q8T QRE Q0k QU Qdrd QdrW QdrU.
Open Scope N_scope.
Local Opaque evaluate.
Import Qafm.
Theorem tracked_publish_full_index_handle `{pair_check:DescriptorPairCheck} {F}
(s t:state 64 F)h root ret arr n:Ya s(strlit "m")h ->Ya s(strlit "root")root ->typed_returned_node s h root ->Yhv s arr h n ->w2n arr+16*n<=w2n h ->evaluate(YcIn,s)=(Some(panSem.Return ret),t) ->typed_root_handle t h/\Yhv t arr h n.
Proof.
intros M R Node Values Fit Run.
destruct(tracked_publish_typed_indexed_root s t h root ret arr n M R Node Values Fit Run)as[Fields Final].
split;[apply join_indexed_root_fields;[|exact Fields]|exact Final].
apply(path_store_result s t h ret);[|exact Run].
exists root;split;[exact M|split;[exact R|]].
apply(proj2(Y3Y s h root)).
destruct Node as(hp&live&kinds&Pool&_&In).
exists hp,live,kinds;exact(conj Pool In).
Qed.
End Qdsi.
Module Qdsj.
Import QaTw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QvA QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QvA Quz QaL3 QaOn Qah QG Qaw QaKu.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qdi QaA Qa6P Qak QaOl QaL5 QaZ QbC.
Local Opaque guestAst Yi evaluate.
Import QaP0.
Import QaTx QaTz QaTl QgL QaTk QaOw Qdrb QdrW QdrU QafT QaUq QdsN QdsK.
Local Opaque guestAst.
Import Qafn.
Definition separated_setter_effect `{pair_check:DescriptorPairCheck} {F}(start:state 64 F):=forall s t h arr n ptr len ret,reached QG.entry_call start setter_body s ->Ya s(strlit "m")h ->typed_root_handle s h ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->(Yni h ptr len/\len<>n2w 0) ->Yhv s arr h n ->w2n arr+16*n<=w2n h -> (exists out key,FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n arr) ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->typed_root_handle t h/\Yhv t arr h n.
Theorem separated_rows_via_setter input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in @separated_setter_effect Ycgd _ start ->separated_index_rows start.
Proof.
intros D start Effect row t h arr n i Seen Hr Typed Ar Count Ix LT Bound Room Values(key&Key&Safe)Run.
pose proof(structural_typed_handle row h Typed)as Graph.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
destruct(YcIg _ _ _ _ _ _ _ Run)as(st&last&Bind&Tail& ->).
destruct(Ya5 _ _ _ _ Tail)as(done_&Step&Inc).
assert(Path:follows_route[binding_tail;seq_first]YhA row indexed_set_call st).
{ do 2 eexists;split;[reflexivity|split;[exact Bind|]];do 2 eexists;split;[reflexivity|split;[apply seq_left_run|split;reflexivity]]. }
pose proof(YcIE _ _ _ _ _ _ _ Seen Path)as At.
destruct(YcWi start row st h(n2w i)M Base Seen Hr Ix Graph Path)as(H&Owned).
destruct(YbP _ _ _ _ _ Step Logic.I)as(vs&pc&ls&rt&v&mid&Args&Look&Call&_&EndState).
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof(Yal _ _ _ _ _ _ _ _ _ C Yb27 Look)as ->.
assert(Enter:QJ.entry_call st(strlit "mpt_set")YcIa setter_body ls rt)by(exists vs;split;[exact Args|split;[exact Look|eapply YkD;exact Step]]).
assert(Visit:reached QG.entry_call start setter_body(set_locals ls(dec_clock st)))by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
assert(ArgLocal:forall k,k<>strlit "klen" ->FLOOKUP(locals st)k=FLOOKUP(locals row)k).
{ destruct Path as(b&en& [= <-] &Bind0&b2&en2& [= <-] &Edge&_& <-);inversion Edge;subst.
destruct(Ymq _ _ _ _ _ _ _ _ _ _ index_encoder_path(YN _ _(proj1 M)_ _ Seen)Bind0)as(pc0&ls0&rt0&val&z&_&_& ->).
intros name N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Ast:Ya st(strlit "slice_arr")arr)by(unfold Ya;rewrite ArgLocal by discriminate;exact Ar).
assert(Ist:Ya st(strlit "i")(n2w i))by(unfold Ya;rewrite ArgLocal by discriminate;exact Ix).
destruct(indexed_row_descriptor_frame row st h arr key(n2w i)n(YN _ _(proj1 M)_ _ Seen)Ix Key Safe Room Values Typed Path)as(Fst&Vst&Gl).
destruct(YcWz start row YhA M Base eq_refl Seen)as(out&dst&Hash&Dst&Range);rewrite Key in Dst;injection Dst as<-.
assert(Ord:exists out key,FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals st)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n arr)by(exists out,key;rewrite Gl;auto).
destruct(Ycgg st arr h n i ls rt C Ast Ist Vst LT Enter)as(ptr&len&Ptr&Len&Good).
pose proof(YcWk st h(strlit "m")_ _ _ _ ls rt C H Enter)as Hin.
subst done_;destruct(Yc5 _ _ _ _ Inc)as(val&_& ->).
exact(Effect(set_locals ls(dec_clock st))mid h arr n ptr len v Visit Hin(join_indexed_root_fields st h Owned Fst)Ptr Len Good Vst Room Ord Call).
Qed.
End Qdsj.
Module Qdsk.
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
Import QN QaB QU QvA QaTw Qan QaL8 QaM0 QZr QgL QaTl QbN QaM QQ QaUq Qafm QaU1 Qaf Qwi QJ Qa1 Qafn QAr QaU3 QaU4 QKX QGF QG QaUG QaTk QaUm QgX QdrW QdsK Qdsi Qdrd Qdsj Qdrf Qdrn QdrU QdsG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qafo.
Definition internal_index_insertion `{pair_check:DescriptorPairCheck} {F}(start:state 64 F):=forall(s t:state 64 F)h node vp vl arr count,mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ys5 s ->Ya s(strlit "m")h ->Ya s(strlit "root")node ->YL7 s h ->memory s h=Word node ->node<>n2w 0 ->(theWord(memory s node)=n2w 2 \/theWord(memory s node)=n2w 3) ->typed_root_handle s h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vl ->Yni h vp vl ->Yhv s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Ys5,s)=(None,t) ->exists r,Ya t(strlit "m")h/\Ya t(strlit "root")r/\typed_returned_node t h r/\Yhv t arr h count.
Theorem separated_typed_setter_arm `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h arr n old ptr len:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YxP s ->Ya s(strlit "m")h ->Ya s(strlit "root")old ->memory s h=Word old ->YL7 s h ->typed_root_handle s h ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->Yni h ptr len ->len<>n2w 0 ->Yhv s arr h n ->w2n arr+16*n<=w2n h ->internal_index_insertion start ->evaluate(YxP,s)=(None,t) ->exists r,Ya t(strlit "m")h/\Ya t(strlit "root")r/\typed_returned_node t h r/\Yhv t arr h n.
Proof.
intros M B At H R Cell Paths Typed P L Range Nonzero V Room Internal Run.
destruct(decide(old=n2w 0))as[->|Nz].
{ apply(tracked_typed_empty_path_arm start s t h arr n M B At H R Paths);[exists ptr,len;auto|exact Run]. }
assert(Pos:(n2w 0<+len)%w=true).
{ apply WORD_LO;change(0<w2n len);destruct(N.eq_dec(w2n len)0)as[Eq|Ne];[exfalso;apply Nonzero;rewrite<-(n2w_w2n len),Eq;reflexivity|lia]. }
assert(Ptr:ptr<>n2w 0).
{ intro Eq;subst ptr;destruct(proj2 Range Pos)as(_&Lo&_);change(w2n YG<=0)in Lo;vm_compute in Lo;lia. }
let g:=eval hnf in YxP in lazymatch g with If ?guard _ _=>change(evaluate(If guard YzH Ys5,s)=(None,t))in Run;assert(G:eval s guard=Some(ValWord(n2w 0)))end.
{ cbn[eval extra.OPT_MMAP asm.word_cmp];rewrite P,L;cbn[ValWord];assert(X:bool_decide(ptr=n2w 0)=false)by(destruct(bool_decide(ptr=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]);assert(Y:bool_decide(len=n2w 0)=false)by(destruct(bool_decide(len=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]);rewrite X,Y;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ G))as Visit;rewrite(Ynk _ _ _ _ G)in Run.
destruct(decide(theWord(memory s old)=n2w 1))as[Tag|Other].
- exact(tracked_typed_leaf_insert_update start s t h old ptr len arr n M B Visit H R Paths Cell Nz Tag Typed P L Range V Room Run).
- assert(Tags:theWord(memory s old)=n2w 2 \/theWord(memory s old)=n2w 3).
{ destruct Typed as(hp&r&live&kinds& (_&_&_&_&_&_&_&_&_&_&_&_&Graph&_) & (_&_&Edges) &Stored&Member).
rewrite Cell in Stored;injection Stored as<-;destruct Member as[Z|In];[contradiction|].
pose proof(proj1(Graph old In))as Tag;specialize(Edges old In);destruct(kinds old);cbn[Ynl]in Tag;intuition congruence. }
exact(Internal s t h old ptr len arr n M B Visit H R Paths Cell Nz Tags Typed P L Range V Room Run).
Qed.
Theorem separated_descriptor_setter `{pair_check:DescriptorPairCheck} {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->internal_index_insertion start ->separated_setter_effect start.
Proof.
intros M B Internal s t h arr n ptr len ret At H Typed Ptr Len(Valid&Nz)V Size(out&dst&O&D&OL&DL)E.
pose proof(structural_typed_handle s h Typed)as Own.
destruct(YcIr _ _ _ _ _ _ _ _ E)as(en&last&Edge&Tail& ->).
pose proof(YcKi start s en h M B At H Own Edge)as(Hm&Data).
pose proof(Ycgj start s setter_body M B eq_refl At out O)as Sponge.
assert(WS:Yg2 out<=w2n arr)by(unfold Yg2;apply N.max_lub;lia).
destruct(tracked_setter_binding_fields start s en h arr n out M B At H Typed V O WS Size Edge)as(Fields&Ven).
assert(Args:Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")len).
{ destruct(Ymq _ _ _ _ _ _ _ _ _ _ setter_binding_path(YN _ _(proj1 M)_ _ At)Edge)as(pc&ls&rt&val&z&_&_& ->).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
pose proof(reached_child _ _ _ _ _ _ At Edge)as RootSite.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&end_&Read&Rest& ->).
destruct(YDA _ _ _ _ _ _ _ _ _ RootSite Tail)as(v2&z&Read2&_&Parent&_).
rewrite Read in Read2;injection Read2 as<-.
destruct(YcGL en v Read)as(handle&old&Handle&Cell& ->).
unfold Ya in Handle;rewrite Hm in Handle;injection Handle as<-.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>destruct(YaG p q st end_ ret eq_refl Rest)as(before&Step&Store)end.
pose proof(reached_child _ _ _ _ _ _ Parent(seq_left_run _ _ _))as Site.
assert(Data':YL7(set_var(strlit "root")(ValWord old)en)h).
{ destruct Data as(hpv&o0&d0&root&sec&live&kinds&key&sz&Graph&Pair&More).
exists hpv,o0,d0,root,sec,live,kinds,key,sz;split;[exact Graph|split;[|exact More]].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pair. }
assert(HH:Ya(set_var(strlit "root")(ValWord old)en)(strlit "m")h)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hm).
assert(RR:Ya(set_var(strlit "root")(ValWord old)en)(strlit "root")old)by reflexivity.
destruct Args as(PtrE&LenE).
set(row:=set_var(strlit "root")(ValWord old)en)in*.
assert(Args':Ya row(strlit "vptr")ptr/\Ya row(strlit "vlen")len)by(unfold row,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct(separated_typed_setter_arm start row before h arr n old ptr len M B Site HH RR Cell Data' (join_indexed_root_fields row h(YcKh row h Data')Fields) (proj1 Args') (proj2 Args')Valid Nz Ven Size Internal Step)as(r&Hafter&Rafter&Node&Vafter).
exact(tracked_publish_full_index_handle before end_ h r ret arr n Hafter Rafter Node Vafter Size Store).
Qed.
End Qdsk.
Module Qdsl.
Import Base.
Import words.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qafo Qafn QafT QaUo QaUl QaTw QN Qah Qaw QaOO Qdsk Qdsj QdsN QdsI QdsF.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qafp.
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
- exact(Yaa _ _ _ D).
- apply execution_internal_index_insertion.
Qed.
End Qdsl.
Module Qdsm.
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
Import Qap Qbe Qa7 QgM.
Import Parameters.
Import ProtectedGlobal Qo6.
Import QafB QJ QQ QG QAr.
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
Import QN QT QU QQ Qbe QaIw Qo6 QJ.
Import Parameters.
Import QAr QJ QG Qe0 QaTi QdrM QafA.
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
Import QT QU QN Qbe QQ.
Import alist.
Import QJ QU QgM Qaf QQ Qay QoR QbT QbM QG Qfl QdKF QdKK Qo6 QeC.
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
Import QN QT QU Qbe QaIw.
Import Qo6 QAr QQ.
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
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH QU.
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
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH QU.
Import SourceSemantics.
Import Qo6.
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
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH QU.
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
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH QU.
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
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7.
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
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH QU.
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
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH QU.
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
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH QU.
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
Import QN QT QU QQ Qds QeC Qhc Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import QbT QaP QeQ QU Qay QbM QT QN QQ Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1.
Import QrN Q8A.
Import IRBackCapDecoderItems Qab Q7t.
Import QaQ Q23 QAr QAT.
Import alist finite_map.
Import QdYX QnR Qqj Qbe.
Import QbIt Qbe QAT Q23 QdYX QJe QQ Q9R QdYa Qat QdYb QbX.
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
Import QN QT QU QQ QbT Qay.
Import List Lia Bool.
Import QZH QdYd QdYc QJe Q9R QdYf.
Import QdrN QdrO.
Import QdrN QdrO QdrP.
Import QdrN QdrO QdrP QdrQ.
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
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH QU.
Import SourceSemantics.
Import Qo6.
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
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH QU.
Import SourceSemantics.
Import Qo6.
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
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7.
Import alignment.
Import Qo6 QAr QdrN QdrO QdrP QdrQ QdrR.
Import QafA Qo6 QdrT.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QafG QaTk QaTi QG SiteTracker QJ Qaf QT QN QU Qab Qe0.
Import QQ QZH QdrU QdrM QdrN QdrP QdsQ.
Import ListNotations.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Definition Ylea:=Yh guestFn_node_rlp.
Definition hash_code:=Yh guestFn_node_hash.
Definition root_code:=Yh guestFn_mpt_root.
Definition field_of i:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w i)]).
Definition Yleb e:exp 64:=Cmp NotEqual e(panLang.Const(n2w 0)).
Definition Ylec:prog 64:=match Ylea with Dec _ _ _(Seq(If _ p _)_)=>p|_=>panLang.Skip end.
Definition Yled:prog 64:=match Ylea with Dec _ _ _(Seq _(Seq _(Seq _ p)))=>p|_=>panLang.Skip end.
Definition Ylee:prog 64:=panLang.Call(Some(None,None))(strlit "mpt_fail")[panLang.Const(n2w 2)].
Definition Ylef:prog 64:=panLang.Call(Some(None,None))(strlit "_node_rlp_fill")[Var Local(strlit "node")].
Definition Yleg:exp 64:=Yleb(Var Local(strlit "cached")).
Definition Yleh:exp 64:=Cmp Equal(field_of 0)(panLang.Const(n2w 0)).
Lemma Ylei:Ylea=Dec(strlit "cached")One(field_of 8)(Seq(If Yleg Ylec panLang.Skip)(Seq(If Yleh Ylee panLang.Skip)(Seq Ylef Yled))).
Proof. vm_compute;reflexivity. Qed.
Definition hash_rest:prog 64:=match hash_code with Dec _ _ _(Seq _(DecCall _ _ _ _ p))=>p|_=>panLang.Skip end.
Lemma hash_shape:hash_code=Dec(strlit "cached")One(field_of 24)(Seq(If Yleg(panLang.Return(Var Local(strlit "cached")))panLang.Skip)(DecCall(strlit "r")(Comb[One;One])(strlit "node_rlp")[Var Local(strlit "node")]hash_rest)).
Proof. vm_compute;reflexivity. Qed.
Definition Ylej:prog 64:=match root_code with Dec _ _ _(Seq(If _ p _)_)=>p|_=>panLang.Skip end.
Definition Ylek:prog 64:=match root_code with Dec _ _ _(Seq _(DecCall _ _ _ _ p))=>p|_=>panLang.Skip end.
Lemma root_shape:root_code=Dec(strlit "root")One(panLang.Load One(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w 0)])) (Seq(If(Cmp Equal(Var Local(strlit "root"))(panLang.Const(n2w 0)))Ylej panLang.Skip)(DecCall(strlit "h")One(strlit "node_hash")[Var Local(strlit "root")]Ylek)).
Proof. vm_compute;reflexivity. Qed.
Definition cell p:N:=match QdKK.cell_body QdYP.YMX p with Some n=>n|None=>0 end.
Definition Ylel:N:=Eval vm_compute in cell(If Yleg Ylec panLang.Skip)+cell(If Yleh Ylee panLang.Skip)+cell Yled.
Definition Ylem:N:=Eval vm_compute in cell(If Yleg(panLang.Return(Var Local(strlit "cached")))panLang.Skip)+cell hash_rest.
Definition Ylen:N:=Eval vm_compute in cell(If(Cmp Equal(Var Local(strlit "root"))(panLang.Const(n2w 0)))Ylej panLang.Skip)+cell Ylek.
Definition Yleo:N:=Eval vm_compute in Yle6+Ylel+2000.
Definition Ylep:N:=Eval vm_compute in Yleo+Ylem+2000.
Definition Yleq:N:=Eval vm_compute in Ylep+Ylen+2000.
Print Ylel.
Print Ylem.
Print Ylen.
Print Yleq.
Lemma Yler:FLOOKUP Yi(strlit "_node_rlp_fill")=Some([(strlit "node",One)],(FB,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Yles:FLOOKUP Yi(strlit "node_rlp")=Some([(strlit "node",One)],(Ylea,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma Ylet:FLOOKUP Yi(strlit "node_hash")=Some([(strlit "node",One)],(hash_code,One)).
Proof. vm_compute;reflexivity. Qed.
Section Root.
Context {F:Type}.
Local Abbreviation work:=(@QbT.Ybq F).
Local Abbreviation top:=QG.entry_call.
Definition Yleu(start:state 64 F):=YdPE start/\YbGL top start.
Lemma cells s p n:mapped s ->(match QdKK.cell_body QdYP.YMX p with Some _=>true|None=>false end)=true ->cell p<=n ->work s p n.
Proof.
intros M Q B;apply piece;[exact M|];unfold cell in B;destruct(QdKK.cell_body QdYP.YMX p);[apply N.leb_le;exact B|discriminate Q].
Qed.
Lemma Ylev(s u:state 64 F)p:leaves p=true ->evaluate(If Yleg p panLang.Skip,s)=(None,u) ->u=s.
Proof. intros L E;exact(proj1(passed _ _ _ _ L E)). Qed.
Theorem Ylew(start s:state 64 F)h node:Yleu start ->reached top start Ylea s ->mapped s ->Ya s(strlit "node")node ->typed_encoding_root s h node ->work s Ylea Yleo.
Proof.
intros(Setup&Sites)At M Nd Typed;rewrite Ylei in At|-*.
refine(Q9R.work_most s _(Yle6+Ylel+2000)_ _ _);[|vm_compute;discriminate].
refine(Q9R.work_most s _ _ _(QdYd.YOP s _ _ _ _(Yle6+Ylel+1500)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros c C;destruct(QdLN.loaded_word s(strlit "node")node 8 _ C Nd)as(cw& -> &Cell).
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ C eq_refl))as A1.
match goal with|-QbT.Ybq ?st _ _=>set(a:=st)in*end.
assert(Ma:mapped a)by exact M.
assert(Na:Ya a(strlit "node")node)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(Side:cell(If Yleg Ylec panLang.Skip)+cell(If Yleh Ylee panLang.Skip)+cell Yled=Ylel)by(vm_compute;reflexivity).
set(c1:=cell(If Yleg Ylec panLang.Skip))in Side;set(c2:=cell(If Yleh Ylee panLang.Skip))in Side;set(c3:=cell Yled)in Side.
refine(Q9R.work_most a _ _ _(QJe.flat_seq a _ _ c1(Yle6+c2+c3+1000)_ _)_);[apply cells;[exact Ma|vm_compute;reflexivity|apply N.le_refl]| |lia].
intros u1 E1;pose proof(Ylev a u1 Ylec eq_refl E1)as ->.
refine(Q9R.work_most a _ _ _(QJe.flat_seq a _ _ c2(Yle6+c3+800)_ _)_);[apply cells;[exact Ma|vm_compute;reflexivity|apply N.le_refl]| |lia].
intros u2 E2;pose proof(YIy _ _ _ _(proj1 Ma)E2)as ->.
assert(A2:reached top start Ylef a).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[exact A1|apply seq_right_run;exact E1]|apply seq_right_run;exact E2]|apply seq_left_run]. }
refine(Q9R.work_most a _ _ _(QJe.flat_seq a _ _(Yle6+100) (c3+100)_ _)_);[| |lia].
- refine(Q9R.work_most a _ _ _(QJe.flat_call a _ _ _ Yle6(or_intror eq_refl)_)_);[|vm_compute;discriminate].
intros b l r En;pose proof(reached_child _ _ _ _ _ _ A2(called_run _ _ _ _ _ _ _ En))as A3.
assert(Args:extra.OPT_MMAP(eval a)[Var Local(strlit "node")]=Some[ValWord node]).
{ unfold Ya in Na;cbn[extra.OPT_MMAP eval lookup_kvar];rewrite Na;reflexivity. }
destruct(entered a(strlit "_node_rlp_fill")_ b l r _ _ _ _(proj1 Ma)Yler Args En)as(-> & ->).
destruct(Setup _ A3)as(Mx&Ax&Lx).
refine(YleA top start _ Sites A3 _).
exists h,node;split;[exact Mx|split;[exact Ax|split;[reflexivity|split;[exact Typed|exact Lx]]]].
- intros u U;apply cells;[exact(YI _ _ _ _ U Ma)|vm_compute;reflexivity|lia].
Qed.
Theorem Ylex(start s:state 64 F)h node:Yleu start ->reached top start hash_code s ->mapped s ->Ya s(strlit "node")node ->typed_encoding_root s h node ->work s hash_code Ylep.
Proof.
intros Ready At M Nd Typed;rewrite hash_shape in At|-*.
refine(Q9R.work_most s _(Yleo+Ylem+2000)_ _ _);[|vm_compute;discriminate].
refine(Q9R.work_most s _ _ _(QdYd.YOP s _ _ _ _(Yleo+Ylem+1500)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros c C;destruct(QdLN.loaded_word s(strlit "node")node 24 _ C Nd)as(cw& -> &Cell).
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ C eq_refl))as A1.
match goal with|-QbT.Ybq ?st _ _=>set(a:=st)in*end.
assert(Ma:mapped a)by exact M.
assert(Na:Ya a(strlit "node")node)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(Side:cell(If Yleg(panLang.Return(Var Local(strlit "cached")))panLang.Skip)+cell hash_rest=Ylem)by(vm_compute;reflexivity).
set(c1:=cell(If Yleg(panLang.Return(Var Local(strlit "cached")))panLang.Skip))in Side;set(c3:=cell hash_rest)in Side.
refine(Q9R.work_most a _ _ _(QJe.flat_seq a _ _ c1(Yleo+c3+1000)_ _)_);[apply cells;[exact Ma|vm_compute;reflexivity|apply N.le_refl]| |lia].
intros u1 E1;pose proof(Ylev a u1(panLang.Return(Var Local(strlit "cached")))eq_refl E1)as ->.
pose proof(reached_child _ _ _ _ _ _ A1(seq_right_run _ _ _ _ E1))as A2.
refine(Q9R.work_most a _ _ _(QJe.flat_bind a _ _ _ _ _ Yleo(c3+100)_ _)_);[| |match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
- intros b l r En;pose proof(reached_child _ _ _ _ _ _ A2(bound_run _ _ _ _ _ _ _ _ _ En))as A3.
assert(Args:extra.OPT_MMAP(eval a)[Var Local(strlit "node")]=Some[ValWord node]).
{ unfold Ya in Na;cbn[extra.OPT_MMAP eval lookup_kvar];rewrite Na;reflexivity. }
destruct(entered a(strlit "node_rlp")_ b l r _ _ _ _(proj1 Ma)Yles Args En)as(-> & ->).
exact(Ylew start _ h node Ready A3 M eq_refl Typed).
- intros b l r v z En Run;apply cells;[exact(YI _ _ _ _ Run Ma)|vm_compute;reflexivity|lia].
Qed.
Theorem root_work(start s:state 64 F)h:Yleu start ->reached top start root_code s ->mapped s ->Ya s(strlit "m")h ->typed_root_handle s h ->work s root_code Yleq.
Proof.
intros Ready At M Hm Typed;rewrite root_shape in At|-*.
refine(Q9R.work_most s _(Ylep+Ylen+2000)_ _ _);[|vm_compute;discriminate].
refine(Q9R.work_most s _ _ _(QdYd.YOP s _ _ _ _(Ylep+Ylen+1500)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros c C;destruct(QdLN.loaded_word s(strlit "m")h 0 _ C Hm)as(node& -> &Cell).
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ C eq_refl))as A1.
change(memory s(h+n2w 0)%w=panSem.Word node)in Cell;rewrite(proj1 WORD_ADD_0)in Cell.
match goal with|-QbT.Ybq ?st _ _=>set(a:=st)in*end.
assert(Ma:mapped a)by exact M.
assert(Na:Ya a(strlit "root")node)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Side:cell(If(Cmp Equal(Var Local(strlit "root"))(panLang.Const(n2w 0)))Ylej panLang.Skip)+cell Ylek=Ylen)by(vm_compute;reflexivity).
set(c1:=cell(If(Cmp Equal(Var Local(strlit "root"))(panLang.Const(n2w 0)))Ylej panLang.Skip))in Side;set(c3:=cell Ylek)in Side.
refine(Q9R.work_most a _ _ _(QJe.flat_seq a _ _ c1(Ylep+c3+1000)_ _)_);[apply cells;[exact Ma|vm_compute;reflexivity|apply N.le_refl]| |lia].
intros u1 E1;destruct(passed a u1 _ Ylej eq_refl E1)as(-> &G).
assert(Nz:node<>n2w 0).
{ destruct(guard_reads _ _ G)as(x&X&Nx);cbn[eval lookup_kvar]in X;unfold Ya in Na;rewrite Na in X;injection X as<-;exact Nx. }
assert(T:typed_encoding_root a h node).
{ destruct Typed as(hp&rootnode&live&kinds&Pool&Data&Read&Child);rewrite Cell in Read;injection Read as<-.
destruct Child as[Z|In];[contradiction|];exists hp,live,kinds;exact(conj Pool(conj Data In)). }
pose proof(reached_child _ _ _ _ _ _ A1(seq_right_run _ _ _ _ E1))as A2.
refine(Q9R.work_most a _ _ _(QJe.flat_bind a _ _ _ _ _ Ylep(c3+100)_ _)_);[| |match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
- intros b l r En;pose proof(reached_child _ _ _ _ _ _ A2(bound_run _ _ _ _ _ _ _ _ _ En))as A3.
assert(Args:extra.OPT_MMAP(eval a)[Var Local(strlit "root")]=Some[ValWord node]).
{ unfold Ya in Na;cbn[extra.OPT_MMAP eval lookup_kvar];rewrite Na;reflexivity. }
destruct(entered a(strlit "node_hash")_ b l r _ _ _ _(proj1 Ma)Ylet Args En)as(-> & ->).
exact(Ylex start _ h node Ready A3 M eq_refl T).
- intros b l r v z En Run;apply cells;[exact(YI _ _ _ _ Run Ma)|vm_compute;reflexivity|lia].
Qed.
End Root.
End Qdsm.
Module Qdsn.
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
Import QN QT QU QQ QaQ QG QaT Qaq Qah Qaw Qlc QbY Qb6 Qcy QaF1 QiF Qay Qao Qab Quz QdZi QY QJ Qcl Qcn QxJ Qfy QDK QCY QahP Qafk.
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
Import QU QT Qa8 QbT Qao QQ QN Qbx QbM Qay.
Import extra.
Import SourceSemantics Parameters.
Import list.
Import QJ Quz Qsx QwD QdZi Qdr1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Import panLang.
Import QQ QT QJ Qao.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe QaZ Qa7 QgM.
Import Parameters.
Import ProtectedGlobal.
Import QJ QQ QY QG QAr.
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
Import QY QN QT QU QQ Qbe QaZ QaIw QJ.
Import Parameters.
Import QAr QJ QG Qaq Qe0.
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
Import QT QU QN Qbe QaZ QQ.
Import alist.
Import QJ QU QaZ QgM QQ Qao Qay QoR QbT QbM Qbx Qa8 QG Qcl Qcn Qfl QdKF QdKK QdKL QeC Qaw Qah QcR Qwh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Import panLang.
Import QQ QT QJ Qao.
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
Import QY QN QT QU Qbe QaZ QaIw.
Import QAr QQ.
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
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH QU QaZ.
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Import panLang.
Import QQ QT QJ Qao.
Import Ast.
Import lemmas.
Import alist.
Import extra.
Import option.
Import panSem panProps.
Import QN QT QY QU QaM QJ QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH QU QaZ.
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
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH QU QaZ.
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
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH QU QaZ.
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
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7.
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
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH QU QaZ.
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
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH QU QaZ.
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
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH QU QaZ.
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
Import Qao QN QT QU QQ Qa8 Qbx Qds QeC Qhc Qnt Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import QbT QaP QeQ QU Qay QbM Qao QT QN QQ Qds Qa8 QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1.
Import Qbx Qa8 QrN Q8A.
Import IRBackCapDecoderItems Qab Q7t.
Import QaQ Q23 QAr QAT.
Import alist finite_map.
Import QdYX QnR Qqj Qbe.
Import QbIt Qbe QAT Q23 QdYX QJe QQ Q9R QdYa Qat QdYb QbX.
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
Import Qao QN QT QU QQ Qa8 Qbx QbT Qay.
Import List Lia Bool.
Import QZH QdYd QdYc QJe Q9R QdYf.
Import QdrN QdrO.
Import QdrN QdrO QdrP.
Import QdrN QdrO QdrP QdrQ.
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
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH QU QaZ.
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
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH QU QaZ.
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
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7.
Import alignment.
Import QAr QdrN QdrO QdrP QdrQ QdrR.
Import QdrT.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaTk QG SiteTracker QJ Qaq QT QN QU Qaw Qah Qab Qe0.
Import Qcy Qb6 QQ QZH QdrU QdsP QdrN QdrP QdsQ.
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
Import QbT QaP QeQ QU Qay QbM Qao QT QN QQ Qds QrN QA0 QBr QdJJ Qjc QoT Q7t Qa8 Qbx QbY QJ Qhj Qcl Qcn Qfl Qwh QdZf QdPp QdKK Qaw Qcy Qb6 QcR QdZi QdZq QdZs QY QdsR QdsS QdsT Qdb0 Qafk QafK QwD QdaV Qdsh QdrU QdsP Qdsl QdrP QdsQ Qdsm.
Import ListNotations.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate.
  Theorem Yley:covered_starts(fun _ _ s0 k=>Y7y(set_clock k s0)).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5 YkLD)).
intros input ctxt s0 k(D&Funds&Output&Next&Steps&Writers&Arrays&Withdrawals&Layout).
unfold start_setup in D;set(start:=set_clock k s0)in*.
assert(Roots:YdYT start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n&Pot&_);exists n;exact Pot).
pose proof(Ydz2 input ctxt s0 k D Roots Next)as Records.
destruct(YhsN input ctxt s0 k D Output Layout Records)as(Sites&Zero).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
apply(YdWa input ctxt s0 k D Sites(Arrays Sites)).
exact(Withdrawals Sites).
Qed.
Theorem Ylez:covered_starts(fun _ _ s0 k=>Yleu(set_clock k s0)).
Proof.
refine(Ya8 _ _ _(Yab _ _(Yab _ _ Ye5 Ycn)Ykag)).
intros input ctxt s0 k((D&Facts)&Sites);split;[|exact Sites].
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Pairs&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Pairs))as(Un&P).
intros e At;destruct(YdPe _ e M B Un P At)as(Me&Ae&_&Le);exact(conj Me(conj Ae Le)).
Qed.
Local Opaque Yi source_work.
Definition Ylf0:=Yh guestFn_build_mpt_indexed.
Definition root_call:prog 64:=panLang.Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "m");Var Local(strlit "out")].
Definition Ylf1:prog 64:=match Ylf0 with DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Seq _(Seq _ p))))=>p|_=>panLang.Skip end.
Lemma Ya3t:Ylf0=DecCall(strlit "mark")One(strlit "heap_mark")[](DecCall(strlit "m")One(strlit "mpt_new")[panLang.Const(n2w 0);panLang.Const(n2w 0)] (Dec(strlit "i")One(panLang.Const(n2w 0))(Seq ridge(Seq root_call Ylf1)))).
Proof. vm_compute;reflexivity. Qed.
Definition mark_fee:N:=Eval vm_compute in call_price(strlit "heap_mark").
Definition Ylf2:N:=Eval vm_compute in call_price(strlit "mpt_new").
Lemma small_prices:YaI QdYP.YMX(strlit "heap_mark")=Some mark_fee/\YaI QdYP.YMX(strlit "mpt_new")=Some Ylf2.
Proof. vm_compute;split;reflexivity. Qed.
Definition Ylf3:N:=YA ridge.
Definition Ylf4:N:=(340+set_price)+Ylf3+(Ylf3+row_fee nibble_price)*(1+10485760).
Definition Ylf5:N:=Eval vm_compute in mark_fee+Ylf2+cell Ylf1.
Definition Ylf6:N:=Eval vm_compute in Ylf4+Yleq+Ylf5+2000.
Print Ylf6.
Print trie_price.
Lemma root_known:FLOOKUP Yi(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(root_code,One)).
Proof. vm_compute;reflexivity. Qed.
Section Builder.
Context {F:Type}.
Local Abbreviation work:=(@QbT.Ybq F).
Local Abbreviation top:=QG.entry_call.
Definition Ylf7(start:state 64 F):Prop:=forall en site caller args,reached top start Ylf0 en ->lreach Ylf0 en site caller ->YJ site(strlit "mpt_root")args ->exists mark,Ya caller(strlit "m")mark/\typed_root_handle caller mark.
Lemma shaped_bind(s:state 64 F)key sh f args q a b: (forall body ls rt,QJ.entry_call s f args body ls rt ->work(set_locals ls(dec_clock s))body a) -> (forall body ls rt v z,QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->shape_of v=sh ->shape_of v=rt ->work(set_var key v(set_locals(locals s)z))q b) ->work s(DecCall key sh f args q) (YA(DecCall key sh f args q)+(a+b)).
Proof.
intros P Q r t k E good W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;apply N.add_le_mono_l,N.le_0_l].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;apply N.add_le_mono_l,N.le_0_l].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(P _ _ _ En)as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Yaz YA body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Bd _ _ _ B Good J)as X.
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;try solve[injection W as<-;lazymatch goal with|-?m+(_+0)<=_=>change(m+(j+0)<=m+(a+b))end;lia].
destruct(andb _ _)eqn:Sh;[|injection W as<-;lazymatch goal with|-?m+(_+0)<=_=>change(m+(j+0)<=m+(a+b))end;lia].
apply andb_true_iff in Sh as(Sh1&Sh2);apply bool_decide_spec in Sh1;apply bool_decide_spec in Sh2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(Yaz YA q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;injection E as<- <-;pose proof(Q _ _ _ _ _ En B Sh1 Sh2 o2 y h Qe good Hw)as X2 end.
injection W as<-;lazymatch goal with|-?m+_<=_=>change(m+(j+h)<=m+(a+b))end;lia.
Qed.
Theorem builder_work(start en:state 64 F):Yleu start ->Ylf7 start ->YbZ top start ridge Ylf4 ->reached top start Ylf0 en ->mapped en ->work en Ylf0 Ylf6.
Proof.
intros Ready Handles Loop At M;destruct small_prices as(Pm&Pn);pose proof(lr0 Ylf0 en)as L0.
rewrite Ya3t in L0 at 2;rewrite Ya3t at 1.
refine(Q9R.work_most en _(Ylf4+Yleq+(mark_fee+Ylf2+cell Ylf1)+2000)_ _ _);[|vm_compute;discriminate].
refine(Q9R.work_most en _ _ _(shaped_bind en _ _ _ _ _ mark_fee(Ylf4+Yleq+(Ylf2+cell Ylf1)+1800)_ _)_);[| |match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
{ intros b l r En;exact(QdYf.body_at _(QdYP.YlAq F)en _ _ b l r _ M Pm En). }
intros b1 l1 r1 v1 z1 En1 Run1 Sa1 Sb1;pose proof(YI _ _ _ _ Run1 M)as M1.
pose proof(lrs _ _ _ _ _ _ L0(l_cont _ _ _ _ _ _ _ _ _ _ _ En1 Run1 Sa1 Sb1))as L1.
match goal with|-QbT.Ybq ?st _ _=>set(a:=st)in*end.
assert(Ma:mapped a)by exact M1.
refine(Q9R.work_most a _ _ _(shaped_bind a _ _ _ _ _ Ylf2(Ylf4+Yleq+cell Ylf1+1600)_ _)_);[| |match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
{ intros b l r En;exact(QdYf.body_at _(QdYP.YlAq F)a _ _ b l r _ Ma Pn En). }
intros b2 l2 r2 v2 z2 En2 Run2 Sa2 Sb2;pose proof(YI _ _ _ _ Run2 Ma)as M2.
pose proof(lrs _ _ _ _ _ _ L1(l_cont _ _ _ _ _ _ _ _ _ _ _ En2 Run2 Sa2 Sb2))as L2.
match goal with|-QbT.Ybq ?st _ _=>set(c:=st)in*end.
assert(Mc:mapped c)by exact M2.
refine(Q9R.work_most c _ _ _(QdYd.YOP c _ _ _ _(Ylf4+Yleq+cell Ylf1+1400)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros v V;cbn[eval]in V;injection V as<-.
pose proof(lrs _ _ _ _ _ _ L2(l_dec(strlit "i")One(panLang.Const(n2w 0)) (Seq ridge(Seq root_call Ylf1))c(ValWord(n2w 0))eq_refl eq_refl))as L3.
match goal with|-QbT.Ybq ?st _ _=>set(d:=st)in*end.
assert(Md:mapped d)by exact M2.
pose proof(lrs _ _ _ _ _ _ L3(l_seql _ _ _))as L4.
refine(Q9R.work_most d _ _ _(QJe.flat_seq d _ _ Ylf4(Yleq+cell Ylf1+1200)_ _)_);[| |lia].
{ intros r t k E Nt W;exact(Loop d r t k(reached_trans top start en Ylf0 At _ _(Y8 _ _ _ _ L4))Md E Nt W). }
intros u Eu;pose proof(YI _ _ _ _ Eu Md)as Mu.
pose proof(lrs _ _ _ _ _ _(lrs _ _ _ _ _ _ L3(l_seqr _ _ _ _ Eu))(l_seql _ _ _))as L5.
destruct(Handles en root_call u _ At L5(conj eq_refl eq_refl))as(mark&Hm&Typed).
refine(Q9R.work_most u _ _ _(QJe.flat_seq u _ _(Yleq+100) (cell Ylf1+100)_ _)_);[| |lia].
- refine(Q9R.work_most u _ _ _(QJe.flat_call u _ _ _ Yleq(or_intror eq_refl)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros b l r En;pose proof(reached_child _ _ _ _ _ _(reached_trans top start en Ylf0 At _ _(Y8 _ _ _ _ L5))(called_run _ _ _ _ _ _ _ En))as A5.
pose proof En as(vs&Args&_);cbn[extra.OPT_MMAP]in Args.
assert(Ev:eval u(Var Local(strlit "m"))=Some(ValWord mark))by exact Hm.
rewrite Ev in Args;destruct(eval u(Var Local(strlit "out")))as[o|]eqn:Out;[|discriminate Args].
assert(A2:extra.OPT_MMAP(eval u)[Var Local(strlit "m");Var Local(strlit "out")]=Some[ValWord mark;o])by(cbn[extra.OPT_MMAP];rewrite Ev,Out;reflexivity).
destruct(entered u(strlit "mpt_root")_ b l r _ _ _ _(proj1 Mu)root_known A2 En)as(-> & ->).
exact(root_work start _ mark Ready A5 Mu eq_refl Typed).
- intros y Y;apply cells;[exact(YI _ _ _ _ Y Mu)|vm_compute;reflexivity|lia].
Qed.
End Builder.
Theorem Ylf8:phase_ok PayloadTrie Ylf6.
Proof.
refine(Ya8 _ _ _(Yab _ _(Yab _ _(Yab _ _ Ye5(Yab _ _ Ycn live_inputs)) (Yab _ _ covered_setter_returns(Yab _ _ sharp_set sharp_root)))(Yab _ _ Ylez Yley))).
intros input ctxt s0 k(((D&Facts&Live)&Setter&U&R)&Ready&Entries).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(Un&P).
intros s r t w At Ms E Nt W.
refine(builder_work(set_clock k s0)s Ready _ _ At Ms r t w E Nt W).
- intros en site caller args A L C;exact(reached_builder_root_handle input ctxt s0 k en site caller args D Sites(initialized_execution_index_rows input ctxt s0 k D)Entries A L C).
- pose proof(YcAT _ _ _ _ U R)as Env.
refine(Qdr1.ridge_return_budget _ _(row_fee nibble_price) (340+set_price)_ _ _).
+exact(continuing_cost _ _ M B(priced_rows_via_setter _ _ _ _ _ D Setter)).
+intros st Here;split;[exact(YlDN _ _ 0 M B Un P(N.le_0_l _)Here)|exact(Live st Here)].
+exact(YMu _ _ _ _ Env YhA _(YSG _) (YcAW set_price root_price)).
Qed.
End Qdsn.
Module Qdso.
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
Import QbT QaP QeQ Qay QbM Qao QT QN QQ Qds QrN QA0 QBr QdJJ Qjc QoT Q7t Qa8 QJ Qhj Qcl Qcn Qfl Qwh QdZf QdPp QdKK QwD Qaw Qcy Qb6 QcR QdZn QdZi QdZs QY QdaV QdaY Qdqz Qdr2 Qdr4 Qdeo Qcg Qcz QdZg QbY Qdr5.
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
Import QN QT QQ QaQ QG QaT Qaw Qlc QbY Qb6 Qcy QaF1 QiF Qay Qao Qab Quz QdZg QdZi QY QJ Qcl Qcn Qafk.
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
Import QT Qa8 QbT Qao QQ QN QbM Qay.
Import extra.
Import SourceSemantics Parameters.
Import list.
Import QJ Quz Qsx QwD QdZi Qdr1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Import panLang.
Import QQ QT QJ Qao.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe QaZ Qa7 QgM.
Import Parameters.
Import ProtectedGlobal.
Import QJ QQ QY QG QAr.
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
Import QY QN QT QQ Qbe QaZ QaIw QJ.
Import Parameters.
Import QAr QJ QG Qe0.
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
Import QT QN Qbe QaZ QQ.
Import alist.
Import QJ QaZ QgM QQ Qao Qay QoR QbT QbM Qa8 QG Qcl Qcn Qfl QdKF QdKK QeC Qaw QcR Qwh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Import panLang.
Import QQ QT QJ Qao.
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
Import QY QN QT Qbe QaZ QaIw.
Import QAr QQ.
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
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH QaZ.
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Import panLang.
Import QQ QT QJ Qao.
Import Ast.
Import lemmas.
Import alist.
Import extra.
Import option.
Import panSem panProps.
Import QN QT QY QaM QJ QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH QaZ.
Import SourceSemantics.
Import QdYk.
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
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH QaZ.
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
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH QaZ.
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
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7.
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
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH QaZ.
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
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH QaZ.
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
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH QaZ.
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
Import Qao QN QT QQ Qa8 Qds QeC Qhc Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import QbT QaP QeQ Qay QbM Qao QT QN QQ Qds Qa8 QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1.
Import Qa8 QrN Q8A.
Import IRBackCapDecoderItems Qab Q7t.
Import QaQ Q23 QAr QAT.
Import alist finite_map.
Import QdYX QnR Qqj Qbe.
Import QbIt Qbe QAT Q23 QdYX QJe QQ Q9R QdYa Qat QdYb QbX.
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
Import Qao QN QT QQ Qa8 QbT Qay.
Import List Lia Bool.
Import QZH QdYd QdYc QJe Q9R QdYf.
Import QdrN QdrO.
Import QdrN QdrO QdrP.
Import QdrN QdrO QdrP QdrQ.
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
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH QaZ.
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
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH QaZ.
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
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7.
Import alignment.
Import QAr QdrN QdrO QdrP QdrQ QdrR.
Import QdrT.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QG SiteTracker QJ QT QN Qaw Qab Qe0.
Import Qcy Qb6 QQ QZH QdsP QdrN QdrP QdsQ.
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
Import QbT QaP QeQ Qay QbM Qao QT QN QQ Qds QrN QA0 QBr QdJJ Qjc QoT Q7t Qa8 QbY QJ Qhj Qcl Qcn Qfl Qwh QdZf QdPp QdKK Qaw Qcy Qb6 QcR QdZn QdZi QdZs QY QdsR QdsS QdsT Qdb0 Qafk QwD QdaV QdsP Qdsl QdrP QdsQ Qdsm.
Import Qdr4 Qdb0 QdsQ Qdsm Qdsn.
Import ListNotations.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Definition Ylf9:N:=Eval vm_compute in Yleq+Ylf5+2000.
Definition YlfA:N:=Eval vm_compute in row_fee nibble_price.
Print Ylf9.
Print YlfA.
Definition YlfB limit:=Qdr4.ridge_work limit set_price Ylf9 YlfA.
Definition YlfC {F}(start:state 64 F):=forall s,reached QG.entry_call start YHG s ->mapped s ->has_heap s ->YbZ YHG s(Yh guestFn_build_mpt_indexed) (YlfB((Qcz.room s+6)/8)).
Section Builder.
Context {F:Type}.
Local Abbreviation work:=(@QbT.Ybq F).
Local Abbreviation top:=QG.entry_call.
Theorem builder_at(start en:state 64 F)loop:Yleu start ->Ylf7 start ->(forall u,reached Ylf0 en ridge u ->mapped u ->work u ridge loop) ->reached top start Ylf0 en ->mapped en ->work en Ylf0(loop+Ylf9).
Proof.
intros Ready Handles Loop At M;destruct small_prices as(Pm&Pn);pose proof(lr0 Ylf0 en)as L0.
rewrite Ya3t in L0 at 2;rewrite Ya3t at 1.
refine(Q9R.work_most en _(loop+Yleq+(mark_fee+Ylf2+cell Ylf1)+2000)_ _ _);[|rewrite<-N.add_assoc,<-N.add_assoc;apply N.add_le_mono_l;vm_compute;discriminate].
refine(Q9R.work_most en _ _ _(shaped_bind en _ _ _ _ _ mark_fee(loop+Yleq+(Ylf2+cell Ylf1)+1800)_ _)_);[| |match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
{ intros b l r En;exact(QdYf.body_at _(QdYP.YlAq F)en _ _ b l r _ M Pm En). }
intros b1 l1 r1 v1 z1 En1 Run1 Sa1 Sb1;pose proof(YI _ _ _ _ Run1 M)as M1.
pose proof(lrs _ _ _ _ _ _ L0(l_cont _ _ _ _ _ _ _ _ _ _ _ En1 Run1 Sa1 Sb1))as L1.
match goal with|-QbT.Ybq ?st _ _=>set(a:=st)in*end.
assert(Ma:mapped a)by exact M1.
refine(Q9R.work_most a _ _ _(shaped_bind a _ _ _ _ _ Ylf2(loop+Yleq+cell Ylf1+1600)_ _)_);[| |match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
{ intros b l r En;exact(QdYf.body_at _(QdYP.YlAq F)a _ _ b l r _ Ma Pn En). }
intros b2 l2 r2 v2 z2 En2 Run2 Sa2 Sb2;pose proof(YI _ _ _ _ Run2 Ma)as M2.
pose proof(lrs _ _ _ _ _ _ L1(l_cont _ _ _ _ _ _ _ _ _ _ _ En2 Run2 Sa2 Sb2))as L2.
match goal with|-QbT.Ybq ?st _ _=>set(c:=st)in*end.
assert(Mc:mapped c)by exact M2.
refine(Q9R.work_most c _ _ _(QdYd.YOP c _ _ _ _(loop+Yleq+cell Ylf1+1400)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros v V;cbn[eval]in V;injection V as<-.
pose proof(lrs _ _ _ _ _ _ L2(l_dec(strlit "i")One(panLang.Const(n2w 0)) (Seq ridge(Seq root_call Ylf1))c(ValWord(n2w 0))eq_refl eq_refl))as L3.
match goal with|-QbT.Ybq ?st _ _=>set(d:=st)in*end.
assert(Md:mapped d)by exact M2.
pose proof(lrs _ _ _ _ _ _ L3(l_seql _ _ _))as L4.
refine(Q9R.work_most d _ _ _(QJe.flat_seq d _ _ loop(Yleq+cell Ylf1+1200)_ _)_);[| |lia].
{ intros r t k E Nt W;exact(Loop d(Y8 _ _ _ _ L4)Md r t k E Nt W). }
intros u Eu;pose proof(YI _ _ _ _ Eu Md)as Mu.
pose proof(lrs _ _ _ _ _ _(lrs _ _ _ _ _ _ L3(l_seqr _ _ _ _ Eu))(l_seql _ _ _))as L5.
destruct(Handles en root_call u _ At L5(conj eq_refl eq_refl))as(mark&Hm&Typed).
refine(Q9R.work_most u _ _ _(QJe.flat_seq u _ _(Yleq+100) (cell Ylf1+100)_ _)_);[| |lia].
- refine(Q9R.work_most u _ _ _(QJe.flat_call u _ _ _ Yleq(or_intror eq_refl)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros b l r En;pose proof(reached_child _ _ _ _ _ _(reached_trans top start en Ylf0 At _ _(Y8 _ _ _ _ L5))(called_run _ _ _ _ _ _ _ En))as A5.
pose proof En as(vs&Args&_);cbn[extra.OPT_MMAP]in Args.
assert(Ev:eval u(Var Local(strlit "m"))=Some(ValWord mark))by exact Hm.
rewrite Ev in Args;destruct(eval u(Var Local(strlit "out")))as[o|]eqn:Out;[|discriminate Args].
assert(A2:extra.OPT_MMAP(eval u)[Var Local(strlit "m");Var Local(strlit "out")]=Some[ValWord mark;o])by(cbn[extra.OPT_MMAP];rewrite Ev,Out;reflexivity).
destruct(entered u(strlit "mpt_root")_ b l r _ _ _ _(proj1 Mu)root_known A2 En)as(-> & ->).
exact(root_work start _ mark Ready A5 Mu eq_refl Typed).
- intros y Y;apply cells;[exact(YI _ _ _ _ Y Mu)|vm_compute;reflexivity|lia].
Qed.
End Builder.
Theorem YlfD:covered_starts(fun _ _ s0 k=>YlfC(set_clock k s0)).
Proof.
refine(Ya8 _ _ _(Yab _ _(Yab _ _(Yab _ _ Ye5(Yab _ _ Ycn live_inputs)) (Yab _ _ covered_setter_returns(Yab _ _ sharp_set sharp_root)))(Yab _ _ Ylez Yley))).
intros input ctxt s0 k(((D&Facts&Live)&Setter&U&R)&Ready&Entries)s At Map H.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(Un&P).
intros en r t w Here Me E Nt W.
pose proof(reached_trans _ _ _ _ At _ _ Here)as Full.
set(limit:=(Qcz.room s+6)/8).
refine(Q9R.work_most en _((340+set_price)+YA ridge+(YA ridge+YlfA)*(1+limit)+Ylf9)_ _ _ r t w E Nt W).
2:{ unfold YlfB,Qdr4.ridge_work;fold limit;change(YA ridge)with 4;lia. }
refine(builder_at(set_clock k s0)en _ Ready _ _ Full Me).
- intros e site caller args A L C;exact(reached_builder_root_handle input ctxt s0 k e site caller args D Sites(initialized_execution_index_rows input ctxt s0 k D)Entries A L C).
- intros u Ur Mu r1 t1 k1 E1 N1 W1.
pose proof(YcAT _ _ _ _ U R)as Env.
refine(Qdr3.ridge_return_budget YHG s YlfA(340+set_price)limit(set_clock k s0) (fun t=>tail_blocks s t Map H)_ _ _ u r1 t1 k1(reached_trans _ _ _ _ Here _ _ Ur)Mu E1 N1 W1).
+exact(continuing_cost _ _ M B(priced_rows_via_setter _ _ _ _ _ D Setter)).
+intros st Site;pose proof(reached_trans _ _ _ _ At _ _ Site)as Fu.
exact(conj(YlDN _ _ 0 M B Un P(N.le_0_l _)Fu)(conj(Live st Fu)Fu)).
+intros st r2 t2 j Site;exact(YMu _ _ _ _ Env YhA _(YSG _) (YcAW set_price root_price)st r2 t2 j(reached_trans _ _ _ _ At _ _ Site)).
Qed.
End Qdso.
Module Qdsp.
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
Import QaP QeQ Qay QbM Qao QT QN QQ Qds QrN QA0 QBr QdJJ Qjc QoT Q7t QbY Qq4 QJ Qhj Qfl QdPp QdKK QwD.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import QdPq QkT QG QaW QdSn QdSo.
  Import Qdo8 Qcg QbY Qb8 Qfl QaB.
Definition silent(_:exp 64)(_:prog 64):option N:=None.
Lemma silent_checks {F} root(start:state 64 F):forall p,reached_loops root start silent p.
Proof.
fix IH 1;intro p;destruct p;cbn[reached_loops];try exact I;try solve[split;apply IH|apply IH|intros n H;discriminate].
destruct o as[[dst[[tag[key h]]|]]|];try exact I;apply IH.
Qed.
Definition from_beacon(n:N)(p:prog 64):option N:=if Ylo "process_unchecked_system_transaction" p then Some n else None.
Example one_cut n:marked_regions(from_beacon n)Yjs=[(YaM,n)].
Proof. reflexivity. Qed.
Definition pre_quote n:=region_quote(from_beacon n)silent block_known Yjs.
Theorem priced_head(start:state 64 HostMemory.HostMemory)n k:YbZ QG.entry_call start YaM n ->region_quote(from_beacon n)silent block_known Yjs=Some k ->YbZ QG.entry_call start Yjs k.
Proof.
intros R Q;refine(Y2d(from_beacon n)silent block_known(reached QG.entry_call start)(fun _=>true)_ _ Yjs k _ _ Q).
- intros p s q u _ _ T Step;exact(reached_child _ _ _ _ _ _ T Step).
- intros f ps p sh z D H;apply(Ydr QG.entry_call start);exact(block_known_sound _ _ _ _ _ _ D H).
- apply YS4;rewrite one_cut;intros q m[E|[]];injection E as<- <-;exact R.
- apply loops_checks,silent_checks.
Qed.
Import QY.
Definition new_bloom_price:N:=YA YwW+180000000000000000000.
Definition cheaper_marks(p:prog 64):option N:=if YDL p then Some new_bloom_price else None.
Theorem priced_local(base:state 64 HostMemory.HostMemory)root(start:state 64 HostMemory.HostMemory)cost:reached QG.entry_call base root start ->mapped base ->YbZ root start YwW new_bloom_price ->Yanx root start cost ->forall p n,region_quote cheaper_marks silent(known_env cost)p=Some n ->YbZ root start p n.
Proof.
intros Origin M Bloom Calls p0 n0 Quote.
refine(Y2d cheaper_marks silent(known_env cost)(reached root start)(fun _=>true)_ _ p0 n0 _ _ Quote).
- intros p s q u _ _ R Step;exact(reached_child _ _ _ _ _ _ R Step).
- intros f ps p sh n D;unfold known_env;destruct(existsb(fun k=>bool_decide(f=k))Yanm)eqn:H.
+intros[= <-];apply existsb_exists in H as(k&Mem&Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+intro Q;apply(Ydr root start);exact(block_known_sound _ _ _ _ _ _ D Q).
- apply marked_regions_hold;intros q n Q s r t k At Ms E Ok W;unfold cheaper_marks in Q;destruct(YDL q)eqn:Mk;[injection Q as<-|discriminate Q].
pose proof(reached_trans _ _ _ _ _ _ Origin At)as Site.
pose proof(Yc7 YDL _ _ _ _(proj1 M)Site Mk)as In;change(List.In q(Ye1 YDL QG.entry_call))in In;rewrite Yl2H in In;destruct In as[<-|[]].
exact(Bloom s r t k At Ms E Ok W).
- apply loops_checks,silent_checks.
Qed.
End Qdsp.
Module Qdsq.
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
Import QaP QeQ Qay QbM Qao QT QN QQ Qds QrN QA0 QBr QdJJ Qjc QoT Q7t QbY Qq4 QJ Qhj Qfl QdPp QdKK QwD.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import QdPq QkT QG QaW QdSn QdSo.
  Import Qdo8 Qcg QbY Qb8 Qfl QaB.
Definition silent(_:exp 64)(_:prog 64):option N:=None.
Lemma silent_checks {F} root(start:state 64 F):forall p,reached_loops root start silent p.
Proof.
fix IH 1;intro p;destruct p;cbn[reached_loops];try exact I;try solve[split;apply IH|apply IH|intros n H;discriminate].
destruct o as[[dst[[tag[key h]]|]]|];try exact I;apply IH.
Qed.
Definition from_beacon(n:N)(p:prog 64):option N:=if Ylo "process_unchecked_system_transaction" p then Some n else None.
Example one_cut n:marked_regions(from_beacon n)Yjs=[(YaM,n)].
Proof. reflexivity. Qed.
Definition pre_quote n:=region_quote(from_beacon n)silent block_known Yjs.
Theorem priced_head(start:state 64 HostMemory.HostMemory)n k:YbZ QG.entry_call start YaM n ->region_quote(from_beacon n)silent block_known Yjs=Some k ->YbZ QG.entry_call start Yjs k.
Proof.
intros R Q;refine(Y2d(from_beacon n)silent block_known(reached QG.entry_call start)(fun _=>true)_ _ Yjs k _ _ Q).
- intros p s q u _ _ T Step;exact(reached_child _ _ _ _ _ _ T Step).
- intros f ps p sh z D H;apply(Ydr QG.entry_call start);exact(block_known_sound _ _ _ _ _ _ D H).
- apply YS4;rewrite one_cut;intros q m[E|[]];injection E as<- <-;exact R.
- apply loops_checks,silent_checks.
Qed.
Import QY.
Definition new_bloom_price:N:=YA YwW+2150000000000000000000.
Definition cheaper_marks(p:prog 64):option N:=if YDL p then Some new_bloom_price else None.
Theorem priced_local(base:state 64 HostMemory.HostMemory)root(start:state 64 HostMemory.HostMemory)cost:reached QG.entry_call base root start ->mapped base ->YbZ root start YwW new_bloom_price ->Yanx root start cost ->forall p n,region_quote cheaper_marks silent(known_env cost)p=Some n ->YbZ root start p n.
Proof.
intros Origin M Bloom Calls p0 n0 Quote.
refine(Y2d cheaper_marks silent(known_env cost)(reached root start)(fun _=>true)_ _ p0 n0 _ _ Quote).
- intros p s q u _ _ R Step;exact(reached_child _ _ _ _ _ _ R Step).
- intros f ps p sh n D;unfold known_env;destruct(existsb(fun k=>bool_decide(f=k))Yanm)eqn:H.
+intros[= <-];apply existsb_exists in H as(k&Mem&Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+intro Q;apply(Ydr root start);exact(block_known_sound _ _ _ _ _ _ D Q).
- apply marked_regions_hold;intros q n Q s r t k At Ms E Ok W;unfold cheaper_marks in Q;destruct(YDL q)eqn:Mk;[injection Q as<-|discriminate Q].
pose proof(reached_trans _ _ _ _ _ _ Origin At)as Site.
pose proof(Yc7 YDL _ _ _ _(proj1 M)Site Mk)as In;change(List.In q(Ye1 YDL QG.entry_call))in In;rewrite Yl2H in In;destruct In as[<-|[]].
exact(Bloom s r t k At Ms E Ok W).
- apply loops_checks,silent_checks.
Qed.
End Qdsq.
Module Qdsr.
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
Import QN QT QU Qbe Qda QbC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QoT QaY QaZ QaSQ QdA6.
Definition YlfE {F}(s:state 64 F):=exists i,Ya s(strlit "i")i/\ forall n,Ya s(strlit "len")n ->w2n i<=w2n n.
Lemma YlfF {F}(s:state 64 F)i n:Ya s(strlit "i")i ->Ya s(strlit "len")n ->eval s Ycdj=Some(ValWord(if w2n n<? w2n(i+n2w 64)%w then n2w 0 else n2w 1)).
Proof.
intros I N;unfold Ycdj;cbn[eval loc];rewrite(Ybj _ _ _ _ I),N.
cbn[asm.word_cmp ValWord];rewrite word_lo_w2n;destruct(_<? _);reflexivity.
Qed.
Lemma YlfG {F}(s t:state 64 F):Ya s(strlit "i")(n2w 0) ->evaluate(Ycdk,s)=(None,t) ->exists i,Ya t(strlit "i")i/\ forall n,Ya t(strlit "len")n ->w2n i<=w2n n<w2n i+64.
Proof.
intros Z Run.
assert(V:YlfE s)by(exists(n2w 0);split;[exact Z|intros;apply N.le_0_l]).
assert(Step:forall(x y:state 64 F)w,YlfE x ->eval x Ycdj=Some(ValWord w) ->w<>n2w 0 ->evaluate(YZt,dec_clock x)=(None,y) ->YlfE y).
{ intros x y w(i&I&Le)G NZ Row.
destruct(Ya5 _ _ _ _ Row)as(v&Call&Inc).
pose proof(Yil _ _ _ _ Call)as L.
assert(Iv:Ya v(strlit "i")i)by(unfold Ya;rewrite L;exact I).
destruct(Yc5 _ _ _ _ Inc)as(z&Add& ->).
rewrite(Ybj _ _ _ _ Iv)in Add;injection Add as<-.
exists(i+n2w 64)%w;split;[reflexivity|]. intros n N.
unfold Ya in N;cbn[set_var set_locals locals]in N;rewrite FLOOKUP_UPDATE,L in N.
change(Ya x(strlit "len")n)in N.
rewrite(YlfF _ _ _ I N)in G.
destruct(N.ltb_spec(w2n n)(w2n(i+n2w 64)%w));[injection G as<-;contradiction|lia].
}
destruct(QdA6.while_exit YlfE Ycdj YZt eq_refl(fun x H=>H)Step s t V Run)as((i&I&Le)&G).
- exists i;split;[exact I|]. intros n N;split;[auto|].
rewrite(YlfF _ _ _ I N)in G.
destruct(N.ltb_spec(w2n n)(w2n(i+n2w 64)%w));[|discriminate G].
rewrite<-(n2w_w2n i),word_add_n2w,w2n_n2w in H.
eapply N.lt_le_trans;[exact H|apply N.mod_le;discriminate].
Qed.
End Qdsr.
Module Qdss.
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
Import Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl Qj2 Qyl QaP QbM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qys QzH Qwb QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QyO QzQ Qzt Qzw.
Import Qwc QeC FrameIterationWork.
Import QAt.
Import Qhf Qds QBB Qfo Qcg.
Import words.
Import QBL QpU Q7h.
  Import QdaG QmP QmY QaM Qa6X Qwb QdZp Qv8 QeC Qfo QdaJ.
Import Qn0 Qhc.
Definition YlfH:state2:=List.fold_left(take[]) [Row 300 "memcpy" [top;top;(0,256)];Row 300 "memzero" [top;(0,256)]] (sharp_table|+ (strlit "sha256_finish",417),[]).
Definition YlfI:=match YaOS with Dec _ _ _ p=>p|_=>panLang.Skip end.
Definition YlfJ:renv:=[(strlit "rem",(0,63))].
Definition YlfK:=QdaJ.all_price trial_text YlfH 100 YlfI YlfJ.
Lemma YlfL F:good F YlfH.
Proof.
unfold YlfH;apply(plan_good F[] (List.Forall_nil _));split;[|constructor].
apply YsB;[exact(YkZx F)|].
intros ps p sh D;exact(QdZp.sha_env_sound F _ _ _ _ _ D eq_refl).
Qed.
Definition YlfM:N:=31726.
Theorem YlfN {F}(s:state 64 F):mapped s ->knows s YlfJ ->forall r t k,evaluate(YlfI,s)=(r,t) ->r<>Some TimeOut ->source_work YA YlfI s=Some k ->k<=YlfM.
Proof.
intros M K r t k E Nt W.
assert(Q:match YlfK with Some o=>rc o=?YlfM|None=>false end=true)by(vm_compute;reflexivity).
unfold YlfK,all_price in Q;cbn[fst snd]in Q.
destruct(cost _ _ _ _ _)as[o|]eqn:H;[|discriminate Q].
apply N.eqb_eq in Q;rewrite<-Q.
exact(proj1(cost_sound _ _ _ _ s _ o(known_ok F _ _(proj1(YlfL F)) (proj2(YlfL F))) (QdaJ.all_loops_ok F trial_text 100 _ _(trial_text_ok F) (proj1(YlfL F)) (proj2(YlfL F)))M K H r t k E Nt W)).
Qed.
End Qdss.
Module Qdst.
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
Import QT QN QU QQ QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qbn Qao Qay Qa8 QSF Qjc QbT Qlw QbM Qn0 Qdsr Qdss Qds QeC QdJP QdZp QaSQ.
Local Opaque evaluate Yi source_work.
Definition YlfO:exp 64:=Op asm.Sub[Var Local(strlit "len");Var Local(strlit "i")].
Lemma YlfP {F}(s t:state 64 F)v:Ya s(strlit "i")(n2w 0) ->evaluate(Ycdk,s)=(None,t) ->eval t YlfO=Some v ->knows(set_var(strlit "rem")v t)YlfJ.
Proof.
intros Z Run E.
destruct(YlfG _ _ Z Run)as(i&I&Q).
unfold YlfO in E;cbn[eval extra.OPT_MMAP]in E;rewrite I in E.
destruct(FLOOKUP(locals t)(strlit "len"))as[[[n]| |]|]eqn:N;try discriminate E.
specialize(Q n N);injection E as<-.
intros x a u A U;cbn[YlfJ rassoc]in A.
destruct(Yc8 x(strlit "rem"))as[->|];[|discriminate A].
injection A as<-;cbn[set_var set_locals locals]in U;rewrite FLOOKUP_UPDATE in U.
change(Some(ValWord(n-i)%w)=Some u)in U;injection U as<-.
change(0<=w2n(n-i)%w<=63);rewrite YkSB by lia;lia.
Qed.
Definition YlfQ:=YaOU 52 sha_loop_work(4+YlfM).
Theorem YlfR F:@Yb1 F YA Y8R YlfQ.
Proof.
intros s r t k M E G W.
revert r t k E G W.
change(QbT.Ybq s(Seq YaOR(Dec(strlit "i")One(panLang.Const(n2w 0)) (Seq Ycdk YaOS))) (YaOU 52 sha_loop_work(4+YlfM))).
refine(Yr1 s _ _ 52 _(fun r t k=>YdY _ YaOI YaOR 52(f_equal fst checked_sha_sides)s r t k M)_).
intros u Run;pose proof(YI _ _ _ _ Run M)as Mu.
intros r t k E ok W;refine(Ypt _ _ _ _ _ _ _ _ _ _ E ok W).
intros v[= <-]vt vr vk;revert vr vt vk;set(entry:=set_var(strlit "i") (ValWord(n2w 0))u).
refine(Yr1 entry Ycdk YaOS sha_loop_work(4+YlfM) (fun r t k=>sha_loop_fine F entry r t k Mu)_).
intros z Loop;pose proof(YI _ _ _ _ Loop Mu)as Mz.
change(QbT.Ybq z(Dec(strlit "rem")One YlfO YlfI) (4+YlfM)).
intros r' t' k' E' G' W';refine(Ypt _ _ _ _ _ _ _ _ _ _ E' G' W').
intros x X tx rx j;exact(YlfN(set_var(strlit "rem")x z)Mz(YlfP entry z x eq_refl Loop X)rx tx j).
Qed.
End Qdst.
Module Qdsu.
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
Import QaP QeQ Qay QbM Qao QT QN Qbn Qds Qg3 QrN QA0 QBr QdJJ Qjc QoT Q7t.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdJL.
  Import QdZp Qdst.
Definition sha_price:N:=Eval vm_compute in YlfQ.
Definition requests_table:specs:=[(strlit "heap_mark",Ye4 2);(strlit "heap_release",Ye4 5);(strlit "alloc",Ye4 84);(strlit "sha256",Ye4 sha_price)].
Lemma requests_table_ok F:@specs_ok F requests_table.
Proof.
apply specs_cons;[apply(fixed_spec F _ _ _ _ _ mark_decl);vm_compute;reflexivity|].
apply specs_cons;[apply(fixed_spec F _ _ _ _ _ YkQN);vm_compute;reflexivity|].
apply specs_cons;[apply(fixed_spec F _ _ _ _ _ alloc_decl);vm_compute;reflexivity|].
apply specs_cons;[exact(Yt8 F _ _ _ _ _ sha_decl(YlfR F))|apply specs_nil].
Qed.
Local Opaque sha_price.
Definition slice_step:N:=sha_price+100.
Definition requests_hash_price:N:=slice_step*1944059872+sha_price+1000.
Definition slice_state a n(o:panSem.v 64)c m a0(l:env) (_:world) (k:N):Prop:=exists i,inside a(16*i) /\ l=[(strlit "i",ValWord(n2w i));(strlit "cat",ValWord c);(strlit "mark",ValWord m);(strlit "arr",ValWord a);(strlit "n",n);(strlit "out",o)] /\k<=a0+slice_step*i.
Lemma next_slice p i:inside p(16*i) ->ordinaryDomain(p+n2w i*n2w 16)%w ->ordinaryDomain(p+(n2w i*n2w 16+n2w 8))%w ->inside p(16*(i+1)).
Proof.
intros In A B;rewrite word_mul_n2w in*;pose proof(Y3t _ _ In)as Top;unfold YgD in Top.
assert(V:w2n(n2w(i*16):word 64)=16*i)by(rewrite small_word;unfold wrap;lia).
destruct(YhwJ p(n2w(i*16))8 16 ltac:(rewrite V;exact In)eq_refl eq_refl A B)as[Next _].
rewrite V in Next;replace(16*(i+1))with(16*i+16)by lia;exact Next.
Qed.
Theorem requests_hash_work F:@Yb1 F YA(Yh guestFn_compute_requests_hash)requests_hash_price.
Proof.
refine(Ypa F requests_table 30 _[strlit "arr";strlit "n";strlit "out"]_(requests_table_ok F)_).
intros vs w L;destruct vs as[|arr[|n[|o[|? ?]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=requests_hash_price);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=requests_hash_price).
assert(Hx:forall k,k<=requests_hash_price ->kx k)by(intros k H;exact H).
assert(Hr:forall v w' k,k<=requests_hash_price ->True ->kr v w' k)by(intros ? ? k H _;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=requests_hash_price)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
unfold guestFn_compute_requests_hash,requests_table;open_step;gwalk;try(apply Hx;unfold after,requests_hash_price in*;lia).
destruct arr as[[arr]|?|? ?].
all:match goal with| |- goes _ _(While _ _) [_;(_,panSem.Val(Word ?c));(_,panSem.Val(Word ?m));(_,panSem.Val(Word ?z));(_,?y);_]_ ?b _ _ _ _=>apply(Ye2(slice_state z y o c m b)) | |- goes _ _(While _ _) [_;(_,?c);(_,?m);(_,?z);(_,?y);_]_ ?b _ _ _ _=>apply(Ye2(fun l' _ a'=>(exists i:word 64,l'=[(strlit "i",panSem.Val(Word i));(strlit "cat",c);(strlit "mark",m);(strlit "arr",z);(strlit "n",y);(strlit "out",o)]) /\a'=b))end.
{ exists 0;split;[left;reflexivity|split;[reflexivity|lia]]. }
{ intros l u a(i&In& -> &Pay);pose proof(Y3t _ _ In)as Top;unfold YgD in Top.
assert(Rest:a+slice_step<=requests_hash_price-900)by(unfold requests_hash_price,slice_step in*;unfold after in*;nia).
reduce;split;[apply Hx;unfold after,slice_step in*;lia|split;intro G].
- gwalk;try(apply Hx;unfold after,slice_step in*;lia).
match goal with A:ordinaryDomain(arr+n2w i*n2w 16)%w,B:ordinaryDomain(arr+(n2w i*n2w 16+n2w 8))%w|- _=>pose proof(next_slice arr i In A B)as In' end.
exists(i+1);split;[exact In'|split;[rewrite word_add_n2w;reflexivity|unfold after,slice_step in*;lia]].
- gwalk;first[apply Hx|apply Hr;[|exact I]];unfold after,slice_step in*;lia. }
all:try(split;[eexists;reflexivity|reflexivity]).
all:intros zz uz az[[iz ->] ->];reduce;split;[apply Hx;unfold after,requests_hash_price in*;lia|split;intro G];gwalk;first[apply Hx|apply Hr;[|exact I]];unfold after,requests_hash_price in*;lia.
Qed.
Eval vm_compute in(QdZp.requests_hash_price,requests_hash_price).
End Qdsu.
Module Qdsv.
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
Import QaP QeQ Qay QbM QT QN QQ Qds QrN QA0 QBr QdJJ Qjc QoT Q7t Qa8 QdJL QbY Qq4 QJ QrR Qhj Qfl QdJM QdPp QdKK QwD.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import QdPq QkT QG QaW QdSn QdSo.
  Import Qdo8 Qcg QbY Qfl.
Import QY Qdsq.
Definition block_known(f:mlstring):=if bool_decide(f=strlit "compute_requests_hash")then Some Qdsu.requests_hash_price else QdPq.block_known f.
Lemma block_known_sound F:@Ydq F block_known.
Proof.
intros f args p sh n D Q;unfold block_known in Q;destruct(bool_decide _)eqn:B;[|exact(QdPq.block_known_sound F _ _ _ _ _ D Q)].
apply bool_decide_spec in B;subst f;injection Q as<-;rewrite QdJM.requests_decl in D;injection D as _<- _;exact(Qdsu.requests_hash_work F).
Qed.
Definition known_symbol f:=if existsb(fun k=>bool_decide(f=k))Yanm then Some(0,[f])else option_map Y4y(block_known f).
Definition known_env(cost:mlstring->N)f:=if existsb(fun k=>bool_decide(f=k))Yanm then Some(cost f)else block_known f.
Theorem priced_local(base:state 64 HostMemory.HostMemory)root(start:state 64 HostMemory.HostMemory)cost:reached QG.entry_call base root start ->mapped base ->YbZ root start YwW new_bloom_price ->Yanx root start cost ->forall p n,region_quote cheaper_marks silent(known_env cost)p=Some n ->YbZ root start p n.
Proof.
intros Origin M Bloom Calls p0 n0 Quote.
refine(Y2d cheaper_marks silent(known_env cost)(reached root start)(fun _=>true)_ _ p0 n0 _ _ Quote).
- intros p s q u _ _ R Step;exact(reached_child _ _ _ _ _ _ R Step).
- intros f ps p sh n D;unfold known_env;destruct(existsb(fun k=>bool_decide(f=k))Yanm)eqn:H.
+intros[= <-];apply existsb_exists in H as(k&Mem&Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+intro Q;apply(Ydr root start);exact(block_known_sound _ _ _ _ _ _ D Q).
- apply marked_regions_hold;intros q n Q s r t k At Ms E Ok W;unfold cheaper_marks in Q;destruct(YDL q)eqn:Mk;[injection Q as<-|discriminate Q].
pose proof(reached_trans _ _ _ _ _ _ Origin At)as Site.
pose proof(Yc7 YDL _ _ _ _(proj1 M)Site Mk)as In;change(List.In q(Ye1 YDL QG.entry_call))in In;rewrite Yl2H in In;destruct In as[<-|[]].
exact(Bloom s r t k At Ms E Ok W).
- apply loops_checks,silent_checks.
Qed.
End Qdsv.
Module Qdsw.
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
Import QaP QeQ Qay QbM QT QN QQ Qds QrN QA0 QBr QdJJ Qjc QoT Q7t QbY Qq4 QJ Qhj Qfl QdPp QdKK QwD.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import QdPq QkT QG QaW QdSn QdSo Qdo7.
  Import Qdo8 Qcg QbY Qb8 Qfl QaB.
Definition silent(_:exp 64)(_:prog 64):option N:=None.
Lemma silent_checks {F} root(start:state 64 F):forall p,reached_loops root start silent p.
Proof.
fix IH 1;intro p;destruct p;cbn[reached_loops];try exact I;try solve[split;apply IH|apply IH|intros n H;discriminate].
destruct o as[[dst[[tag[key h]]|]]|];try exact I;apply IH.
Qed.
Definition from_beacon(n:N)(p:prog 64):option N:=if Ylo "process_unchecked_system_transaction" p then Some n else None.
Example one_cut n:marked_regions(from_beacon n)Yjs=[(YaM,n)].
Proof. reflexivity. Qed.
Definition pre_quote n:=region_quote(from_beacon n)silent block_known Yjs.
Theorem priced_head(start:state 64 HostMemory.HostMemory)n k:YbZ QG.entry_call start YaM n ->region_quote(from_beacon n)silent block_known Yjs=Some k ->YbZ QG.entry_call start Yjs k.
Proof.
intros R Q;refine(Y2d(from_beacon n)silent block_known(reached QG.entry_call start)(fun _=>true)_ _ Yjs k _ _ Q).
- intros p s q u _ _ T Step;exact(reached_child _ _ _ _ _ _ T Step).
- intros f ps p sh z D H;apply(Ydr QG.entry_call start);exact(block_known_sound _ _ _ _ _ _ D H).
- apply YS4;rewrite one_cut;intros q m[E|[]];injection E as<- <-;exact R.
- apply loops_checks,silent_checks.
Qed.
Import QY.
Theorem priced_local(base:state 64 HostMemory.HostMemory)root(start:state 64 HostMemory.HostMemory)cost:reached QG.entry_call base root start ->mapped base ->YbZ root start YwW bloom_call_price ->Yanx root start cost ->forall p n,region_quote bloom_marks silent(known_env cost)p=Some n ->YbZ root start p n.
Proof.
intros Origin M Bloom Calls p0 n0 Quote.
refine(Y2d bloom_marks silent(known_env cost)(reached root start)(fun _=>true)_ _ p0 n0 _ _ Quote).
- intros p s q u _ _ R Step;exact(reached_child _ _ _ _ _ _ R Step).
- intros f ps p sh n D;unfold known_env;destruct(existsb(fun k=>bool_decide(f=k))Yanm)eqn:H.
+intros[= <-];apply existsb_exists in H as(k&Mem&Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+intro Q;apply(Ydr root start);exact(block_known_sound _ _ _ _ _ _ D Q).
- apply marked_regions_hold;intros q n Q s r t k At Ms E Ok W;unfold bloom_marks in Q;destruct(YDL q)eqn:Mk;[injection Q as<-|discriminate Q].
pose proof(reached_trans _ _ _ _ _ _ Origin At)as Site.
pose proof(Yc7 YDL _ _ _ _(proj1 M)Site Mk)as In;change(List.In q(Ye1 YDL QG.entry_call))in In;rewrite Yl2H in In;destruct In as[<-|[]].
exact(Bloom s r t k At Ms E Ok W).
- apply loops_checks,silent_checks.
Qed.
End Qdsw.
Module Qdsx.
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
Import QaP QeQ Qay QbM QT QN QQ Qds QrN QA0 QBr QdJJ Qjc QoT Q7t QbY Qq4 QJ Qhj Qfl QdPp QdKK QwD.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import QG QdSn QdSo Qdo7.
  Import Qdeo QY Qcg Qcz Qdso.
Definition YlfS:=strlit "build_mpt_indexed".
Definition YlfT(c:mlstring->N)(n m:N) (x:mlstring):N:=if bool_decide(x=YlfS)then n else if bool_decide(x=strlit "compute_state_root")then m else c x.
Section EndPrice.
Variable start:state 64 HostMemory.HostMemory.
Variable c:mlstring->N.
Let root:=QG.entry_call.
Hypothesis M:mapped start.
Hypothesis Bloom:YbZ root start YwW bloom_call_price.
Hypothesis Calls:Yanx root start c.
Hypothesis Tails:Qdso.YlfC start.
Hypothesis Z:forall s,reached root start YHG s->mapped s->has_heap s->YbZ YHG s(Yh guestFn_compute_state_root)(Qdma.YlXB s).
Lemma YlfU s:reached root start YHG s ->forall p n,YbZ root start p n ->YbZ YHG s p n.
Proof. intros At p n B u r t k Site;exact(B u r t k(reached_trans _ _ _ _ _ _ At Site)). Qed.
Definition YaIa(s:state 64 HostMemory.HostMemory):=YlfT c(YlfB((room s+6)/8)) (Qdma.YlXB s).
Lemma local_calls s:reached root start YHG s ->mapped s ->has_heap s ->Yanx YHG s(YaIa s).
Proof.
intros Site Map Heap f ps p sh In Decl;unfold YaIa,YlfT.
destruct(bool_decide(f=YlfS))eqn:H.
- apply bool_decide_spec in H;subst f.
assert(D:FLOOKUP Yi YlfS=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
rewrite D in Decl;injection Decl as _<- _.
exact(Tails s Site Map Heap).
- destruct(bool_decide(f=strlit "compute_state_root"))eqn:J.
+apply bool_decide_spec in J;subst f.
assert(D:FLOOKUP Yi(strlit "compute_state_root")=Some([(strlit "out",One)],(Yh guestFn_compute_state_root,One)))by(vm_compute;reflexivity).
rewrite D in Decl;injection Decl as _<- _;exact(Z s Site Map Heap).
+exact(YlfU s Site _ _(Calls f ps p sh In Decl)).
Qed.
End EndPrice.
End Qdsx.
Module Qdsy.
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
Import QN QT QU QQ QaQ QJ QaT Qlc QbY QaF1 QiF Qbn Qao Qab Qlv.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import Quz QdZg QdZi Qbn QJ QcQ QU Qdo.
Definition YlfV {F}(s:state 64 F)limit:=forall n,Ya s(strlit "n")n ->w2n n<=limit.
Theorem YlfW {F} root(start:state 64 F)limit b:(forall s,reached root start ridge s->YlfV s limit)->YbZ root start YhA b ->let g:=fst YanJ in let c:=YA(While g YhA)in YbZ root start(While g YhA) (c+(c+b)*(1+limit)).
Proof.
intros Limit Price g c s r t h Reached M E good W.
set(rank:=fun st:state 64 F=>1+(limit-Ya0G st(strlit "i"))).
assert(Bound:h<=c+(c+b)*rank s).
{ eapply(Yos YA g YhA(fun st k=>mapped st/\ reached root start(While g YhA)st/\ k=rank st)b); [|exact(conj M(conj Reached eq_refl))|exact E|exact good|exact W].
intros st k v res u[Map[At ->]]G nz clk B nt.
assert(Row:reached root start YhA(dec_clock st))by(eapply reached_child;[exact At|eapply while_body_run;eassumption||lia]).
split;[intros j;exact(Price(dec_clock st)res u j Row Map B nt)|].
destruct res as[exit|];[destruct exit|];try solve[unfold rank;lia].
- exfalso;exact(YD6 YhA eq_refl _ _ B).
- exists(rank u);split;[|split;[exact(YI _ _ _ _ B Map)|split;[|reflexivity]]].
2:{ eapply reached_child;[exact At|eapply while_next_run with(w:=v) (r:=None);[exact G|exact nz|lia|exact B|left;reflexivity]]. }
change(eval st(Cmp Lower(Var Local(strlit "i")) (Var Local(strlit "n")))=Some(ValWord v))in G.
destruct(lower_true _ _ _ _ G nz)as(i&n&I&Nn&Less).
pose proof(Limit st At n Nn)as Hi.
pose proof(YhI(strlit "i")YhA 1 eq_refl(dec_clock st)i I)as Next.
rewrite B in Next.
unfold rank;rewrite(Ya0I _ _ _ I),(Ya0I _ _ _ Next).
unfold word_add;rewrite !w2n_n2w.
pose proof(w2n_lt n)as Fit.
change(dimword 64)with 18446744073709551616 in*.
rewrite(N.mod_small 1)by lia;rewrite N.mod_small by lia;lia. }
eapply N.le_trans;[exact Bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold rank;lia.
Qed.
End Qdsy.
Module Qdsz.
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
Import QT Qa8 QN QbM.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import list.
Import QJ Quz Qsx QwD QdZi Qden Qdsy.
Section VariableRoom.
Variable limit:N.
Lemma YlfX {F} root(start:state 64 F)b: (forall s,reached root start ridge s->YlfV s limit)->YbZ root start YhA b ->reached_loops root start(ridge_extra limit b)(Yh guestFn_build_mpt_indexed).
Proof.
intros Lim Row;unfold Yh;cbn[guestFn_build_mpt_indexed body reached_loops];split;[|repeat split].
intros extra H;unfold ridge_extra in H;injection H as<-;exact(YlfW root start limit b Lim Row).
Qed.
Theorem YlfY {F} root(start:state 64 F)update digest: (forall s,reached root start ridge s->YlfV s limit)->YbZ root start(Yh guestFn_mpt_set)update ->YbZ root start(Yh guestFn_mpt_root)digest ->YbZ root start(Yh guestFn_build_mpt_indexed)(ridge_work limit update digest).
Proof.
intros Lim U R;pose proof(YcAT _ _ _ _ U R)as Env.
apply(YUL root start(ridge_extra limit(340+update))(Y4s update digest)Env); [apply YlfX;[exact Lim|];exact(YMu root start _ _ Env YhA _(YSG _) (YcAW update digest))|exact(ridge_reflects limit update digest)].
Qed.
End VariableRoom.
End Qdsz.
Module Qdt0.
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
Import QTR QeS QU.
Open Scope N_scope.
Import Qdeo.
Definition YlfZ(p:prog 64):bool:=match p with|panLang.Call(Some(None,None))f[_;Var Local k;_]=>bool_decide(f=strlit "build_mpt_indexed") &&bool_decide(k=strlit "ntx") |_=>false end.
Definition Ylfa(f:mlstring):=negb(existsb(fun g=>bool_decide(f=g)) [strlit "execute_block";strlit "run_attempt";strlit "attempt_l1";strlit "attempt_l2";strlit "attempt_l3";strlit "attempt_l4";strlit "attempt_l5";strlit "attempt_l6";strlit "attempt_l7";strlit "verify_stateless_new_payload";strlit "main"]).
Example counted_scope:forallb(YaD YlfZ Ylfa)(functions guestAst)=true/\ forallb(YaD(fun _=>false)Ylfa)(functions guestAst)=true/\excludes_site(fun _=>false)Ylfa YHG=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition Ylfb {F}(s:state 64 F):=forall w,Ya s(strlit "ntx")w ->w2n w<=8279.
Lemma counted_path {F}(s t:state 64 F)q:code s=Yi ->Ylfb s ->reached YHG s q t ->YlfZ q=true ->Ylfb t.
Proof.
intros C Bound Site Mark n Word.
destruct counted_scope as(M&A&B).
pose proof(YMt _ _ _ _ _ _ M A B C Site Mark)as L.
pose proof(YjI(strlit "ntx")YHG s q t eq_refl L)as Eq.
apply Bound;unfold Ya;rewrite<-Eq;exact Word.
Qed.
End Qdt0.
Module Qdt1.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qay QbM Qao QT QQ.
Open Scope N_scope.
Import QbT QJ.
Lemma Ylfc {F} f args a(s:state 64 F) :mapped s -> (forall body ls rt,entry_call s f args body ls rt ->Ybq(set_locals ls(dec_clock s))body a) ->Ybq s(panLang.Call(Some(None,None))f args) (YA(panLang.Call(Some(None,None))f args)+a).
Proof.
intros M call r t k E good W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;lia].
destruct(lookup_code(code s)f vs)as[[body[ls ret]]|]eqn:Look;[|injection W as<-;lia].
destruct(clock s=?0)eqn:Clock;[injection W as<-;lia|].
assert(Entry:entry_call s f args body ls ret)by(exists vs;split;[exact Args|split;[exact Look|apply N.eqb_neq;exact Clock]]).
rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?callee_body,?entry)] =>destruct(evaluate(callee_body,entry))as[res u]eqn:R;assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction);destruct(Yaz YA callee_body entry)as[j J];rewrite J in W;pose proof(call body ls ret Entry)as paid;pose proof(paid res u j R ok J)as body_bound;pose proof(YI _ _ _ _ R(M:mapped entry))as mid end.
destruct res as[res|];[destruct res|];cbn beta iota in W;injection W as<-;lia.
Qed.
End Qdt1.
Module Qdt2.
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
Import Qcf QN QT QJ Qav Ql1 SiteTracker.
Import QTR QeS Qdsy Qdsz QdZi QU QQ Qden.
Open Scope N_scope.
Local Definition tree:=Yh guestFn_build_mpt_indexed.
Definition Ylfd:=Eval vm_compute in grow_preparation 16(source_callees tree).
Definition Ylfe:=Ydz Ylfd.
Example tree_scope:forallb(YaD YlDM Ylfe)(functions guestAst)=true/\ forallb(YaD(fun _=>false)Ylfe)(functions guestAst)=true/\excludes_site(fun _=>false)Ylfe tree=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ylff {F}(en u:state 64 F)limit:code en=Yi ->YlfV en limit ->reached tree en ridge u ->YlfV u limit.
Proof.
intros C Bound Site n Word.
destruct tree_scope as(M&A&B).
pose proof(YMt _ _ _ _ _ _ M A B C Site eq_refl)as L.
pose proof(YjI(strlit "n")tree en ridge u eq_refl L)as Eq.
apply Bound;unfold Ya;rewrite<-Eq;exact Word.
Qed.
Theorem Ylfg {F}(en:state 64 F)limit update digest:mapped en ->YlfV en limit ->YbZ tree en(Yh guestFn_mpt_set)update ->YbZ tree en(Yh guestFn_mpt_root)digest ->YbZ tree en tree(ridge_work limit update digest).
Proof.
intros M Bound;apply YlfY;intros u;exact(Ylff en u limit(proj1 M)Bound).
Qed.
End Qdt2.
Module Qdt3.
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
Import QbT QaP QeQ Qay QbM Qao QT QN QQ Qds QrN QA0 QBr QdJJ Qjc QoT Q7t Qa8 QJ Qhj Qcl Qcn Qfl Qwh QdZf QdPp QdKK QwD QcR QdZi QY QdaV QdaY Qcg QbY Qdr5.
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
Import QN QT QQ QaQ QG QaT Qlc QbY QaF1 QiF Qay Qao Qab Quz QdZi QY QJ Qcl Qcn Qafk.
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
Import QT Qa8 QbT Qao QQ QN QbM Qay.
Import extra.
Import SourceSemantics Parameters.
Import list.
Import QJ Quz Qsx QwD QdZi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Import panLang.
Import QQ QT QJ Qao.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe Qa7 QgM.
Import Parameters.
Import ProtectedGlobal.
Import QJ QQ QY QG QAr.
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
Import QY QN QT QQ Qbe QaIw QJ.
Import Parameters.
Import QAr QJ QG Qe0.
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
Import QT QN Qbe QQ.
Import alist.
Import QJ QgM QQ Qao Qay QoR QbT QbM Qa8 QG Qcl Qcn Qfl QdKF QdKK QeC QcR Qwh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Import panLang.
Import QQ QT QJ Qao.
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
Import QY QN QT Qbe QaIw.
Import QAr QQ.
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
Import QN QT QY QaM QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH.
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Import panLang.
Import QQ QT QJ Qao.
Import Ast.
Import lemmas.
Import alist.
Import extra.
Import option.
Import panSem panProps.
Import QN QT QY QaM QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH.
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
Import QN QT QY QaM QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH.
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
Import QN QT QY QaM QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH.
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
Import QN QT QY QaM QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7.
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
Import QN QT QY QaM QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH.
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
Import QN QT QY QaM QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH.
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
Import QN QT QY QaM QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH.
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
Import Qao QN QT QQ Qa8 Qds QeC Qhc Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import QbT QaP QeQ Qay QbM Qao QT QN QQ Qds Qa8 QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1.
Import Qa8 QrN Q8A.
Import IRBackCapDecoderItems Qab Q7t.
Import QaQ Q23 QAr QAT.
Import alist finite_map.
Import QdYX QnR Qqj Qbe.
Import QbIt Qbe QAT Q23 QdYX QJe QQ QdYa Qat QbX.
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
Import Qao QN QT QQ Qa8 QbT Qay.
Import List Lia Bool.
Import QZH QdYc QJe QdYf.
Import QdrN QdrO.
Import QdrN QdrO QdrP.
Import QdrN QdrO QdrP.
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
Import QN QT QY QaM QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH.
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
Import QN QT QY QaM QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH.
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
Import QN QT QY QaM QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7.
Import alignment.
Import QAr QdrN QdrO QdrP.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QG SiteTracker QJ QT QN Qab Qe0.
Import QQ QZH QdsP QdrN QdrP QdsQ.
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
Import QbT QaP QeQ Qay QbM Qao QT QN QQ Qds QrN QA0 QBr QdJJ Qjc QoT Q7t Qa8 QbY QJ Qhj Qcl Qcn Qfl Qwh QdZf QdPp QdKK QcR QdZi QY QdsT Qdb0 Qafk QwD QdaV QdsP Qdsl QdrP QdsQ.
Import Qdb0 QdsQ Qdsn.
Import ListNotations.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Import Qdso Qdsy Qdt2.
Definition counted_price:N:=Eval vm_compute in YA ridge+(YA ridge+(340+QdZf.set_price))*(1+8279)+Ylf9.
Print counted_price.
Definition Ylfh {F} (start:state 64 F):=forall en,reached QG.entry_call start Ylf0 en ->mapped en ->YlfV en 8279 ->QbT.Ybq en Ylf0 counted_price.
Theorem Ylfi:covered_starts(fun _ _ s0 k=>Ylfh(set_clock k s0)).
Proof.
refine(Ya8 _ _ _(Yab _ _(Yab _ _(Yab _ _ Ye5(Yab _ _ Ycn live_inputs)) (Yab _ _ covered_setter_returns(Yab _ _ sharp_set sharp_root)))(Yab _ _ Ylez Yley))).
intros input ctxt s0 k(((D&Facts&Live)&Setter&U&R)&Ready&Entries)en Full Me Bound.
unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
change(QbT.Ybq en Ylf0(YA ridge+(YA ridge+(340+QdZf.set_price))*(1+8279)+Ylf9)).
refine(builder_at(set_clock k s0)en _ Ready _ _ Full Me).
- intros e site caller args A L C;exact(reached_builder_root_handle input ctxt s0 k e site caller args D Sites(initialized_execution_index_rows input ctxt s0 k D)Entries A L C).
- intros u Ur Mu r1 t1 k1 E1 N1 W1.
pose proof(YcAT _ _ _ _ U R)as Env.
refine(YlfW Ylf0 en 8279(340+QdZf.set_price)_ _ u r1 t1 k1 Ur Mu E1 N1 W1).
+intros st Site;exact(Ylff en st 8279(proj1 Me)Bound Site).
+intros st r2 t2 j Site;exact(YMu _ _ _ _ Env YhA _(YSG _) (YcAW QdZf.set_price QdZf.root_price)st r2 t2 j(reached_trans _ _ _ _ Full _ _ Site)).
Qed.
End Qdt3.
Module Qdt4.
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
Import QN QT QJ QU Qe0 QaQ QG QQ QS9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QagQ.
Import QY Qdt1 Qdsy Qao QbT.
Local Lemma middle_arg {A B}(f:A->option B)x y z vs:OPT_MMAP f[x;y;z]=Some vs ->exists a b c,vs=[a;b;c] /\f y=Some b.
Proof.
cbn[OPT_MMAP];destruct(f x),(f y),(f z);try discriminate;intros[= <-];eauto 8.
Qed.
Definition indexed_site(x z:exp 64):=panLang.Call(Some(None,None)) (strlit "build_mpt_indexed") [x;Var Local(strlit "ntx");z].
Import Qdt3.
Theorem bounded_call {F} root(start s:state 64 F)x z base:reached root start(indexed_site x z)s ->mapped s -> (forall w,Ya s(strlit "ntx")w ->w2n w<=8279) ->reached QG.entry_call base root start ->Ylfh base ->Ybq s(indexed_site x z) (YA(indexed_site x z)+counted_price).
Proof.
intros Site Map Small Origin Price.
apply Ylfc;[exact Map|].
intros body ls rt Entry.
pose proof(reached_child _ _ _ _ _ _ Site(called_run _ _ _ _ _ _ _ Entry))as At.
destruct Entry as(vs&A&Look&Clock).
destruct(middle_arg _ _ _ _ _ A)as(a&b&c& -> &Ntx).
destruct(YdSa s _ _ _ _ _ _ _ _(proj1 Map)QS9.builder_decl Look)as(-> & -> & ->).
lazymatch type of At with reached _ _ _ ?st=>set(en:=st)in*end.
assert(Sz:YlfV en 8279).
{ intros n Word;unfold en,Ya in Word;cbn[set_locals locals list.ZIP list.MAP List.map]in Word.
rewrite FLOOKUP_FUPDATE_LIST in Word;apply Small;unfold Ya;change(FLOOKUP(locals s)(strlit "ntx")=Some b)in Ntx;rewrite Ntx;exact Word. }
exact(Price en(QY.reached_trans _ _ _ _ _ _ Origin At)Map Sz).
Qed.
End Qdt4.
Module Qdt5.
Import Q4x Qab.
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
Import Qas QT QQ Qaf QJ QG Q4l Q7m Q2O Qa9 Q4x QAW QTJ Q3k Q2B Q2N Qti QlT Q0C Qcj6 QKs Q0l QN QaT Qc9j QVC Qat QdO Qq5 Qcpz Qcq5 Qcps Qcq6 QcqG QcqD Qq2 Q7r QPz QcqI QXq QdBx QdBy QdBz QdC9 QJ9 QtP.
Import HostMemory.
Import QQj QWc QPv QVm QUK QAW QV2 QJ9 QqH QBj QBs.
Import QUQ QWk QVt QH9 QGa QWD Q7m.
Import Q9B.
Import Q69 Q2O QciA QM1 Qcj6 Qcng Qcnr Qcj9 QR3 QVQ Q4x.
Import QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QaX QhI Qi7 QiW Qi5 Qb8 QiE QjQ QjT QjC QgC QfS Qbe QlT QJK QCf QlO QiF Qnj Qha QgV Qkb QiP.
Import QaY QaW.
Import QKL.
Import QXL QX6.
Import QYm.
Import QM4 QYB QfA QYO QT4 QtR Qp1 QbY QeV QeP QdO Qab QdK Qe8 Qd5 QaQ QT QlG QQ Qaf QJ QN QED Qat QiN Qas QG QY QaT Qav QDm Qtp Qbd QNq QWZ QmO QYJ QWm Q0M Qr1 Q0U Qa9.
Import Qc3c.
Import Qcpv Qcpt Qcpu.
Import Qcpy Qcq0 QTs QEc QUL Qcq4 Q4l QcjD Qcns QcjB QKs QVC Qcq6 QcqA QcqC Q0D QPq Qt5 QcqD Qcps Qcq5 Qcpz Qq5 Q7a QQb Qyj Qqh QtP QTJ Q3k QQf Q2B Q0C Qti Qc9j Q2N QpH Q7R QmH.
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
Import QT Qav QKn QaY QQ Qaf QJ Qab QY Qat QG Qa9.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QDm QcY4 QYX.
Local Opaque evaluate guestAst.
Import QDm QQ Qq5 QY9 Qcpr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdO Qqh QJ Qab QQ QG QN QT Qaf QeP QlO QvG QfA QvP Qb8 QgC.
Open Scope N_scope.
Import Qh5 QxA Qa9 Qat QaT Q3p QCB QIB Q38.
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
Import Qaf Qe0 QJ SiteTracker QG QQ QN QT QY.
Import QbY Qdc QgI QaM Qab QY6 Qav QIB QaQ Q0N Q0Y.
Import Q0x ProtectedGlobal.
Import HostMemory.
Import Q2Y Q4k Qat QCB QDX Q37.
Import Q1f Qas QJX QJs QOJ QkM Q5x Q42 QPa QPC QbF Qby Q26 QTg Qda Q5J Q5y Q5L ReceiptHistoryRelocationStep Q35 ReceiptHistoryCoveredDestroy Q4y QcG QkY Q3K Q1Z QFq QUm Q5c Q48 Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 Q5U Q5G Q36 QFu Q5w Q5V Q2F Q5s QXz Q5H Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r QqO QGc Qbd.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import Q4z QGI QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QuY QJc Qd5 Q1L Qtp Qr1 QlG.
Import alist.
Import QdK Qe8.
Import panLang.
Open Scope N_scope.
Import QDo QvG QBc Qxs QBb Qd3V QC6.
Open Scope N_scope.
Import QuY QgC QfS.
Local Opaque evaluate Yi guestAst.
Import Qcrl Qat.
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
Import QT QQ QbF Qaf QJ QY QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q7A Qbd QaW QaM QcmW QcmU QaT Qas Qat Qhl QkM Qccb Qab Q1K Qav.
Import Q92 Qcqk QPa QchU QOJ Qby ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q06 Qbnb Qcqp.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqq Qcqr Qcqs Qcqt Qcqu Qcqw Qcqx Qcqy Qcqz Qcr0 Qcr1 Qcr2 Qcr3 Qcr4 Qcr5 Qcr6 Qcr7 Qcr8 Qcr9 QcrA QcrE QcrC Qcrm Q82 Qcmc QaM.
Import Q82 Qcrn Qcro Qwr Qab Qd2r Qd2s Qd2t Qxs QBb QBc QvG QVz QcG QN Q5S QHx QJ3 QX8 Qd2y QCD Qd2z Q8z Qd3Q Qat QQk Qcsz Q7S QcsI QaT QcsE QcsH QSw Qcn3 Q8k Qcn2 Qcn4 QmO QlT QA2 QR3 QfA Q7a QQ QGs QqO Qti Qcnd Qcne QFF Qq5 QtP QVQ QJ9.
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
Import Qas QeN QT QH9 QJ Qab QpH QqH QPv QBj QGa QQj QBs QN Qat QG QAW QPJ QG2 QHj QaW Qav Qyp QaX.
Import extra.
Import QWc QmH QlO QVm QUK QV2 Qa9 QKs QBZ QdO QEc QUQ QTs QWk QVt QaT QWD QVg QH1 Qsj Qhv QqH Qaf QY QEL QTJ Q5S QkM QA2 QtP Qq5 Q4l Qcox Qab QCD.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QEL QHx Qcsz QVg QA2 QcsJ Q7S QGc QcsE QcsH.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT Qtp QlG Qqh QQ Qaf QJ QN Qat QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import Qr1 Qat Qa9 QaQ QaM QY QJ Qab QQ QvP Qh5 QyK Qaf.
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
Import QaM QQ QbF QJ QN QG QUY.
Open Scope N_scope.
Import Qhv Qsj QQu QA2 QH1 QmO QpH QlT QqH Qq2 Qyj Qq5 QC6 Qti QmH QEL QRP QFF Qbd QaW Qb8 QfA Qcrt QEQ QW3 Qcrr QDX Qyp QqO QGs QQk Qcs4 QcsL Qcs3 QPI QuY Qd5 QSB Qcsy Qcss QvG QHx QzJ QY QkV.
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
Import QG QN QQ QaM Qb8 QqO QcJ QJ Qab QyK QDo Qct6 QFH QX8 Qxs Q8W.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qq2 QuY QcvP QcvQ QAk QEQ QPI QVg Qhv Qsj QfA QW3 QDX Qd2o QQk Qd2p Qd3R Qd3Q Q8z Qd2n Q52 Q9D Qd2m Qd3U QJ3 QDo QvG Qxs QBb QBc Qd2z QCD QHx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdO Qqh QJ Qab QQ QG QN QT Qaf QeP QlO QvG QfA QvP Qb8 QgC.
Open Scope N_scope.
Import Qh5 QxA Qa9 Qat QaT Q3p QCB QIB Q38.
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
Import Qaf Qe0 QJ SiteTracker QG QQ QN QT QY.
Import QbY Qdc QgI QaM Qab QY6 Qav QIB QaQ Q0N Q0Y.
Import Q0x ProtectedGlobal.
Import HostMemory.
Import Q2Y Q4k Qat QCB QDX Q37.
Import Q1f Qas QJX QJs QOJ QkM Q5x Q42 QPa QPC QbF Qby Q26 QTg Qda Q5J Q5y Q5L ReceiptHistoryRelocationStep Q35 ReceiptHistoryCoveredDestroy Q4y QcG QkY Q3K Q1Z QFq QUm Q5c Q48 Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 Q5U Q5G Q36 QFu Q5w Q5V Q2F Q5s QXz Q5H Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r QqO QGc Qbd.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import Q4z QGI QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QuY QJc Qd5 Q1L Qtp Qr1 QlG.
Import alist.
Import QdK Qe8.
Import panLang.
Open Scope N_scope.
Import QDo QvG QBc Qxs QBb Qd3V QC6.
Open Scope N_scope.
Import QuY QgC QfS Qd3W Qd3k QTO Qhv Qq2 QPz QXq QKn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3l QDo QvG Q1L Qd3W Q9C QTi Qhv QPI QUh QdK QSB QcIL Q5P QuY Qsj Qq2 Qd5 Qe8 QaW QQ.
Import QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QaX QhI Qi7 QiW Qi5 Qb8 QiE QjQ QjT QjC QgC QfS Qbe QmH QlT QJK QCf QlO QiF Qnj Qha QgV Qkb QiP QPq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qbd QG QQ QaY QY QaW.
Import SourceSemantics.
Import lemmas.
Import QeP.
Import alignment.
Import extra.
Import option.
Import Qas Qt5.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKL.
Import QXL QX6.
Import QYm.
Import QNq QM4 QYB QfA QYO QT4 QtR Qp1 QbY QeV QeP QdO Qab QdK Qe8 Qd5 QaQ QT QlG QQ Qaf QJ QN QED Qat QiN Qas QG QY Qa9 QaT Qav Qr1 QDm Qqh Qtp Qbd.
Import HostMemory.
Import Qt5 QNq QWZ QmO QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qr1 Q0U Qa9 Qqh QQb QcqP QG QJ QN QT QQ QY Qaf QdK QbY Qp1 QlG QtR QAV QeV Qav QxA Qh5 QcqL QcqM.
Import QPz QAV QtR Qp1 Qq2 QY9 QcqI.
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
Import QdO Qqh QJ Qab QQ QG QN QT Qaf QeP QlO QvG QfA QvP Qb8 QgC.
Open Scope N_scope.
Import Qh5 QxA Qa9 Qat QaT Q3p QCB QIB Q38.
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
Import Qaf Qe0 QJ SiteTracker QG QQ QN QT QY.
Import QbY Qdc QgI QaM Qab QY6 Qav QIB QaQ Q0N Q0Y.
Import Q0x ProtectedGlobal.
Import HostMemory.
Import Q2Y Q4k Qat QCB QDX Q37.
Import Q1f Qas QJX QJs QOJ QkM Q5x Q42 QPa QPC QbF Qby Q26 QTg Qda Q5J Q5y Q5L ReceiptHistoryRelocationStep Q35 ReceiptHistoryCoveredDestroy Q4y QcG QkY Q3K Q1Z QFq QUm Q5c Q48 Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 Q5U Q5G Q36 QFu Q5w Q5V Q2F Q5s QXz Q5H Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r QqO QGc Qbd.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import Q4z QGI QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QuY QJc Qd5 Q1L Qtp Qr1 QlG.
Import alist.
Import QdK Qe8.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3R Qd2y QvG QBc QkV Qd2p Qd2m Qd3o QDo QCD Qhv Qsj QTi QHx QcJ.
Import Qd3t Q8z Qd3q Qd3p Qd3n Qd3m Qd3l Q52 Q9D Qd3U Qd3W Qxs QBb Qd3V Q7r QcvZ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdCB QdC7 QdEh QdEp Qd3u QdEg.
Import Qd3P Qd3U QBb QTC Q1r QBc Qd3m QdBz QdC8 QdCC QdCD QdCE Qc3Z QcqI.
Import QN QT QJ Qaf QaM ProtectedGlobal Qav.
Import QQ QY QaT QG QaX QeV Qd5 Qe8 Qab QdK QaYu QlG.
Import QaYw Qp1.
Import Qc3m.
Import Qc3o Qc3k QaZc QiE QaYF QeP Qc3l.
Import Qc3W Qc3T Qc3Y Qc3X Qc3c Qc3q Qlc Qdc Qc3p.
Import Qr5 QKn QxA Qc3x Qhv QcvZ QXq QcqK QPz QcqJ QcJ QdEZ QdEY QTO Qbd QaW QdEa QdEb QdG8 QcqD Qyj Qqh Qb8.
Import QdO QFD Qc3a Qc3r QaY QWm QcYC QlT QQb Qq2 Qq5 QY9 QtP QcqH.
Import QdCA QcqG Qcps QdSf QdSg QdSh QdSi QdSj QdSk QdSl.
Local Opaque evaluate Yi guestAst.
Import QdEg QdEh SiteTracker QagH QbY Qp1.
Import Qbd QaW QsO.
Import QdSm QdSn QTR QPJ Qav Qdc.
Import QdSo.
Definition Ylfj:list(exp 64):=[panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 56)]);panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 64)]);loc "rqh"].
Definition Ylfk:prog 64:=discard "compute_requests_hash" Ylfj.
Definition Ylfl(p:prog 64):=match p with panLang.Call(Some(None,None))f(panLang.Load _ _::_)=>bool_decide(f=strlit "compute_requests_hash")|_=>false end.
Lemma Ylfm:Ye1 Ylfl QG.entry_call=[Ylfk].
Proof. vm_compute;reflexivity. Qed.
Example call_after_tail:forallb(cut_entry tail_mark Ylfl anywhere)(functions guestAst)=true/\ YfA tail_mark Ylfl anywhere QG.entry_call=true/\YfA tail_mark Ylfl anywhere Ylfk=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example tail_marks:forallb(YaD allocation_mark tail_member)(functions guestAst)=true/\ forallb(YaD Ylfl tail_member)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example call_after_allocation:forallb(cut_entry allocation_mark Ylfl within)(functions guestAst)=true/\ YfA allocation_mark Ylfl within Yfs=true/\YfA allocation_mark Ylfl within Ylfk=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ylfn(start s:S):mapped start ->reached QG.entry_call start Ylfk s ->exists b last e,reached QG.entry_call start YaM b/\reached YaM b Yfs last/\ lreach Yfs last Yyg e/\lreach Yyg e Ylfk s.
Proof.
intros M At;pose proof(proj1 M)as C.
destruct call_after_tail as(T1&I1&O1).
destruct(Yfu _ _ _ T1 _ _ _ _ C I1 O1 At)as(q1&last&Mark1&R1&S1).
pose proof(Yc7 tail_mark _ _ _ _ C R1 Mark1)as Z1;rewrite tail_sites in Z1;destruct Z1 as[<-|[]].
destruct tail_after_beacon as(T2&I2&O2).
destruct(Yfu _ _ _ T2 _ _ _ _ C I2 O2 R1)as(q2&b&Mark2&R2&S2).
pose proof(Yc7 YK1 _ _ _ _ C R2 Mark2)as Z2;rewrite Yl2I in Z2;destruct Z2 as[<-|[]].
pose proof(YN _ _ C _ _ R1)as Cl.
destruct call_after_allocation as(T3&I3&O3).
destruct(Yfu _ _ _ T3 _ _ _ _ Cl I3 O3 S1)as(q3&e&Mark3&R3&S3).
pose proof(Yc7 allocation_mark _ _ _ _ C(reached_trans _ _ _ _ _ _ R1 R3)Mark3)as Z3;rewrite Yl2J in Z3;destruct Z3 as[<-|[]].
destruct tail_scope as(Closed&Root&Inner);destruct tail_marks as(Alloc&Bloom).
exists b,last,e;split;[exact R2|split;[exact S2|split]].
- exact(YMt allocation_mark tail_member _ _ _ _ Alloc Closed Root Cl R3 Mark3).
- exact(YMt Ylfl tail_member _ _ _ _ Bloom Closed Inner(YN _ _ Cl _ _ R3)S3 ltac:(vm_compute;reflexivity)).
Qed.
End Qdt5.
Module Qdt6.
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
Import Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qfl Qj2 Qyl QaP QbM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qys QzH Qwb QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QyO QzQ Qzt Qzw.
Import Qwc QeC FrameIterationWork Qa8.
Import QAt.
Import Qhf Qds QBB Qfo Qcg.
Import words.
Import QBL QpU Qhc Q7h.
  Import QdaG QmP QmY QaM Qa6X Qwb QdZp Qv8 QeC Qfo QdaJ.
Definition request_map:=sharp_table|+ (strlit "sha256",sha_price).
Definition eight:renv:=[(strlit "n",(0,8))].
Definition req_body:=Yh guestFn_compute_requests_hash.
Definition req_cost:=QdaJ.all_price trial_text(request_map,[])100 req_body eight.
Definition req_limit:=Eval vm_compute in match req_cost with Some o=>rc o|None=>0 end.
Print req_limit.
Lemma request_map_sound F:@Ydq F(YaI request_map).
Proof.
apply YsB;[exact(YkZx F)|].
intros ps p sh D;cbn[fst snd]in D|-*;rewrite QdZp.sha_decl in D;injection D as _<- _;exact(sha_work F).
Qed.
Theorem Ylfo {F}(s:state 64 F):mapped s ->knows s eight ->forall r t k,evaluate(req_body,s)=(r,t) ->r<>Some TimeOut ->source_work YA req_body s=Some k ->k<=req_limit.
Proof.
intros M K r t k E Nt W.
assert(Q:match req_cost with Some o=>rc o=?req_limit|None=>false end=true)by(vm_compute;reflexivity).
unfold req_cost,all_price in Q;cbn[fst snd]in Q.
destruct(cost _ _ _ _ _)as[o|]eqn:H;[|discriminate Q].
apply N.eqb_eq in Q;rewrite<-Q.
exact(proj1(cost_sound _ _ _ _ s _ o(known_ok F request_map[] (request_map_sound F) (List.Forall_nil _)) (QdaJ.all_loops_ok F trial_text 100 request_map[] (trial_text_ok F) (request_map_sound F) (List.Forall_nil _))M K H r t k E Nt W)).
Qed.
Print req_limit.
End Qdt6.
Module Qdt7.
Import Q4x Qab.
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
Import Qas QT QQ QJ QG Q4l Q7m Q2O Qa9 Q4x QAW QTJ Q3k Q2B Q2N Qti QlT Q0C Qcj6 QKs Q0l QN QaT Qc9j QVC Qat QdO Qq5 Qcpz Qcq5 Qcps Qcq6 QcqG QcqD Qq2 Q7r QPz QcqI QXq QdBx QdBy QdBz QdC9 QJ9 QtP QZ.
Import HostMemory.
Import QQj QWc QPv QVm QUK QAW QV2 QJ9 QqH QBj QBs.
Import QUQ QWk QVt QH9 QGa QWD Q7m.
Import Q9B.
Import Q69 Q2O QciA QM1 Qcj6 Qcng Qcnr Qcj9 QR3 QVQ Q4x.
Import QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QaX QhI Qi7 QiW Qi5 Qb8 QiE QjQ QjT QjC QgC QfS Qbe QlT QJK QCf QlO QiF Qnj Qha QgV Qkb QiP.
Import QaY.
Import QKL.
Import QXL QX6.
Import QYm.
Import QM4 QYB QfA QYO QT4 QtR Qp1 QbY QeV QeP QdO Qab QdK Qe8 Qd5 QaQ QT QlG QQ QJ QN QED Qat QiN QZ Qas QG QaT QDm Qtp QNq QWZ QmO QYJ QWm Q0M Qr1 Q0U Qa9.
Import Qc3c.
Import Qcpv Qcpt Qcpu.
Import Qcpy Qcq0 QTs QEc QUL Qcq4 Q4l QcjD Qcns QcjB QKs QVC Qcq6 QcqA QcqC Q0D QPq Qt5 QcqD Qcps Qcq5 Qcpz Qq5 Q7a QQb Qyj Qqh QtP QTJ Q3k QQf Q2B Q0C Qti Qc9j Q2N QpH Q7R QmH.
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
Import QZ QT QKn QaY QQ QJ Qab Qat QG Qa9.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QDm QcY4 QYX.
Local Opaque evaluate guestAst.
Import QDm QQ Qq5 QY9 Qcpr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdO Qqh QJ Qab QQ QG QN QT QeP QlO QvG QfA QvP Qb8 QgC.
Open Scope N_scope.
Import QZ Qh5 QxA Qa9 Qat QaT Q3p QCB QIB Q38.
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
Import Qe0 QJ SiteTracker QG QQ QN QT.
Import QZ QbY Qdc QgI QaM Qab QY6 QIB QaQ Q0N Q0Y.
Import Q0x ProtectedGlobal.
Import HostMemory.
Import Q2Y Q4k Qat QCB QDX Q37.
Import Q1f Qas QJX QJs QOJ QkM Q5x Q42 QPa QPC QbF Qby Q26 QTg Qda Q5J Q5y Q5L ReceiptHistoryRelocationStep Q35 ReceiptHistoryCoveredDestroy Q4y QcG QkY Q3K Q1Z QFq QUm Q5c Q48 Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 Q5U Q5G Q36 QFu Q5w Q5V Q2F Q5s QXz Q5H Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r QqO QGc.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import Q4z QGI QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QuY QJc Qd5 Q1L Qtp Qr1 QlG.
Import alist.
Import QdK Qe8.
Import panLang.
Open Scope N_scope.
Import QDo QvG QBc Qxs QBb Qd3V QC6.
Open Scope N_scope.
Import QuY QgC QfS.
Local Opaque evaluate Yi guestAst.
Import Qcrl Qat.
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
Import QZ QT QQ QbF QJ QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q7A QaM QcmW QcmU QaT Qas Qat Qhl QkM Qccb Qab Q1K.
Import Q92 Qcqk QPa QchU QOJ Qby ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q06 Qbnb Qcqp.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqq Qcqr Qcqs Qcqt Qcqu Qcqw Qcqx Qcqy Qcqz Qcr0 Qcr1 Qcr2 Qcr3 Qcr4 Qcr5 Qcr6 Qcr7 Qcr8 Qcr9 QcrA QcrE QcrC Qcrm Q82 Qcmc QaM.
Import Q82 Qcrn Qcro Qwr Qab Qd2r Qd2s Qd2t Qxs QBb QBc QvG QVz QcG QN Q5S QHx QJ3 QX8 Qd2y QCD Qd2z Q8z Qd3Q Qat QQk Qcsz Q7S QcsI QaT QcsE QcsH QSw Qcn3 Q8k Qcn2 Qcn4 QmO QlT QA2 QR3 QfA Q7a QQ QGs QqO Qti Qcnd Qcne QFF Qq5 QtP QVQ QJ9 QZ.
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
Import Qas QeN QT QH9 QJ Qab QpH QqH QPv QBj QGa QQj QBs QN Qat QG QAW QG2 QHj Qyp QaX.
Import extra.
Import QWc QmH QlO QVm QUK QV2 Qa9 QKs QBZ QdO QEc QUQ QTs QWk QVt QaT QWD QVg QH1 Qsj Qhv QqH QEL QTJ Q5S QkM QA2 QtP Qq5 Q4l Qcox Qab QCD.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QEL QHx Qcsz QVg QA2 QcsJ Q7S QGc QcsE QcsH.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QZ QT Qtp QlG Qqh QQ QJ QN Qat QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import Qr1 Qat Qa9 QZ QaQ QaM QJ Qab QQ QvP Qh5 QyK.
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
Import QZ QaM QQ QbF QJ QN QG QUY.
Open Scope N_scope.
Import Qhv Qsj QQu QA2 QH1 QmO QpH QlT QqH Qq2 Qyj Qq5 QC6 Qti QmH QEL QRP QFF Qb8 QfA Qcrt QEQ QW3 Qcrr QDX Qyp QqO QGs QQk Qcs4 QcsL Qcs3 QPI QuY Qd5 QSB Qcsy Qcss QvG QHx QzJ QkV.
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
Import QG QN QQ QZ QaM Qb8 QqO QcJ QJ Qab QyK QDo Qct6 QFH QX8 Qxs Q8W.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qq2 QuY QcvP QcvQ QAk QEQ QPI QVg Qhv Qsj QfA QW3 QDX Qd2o QQk Qd2p Qd3R Qd3Q Q8z Qd2n Q52 Q9D Qd2m Qd3U QJ3 QDo QvG Qxs QBb QBc Qd2z QCD QHx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdO Qqh QJ Qab QQ QG QN QT QeP QlO QvG QfA QvP Qb8 QgC.
Open Scope N_scope.
Import QZ Qh5 QxA Qa9 Qat QaT Q3p QCB QIB Q38.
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
Import Qe0 QJ SiteTracker QG QQ QN QT.
Import QZ QbY Qdc QgI QaM Qab QY6 QIB QaQ Q0N Q0Y.
Import Q0x ProtectedGlobal.
Import HostMemory.
Import Q2Y Q4k Qat QCB QDX Q37.
Import Q1f Qas QJX QJs QOJ QkM Q5x Q42 QPa QPC QbF Qby Q26 QTg Qda Q5J Q5y Q5L ReceiptHistoryRelocationStep Q35 ReceiptHistoryCoveredDestroy Q4y QcG QkY Q3K Q1Z QFq QUm Q5c Q48 Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 Q5U Q5G Q36 QFu Q5w Q5V Q2F Q5s QXz Q5H Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r QqO QGc.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import Q4z QGI QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QuY QJc Qd5 Q1L Qtp Qr1 QlG.
Import alist.
Import QdK Qe8.
Import panLang.
Open Scope N_scope.
Import QDo QvG QBc Qxs QBb Qd3V QC6.
Open Scope N_scope.
Import QuY QgC QfS Qd3W Qd3k QTO Qhv Qq2 QPz QXq QKn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3l QDo QvG Q1L Qd3W Q9C QTi Qhv QPI QUh QdK QSB QcIL Q5P QuY Qsj Qq2 Qd5 Qe8 QQ.
Import QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QaX QhI Qi7 QiW Qi5 Qb8 QiE QjQ QjT QjC QgC QfS Qbe QmH QlT QJK QCf QlO QiF Qnj Qha QgV Qkb QiP QPq.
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
Import QZ QeP.
Import alignment.
Import extra.
Import option.
Import Qas Qt5.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKL.
Import QXL QX6.
Import QYm.
Import QNq QM4 QYB QfA QYO QT4 QtR Qp1 QbY QeV QeP QdO Qab QdK Qe8 Qd5 QaQ QT QlG QQ QJ QN QED Qat QiN QZ Qas QG Qa9 QaT Qr1 QDm Qqh Qtp.
Import HostMemory.
Import Qt5 QNq QWZ QmO QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qr1 Q0U Qa9 Qqh QQb QcqP QG QJ QN QT QQ QdK QbY Qp1 QlG QtR QAV QZ QeV QxA Qh5 QcqL QcqM.
Import QPz QAV QtR Qp1 Qq2 QY9 QcqI.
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
Import QdO Qqh QJ Qab QQ QG QN QT QeP QlO QvG QfA QvP Qb8 QgC.
Open Scope N_scope.
Import QZ Qh5 QxA Qa9 Qat QaT Q3p QCB QIB Q38.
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
Import Qe0 QJ SiteTracker QG QQ QN QT.
Import QZ QbY Qdc QgI QaM Qab QY6 QIB QaQ Q0N Q0Y.
Import Q0x ProtectedGlobal.
Import HostMemory.
Import Q2Y Q4k Qat QCB QDX Q37.
Import Q1f Qas QJX QJs QOJ QkM Q5x Q42 QPa QPC QbF Qby Q26 QTg Qda Q5J Q5y Q5L ReceiptHistoryRelocationStep Q35 ReceiptHistoryCoveredDestroy Q4y QcG QkY Q3K Q1Z QFq QUm Q5c Q48 Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 Q5U Q5G Q36 QFu Q5w Q5V Q2F Q5s QXz Q5H Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r QqO QGc.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import Q4z QGI QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QuY QJc Qd5 Q1L Qtp Qr1 QlG.
Import alist.
Import QdK Qe8.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3R Qd2y QvG QBc QkV Qd2p Qd2m Qd3o QDo QCD Qhv Qsj QTi QHx QcJ.
Import Qd3t Q8z Qd3q Qd3p Qd3n Qd3m Qd3l Q52 Q9D Qd3U Qd3W Qxs QBb Qd3V Q7r QcvZ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdCB QdC7 QdEh QdEp Qd3u QdEg.
Import Qd3P Qd3U QBb QTC Q1r QBc Qd3m QdBz QdC8 QdCC QdCD QdCE Qc3Z QcqI.
Import QN QT QJ QaM ProtectedGlobal.
Import QQ QaT QG QaX QeV Qd5 Qe8 Qab QdK QaYu QlG.
Import QaYw Qp1.
Import Qc3m.
Import Qc3o Qc3k QaZc QiE QaYF QeP Qc3l.
Import Qc3W Qc3T Qc3Y Qc3X Qc3c Qc3q QZ Qlc Qdc Qc3p.
Import Qr5 QKn QxA Qc3x Qhv QcvZ QXq QcqK QPz QcqJ QcJ QdEZ QdEY QTO QdEa QdEb QdG8 QcqD Qyj Qqh Qb8.
Import QdO QFD Qc3a Qc3r QaY QWm QcYC QlT QQb Qq2 Qq5 QY9 QtP QcqH.
Import QdCA QcqG Qcps QdSf QdSg QdSh QdSi QdSj QdSk QdSl.
Local Opaque evaluate Yi guestAst.
Import QdEg QdEh SiteTracker QbY Qp1.
Import QsO.
Import QdSm QdSn Qdc.
Import Qf9 QaP Qcs Qap Qbp QaX.
Import QpE Qab.
Import QaN5 Qa3.
Import QaH QeG Qa2 QQ QG QT QN QJ Qgr QmN Qb8.
Import Qfl IRBackCapBuilderShift SiteTracker QdSo.
Import QcrS QcrH QcrG QdP5 QdSp QdSw QdT1 QdT2 Qay Qao.
Local Opaque evaluate Yi guestAst source_work.
Import Qdt6 Qdt5 QdT3 QeC.
Definition hash_price:=Qdt6.req_limit.
Lemma Ylfp:FLOOKUP Yi(strlit "compute_requests_hash")=Some([(strlit "arr",One);(strlit "n",One);(strlit "out",One)],(Qdt6.req_body,One)).
Proof. vm_compute;reflexivity. Qed.
Definition at_call(s:S)(p:prog 64)(u:S):=(p=Ylfk/\u=s) \/exists ls rt,QJ.entry_call s(strlit "compute_requests_hash")Ylfj p ls rt/\u=set_locals ls(dec_clock s).
Definition hash_only(f:mlstring):option N:=if bool_decide(f=strlit "compute_requests_hash")then Some hash_price else None.
Definition Ylfq:N:=YA Ylfk+hash_price.
Lemma call_quote:Qa8.normal_quote_using(fun _ _=>None)hash_only Ylfk=Some Ylfq.
Proof. vm_compute;reflexivity. Qed.
Lemma Ylfr(s:S): (forall p ls rt,QJ.entry_call s(strlit "compute_requests_hash")Ylfj p ls rt ->QbT.Ybq(set_locals ls(dec_clock s))p hash_price) ->mapped s ->QbT.Ybq s Ylfk Ylfq.
Proof.
intros Body M r t k E Ok W.
refine(QJ.YaMx(at_call s)Ylfl _(fun _ _=>None)hash_only _ Ylfk Ylfq _ call_quote s r t k(or_introl(conj eq_refl eq_refl))M E Ok W).
- intros p u q v Safe _[(-> & ->)|(ls&rt&En& ->)]Step.
+right;unfold Ylfk,discard in Step;inversion Step;subst;do 2 eexists;split;[eassumption|reflexivity].
+exfalso;destruct En as(vs&_&L&_);rewrite(proj1 M)in L.
pose proof Ylfp as Fn.
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
clear -Safe;vm_compute in Safe;discriminate Safe.
- intros f ps p sh n D Q u r1 t1 k1 V Mu E1 Ok1 W1;unfold hash_only in Q;destruct(bool_decide(f=strlit "compute_requests_hash"))eqn:Eq;[injection Q as<-|discriminate Q].
destruct V as[(-> & ->)|(ls&rt&En& ->)].
+exfalso.
apply bool_decide_spec in Eq;subst f;rewrite Ylfp in D;discriminate D.
+exact(Body p ls rt En r1 t1 k1 E1 Ok1 W1).
- split;[vm_compute;reflexivity|exact I].
Qed.
Theorem hash_entry(s:S)bo idx:mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->Yl s bo 64=panSem.Word idx ->w2n idx<=8 ->QbT.Ybq s Ylfk Ylfq.
Proof.
intros M Bo Cell Small;apply Ylfr;[|exact M].
intros p ls rt(vs&Vals&Look&_).
assert(Ad:eval s(Op asm.Add[Var Global(strlit "bo");Const(n2w 64)])=Some(ValWord(bo+n2w 64)%w)).
{ cbn[eval lookup_kvar extra.OPT_MMAP];rewrite Bo;reflexivity. }
cbn[Ylfj extra.OPT_MMAP]in Vals.
destruct(eval s(panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 56)])))as[x|]eqn:A;[|discriminate Vals].
destruct(eval s(panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 64)])))as[y|]eqn:Ld;[|discriminate Vals].
destruct(eval s(loc "rqh"))as[o|]eqn:O;[|discriminate Vals].
rewrite(loaded_value s _ _ _ y Ad Cell Ld)in Vals;injection Vals as<-.
unfold lookup_code in Look;rewrite(proj1 M),Ylfp in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch goal with|- QbT.Ybq ?en _ _=>refine(Qdt6.Ylfo en M _)end.
intros name a u;cbn[eight rassoc];destruct(Qds.Yc8 name(strlit "n"))as[->|D];[|discriminate].
intros[= <-]L;change(Some(ValWord idx:panSem.v 64)=Some u)in L;injection L as<-.
change(0<=w2n idx/\ w2n idx<=8);lia.
Qed.
End Qdt7.
Module Qdt8.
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
Import QN QT QJ QU Qe0 QaQ QQ QS9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QagQ.
Import QY Qdt1 Qdt2 Qdsy Qden Qao QbT.
Local Lemma middle_arg {A B}(f:A->option B)x y z vs:OPT_MMAP f[x;y;z]=Some vs ->exists a b c,vs=[a;b;c] /\f y=Some b.
Proof.
cbn[OPT_MMAP];destruct(f x),(f y),(f z);try discriminate;intros[= <-];eauto 8.
Qed.
Definition indexed_site(x z:exp 64):=panLang.Call(Some(None,None)) (strlit "build_mpt_indexed") [x;Var Local(strlit "ntx");z].
Theorem counted_call {F} root(start s:state 64 F)x z limit update digest:reached root start(indexed_site x z)s ->mapped s -> (forall w,Ya s(strlit "ntx")w ->w2n w<=limit) ->YbZ root start(Yh guestFn_mpt_set)update ->YbZ root start(Yh guestFn_mpt_root)digest ->Ybq s(indexed_site x z) (YA(indexed_site x z)+ridge_work limit update digest).
Proof.
intros Site Map Small U R.
apply Ylfc;[exact Map|].
intros body ls rt Entry.
pose proof(reached_child _ _ _ _ _ _ Site(called_run _ _ _ _ _ _ _ Entry))as At.
destruct Entry as(vs&A&Look&Clock).
destruct(middle_arg _ _ _ _ _ A)as(a&b&c& -> &Ntx).
destruct(YdSa s _ _ _ _ _ _ _ _(proj1 Map)QS9.builder_decl Look)as(-> & -> & ->).
lazymatch type of At with reached _ _ _ ?st=>set(en:=st)in*end.
assert(Sz:YlfV en limit).
{ intros n Word;unfold en,Ya in Word;cbn[set_locals locals list.ZIP list.MAP List.map]in Word.
rewrite FLOOKUP_FUPDATE_LIST in Word;apply Small;unfold Ya;change(FLOOKUP(locals s)(strlit "ntx")=Some b)in Ntx;rewrite Ntx;exact Word. }
intros r t j;refine(Ylfg en limit update digest Map Sz _ _ en r t j(reached_root _ _)Map).
- intros u o v k P;exact(U u o v k(reached_trans _ _ _ _ _ _ At P)).
- intros u o v k P;exact(R u o v k(reached_trans _ _ _ _ _ _ At P)).
Qed.
End Qdt8.
Module Qdt9.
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
Import QaP QeQ Qay QbM Qao QT QN QQ Qds QrN QA0 QBr QdJJ Qjc QoT Q7t QbY Qq4 QJ Qhj Qfl Qwh QdPp QdKK QwD.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import QdPq QkT QG QaW QdSn QdSo Qdo7.
  Import Qdo8 Qcg QbY Qfl.
Import QY Qdsp Qdt4 Qdt3.
Import Qdsv Qdt5 Qdt7 Qdeo Qaf Qdt8 Qdt0 QdZf.
Definition indexed_fee:=counted_price.
Lemma shape q:YlfZ q=true ->exists x z,q=indexed_site x z.
Proof.
unfold YlfZ;intro E.
repeat match type of E with context[match ?v with _=>_ end]=>is_var v;destruct v;try discriminate E end.
apply andb_true_iff in E as[A B];apply bool_decide_spec in A,B;subst;eexists;eexists;reflexivity.
Qed.
Definition Ylfs(p:prog 64):option N:=if YlfZ p then Some(YA p+indexed_fee)else if YDL p then Some QdpA.bloom_call_price else if Ylfl p then Some Ylfq else None.
Local Abbreviation root:=YHG.
Theorem priced_local(base:state 64 HostMemory.HostMemory) (start:state 64 HostMemory.HostMemory)cost:reached QG.entry_call base root start ->Ylfh base ->mapped base ->Ylfb start ->YbZ root start(Yh guestFn_mpt_set)set_price ->YbZ root start(Yh guestFn_mpt_root)root_price ->YbZ root start Ylfk Ylfq ->YbZ root start YwW QdpA.bloom_call_price ->Yanx root start cost ->forall p n,region_quote Ylfs silent(known_env cost)p=Some n ->YbZ root start p n.
Proof.
intros Origin Price M Count U R0 Hash Bloom Calls p0 n0 Quote.
refine(Y2d Ylfs silent(known_env cost)(reached root start)(fun _=>true)_ _ p0 n0 _ _ Quote).
- intros p s q u _ _ R Step;exact(reached_child _ _ _ _ _ _ R Step).
- intros f ps p sh n D;unfold known_env;destruct(existsb(fun k=>bool_decide(f=k))Yanm)eqn:H.
+intros[= <-];apply existsb_exists in H as(k&Mem&Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+intro Q;apply(Ydr root start);exact(block_known_sound _ _ _ _ _ _ D Q).
- apply marked_regions_hold;intros q n Q s r t k At Ms E Ok W;unfold Ylfs in Q;destruct(YlfZ q)eqn:Pick.
{ injection Q as<-;pose proof(counted_path start s q(YN _ _(proj1 M)_ _ Origin)Count At Pick)as Size.
destruct(shape q Pick)as(x&z& ->);exact(bounded_call _ _ _ _ _ _ At Ms Size Origin Price r t k E Ok W). }
destruct(YDL q)eqn:Mk.
2:{ destruct(Ylfl q)eqn:Hq;[injection Q as<-|discriminate Q].
pose proof(reached_trans _ _ _ _ _ _ Origin At)as Site.
pose proof(Yc7 Ylfl _ _ _ _(proj1 M)Site Hq)as Is;change(List.In q(Ye1 Ylfl QG.entry_call))in Is;rewrite Ylfm in Is;destruct Is as[<-|[]].
exact(Hash s r t k At Ms E Ok W). }
injection Q as<-.
pose proof(reached_trans _ _ _ _ _ _ Origin At)as Site.
pose proof(Yc7 YDL _ _ _ _(proj1 M)Site Mk)as In;change(List.In q(Ye1 YDL QG.entry_call))in In;rewrite Yl2H in In;destruct In as[<-|[]].
exact(Bloom s r t k At Ms E Ok W).
- apply loops_checks,silent_checks.
Qed.
End Qdt9.
Module QdtA.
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
Import QaP QeQ Qay QbM QT QN QQ Qds QrN QA0 QBr QdJJ Qjc QoT Q7t QbY Qq4 QJ QrR Qhj Qfl Qwh QdPp QdKK QwD.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import QdPq QkT QG QdSn QdSo Qdo7.
  Import Qdo8 Qdeo Qdo9 Qcg Qcz QdZf Qden Qdso.
Import Qdsx.
Section Symbolic.
Variable Ylft:N.
Definition final_sites:=List.map strlit["build_block_access_list_rlp";"validate_block_access_list_gas_limit";"compute_state_root";"build_mpt_indexed"].
Hypothesis Ylfu:forall cost,region_quote Qdt9.Ylfs silent(Qdsv.known_env cost)YHG=Some(open_value cost(Ylft,final_sites)).
Definition Ylfv c:=open_value(YlfT c(YlfB 0)Qdma.YlXA) (Ylft,final_sites).
Definition allowance c:=Ylfv c+(4+YlfA).
Lemma Ylfw c n m:open_value(YlfT c n m)(Ylft,final_sites)=Ylft+(c(strlit "build_block_access_list_rlp")+(c(strlit "validate_block_access_list_gas_limit")+(m+(n+0)))).
Proof. reflexivity. Qed.
Section EndPrice.
Variable start:state 64 HostMemory.HostMemory.
Variable c:mlstring->N.
Let root:=QG.entry_call.
Hypothesis M:mapped start.
Hypothesis Hash:YbZ root start Qdt5.Ylfk Qdt7.Ylfq.
Hypothesis Bloom:YbZ root start YwW QdpA.bloom_call_price.
Hypothesis Calls:Yanx root start c.
Hypothesis U:YbZ root start(Yh guestFn_mpt_set)set_price.
Hypothesis R:YbZ root start(Yh guestFn_mpt_root)root_price.
Hypothesis Count:forall s,reached root start YHG s ->Qdt0.Ylfb s.
Hypothesis Both:Qdt3.Ylfh start.
Hypothesis Tails:Qdso.YlfC start.
Hypothesis Z:forall s,reached root start YHG s->mapped s->has_heap s->YbZ YHG s(Yh guestFn_compute_state_root)(Qdma.YlXB s).
Lemma Ylfx C:511000000000<=C ->Qdqx.finish_paid C root start YHG(allowance c).
Proof.
intros Big s At Map H r t j E Nt W.
pose proof(Qdt9.priced_local start s(YaIa c s)At Both M(Count s At) (YlfU start s At _ _ U) (YlfU start s At _ _ R) (YlfU start s At _ _ Hash) (YlfU start s At _ _ Bloom) (local_calls start c Calls Tails Z s At Map H)_ _(Ylfu(YaIa c s))s r t j(reached_root _ _)Map E Nt W)as Cost.
refine(N.le_trans _ _ _ Cost _).
unfold allowance,Ylfv,YaIa;rewrite !Ylfw.
set(n:=(room s+6)/8).
assert(B:n*8<=room s+6)by(unfold n;rewrite N.mul_comm;apply N.mul_div_le;discriminate).
pose proof(N.mul_le_mono_r _ _(room s)Big)as Rate.
unfold YlfB,Qdr4.ridge_work,YlfA,Qdma.YlXB,Qdma.YlX9;lia.
Qed.
End EndPrice.
End Symbolic.
End QdtA.
Module QdtB.
Import Q4x Qab.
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
Import Qas QT Qag QQ Qaf QJ QG Qaz Q4l Q7m Qae Q2O Qa9 Q4x Qad QAW QTJ Q3k Q2B Q2N Qti QlT Q0C Qcj6 QKs Q0l QN QaT Qc9j QVC Qat QdO Qq5 Qcpz Qcq5 Qcps Qcq6 QcqG QcqD Qq2 Q7r QPz QcqI QXq QdBx QdBy QdBz QdC9 QJ9 QtP QZ.
Import HostMemory.
Import QQj QWc QPv QVm QUK QAW QV2 QJ9 QqH QBj QBs.
Import QUQ QWk QVt QH9 QGa QWD Q7m.
Import Q9B.
Import Q69 Q2O QciA QM1 Qcj6 Qcng Qcnr Qcj9 QR3 QVQ Q4x.
Import QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal Qbw QgW Qhy QaX Qax QhI Qi7 QiW Qi5 Qb8 QiE QjQ QjT QjC QgC QfS Qbe QlT QJK QCf QlO QZ1 QiF Qnj Qha QgV Qkb QiP.
Import Qaz.
Import Qah Qaw QaB.
Import Qic.
Import QKL.
Import Qd0 QXL QRu QX6.
Import QYm.
Import QM4 QYB QfA QYO QT4 QtR Qp1 QbY Qak Qac QaI QeV QeP QdO Qab QdK Qe8 Qd5 QaQ QT Qag QU QlG QQ Qaf Qc4 QJ QN QaA QED Qat QiN QcM QZ Qas QG QY Qae Qai QaT Qad QDm Qtp QNq QWZ QmO QYJ QWm Q0M Qr1 Q0U Qa9.
Import Qc3n Qc3b Qagh Qc3c.
Import Qcpv Qcpt Qcpu.
Import Qcpy Qcq0 QTs QEc QUL Qcq4 Q4l QcjD Qcns QcjB QKs QVC Qcq6 QcqA QcqC Q0D QPq Qt5 QcqD Qcps Qcq5 Qcpz Qq5 Q7a QQb Qyj Qqh QtP QTJ Q3k QQf Q2B Q0C Qti Qc9j Q2N QpH Q7R QmH.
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
Import QZ QT Qag QU QKn QQ Qai Qaf QJ Qab QY Qat QG Qae Qa9.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QDm QcY4 QYX Qac.
Local Opaque evaluate guestAst.
Import QDm QQ Qad Qq5 QY9 Qcpr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdO Qqh QcM QJ Qae Qaw QaI Qai Qab QQ QG QN QT Qaf Qac Qad Qag QeP Qaz QlO QvG QfA QvP Qb8 QgC.
Open Scope N_scope.
Import QZ Qh5 QxA Qa9 Qat QaT Q3p QCB QIB Q38.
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
Import Qaf Qah Qe0 QJ SiteTracker QU QG QQ QN QT QY Qaw Qai Qad Qae Qax.
Import QZ Qag QbY Qak Qac Qdc QgI QaM Qab QY6 Qd0 QIB QaQ Q0N Q0Y.
Import Q0x ProtectedGlobal.
Import HostMemory.
Import Qag Q2Y Q4k Qat QCB QDX Q37.
Import Q1f Qas QJX QJs QOJ QkM Q5x Q42 QPa QPC QaB QbF Qfv Qby Q26 QTg Qnu Q5J Q5y Q5L ReceiptHistoryRelocationStep Q35 ReceiptHistoryCoveredDestroy Q4y QcG QkY Q3K Q1Z QFq QUm Q5c Q48 Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 Q5U Q5G Q36 QFu Q5w Q5V Q2F Q5s QXz Q5H Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r QqO QGc.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import Q4z QGI QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QuY QJc QkP Qd5 Q1L Qtp Qr1 Qc4 QlG.
Import alist.
Import QaA QdK Qe8 Qq9.
Import panLang.
Open Scope N_scope.
Import QDo QvG QBc Qxs QBb Qd3V QC6.
Open Scope N_scope.
Import QuY QgC QfS.
Local Opaque evaluate Yi guestAst.
Import Qcrl Qat.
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
Import QZ QT Qag QU Qah QQ QbF Qac Qai Qaf QJ Qnu QY QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q7A QaA QaM QcmW QcmU QaT Qaz Qas Qat Qhl Qad Qnu QkM Qccb Qab Q1K.
Import Q92 Qcqk QPa QchU QOJ Qby ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q06 Qbnb Qcqp QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqq Qcqr Qcqs Qcqt Qcqu Qcqw Qcqx Qcqy Qcqz Qcr0 Qcr1 Qcr2 Qcr3 Qcr4 Qcr5 Qcr6 Qcr7 Qcr8 Qcr9 QcrA QcrE QcrC Qcrm Q82 Qcmc QaM.
Import Q82 Qcrn Qcro Qwr Qab Qd2r Qd2s Qaw Qd2t Qxs QBb QBc QvG QVz QcG QN Q5S QHx QJ3 QX8 Qd2y QCD Qd2z Q8z Qd3Q Qae Qat QQk Qcsz Q7S QcsI QaT QcsE QcsH QSw QaI Qcn3 Q8k Qcn2 Qcn4 QmO QlT Qak Qac QA2 QR3 QfA Q7a QQ QGg QGs QqO Qti Qcnd Qcne QFF Qq5 QtP QVQ QJ9 QZ.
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
Import Qas QeN QT QU QH9 Qai QJ Qab QpH QqH QPv QBj QGa QQj QBs QN Qat QG Qaz QAW Qae QG2 QHj Qyp QaX.
Import extra.
Import QWc QmH QlO QVm QUK QV2 Qa9 QKs QBZ QdO QEc QUQ QTs QWk QVt QaT QWD QVg QH1 Qsj Qhv QqH Qayp Qag Qaf QY QEL QTJ Q5S QkM QA2 QtP Qq5 Q4l Qcox Qab QCD.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QEL QHx Qcsz QVg QA2 Qae QcsJ Q7S QGc QcsE QcsH.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QZ QT Qag QU Qtp QlG Qqh QQ Qai Qaf Qc4 QJ QN Qat QG Qae QaA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import Qr1 Qat Qa9 QZ QaQ QaM QY QJ Qab QQ Qac Qak Qad QaB QvP Qh5 QyK Qaf.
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
Import QaB QZ QaM QQ QbF Qac QJ Qfv QN QG Qak QUY.
Open Scope N_scope.
Import Qhv Qsj Qaz QQu QA2 QH1 QmO QpH QlT QqH Qq2 Qyj Qq5 QcM QC6 Qaw Qah Qti QmH QEL QRP QGg QFF QkP Qyo Qbw Qag Qb8 QfA Qcrt QEQ QW3 Qcrr QDX Qyp QqO QGs QQk Qcs4 QcsL Qcs3 QPI QuY Qd5 QSB Qcsy Qcss QvG QHx QzJ QaI QY QkV.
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
Import QG QN Qai QQ QZ QaM Qb8 QqO QcJ Qak QJ Qab QyK QDo Qct6 QFH QX8 Qxs Q8W.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qq2 QuY Qaw Qah Qac QcvP QcvQ QAk QEQ QPI QVg Qhv Qsj QfA QW3 QDX Qd2o QQk Qd2p Qd3R Qd3Q Q8z Qd2n Q52 Q9D Qd2m Qd3U QJ3 QDo QvG Qxs QBb QBc Qd2z Qc4 QCD QHx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdO Qqh QcM QJ Qae Qaw QaI Qai Qab QQ QG QN QT Qaf Qac Qad Qag QeP Qaz QlO QvG QfA QvP Qb8 QgC.
Open Scope N_scope.
Import QZ Qh5 QxA Qa9 Qat QaT Q3p QCB QIB Q38.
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
Import Qaf Qah Qe0 QJ SiteTracker QU QG QQ QN QT QY Qaw Qai Qad Qae Qax.
Import QZ Qag QbY Qak Qac Qdc QgI QaM Qab QY6 Qd0 QIB QaQ Q0N Q0Y.
Import Q0x ProtectedGlobal.
Import HostMemory.
Import Qag Q2Y Q4k Qat QCB QDX Q37.
Import Q1f Qas QJX QJs QOJ QkM Q5x Q42 QPa QPC QaB QbF Qfv Qby Q26 QTg Qnu Q5J Q5y Q5L ReceiptHistoryRelocationStep Q35 ReceiptHistoryCoveredDestroy Q4y QcG QkY Q3K Q1Z QFq QUm Q5c Q48 Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 Q5U Q5G Q36 QFu Q5w Q5V Q2F Q5s QXz Q5H Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r QqO QGc.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import Q4z QGI QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QuY QJc QkP Qd5 Q1L Qtp Qr1 Qc4 QlG.
Import alist.
Import QaA QdK Qe8 Qq9.
Import panLang.
Open Scope N_scope.
Import QDo QvG QBc Qxs QBb Qd3V QC6.
Open Scope N_scope.
Import QuY QgC QfS Qd3W Qd3k QTO Qhv Qq2 QPz QXq QKn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3l QDo QvG Q1L Qd3W Q9C QTi Qhv QPI QUh QdK QkP QSB QcIL Q5P QuY Qsj Qq2 Qd5 Qe8 Qac QQ.
Import QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal Qbw QgW Qhy QaX Qax QhI Qi7 QiW Qi5 Qb8 QiE QjQ QjT QjC QgC QfS Qbe QmH QlT QJK QCf QlO QZ1 QiF Qnj Qha QgV Qkb QiP QPq.
Import Qaz Qai.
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
Import Qaw QZ QaB QeP QcM.
Import alignment.
Import Qic.
Import extra.
Import option.
Import Qas Qt5.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKL.
Import Qd0 QXL QRu QX6.
Import QYm.
Import QNq QM4 QYB QfA QYO QT4 QtR Qp1 QbY Qak Qac QaI QeV QeP QdO Qab QdK Qe8 Qd5 QaQ QT Qag QU QlG QQ Qaf Qc4 QJ QN QaA QED Qat QiN QcM QZ Qas QG QY Qa9 Qae Qai QaT Qad Qr1 QDm Qqh Qtp.
Import HostMemory.
Import Qt5 QNq QWZ QmO QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qr1 Q0U Qa9 Qqh QQb QcqP QcM QG QJ QN QT QU QQ Qac QY Qaw Qah Qaf Qai QaI Qak QdK QbY Qp1 QlG Qc4 QtR QAV QZ Qae Qad QeV QxA Qh5 QcqL QcqM QCg.
Import QPz Qc4 QAV QtR Qp1 Qq2 QY9 QcqI.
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
Import QdO Qqh QcM QJ Qae Qaw QaI Qai Qab QQ QG QN QT Qaf Qac Qad Qag QeP Qaz QlO QvG QfA QvP Qb8 QgC.
Open Scope N_scope.
Import QZ Qh5 QxA Qa9 Qat QaT Q3p QCB QIB Q38.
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
Import Qaf Qah Qe0 QJ SiteTracker QU QG QQ QN QT QY Qaw Qai Qad Qae Qax.
Import QZ Qag QbY Qak Qac Qdc QgI QaM Qab QY6 Qd0 QIB QaQ Q0N Q0Y.
Import Q0x ProtectedGlobal.
Import HostMemory.
Import Qag Q2Y Q4k Qat QCB QDX Q37.
Import Q1f Qas QJX QJs QOJ QkM Q5x Q42 QPa QPC QaB QbF Qfv Qby Q26 QTg Qnu Q5J Q5y Q5L ReceiptHistoryRelocationStep Q35 ReceiptHistoryCoveredDestroy Q4y QcG QkY Q3K Q1Z QFq QUm Q5c Q48 Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 Q5U Q5G Q36 QFu Q5w Q5V Q2F Q5s QXz Q5H Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r QqO QGc.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import Q4z QGI QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QuY QJc QkP Qd5 Q1L Qtp Qr1 Qc4 QlG.
Import alist.
Import QaA QdK Qe8 Qq9.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3R Qd2y QvG QBc QkV Qd2p Qd2m Qd3o QDo QCD Qhv Qsj QTi QHx QcJ.
Import Qd3t Q8z Qd3q Qd3p Qd3n Qd3m Qd3l Q52 Q9D Qd3U Qd3W Qxs QBb Qd3V Q7r QcvZ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdCB QdC7 QdEh QdEp Qd3u QdEg.
Import Qd3P Qd3U QBb QTC Q1r QBc Qd3m QdBz QdC8 QdCC QdCD QdCE Qc3Z QtT QtV QcqI.
Import QN QT QJ Qaf QaM Qag ProtectedGlobal.
Import QaA QQ QY Qbw Qhy Qad Qah QaT QG Qaw QU Qax Qac Qak QaX QeV Qd5 Qe8 Qab QdK Qc4 QaI Qai QaYc QaNd QaYu QlG.
Import QaYw Qp1.
Import Qc3m.
Import Qc3o Qc3k QaZc QiE QaYF Qae QeP Qc3l Qc3j.
Import Qaay Qc3W QCg Qc3T Qc3Y Qc3X Qc3c Qc3q QZ Qlc Qdc Qc3p QcM.
Import QkP Qd0 Qfv QatF QaB Q4Z Qr5 QKn QxA Qc3x Qc3n Qc3b Qhv QcvZ QXq QcqK QPz QcqJ QcJ Qyo QdEZ QdEY QTO QgW QdEa QdEb QdG8 QcqD Qyj Qqh Qb8.
Import QdO QFD Qc3w Qc3a Qc3r Qc3s Qayp QWm QcYC QlT QQb Qq2 Qq5 QY9 Qc3v QtP QcqH.
Import QdCA QcqG Qcps QdSf QdSg QdSh QdSi QdSj.
Local Opaque evaluate Yi guestAst.
Import QaZR Qax Q5j.
Strategy opaque[Yo0 sys_allowed].
Ltac base_const:=lazymatch type of @YhRw with context[base_addr _=n2w ?c]=>c end.
Local Definition sourceBase:N:=ltac:(let c:=base_const in exact c).
Local Abbreviation checked:=(Yh guestFn_process_checked_system_transaction).
Local Abbreviation unchecked:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation checked_body:=checked.
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Local Abbreviation Yg5:=(Yh guestFn_process_general_purpose_requests).
  Definition phase_start(start s0:S)bo arr pl rows n bs cell raw stable rcs:=w2n bs+80<=w2n(YE bs) /\w2n bs+80<=w2n bo/\ YwH start bo arr pl rows n bs cell raw stable rcs s0/\Y2L s0 bo arr.
Lemma phase_apart(start s0 s:S)bo arr pl rows n bs cell raw stable rcs:phase_start start s0 bo arr pl rows n bs cell raw stable rcs ->YQg start bo arr pl rows n bs cell raw stable rcs s0 s ->Y2L s bo arr.
Proof.
intros(_&_&L&A)St b len J.
exact(A b len(proj2(Yl1o _ _ _ _ _ _ _ _ _ _ _ s0 s L St b len)J)).
Qed.
Section Kept.
Context(start:S)(bo arr pl rows n bs cell raw stable rcs:word 64)(s0:S).
Hypothesis Geo:phase_start start s0 bo arr pl rows n bs cell raw stable rcs.
  Definition band_state(s:S):=Ylr start s bo arr pl rows n bs cell/\YQg start bo arr pl rows n bs cell raw stable rcs s0 s.
Local Abbreviation R s:=(band_state s).
Lemma band_state_frame(s t:S):mapped s ->Yj t=Yj s ->R s ->R t.
Proof.
intros M E(A&St);destruct Geo as(KeyLo&BoLo&L&_).
destruct(Yl1s start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo s t M E A(proj1 St))as(B&St2).
exact(conj B(YZC _ _ _ _ _ _ _ _ _ _ _ s0 s t L St St2)).
Qed.
Local Abbreviation level s:=(forall hp,Yn s hp ->aligned 3 hp).
Lemma alloc_band_state s t rv:mapped s ->Ya s(strlit "n")(n2w 8) ->level s ->evaluate(Yh guestFn_alloc,s)=(Some(panSem.Return rv),t) ->R s ->R t.
Proof.
intros M Arg Al Run(Cat&St);destruct Geo as(KeyLo&BoLo&L&_).
pose proof Cat as(((_& (idx&Journal) &_) &_) &_).
destruct Journal as(h&key&log&hdr&tab&H&_&_&_&_&_&_&_& (_&_& (q&Q&Fit&Hi) &_) &_).
unfold Yn in H;rewrite H in Q;injection Q as<-.
destruct(Yd8 s t(n2w 8)rv(proj1 M)Arg Run)as(p&Ptr&Grow&Limit&Out&Mem&G).
rewrite H in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
enough(X:Ylr start t bo arr pl rows n bs cell/\YQg start bo arr pl rows n bs cell raw stable rcs s t)by exact(conj(proj1 X)(YZC _ _ _ _ _ _ _ _ _ _ _ s0 s t L St(proj2 X))).
refine(Yl1r start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo s t h(Yac h(n2w 8))M H _ _ _ D B _ _ Cat(proj1 St)).
- unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity.
- specialize(Grow Hi);lia.
- intros _;exact(Al h H).
- intros a _ _ _;exact(f_equal(fun m=>m a)Mem).
- intros name Member;rewrite G,FLOOKUP_UPDATE.
assert(name<>strlit "heap_ptr").
{ revert Member;clear;intros J ->;revert J;vm_compute;intuition discriminate. }
destruct(decide _);congruence.
Qed.
Lemma checked_ready_forward_band ready wrapper:mapped ready ->level ready ->follows_route Y7b YL1 ready YT9 wrapper ->R ready ->R wrapper.
Proof.
intros M Al Route Cat;pose proof(proj1 M)as C.
destruct Route as(p&mid& [= <-] &Step&q&after& [= <-] &Entry&_& ->).
change(child_run(Seq Ycvz Ycw0)ready Ycw0 mid)in Step;inversion Step;subst.
match goal with H:evaluate(Ycvz,_)=(None,_) |- _=>apply Ycw1 in H;subst end.
change(child_run(DecCall(strlit "empty")One(strlit "alloc")[panLang.Const(n2w 8)]YOD)ready YOD wrapper)in Entry.
inversion Entry;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Tick)end.
all:change(Some[ValWord(n2w 8)]=Some vs)in Args;injection Args as<-.
all:assert(Fn:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity);unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look].
- injection Look as Bad _ _;discriminate Bad.
- injection Look as BodyEq LocEq RtEq;subst.
lazymatch goal with Run:evaluate(_,?en)=(Some(panSem.Return ?rv),?fin) |- _=>change(evaluate(Yh guestFn_alloc,en)=(Some(panSem.Return rv),fin))in Run;assert(Se:R en)by(exact(band_state_frame ready en M eq_refl Cat));pose proof(alloc_band_state en fin rv M eq_refl Al Run Se)as Last;eapply(band_state_frame fin _(YI _ _ _ _ Run M));[reflexivity|exact Last]end.
Qed.
Definition ext_keeps_band s lower:=forall e fin rv,YI2 s e ->reached checked s ext e ->evaluate(ext,e)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->R s ->R fin/\level fin.
Theorem checked_prefix_band s sys lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->ext_keeps_band s lower ->reached QG.entry_call start checked s ->reached checked s unchecked sys ->lower<=clock sys ->R s ->R sys.
Proof.
intros M B U P Ext At Visit Cut Cat.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YhQt s sys Ms Visit)as(wrapper&Way&Last).
pose proof(YhR6 wrapper sys(YN _ _(proj1 Ms)_ _(YdD _ _ _ _ _ Way))Last)as Exit.
pose proof(Yas _ _ _ _ Last)as Cw.
rewrite<-forward_site_shape in Way.
change(follows_route(seq_second::binding_tail::Y7b) (Seq Qq9.fresh_tx_call Ycv0)s YT9 wrapper)in Way.
destruct Way as(b&mid& [= <-] &First&q&z& [= <-] &Binding&Rest).
pose proof(reached_child _ _ _ _ _ _(reached_root checked s)First)as MidPath.
inversion First;subst.
change(child_run(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]YL1)mid YL1 z)in Binding.
pose proof(path_mapped _ _ _ _ Ms MidPath)as Mm.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))by(vm_compute;reflexivity).
assert(FreshAt:reached QG.entry_call start Qc4.fresh_tx_call s)by(eapply reached_child;[exact At|apply seq_left_run]).
assert(MidCut:lower<=clock mid).
{ pose proof(YdD _ _ _ _ _ Rest)as W.
pose proof(Yas _ _ _ _ W);pose proof(Yas _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ mid)Binding));lia. }
inversion Binding;subst;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as Ent;destruct E as(vs&Args&Look&Tick)end.
all:pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mm)Fn Look)as Eq.
- discriminate Eq.
- subst.
lazymatch goal with Run:evaluate(ext,?en)=(Some(panSem.Return ?rv),?fin) |- _=>assert(EAt:reached checked s ext en)by(eapply reached_child;[exact MidPath|eapply bound_run;exact Ent]);pose proof(Yas _ _ _ _(YdD _ _ _ _ _ Rest))as Time;change(clock wrapper<=clock fin)in Time;assert(Direct:YI2 s en)by(unfold YI2;eexists mid,_,_;split;[eassumption|split;[exact Ent|reflexivity]]);destruct(Ext en fin rv Direct EAt Run ltac:(lia)Cat)as(Done&Level);pose proof(YI _ _ _ _ Run(path_mapped _ _ _ _ Ms EAt))as Mf;lazymatch type of Rest with follows_route _ _ ?ready _ _=>assert(Rc:R ready)by(exact(band_state_frame fin ready Mf eq_refl Done));assert(Mr:mapped ready)by(exact Mf);pose proof(checked_ready_forward_band ready wrapper Mr Level Rest Rc)as Wc;exact(band_state_frame wrapper sys(path_mapped _ _ _ _ Mr(YdD _ _ _ _ _ Rest))Exit Wc)end end.
Qed.
End Kept.
Theorem checked_return_band input ctxt d0 k entry t lower v bo arr pl rows n bs cell raw stable rcs s0 cap:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some d0 ->let start:=set_clock k d0 in phase_start start s0 bo arr pl rows n bs cell raw stable rcs ->reached QG.entry_call start checked entry ->evaluate(checked,entry)=(Some(panSem.Return v),t) ->lower<=clock t ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->ext_keeps_band start bo arr pl rows n bs cell raw stable rcs s0 entry lower -> (forall en fin rv,reached checked entry unchecked en ->evaluate(unchecked,en)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->YrF en bo arr cap ->band_state start bo arr pl rows n bs cell raw stable rcs s0 en ->YrF fin bo arr cap/\band_state start bo arr pl rows n bs cell raw stable rcs s0 fin) ->YrF entry bo arr cap ->band_state start bo arr pl rows n bs cell raw stable rcs s0 entry ->YrF t bo arr cap/\band_state start bo arr pl rows n bs cell raw stable rcs s0 t.
Proof.
intros D start Geo Root Run Cut U P Ext Return(idx&Small&Table)C.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst d0 D)|exact(YQ guestAst _ d0 D)]).
destruct(YhR1 entry t v Run)as(w&last&Way&Body&Frame&Clock).
pose proof(YdD _ _ _ _ _ Way)as WayR.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root WayR))as Mw.
destruct(YhRt w last v Mw Body)as(en&fin&rv&Local&Eval&EntryFrame&FinFrame&SameClock).
pose proof(reached_trans _ _ _ _ _ _ WayR Local)as Reach.
pose proof(evaluate_clock _ _ _ _ Eval)as Time.
assert(Ce:band_state start bo arr pl rows n bs cell raw stable rcs s0 en).
{ exact(checked_prefix_band start bo arr pl rows n bs cell raw stable rcs s0 Geo entry en lower M(Yaa _ _ _ D)U P Ext Root Reach ltac:(lia)C). }
pose proof(YhR3 input ctxt d0 k entry w last v bo arr idx lower D Root Way Body ltac:(lia)U P Table)as Ordered.
rewrite<-forward_site_shape in Way.
pose proof(YhQm input ctxt d0 k entry w lower bo arr idx D Root Way ltac:(pose proof(evaluate_clock _ _ _ _ Body);lia)U P Ordered)as Tw.
assert(Te:YrF en bo arr cap).
{ exists idx;split;[exact Small|].
exact(Ye6Y w en bo arr idx(f_equal memory EntryFrame)(f_equal globals EntryFrame) (f_equal memaddrs EntryFrame)(f_equal be EntryFrame)Tw). }
destruct(Return en fin rv Reach Eval ltac:(lia)Te Ce)as(Tf&Cf).
assert(Final:Yj t=Yj fin)by(now rewrite Frame).
split;[exact(counted_same bo arr fin t cap(f_equal memory Final)(f_equal globals Final)(f_equal memaddrs Final)(f_equal be Final)Tf)|].
exact(band_state_frame start bo arr pl rows n bs cell raw stable rcs s0 Geo fin t(YI _ _ _ _ Eval(path_mapped _ _ _ _ Mw Local))Final Cf).
Qed.
Definition only_memcpy(f:mlstring):=bool_decide(f=strlit "memcpy").
Lemma memcpy_heap:forallb(entry_ok(strlit "heap_ptr")only_memcpy)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma payload_heap:keeps_key(strlit "heap_ptr")only_memcpy QaZR.YcxX=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma append_leaves_aligned(s t:S)ret:mapped s ->evaluate(Yh guestFn_requests_append,s)=(Some(panSem.Return ret),t) ->forall hp,Yn t hp ->aligned 3 hp.
Proof.
intros M Run hp Hp.
change(evaluate(DecCall(strlit "blob")One(strlit "alloc")[QaZR.YcxV]QaZR.YcxX,s)=(Some(panSem.Return ret),t))in Run.
destruct(Qax.Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&val&z&fin&Args&Look&Call&Payload& ->).
cbn[extra.OPT_MMAP]in Args.
destruct(eval s QaZR.YcxV)as[size|]eqn:Sz;[|discriminate Args].
injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yey in Look;destruct(_&&_)%bool eqn:Shape in Look;[injection Look as<- <- <-|discriminate Look].
assert(Word:exists w,size=ValWord w).
{ revert Sz;unfold QaZR.YcxV;clear;intro Sz;cbn[eval extra.OPT_MMAP]in Sz;repeat match type of Sz with context[match ?x with _=>_ end]=>destruct x;try discriminate Sz end;injection Sz as<-;eexists;reflexivity. }
destruct Word as(w& ->).
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Yd8 en z w val(proj1 M)eq_refl Call)as(p&_&_&_&_&_&Gb)end.
set(b:=set_var(strlit "blob")val(set_locals(locals s)z))in*.
assert(Mb:mapped b)by(exact(YI _ _ _ _ Call M)).
pose proof(Yao(strlit "heap_ptr")only_memcpy memcpy_heap(QaZR.YcxX,b)(proj1 Mb)payload_heap _ _ Payload)as Kh.
cbn[snd]in Kh;unfold Yn in Hp.
change(FLOOKUP(globals fin)(strlit "heap_ptr")=Some(ValWord hp))in Hp.
rewrite Kh in Hp;change(globals b)with(globals z)in Hp;rewrite Gb,FLOOKUP_UPDATE in Hp.
injection Hp as<-;exact(Qmv.YmB _ _).
Qed.
  Lemma guarded_append_aligned(s t:S)bo arr cap g args:mapped s ->cap<8 ->YrF s bo arr cap ->(forall hp,Yn s hp ->aligned 3 hp) ->evaluate(If g(panLang.Call(Some(None,None))(strlit "requests_append")args)panLang.Skip,s)=(None,t) ->forall hp,Yn t hp ->aligned 3 hp.
Proof.
intros Ms _ _ Al Run hp Hp.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:Flag;[|rewrite evaluate_eqn in Run;injection Run as<-;exact(Al hp Hp)].
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "requests_append")=Some([(strlit "type_byte",One);(strlit "data",One);(strlit "n",One)],(Yh guestFn_requests_append,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
exact(append_leaves_aligned(set_locals ls(dec_clock s))z rv Ms Body hp Hp).
Qed.
Section Walk.
Context(start:state 64 HostMemory.HostMemory)(lower:N)(bo arr pl rows n bs cell raw stable rcs:word 64)(s0:S).
Hypothesis M:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis KeyLo:w2n bs+80<=w2n(YE bs).
Hypothesis BlockLow:w2n(YE bs)<=w2n bo.
Hypothesis PlBo:w2n pl+64<=w2n bo.
Hypothesis Geo:phase_start start s0 bo arr pl rows n bs cell raw stable rcs.
Local Abbreviation K s:=(band_state start bo arr pl rows n bs cell raw stable rcs s0 s).
Local Abbreviation counted s cap:=(YrF s bo arr cap).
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
unfold call in Run;destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "requests_append")=Some([(strlit "type_byte",One);(strlit "data",One);(strlit "n",One)],(Yh guestFn_requests_append,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(EnCount:counted en cap)by exact(counted_same bo arr s en cap eq_refl eq_refl eq_refl eq_refl Count).
assert(Bound:forall idx,YE9 en bo arr idx ->w2n idx<8)by(intros idx J;pose proof(YhRq en bo arr cap idx EnCount J);lia).
pose proof(k_frame s en Ms eq_refl(conj A St))as(Aen&Sen).
pose proof(Yl1u start en z bo arr pl rows n bs cell raw stable rcs rv Ms PlBo BlockLow KeyLo Bound Al AlT Body(phase_apart start s0 en bo arr pl rows n bs cell raw stable rcs Geo Sen)Aen(proj1 Sen))as St2.
pose proof(Yj9N start en z bo arr pl rows n bs cell rv Ms PlBo BlockLow KeyLo Bound Al Body Aen)as Az.
refine(k_frame z(set_locals(locals s)z)(YI _ _ _ _ Body Ms)eq_refl(conj Az _)).
exact(YZC _ _ _ _ _ _ _ _ _ _ _ s0 en z(proj1(proj2(proj2 Geo)))Sen St2).
Qed.
Definition tail_ok cap(p:prog 64):=forall(s t:state 64 HostMemory.HostMemory)v,reached QG.entry_call start p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->lower<=clock t ->counted s cap ->K s ->counted t 8/\ K t.
Lemma tail_guard cap g args q:cap<8 ->tail_ok(cap+1)q ->tail_ok cap(Seq(If g(panLang.Call(Some(None,None))(strlit "requests_append")args)panLang.Skip)q).
Proof.
intros Small Tail s t v At Run Cut C V;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YaG(If g(panLang.Call(Some(None,None))(strlit "requests_append")args)panLang.Skip)q s t v eq_refl Run)as(u&First&Rest).
assert(AtG:reached QG.entry_call start(If g(panLang.Call(Some(None,None))(strlit "requests_append")args)panLang.Skip)s)by(eapply reached_child;[exact At|apply seq_left_run]).
assert(AtQ:reached QG.entry_call start q u)by(eapply reached_child;[exact At|apply seq_right_run;exact First]).
refine(Tail u t v AtQ Rest Cut(YhR7 s u bo arr cap g args Ms Small C First) (guarded_append_band s u cap g args Ms Small C _ V First)).
exact(request_heap_aligned start s(If g(panLang.Call(Some(None,None))(strlit "requests_append")args)panLang.Skip)M Base ltac:(vm_compute;reflexivity)AtG).
Qed.
Hypothesis Checked:forall cap(s t:state 64 HostMemory.HostMemory)rv,cap<=4 ->reached QG.entry_call start checked_body s ->evaluate(checked_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->counted s cap ->K s ->counted t cap/\K t.
Lemma tail_checked cap k args q:cap<=4 ->tail_ok cap q ->tail_ok cap(DecCall k One(strlit "process_checked_system_transaction")args q).
Proof.
intros Small Tail s t v At Run Cut C V;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&rv&mid&last&Args&Look&AtC&Body&AtQ&Rest&Fr&Cl).
assert(Fn:FLOOKUP Yi(strlit "process_checked_system_transaction")=Some([(strlit "target",One)],(checked_body,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
assert(Tm:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Rest)as Q;change(clock last<=clock mid)in Q;lia).
destruct(Checked cap _ mid rv Small AtC Body Tm(count_frame s(set_locals ls(dec_clock s))cap eq_refl C)(k_frame s(set_locals ls(dec_clock s))Ms eq_refl V))as(Cm&Vm).
pose proof(YI _ _ _ _ Body Ms)as Mm.
pose proof(Tail _ last v AtQ Rest ltac:(lia)(count_frame mid(set_var k rv(set_locals(locals s)mid))cap eq_refl Cm)(k_frame mid(set_var k rv(set_locals(locals s)mid))Mm eq_refl Vm))as Vl.
exact(conj(count_frame last t 8 Fr(proj1 Vl)) (k_frame last t(YI _ _ _ _ Rest Mm)Fr(proj2 Vl))).
Qed.
Lemma tail_return cap e:cap<=8 ->tail_ok cap(panLang.Return e).
Proof.
intros Lim s t v At Run Cut C V;split;[|exact(k_frame s t(path_mapped _ _ _ _ M At)(Ykz _ _ _ _ Run)V)].
apply(count_frame s t 8(Ykz _ _ _ _ Run));destruct C as(i&Hi&St);exists i;split;[lia|exact St].
Qed.
Lemma tail_requests:tail_ok 0 YqX.
Proof.
let p:=eval vm_compute in YqX in change YqX with p.
repeat first[apply tail_guard;[lia|]|apply tail_checked;[lia|]|apply tail_return;lia].
Qed.
Lemma request_body_keeps_band(s t:state 64 HostMemory.HostMemory)v:reached QG.entry_call start Yg5 s ->evaluate(Yg5,s)=(Some(panSem.Return v),t) ->lower<=clock t ->counted s 0 ->K s ->counted t 8/\ K t.
Proof.
intros At Run Cut C V;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ At Run)as(x1&z1&_&A1&E1& ->).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A1 E1)as(x2&z2&_&A2&E2& ->).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A2 E2)as(x3&z3&_&A3&E3& ->).
lazymatch type of A3 with reached _ _ _ ?st=>set(s1:=st)in*end.
assert(Ms1:mapped s1)by exact Ms.
assert(V1:K s1)by exact(k_frame s s1 Ms eq_refl V).
assert(C1:counted s1 0)by exact(count_frame s s1 0 eq_refl C).
destruct(Yfw _ _ _ _ _ _ _ _ _ _ A3 E3)as(vs&pc&ls&rt&value&fin&last&Args&Look&_&Body&AtQ&Rest&Fr&Cl).
change(Some[ValWord(n2w 8)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
assert(LsN:FLOOKUP ls(strlit "n")=Some(ValWord(n2w 8))).
{ unfold lookup_code in Look;rewrite(proj1 Ms1),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as _<- _;reflexivity|discriminate Look]. }
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms1)Fn Look)as ->.
lazymatch type of Body with evaluate(_,?e)=_=>destruct(Yd8 e fin(n2w 8)value(proj1 Ms1)LsN Body)as(hp&H&Grow&Hi& -> &Mem&G)end.
pose proof V1 as((((_& (idx&Journal) &_) &_) &_) &St1).
pose proof Journal as(old&key&lg&owner&tab&Ptr&_&_&_&_&_&_&BoArr&Out&_).
destruct Out as(_&_& (base&Pb&End&Lim) &_).
change(Yn s1 hp)in H;unfold Yn in H,Ptr;rewrite H in Ptr,Pb;injection Ptr as<-;injection Pb as<-;specialize(Grow Lim).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ AtQ Rest)as(y1&w1& [= <-] &B1&F1& ->).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ B1 F1)as(y2&w2& [= <-] &B2&F2& ->).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ B2 F2)as(y3&w3& [= <-] &B3&F3& ->).
lazymatch type of B3 with reached _ _ _ ?st=>set(en:=st)in*end.
assert(Men:mapped en)by exact(path_mapped _ _ _ _ M B3).
assert(Inv:Yd3F s1 en hp).
{ exists hp,(n2w 0),(n2w 0),(Yac hp(n2w 8)).
split;[unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split;[unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split;[unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split]]].
- constructor;change(w2n(n2w 0:word 64))with 0 in*;lia.
- split;[exact G|intros a _;exact(f_equal(fun m=>m a)Mem)]. }
change(evaluate(Seq QaYw.request_loop YqX,en)=(Some(panSem.Return v),w3))in F3.
assert(Split:exists u,evaluate(QaYw.request_loop,en)=(None,u) /\evaluate(YqX,u)=(Some(panSem.Return v),w3)).
{ rewrite evaluate_eqn in F3;cbn[evaluate_body]in F3;rewrite fix_clock_evaluate in F3.
destruct(evaluate(QaYw.request_loop,en))as[[x|]u]eqn:Loop in F3.
- pose proof(YfU QaYw.request_loop ltac:(vm_compute;reflexivity)_ _ _ Loop)as Flow;injection F3 as -> <-;exact(False_rect _ Flow).
- exists u;exact(conj Loop F3). }
destruct Split as(u&Loop&Tail).
destruct(YhRg HostMemory.HostMemory s1 en u hp Men Inv Loop)as(d&used&cap&next&_&_&_&Bounds&Frame).
destruct(evaluate_invariants _ _ _ _ Loop)as(Dom&_&Byte&_).
destruct(evaluate_invariants _ _ _ _ Body)as(DomA&_&ByteA&_).
assert(AtU:reached QG.entry_call start YqX u)by(eapply reached_child;[exact B3|apply seq_right_run;exact Loop]).
assert(DomU:memaddrs u=memaddrs s1)by exact(eq_trans Dom DomA).
assert(ByteU:be u=be s1)by exact(eq_trans Byte ByteA).
assert(Cu:counted u 0).
{ destruct C1 as(j&Small&State);exists j;split;[exact Small|].
apply(Yd3G s1 u bo arr j hp next H State Frame);[destruct Bounds;lia|exact DomU|exact ByteU]. }
destruct Frame as(Globals&Keep).
assert(Top:Yn u next)by(unfold Yn;rewrite Globals,FLOOKUP_UPDATE;reflexivity).
assert(Alv:aligned 3 hp)by(lazymatch type of A3 with reached _ _ ?site _=>exact(request_heap_aligned start s1 site M Base ltac:(vm_compute;reflexivity)A3 hp H)end).
assert(Vu:K u).
{ pose proof Geo as(_&BoLo&L&_).
enough(X:Ylr start u bo arr pl rows n bs cell/\YQg start bo arr pl rows n bs cell raw stable rcs s1 u)by exact(conj(proj1 X)(YZC _ _ _ _ _ _ _ _ _ _ _ s0 s1 u L St1(proj2 X))).
refine(Yl1r start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo s1 u hp next Ms1 H Top _ _ DomU ByteU _ _(proj1 V1)(proj1 St1)).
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
Theorem request_vectors_kept input ctxt s0 k high b s t v bo arr pl rows n bs cell raw stable rcs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start high ->YB QG.entry_call start high ->YbI start high ->Yl1g start bo arr pl rows n bs cell raw stable rcs ->reached QG.entry_call start YaM b ->reached YaM b Yg5 s ->evaluate(Yg5,s)=(Some(panSem.Return v),t) ->high+1<=clock t ->Yl s bo 64=panSem.Word(n2w 0) ->Ylr start s bo arr pl rows n bs cell ->YwH start bo arr pl rows n bs cell raw stable rcs s ->Y2L s bo arr ->YrF t bo arr 8/\ Ylr start t bo arr pl rows n bs cell/\YQg start bo arr pl rows n bs cell raw stable rcs s t.
Proof.
intros D start U0 P0 Seeds VecAt Rb0 Path Run Cut Zero State Loop Apart.
pose proof(Yvd input ctxt s0 k high D U0 P0 Seeds)as Systems.
pose proof(Yl1y input ctxt s0 k high D U0 P0 Seeds)as Vectors.
destruct VecAt as(Places&first&Rfirst&CatFirst&Praw&Pstable&Prcs).
pose proof Places as(b1&Rb&Pl&Ws&Bs&Sw&Low&SpPl&KeyLo&BoLo).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
pose proof(YeT start b b1(proj1 M)Rb0 Rb)as<-.
pose proof(YeT start b first(proj1 M)Rb0 Rfirst)as<-.
assert(U:YC QG.entry_call start(high+1)).
{ intros p st f args bd ls sh Full R Call Entry Time A0;exact(U0 p st f args bd ls sh Full R Call Entry ltac:(lia)A0). }
assert(P:YB QG.entry_call start(high+1)).
{ intros tag st scratch frame R Time X Y;exact(P0 tag st scratch frame R ltac:(lia)X Y). }
pose proof(reached_trans _ _ _ _ _ _ Rb Path)as At.
assert(Tb:high+1<=clock b)by(pose proof(Yas _ _ _ _ Path);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(Ymg input ctxt s0 k b(high+1)D U P Tb Rb)as(pl0&_&_&_&_&Order&_&Pl0&_).
assert(pl0=pl)by(unfold Ya in Pl,Pl0;rewrite Pl in Pl0;injection Pl0 as E;exact(eq_sym E));subst pl0.
pose proof(proj1(proj1 State))as Cat.
assert(Dim:w2n(YE bs)+64<=w2n bo/\w2n pl+64<=w2n bs).
{ pose proof Cat as((Bs1&_&PlB&_) & (idx&h&key&j&block&tab&_&Sk&J1&_&_&K1&K2&K3&_) &_).
destruct(request_output_ancestor start s(proj1 M)At)as(out&Out&Site).
destruct(Yo3 input ctxt s0 k out Yg5 s D Out Site)as(bs0&Bs0&Ad).
rewrite Bs1 in Bs0;injection Bs0 as<-;rewrite Ad in Sk;injection Sk as<-.
split;[lia|exact PlB]. }
destruct Dim as(G1&G3).
assert(Geo:phase_start start s bo arr pl rows n bs cell raw stable rcs)by exact(conj KeyLo(conj BoLo(conj Loop Apart))).
assert(Ks:band_state start bo arr pl rows n bs cell raw stable rcs s s)by exact(conj State(Yl1f _ _ _ _ _ _ _ _ _ _ _ _ Loop)).
destruct(fun Checked=>request_body_keeps_band start(high+1)bo arr pl rows n bs cell raw stable rcs s M Base KeyLo ltac:(lia)ltac:(lia)Geo Checked s t v At Run Cut(YhS4 s bo arr pl rows n bs cell(n2w 0)Cat Zero)Ks)as(Ct&St&Wt);[|exact(conj Ct(conj St Wt))].
intros cap e f rv Small AtC RunC CutC Ce Ke.
refine(checked_return_band input ctxt s0 k e f(high+1)rv bo arr pl rows n bs cell raw stable rcs s cap D Geo AtC RunC CutC U P _ _ Ce Ke).
- intros x y w Direct Visit RunX CutX(Sx&Lx).
destruct(YOn start e checked_body(proj1 M)eq_refl eq_refl AtC)as(out&Out&Site).
destruct(YhRu start e x(high+1)bo arr pl rows n bs cell M Base U P ltac:(pose proof(evaluate_clock _ _ _ _ RunX);pose proof(Yas _ _ _ _ Visit);lia)AtC Direct(proj1(proj1 Sx))Low)as(tx&lg&buf&dir&floor&target&_&_&_&_&_&_&Tg&_).
destruct(Yj9b start e target M Base AtC Tg)as(Al&Nibs).
destruct(Nibs _ _ Visit)as(nib&Nib&Lown).
destruct(Yl1w input ctxt s0 k out e x y(high+1)w bo arr pl rows n bs cell nib target raw stable rcs D Out Site U P SpPl Order Low KeyLo Tg Nib Lown Al Direct Visit RunX CutX BoLo Sx(proj1 Lx))as(Sy&Ly&Vy).
split;[|exact Ly].
exact(conj Sy(YZC _ _ _ _ _ _ _ _ _ _ _ s e y Loop Lx Vy)).
- intros q g w Vq Eq Tq Cq(Sq&Lq).
pose proof(reached_trans _ _ _ _ _ _ AtC Vq)as Rq.
destruct(Systems bo arr pl rows n bs cell q g w Places Rq Eq Tq Sq)as(Early&Join&Mark&Link&Refresh&Passed).
destruct(Yj9M input ctxt s0 k b q g w(high+1)bs pl rows n bo arr cell D U P Rb Pl Rq Eq Tq ltac:(lia)Low KeyLo Early Join Mark Link(proj1(proj1 Sq))Refresh Passed(proj2(proj2 Sq)))as(Sg&Gf).
split;[|split;[exact Sg|]].
+destruct Cq as(idx&Bound&Out);exists idx;split;[exact Bound|].
exact(YPv g bo arr pl rows n bs cell idx(proj1(proj1 Sg))(eq_trans Gf(YeeM q bo arr idx Out))).
+refine(YZC _ _ _ _ _ _ _ _ _ _ _ s q g Loop Lq _).
refine(Vectors bo arr pl rows n bs cell raw stable rcs b q g w Places Rb CatFirst Praw Pstable Prcs _ Eq Tq Sq(proj1 Lq)).
destruct(YTr q g w(YN _ _(proj1 M)_ _ Rq)Eq)as(target&Target).
destruct(YU1 input ctxt s0 k q high target D Rq Target ltac:(pose proof(evaluate_clock _ _ _ _ Eq);lia)U0 P0)as(b2&B2&Path2&_).
pose proof(YeT start b b2(proj1 M)Rb B2)as<-;exact Path2.
Qed.
End QdtB.
Module QdtC.
Import Q4x Qab.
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
Import Qb5 Qas QT QQ QJ QG Q4l Q7m Qae Q2O Qa9 Q4x QAW QTJ Q3k Q2B Q2N Qti QlT Q0C Qcj6 QKs Q0l QN QaT Qc9j QVC Qat QdO Qq5 Qcpz Qcq5 Qcps Qcq6 QcqG QcqD Qq2 Q7r QPz QcqI QXq QdBx QdBy QdBz QdC9 QJ9 QtP.
Import HostMemory.
Import QQj QWc QPv QVm QUK QAW QV2 QJ9 QqH QBj QBs.
Import QUQ QWk QVt QH9 QGa QWD Q7m.
Import Q9B.
Import Q69 Q2O QciA QM1 Qcj6 Qcng Qcnr Qcj9 QR3 QVQ Q4x.
Import QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QaX QhI Qi7 QiW Qi5 Qb8 QiE QjQ QjT QjC QgC QfS Qbe QlT QJK QCf QlO Qb5 QiF Qnj Qha QgV Qkb QiP.
Import Qah.
Import Qc1.
Import QKL.
Import QXL QX6.
Import QYm.
Import QM4 QYB QfA QYO QT4 QtR Qp1 QbY Qak Qc0 Qac QaI QeV QeP QdO Qab Qdi QdK Qe8 Qd5 QaQ QT QU QlG QQ QJ QN QaA QED Qat QiN Qas QG QY Qae Qai QaT Qd4 QDm Qtp QNq QWZ QmO QYJ QWm Q0M Qr1 Q0U Qa9.
Import Qc3b Qagh Qc3c Qcb.
Import Qcpv Qcpt Qcpu.
Import Qcpy Qcq0 QTs QEc QUL Qcq4 Q4l QcjD Qcns QcjB QKs QVC Qcq6 QcqA QcqC Q0D QPq Qt5 QcqD Qcps Qcq5 Qcpz Qq5 Q7a QQb Qyj Qqh QtP QTJ Q3k QQf Q2B Q0C Qti Qc9j Q2N QpH Q7R QmH.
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
Import QT QU QKn QQ Qai QJ Qab QY Qat QG Qae Qa9.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QDm QcY4 QYX Qac Qb5.
Local Opaque evaluate guestAst.
Import QDm QQ Qq5 QY9 Qcpr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdO Qb5 Qqh QJ Qae QaI Qai Qab QQ QG QN QT Qac QeP QlO QvG QfA QvP Qb8 QgC.
Open Scope N_scope.
Import Qcb Qh5 QxA Qa9 Qat QaT Qb5 Q3p QCB QIB Q38.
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
Import Qah Qc0 Qe0 QJ SiteTracker QU QG QQ QN QT QY Qai Qae.
Import QbY Qak Qac Qdc QgI QaM Qab QY6 QIB QaQ Q0N Q0Y.
Import Q0x ProtectedGlobal Qcb.
Import HostMemory.
Import Q2Y Q4k Qat QCB QDX Q37.
Import Q1f Qas QJX QJs QOJ QkM Q5x Q42 QPa QPC QbF Qby Q26 QTg Qnu Q5J Q5y Q5L ReceiptHistoryRelocationStep Q35 ReceiptHistoryCoveredDestroy Q4y QcG QkY Q3K Q1Z QFq QUm Q5c Q48 Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 Q5U Q5G Q36 QFu Q5w Q5V Q2F Q5s QXz Q5H Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r QqO QGc.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import Q4z QGI QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QuY QJc Qd5 Q1L Qtp Qr1 QlG.
Import alist.
Import QaA Qdi QdK Qe8.
Import panLang.
Open Scope N_scope.
Import QDo QvG QBc Qxs QBb Qd3V QC6.
Open Scope N_scope.
Import QuY QgC QfS.
Local Opaque evaluate Yi guestAst.
Import Qcrl Qat.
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
Import QT QU Qah QQ QbF Qac Qai QJ Qnu QY QN QG Qae Qd4 Qc1.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q7A QaA QaM QcmW QcmU QaT Qas Qat Qhl Qnu QkM Qccb Qab Q1K.
Import Q92 Qcqk QPa QchU QOJ Qby ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q06 Qbnb Qcqp QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqq Qcqr Qcqs Qcqt Qcqu Qcqw Qcqx Qcqy Qcqz Qcr0 Qcr1 Qcr2 Qcr3 Qcr4 Qcr5 Qcr6 Qcr7 Qcr8 Qcr9 QcrA QcrE QcrC Qcrm Q82 Qcmc QaM.
Import Q82 Qcrn Qcro Qwr Qab Qd2r Qd2s Qd2t Qxs QBb QBc QvG QVz QcG QN Q5S QHx QJ3 QX8 Qd2y QCD Qd2z Q8z Qd3Q Qae Qat Qb5 QQk Qcsz Q7S QcsI QaT QcsE QcsH QSw Qcb QaI Qcn3 Q8k Qcn2 Qcn4 QmO QlT Qak Qac QA2 QR3 QfA Q7a QQ QGs QqO Qti Qcnd Qcne QFF Qq5 QtP QVQ QJ9.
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
Import Qb5 Qas QeN QT QU QH9 Qc1 Qai QJ Qab QpH QqH QPv QBj QGa QQj QBs QN Qat QG QAW Qae QG2 QHj Qyp QaX.
Import extra.
Import QWc QmH QlO QVm QUK QV2 Qa9 QKs QBZ QdO QEc QUQ QTs QWk QVt QaT QWD Qd4 QVg QH1 Qsj Qhv QqH QY QEL QTJ Q5S QkM QA2 QtP Qq5 Q4l Qcox Qab QCD.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QEL QHx Qcsz QVg QA2 Qae QcsJ Q7S QGc QcsE QcsH.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT QU Qcb Qtp QlG Qqh QQ Qai QJ QN Qat QG Qae QaA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import Qr1 Qat Qa9 QaQ QaM QY QJ Qab QQ Qac Qak QvP Qh5 QyK.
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
Import QaM QQ QbF Qac QJ QN QG Qak QUY.
Open Scope N_scope.
Import Qhv Qsj Qb5 QQu QA2 QH1 QmO QpH QlT QqH Qq2 Qyj Qq5 QC6 Qah Qti QmH QEL QRP QFF Qb8 QfA Qcrt QEQ QW3 Qcrr QDX Qyp QqO QGs QQk Qcs4 QcsL Qcs3 QPI QuY Qd5 QSB Qcsy Qcss QvG QHx QzJ QaI QY QkV.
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
Import QG QN Qai QQ QaM Qb8 Qcb QqO QcJ Qak QJ Qab QyK QDo Qct6 QFH QX8 Qxs Q8W.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qq2 QuY Qah Qac QcvP QcvQ QAk QEQ QPI QVg Qhv Qsj QfA QW3 QDX Qd2o QQk Qd2p Qd3R Qd3Q Q8z Qd2n Q52 Q9D Qd2m Qd3U QJ3 QDo QvG Qxs QBb QBc Qd2z QCD QHx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdO Qb5 Qqh QJ Qae QaI Qai Qab QQ QG QN QT Qac QeP QlO QvG QfA QvP Qb8 QgC.
Open Scope N_scope.
Import Qcb Qh5 QxA Qa9 Qat QaT Qb5 Q3p QCB QIB Q38.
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
Import Qah Qc0 Qe0 QJ SiteTracker QU QG QQ QN QT QY Qai Qae.
Import QbY Qak Qac Qdc QgI QaM Qab QY6 QIB QaQ Q0N Q0Y.
Import Q0x ProtectedGlobal Qcb.
Import HostMemory.
Import Q2Y Q4k Qat QCB QDX Q37.
Import Q1f Qas QJX QJs QOJ QkM Q5x Q42 QPa QPC QbF Qby Q26 QTg Qnu Q5J Q5y Q5L ReceiptHistoryRelocationStep Q35 ReceiptHistoryCoveredDestroy Q4y QcG QkY Q3K Q1Z QFq QUm Q5c Q48 Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 Q5U Q5G Q36 QFu Q5w Q5V Q2F Q5s QXz Q5H Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r QqO QGc.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import Q4z QGI QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QuY QJc Qd5 Q1L Qtp Qr1 QlG.
Import alist.
Import QaA Qdi QdK Qe8.
Import panLang.
Open Scope N_scope.
Import QDo QvG QBc Qxs QBb Qd3V QC6.
Open Scope N_scope.
Import QuY QgC QfS Qd3W Qd3k QTO Qhv Qq2 QPz QXq QKn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3l QDo QvG Q1L Qd3W Q9C QTi Qhv QPI QUh QdK QSB QcIL Q5P QuY Qsj Qq2 Qd5 Qe8 Qcb Qac QQ.
Import QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QaX QhI Qi7 QiW Qi5 Qb8 QiE QjQ QjT QjC QgC QfS Qbe QmH QlT QJK QCf QlO Qb5 QiF Qnj Qha QgV Qkb QiP QPq.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QU QG QaA QQ QY Qdi.
Import SourceSemantics.
Import Qac Qah.
Import lemmas.
Import QeP.
Import alignment.
Import extra.
Import option.
Import Qcb Qas Qt5.
Import asm.
Import list.
Import alist.
Import Qc1.
Import ffi.
Import QKL.
Import QXL QX6.
Import QYm.
Import QNq QM4 QYB QfA QYO QT4 QtR Qp1 QbY Qak Qc0 Qac QaI QeV QeP QdO Qab Qdi QdK Qe8 Qd5 QaQ QT QU Qcb QlG QQ QJ QN QaA QED Qat QiN Qas QG QY Qa9 Qae Qai QaT Qd4 Qr1 QDm Qqh Qtp.
Import HostMemory.
Import Qt5 QNq QWZ QmO QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qr1 Q0U Qa9 Qqh QQb QcqP QcqQ QG QJ QN QT QU QQ Qac QY Qah Qai Qc0 QaI Qak QdK QbY Qp1 QlG Qcb QtR QAV Qae QeV QxA Qh5 QcqL QcqM.
Import QPz Qd4 Qcb QAV QtR Qp1 Qq2 QY9 QcqI.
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
Import QdO Qb5 Qqh QJ Qae QaI Qai Qab QQ QG QN QT Qac QeP QlO QvG QfA QvP Qb8 QgC.
Open Scope N_scope.
Import Qcb Qh5 QxA Qa9 Qat QaT Qb5 Q3p QCB QIB Q38.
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
Import Qah Qc0 Qe0 QJ SiteTracker QU QG QQ QN QT QY Qai Qae.
Import QbY Qak Qac Qdc QgI QaM Qab QY6 QIB QaQ Q0N Q0Y.
Import Q0x ProtectedGlobal Qcb.
Import HostMemory.
Import Q2Y Q4k Qat QCB QDX Q37.
Import Q1f Qas QJX QJs QOJ QkM Q5x Q42 QPa QPC QbF Qby Q26 QTg Qnu Q5J Q5y Q5L ReceiptHistoryRelocationStep Q35 ReceiptHistoryCoveredDestroy Q4y QcG QkY Q3K Q1Z QFq QUm Q5c Q48 Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 Q5U Q5G Q36 QFu Q5w Q5V Q2F Q5s QXz Q5H Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r QqO QGc.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import Q4z QGI QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QuY QJc Qd5 Q1L Qtp Qr1 QlG.
Import alist.
Import QaA Qdi QdK Qe8.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3R Qd2y QvG QBc QkV Qd2p Qd2m Qd3o QDo QCD Qhv Qsj QTi QHx QcJ.
Import Qd3t Q8z Qd3q Qd3p Qd3n Qd3m Qd3l Q52 Q9D Qd3U Qd3W Qxs QBb Qd3V Q7r QcvZ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdCB QdC7 QdEh QdEp Qd3u QdEg.
Import Qd3P Qd3U QBb QTC Q1r QBc Qd3m QdBz QdC8 QdCC QdCD QdCE Qc3Z QcqI.
Import QN QT QJ QaM ProtectedGlobal.
Import QaA QQ QY Qdi Qah QaT QG QU Qac Qak QaX QeV Qd5 Qe8 Qab QdK QaI Qai QaYu QlG.
Import QaYw Qp1.
Import Qc3m.
Import Qc3o Qc3k QaZc QiE QaYF Qae QeP Qc3l.
Import Qc3W Qc3T Qc3Y Qc3X Qc3c Qc3q Qlc Qdc Qc3p.
Import Qr5 QKn QxA Qc3x Qc3b Qhv QcvZ QXq QcqK QPz QcqJ QcJ QdEZ QdEY QTO QdEa QdEb QdG8 QcqD Qyj Qqh Qb8.
Import QdO QFD Qc3a Qc3r Qcb Qd4 Qc1 QWm QcYC QlT QQb Qq2 Qq5 QY9 QtP QcqH.
Import QdCA QcqG Qcps QdSf QdSg QdSh QdSi QdSj QdtB.
Local Opaque evaluate Yi guestAst.
Import QdEg QdEh SiteTracker QagH QbY Qp1.
Strategy opaque[Yo0 sys_allowed].
Local Abbreviation Yg5:=(Yh guestFn_process_general_purpose_requests).
  Lemma tail_shape:Yfs=Seq YDJ(Seq panLang.Skip(Seq Yh8(Seq panLang.Skip(Seq Yuh YuT)))).
Proof. vm_compute;reflexivity. Qed.
Definition plain_leaf(a:prog 64):bool:=match a with Assign _ _ _|panLang.Skip|panLang.Call(Some(None,None))_ _=>true|_=>false end.
  Lemma past_leaf(a b:prog 64)(s e:S):plain_leaf a=true ->lreach(Seq a b)s Yyg e ->exists w,evaluate(a,s)=(None,w) /\lreach b w Yyg e.
Proof.
intros Leaf R;destruct(Qe0.lreach_seq _ _ _ _ _ R)as[(E&_)|[L|X]];[vm_compute in E;discriminate E| |exact X].
exfalso;destruct(lreach_first _ _ _ _ L)as[(E&_)|(q&t&Edge&_)].
- revert Leaf;first[rewrite E|rewrite<-E];vm_compute;discriminate.
- destruct a;try discriminate Leaf;inversion Edge;subst;cbn[plain_leaf]in Leaf;repeat match type of Leaf with context[match ?x with _=>_ end]=>destruct x end;discriminate Leaf.
Qed.
Import Qc3b Qc3c.
Theorem loop_tail_to_requests input ctxt s0 k high b last e bo arr pl rows n bs cell raw stable rcs nib:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start high ->YB QG.entry_call start high ->YbI start high ->Yl1h start(high+1) ->Yl1g start bo arr pl rows n bs cell raw stable rcs ->reached QG.entry_call start YaM b ->reached YaM b Yfs last ->Ya last(strlit "pl")pl ->FLOOKUP(globals last)YaF=Some(ValWord nib) ->FLOOKUP(globals(YcC start))YaF=Some(ValWord nib) ->w2n nib+64<=w2n cell ->w2n nib+64<=w2n pl ->Y7h start last bo arr pl rows n bs cell ->YwH start bo arr pl rows n bs cell raw stable rcs last ->Y2L last bo arr ->lreach Yfs last Yyg e ->high+1<=clock e ->exists z,reached YaM b YuT z/\lreach YuT z Yyg e/\ YrF z bo arr 8/\Ylr start z bo arr pl rows n bs cell/\YQg start bo arr pl rows n bs cell raw stable rcs last z.
Proof.
intros D start U0 P0 Seeds Withdraw VecAt Rb Tail Pl Nib Nib0 NibC NibPl Count Loop Apart Way Cut.
pose proof VecAt as(Places&_).
pose proof Places as(b1&_&_&_&_&Sw&Low&SpPl&KeyLo&BoLo).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(U:YC QG.entry_call start(high+1)).
{ intros p st f args bd ls sh Full R Call Entry Time A0;exact(U0 p st f args bd ls sh Full R Call Entry ltac:(lia)A0). }
assert(P:YB QG.entry_call start(high+1)).
{ intros tag st scratch frame R Time X Y;exact(P0 tag st scratch frame R ltac:(lia)X Y). }
pose proof(reached_trans _ _ _ _ _ _ Rb Tail)as At.
pose proof(path_mapped _ _ _ _ M At)as Ml.
rewrite tail_shape in Way,At,Tail.
destruct(past_leaf YDJ _ _ _ ltac:(vm_compute;reflexivity)Way)as(s1&E1&W1).
destruct(past_leaf panLang.Skip _ _ _ ltac:(vm_compute;reflexivity)W1)as(s2&E2&W2).
destruct(past_leaf Yh8 _ _ _ ltac:(vm_compute;reflexivity)W2)as(s3&E3&W3).
destruct(past_leaf panLang.Skip _ _ _ ltac:(vm_compute;reflexivity)W3)as(s4&E4&W4).
destruct(past_leaf Yuh _ _ _ ltac:(vm_compute;reflexivity)W4)as(z&E5&W5).
rewrite evaluate_eqn in E2;cbn[evaluate_body]in E2;injection E2 as<-.
rewrite evaluate_eqn in E4;cbn[evaluate_body]in E4;injection E4 as<-.
assert(T1:reached YaM b(Seq panLang.Skip(Seq Yh8(Seq panLang.Skip(Seq Yuh YuT))))s1)by(eapply reached_child;[exact Tail|apply seq_right_run;exact E1]).
assert(T2:reached YaM b(Seq Yh8(Seq panLang.Skip(Seq Yuh YuT)))s1)by(eapply reached_child;[exact T1|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
assert(T3:reached YaM b(Seq panLang.Skip(Seq Yuh YuT))s3)by(eapply reached_child;[exact T2|apply seq_right_run;exact E3]).
assert(T4:reached YaM b(Seq Yuh YuT)s3)by(eapply reached_child;[exact T3|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
assert(T5:reached YaM b YuT z)by(eapply reached_child;[exact T4|apply seq_right_run;exact E5]).
assert(Cz:high+1<=clock z)by(pose proof(Yas _ _ _ _(Y8 _ _ _ _ W5));lia).
pose proof(evaluate_clock _ _ _ _ E5)as C5.
assert(M1:mapped s1)by exact(YI _ _ _ _ E1 Ml).
assert(M3:mapped s3)by exact(YI _ _ _ _ E3 M1).
  pose proof(Yk5o start bo arr pl rows n bs cell BoLo KeyLo last s1 Ml E1 Count)as Count1.
assert(Pl1:Ya s1(strlit "pl")pl)by(unfold Ya in*;exact(eq_trans(YeO(strlit "pl")(YDJ,last)eq_refl _ _ E1(or_introl eq_refl))Pl)).
assert(G1:exists v,s1=set_global(strlit "bal_index")v last).
{ change YDJ with(Assign Global(strlit "bal_index")(Op asm.Add[Var Local(strlit "ntx");panLang.Const(n2w 1)]):prog 64)in E1.
rewrite evaluate_eqn in E1;cbn[evaluate_body]in E1;destruct(eval last(Op asm.Add[Var Local(strlit "ntx");panLang.Const(n2w 1)]))as[v|]in E1;[|discriminate E1].
destruct(is_valid_value _ _ _ _)in E1;[injection E1 as<-;exists v;reflexivity|discriminate E1]. }
destruct G1 as(v1&G1).
assert(Keys1:forall key,List.In key(YaF::strlit "heap_ptr"::strlit "ws"::Yag true::Yha) ->FLOOKUP(globals s1)key=FLOOKUP(globals last)key).
{ assert(No:~List.In(strlit "bal_index")(YaF::strlit "heap_ptr"::strlit "ws"::Yag true::Yha))by(vm_compute;intuition discriminate).
intros key In;rewrite G1;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[subst key;contradiction|reflexivity]. }
pose proof(YjyR _ _ _ _ _ _ _ _ _(proj1 Count))as State0.
assert(Step1:YQg start bo arr pl rows n bs cell raw stable rcs last s1).
{ destruct(Yk5l start bo arr pl rows n bs cell BoLo KeyLo last Count)as(hp&H&Lim&_).
refine(proj2(Yl1r start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo last s1 hp hp Ml H _(conj(N.le_refl _)Lim)(fun A=>A)_ _ _ _ State0 Loop)).
- unfold Yn in*;rewrite(Keys1 _(or_intror(or_introl eq_refl)));exact H.
- rewrite G1;reflexivity.
- rewrite G1;reflexivity.
- intros a _ _ _;rewrite G1;reflexivity.
- intros key In;exact(Keys1 key(or_intror(or_intror In))). }
pose proof(eq_trans(Keys1 _(or_introl eq_refl))Nib)as Nib1.
  assert(At3:reached QG.entry_call start Yh8 s1)by(eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Rb T2)|apply seq_left_run]).
assert(ArrLo:w2n bs+80<=w2n arr).
{ pose proof(proj1(proj1 State0))as(_& (i2&h2&k2&l2&o2&t2&_&_&_&_&_&_&_&G2&_) &_);lia. }
destruct(Yj9s start s1 bo arr pl rows n bs cell ArrLo(YjyR _ _ _ _ _ _ _ _ _(proj1 Count1)))as(_&Cat48&Cat56).
destruct(Yjzf input ctxt s0 k s1 s3(high+1)bo arr pl rows n bs cell nib D U P At3 E3 ltac:(lia)Pl1 Sw Low Nib1 Nib0 NibC SpPl NibPl KeyLo Cat48 Cat56(proj1 Count1))as(Q3&Z3&_).
assert(Count3:Y7h start s3 bo arr pl rows n bs cell)by exact(conj Q3(eq_trans Z3(proj2 Count1))).
pose proof(Withdraw bo arr pl rows n bs cell raw stable rcs nib s1 s3 VecAt At3 E3 ltac:(lia)Pl1 Nib1 Nib0 NibC NibPl Count1 Count3(proj1 Step1))as Step3.
pose proof(YZC _ _ _ _ _ _ _ _ _ _ _ last s1 s3 Loop Step1 Step3)as Upto3.
pose proof(YjyR _ _ _ _ _ _ _ _ _ Q3)as State3.
  assert(Pos:clock s3<>0)by exact(YkD _ _ _ _ E5).
pose proof E5 as Run5.
destruct(YbP _ _ _ _ _ Run5 Logic.I)as(vs&pc&ls&rt&v&y&Vals&Look&Body&_&Ez).
assert(Fn:exists ps rt0,FLOOKUP Yi(strlit "process_general_purpose_requests")=Some(ps,(Yg5,rt0)))by(vm_compute;do 2 eexists;reflexivity).
destruct Fn as(ps&rt0&Fn);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M3)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s3))in*.
assert(Path:reached YaM b Yg5 en).
{ eapply reached_child;[eapply reached_child;[exact T4|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;exact(conj Vals(conj Look Pos)). }
destruct(Yl1s start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo s3 en M3 eq_refl State3(proj1 Step3))as(StateE&StepE).
pose proof(YZC _ _ _ _ _ _ _ _ _ _ _ last s3 en Loop Upto3 StepE)as UptoE.
assert(ApartE:Y2L en bo arr).
{ exact(phase_apart start last en bo arr pl rows n bs cell raw stable rcs(conj KeyLo(conj BoLo(conj Loop Apart)))UptoE). }
assert(Cy:high+1<=clock y)by(rewrite Ez in Cz;exact Cz).
destruct(request_vectors_kept input ctxt s0 k high b en y v bo arr pl rows n bs cell raw stable rcs D U0 P0 Seeds VecAt Rb Path Body Cy(proj2 Count3)StateE(proj1 StepE)ApartE)as(CountY&StateY&StepY).
pose proof(YZC _ _ _ _ _ _ _ _ _ _ _ last en y Loop UptoE StepY)as UptoY.
assert(My:mapped y)by exact(YI _ _ _ _ Body M3).
destruct(Yl1s start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo y z My ltac:(rewrite Ez;reflexivity)StateY(proj1 StepY))as(StateZ&StepZ).
exists z;split;[exact T5|split;[exact W5|split;[rewrite Ez;exact(Qc3c.counted_same bo arr y _ 8 eq_refl eq_refl eq_refl eq_refl CountY)|split;[exact StateZ|]]]].
exact(YZC _ _ _ _ _ _ _ _ _ _ _ last y z Loop UptoY StepZ).
Qed.
End QdtC.
Module QdtD.
Import Q4x Qab.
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
Import Qas QT Qag QQ QJ QG Q4l Q7m Qae Q2O Qa9 Q4x Qad QAW QTJ Q3k Q2B Q2N Qti QlT Q0C Qcj6 QKs Q0l QN QaT Qc9j QVC Qat QdO Qq5 Qcpz Qcq5 Qcps Qcq6 QcqG QcqD Qq2 Q7r QPz QcqI QXq QdBx QdBy QdBz QdC9 QJ9 QtP QZ Qaa.
Import HostMemory.
Import QQj QWc QPv QVm QUK QAW QV2 QJ9 QqH QBj QBs.
Import QUQ QWk QVt QH9 QGa QWD Q7m.
Import Q9B.
Import Q69 Q2O QciA QM1 Qcj6 Qcng Qcnr Qcj9 QR3 QVQ Q4x.
Import QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qfm Qdc QdC ProtectedGlobal QaX QhI Qi7 QiW Qi5 Qb8 QiE QjQ QjT QjC QgC QfS Qbe QlT QJK QCf QlO QiF Qnj Qha QgV Qkb QiP.
Import Qah.
Import QKL.
Import QXL QX6.
Import QYm.
Import QM4 QYB QfA QYO QT4 QtR Qp1 QbY Qac QaI QeV QeP QdO Qab QdK Qe8 Qd5 QaQ QT Qag Qan QlG QQ QJ QN QED Qat QiN QZ Qaa Qas QG QY Qae Qai QaT Qav Qad QDm Qtp QNq QWZ QmO QYJ QWm Q0M Qr1 Q0U Qa9.
Import Qc3c.
Import Qcpv Qcpt Qcpu.
Import Qcpy Qcq0 QTs QEc QUL Qcq4 Q4l QcjD Qcns QcjB QKs QVC Qcq6 QcqA QcqC Q0D QPq Qt5 QcqD Qcps Qcq5 Qcpz Qq5 Q7a QQb Qyj Qqh QtP QTJ Q3k QQf Q2B Q0C Qti Qc9j Q2N QpH Q7R QmH.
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
Import QZ QT Qag Qav Qan Qaa QKn QQ Qai QJ Qab QY Qat QG Qae Qa9.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QDm QcY4 QYX Qac.
Local Opaque evaluate guestAst.
Import QDm QQ Qad Qq5 QY9 Qcpr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdO Qqh QJ Qae Qaa QaI Qai Qab Qan QQ QG QN QT Qac Qad Qag QeP QlO QvG QfA QvP Qb8 QgC.
Open Scope N_scope.
Import QZ Qh5 QxA Qa9 Qat QaT Q3p QCB QIB Q38.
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
Import Qah QTl Qe0 QJ SiteTracker QG QQ QN QT QY Qai Qb6 Qad Qae.
Import QZ Qan QgG Qag Qaa QbY Qac QdC Qdc QgI QaM Qab QdG QY6 Qav QIB QaQ Q0N Q0Y.
Import Q0x ProtectedGlobal.
Import HostMemory.
Import Qag Q2Y Q4k Qat QCB QDX Q37.
Import Q1f Qas QJX QJs QOJ QkM Q5x Q42 QPa QPC QbF Qby Q26 QTg Q5J Q5y Q5L ReceiptHistoryRelocationStep Q35 ReceiptHistoryCoveredDestroy Q4y QcG QkY Q3K Q1Z QFq QUm Q5c Q48 Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 Q5U Q5G Q36 QFu Q5w Q5V Q2F Q5s QXz Q5H Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r QqO QGc.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import Q4z QGI QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QuY QJc Qd5 Q1L Qtp Qr1 QlG.
Import alist.
Import QdK Qe8.
Import panLang.
Open Scope N_scope.
Import QDo QvG QBc Qxs QBb Qd3V QC6.
Open Scope N_scope.
Import QuY QgC QfS.
Local Opaque evaluate Yi guestAst.
Import Qcrl Qat.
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
Import QZ QT Qag Qan Qah QQ QbF Qac Qai QJ QY QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q7A QaM QcmW QcmU QaT Qas Qat Qhl Qad QkM Qccb Qab Q1K Qav.
Import Q92 Qcqk QPa QchU QOJ Qby Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q06 Qbnb Qcqp.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqq Qcqr Qcqs Qcqt Qcqu Qcqw Qcqx Qcqy Qcqz Qcr0 Qcr1 Qcr2 Qcr3 Qcr4 Qcr5 Qcr6 Qcr7 Qcr8 Qcr9 QcrA QcrE QcrC Qcrm Q82 Qcmc QaM.
Import Q82 Qcrn Qcro Qwr Qab Qd2r Qd2s Qd2t Qxs QBb QBc QvG QVz QcG QN Q5S QHx QJ3 QX8 Qd2y QCD Qd2z Q8z Qd3Q Qae Qat QQk Qcsz Q7S QcsI QaT Qan QcsE QcsH QSw QaI Qcn3 Q8k Qcn2 Qcn4 QmO QlT Qac QA2 QR3 Qaa QfA Q7a QQ QGs QqO Qti Qcnd Qcne QFF Qq5 QtP QVQ QJ9 QZ.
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
Import Qas QeN QT Qan QH9 Qai QJ Qab QpH QqH QPv QBj QGa QQj QBs QN Qat QG QAW Qae QG2 QHj Qav Qyp QaX.
Import extra.
Import QWc QmH QlO QVm QUK QV2 Qa9 QKs QBZ QdO QEc QUQ QTs QWk QVt QaT QWD QVg QH1 Qsj Qhv QqH Qag QY QEL QTJ Q5S QkM QA2 QtP Qq5 Q4l Qcox Qab QCD.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QEL QHx Qcsz QVg QA2 Qae QcsJ Q7S QGc Qan QcsE QcsH.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QZ QT Qag Qan Qtp QlG Qqh QQ Qai QJ QN Qat QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import Qr1 Qat Qa9 QZ QaQ QaM QY QJ Qab QQ Qac Qad QvP Qh5 QyK.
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
Import QZ QaM QQ QbF Qac QJ QN QG QUY.
Open Scope N_scope.
Import Qhv Qsj QQu QA2 QH1 QmO QpH QlT QqH Qq2 Qyj Qq5 QC6 Qah Qti QmH QEL QRP QFF Qag Qb8 QfA Qcrt QEQ QW3 Qcrr QDX Qyp QgG Qaa QqO QGs QQk Qcs4 QcsL Qcs3 QPI QuY Qd5 QSB Qcsy Qcss QvG QHx QzJ QaI QY QkV.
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
Import QG QN Qai QQ QZ QaM Qb8 QqO QcJ QJ Qab QyK QDo Qct6 QFH QX8 Qxs Q8W.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qq2 QuY Qah Qac QcvP QcvQ QAk QEQ QPI QVg Qhv Qsj QfA QW3 QDX Qd2o QQk Qd2p Qd3R Qd3Q Q8z Qd2n Q52 Q9D Qd2m Qd3U QJ3 QDo QvG Qxs QBb QBc Qd2z QCD QHx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdO Qqh QJ Qae Qaa QaI Qai Qab Qan QQ QG QN QT Qac Qad Qag QeP QlO QvG QfA QvP Qb8 QgC.
Open Scope N_scope.
Import QZ Qh5 QxA Qa9 Qat QaT Q3p QCB QIB Q38.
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
Import Qah QTl Qe0 QJ SiteTracker QG QQ QN QT QY Qai Qb6 Qad Qae.
Import QZ Qan QgG Qag Qaa QbY Qac QdC Qdc QgI QaM Qab QdG QY6 Qav QIB QaQ Q0N Q0Y.
Import Q0x ProtectedGlobal.
Import HostMemory.
Import Qag Q2Y Q4k Qat QCB QDX Q37.
Import Q1f Qas QJX QJs QOJ QkM Q5x Q42 QPa QPC QbF Qby Q26 QTg Q5J Q5y Q5L ReceiptHistoryRelocationStep Q35 ReceiptHistoryCoveredDestroy Q4y QcG QkY Q3K Q1Z QFq QUm Q5c Q48 Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 Q5U Q5G Q36 QFu Q5w Q5V Q2F Q5s QXz Q5H Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r QqO QGc.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import Q4z QGI QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QuY QJc Qd5 Q1L Qtp Qr1 QlG.
Import alist.
Import QdK Qe8.
Import panLang.
Open Scope N_scope.
Import QDo QvG QBc Qxs QBb Qd3V QC6.
Open Scope N_scope.
Import QuY QgC QfS Qd3W Qd3k QTO Qhv Qq2 QPz QXq QKn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3l QDo QvG Q1L Qd3W Q9C QTi Qhv QPI QUh QdK QSB QcIL Q5P QuY Qsj Qq2 Qd5 Qe8 Qac QQ.
Import QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qfm Qdc QdC ProtectedGlobal QaX QhI Qi7 QiW Qi5 Qb8 QiE QjQ QjT QjC QgC QfS Qbe QmH QlT QJK QCf QlO QiF Qnj Qha QgV Qkb QiP QPq.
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
Import QZ Qan QeP.
Import alignment.
Import extra.
Import option.
Import Qas Qt5.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKL.
Import QXL QX6.
Import QYm.
Import QNq QM4 QYB QfA QYO QT4 QtR Qp1 QbY Qac QaI QeV QeP QdO Qab QdK Qe8 Qd5 QaQ QT Qag Qan QlG QQ QJ QN QED Qat QiN QZ Qaa Qas QG QY Qa9 Qae Qai QaT Qav Qad Qr1 QDm Qqh Qtp.
Import HostMemory.
Import Qt5 QNq QWZ QmO QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qr1 Q0U Qa9 Qqh QQb QcqP QG QJ QN QT QQ Qac QY Qah Qai QaI QdK QbY Qp1 QlG QtR QAV QZ Qae Qad QeV Qav QxA Qh5 QcqL QcqM.
Import QPz QAV QtR Qp1 Qq2 QY9 QcqI.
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
Import QdO Qqh QJ Qae Qaa QaI Qai Qab Qan QQ QG QN QT Qac Qad Qag QeP QlO QvG QfA QvP Qb8 QgC.
Open Scope N_scope.
Import QZ Qh5 QxA Qa9 Qat QaT Q3p QCB QIB Q38.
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
Import Qah QTl Qe0 QJ SiteTracker QG QQ QN QT QY Qai Qb6 Qad Qae.
Import QZ Qan QgG Qag Qaa QbY Qac QdC Qdc QgI QaM Qab QdG QY6 Qav QIB QaQ Q0N Q0Y.
Import Q0x ProtectedGlobal.
Import HostMemory.
Import Qag Q2Y Q4k Qat QCB QDX Q37.
Import Q1f Qas QJX QJs QOJ QkM Q5x Q42 QPa QPC QbF Qby Q26 QTg Q5J Q5y Q5L ReceiptHistoryRelocationStep Q35 ReceiptHistoryCoveredDestroy Q4y QcG QkY Q3K Q1Z QFq QUm Q5c Q48 Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 Q5U Q5G Q36 QFu Q5w Q5V Q2F Q5s QXz Q5H Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r QqO QGc.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import Q4z QGI QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QuY QJc Qd5 Q1L Qtp Qr1 QlG.
Import alist.
Import QdK Qe8.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3R Qd2y QvG QBc QkV Qd2p Qd2m Qd3o QDo QCD Qhv Qsj QTi QHx QcJ.
Import Qd3t Q8z Qd3q Qd3p Qd3n Qd3m Qd3l Q52 Q9D Qd3U Qd3W Qxs QBb Qd3V Q7r QcvZ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdCB QdC7 QdEh QdEp Qd3u QdEg.
Import Qd3P Qd3U QBb QTC Q1r QBc Qd3m QdBz QdC8 QdCC QdCD QdCE Qc3Z QcqI.
Import QN QT QJ QaM Qfm Qag QdC ProtectedGlobal Qav.
Import QQ QY Qad Qah QaT QG Qaa Qac QaX QeV Qd5 Qe8 Qab QdK QaI Qai QaYu QlG.
Import QaYw Qp1.
Import Qc3m.
Import Qc3o Qc3k QaZc QiE QaYF Qae QeP Qc3l.
Import Qc3W Qc3T Qc3Y Qc3X Qc3c Qc3q Qan QZ Qlc Qdc Qc3p.
Import Qr5 QKn QxA Qc3x Qhv QcvZ QXq QcqK QPz QcqJ QcJ QdEZ QdEY QTO QgG QdEa QdEb QdG8 QcqD Qyj Qqh Qb8.
Import QdO QFD Qc3a Qc3r QWm QcYC QlT QQb Qq2 Qq5 QY9 QtP QcqH.
Import QdCA QcqG Qcps QdSf QdSg QdSh QdSi QdSj QdSk QdtC.
Local Opaque evaluate Yi guestAst.
Import QdEg QdEh SiteTracker QagH QbY Qp1.
Import QTl Qgy QsO Qot QdG Qb6.
Import QdSm QdSn Qav QdC Qfm Qdc.
  Definition bloom_binding(p:prog 64):=match p with DecCall k _ _ _ _=>bool_decide(k=strlit "bloom")|_=>false end.
Example bloom_binding_writers:forallb(YaD bloom_binding Qdc.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example tail_floor:YFd Yfs=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ylfy input ctxt s0 k high b last e:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start high ->YB QG.entry_call start high ->YbI start high ->Yl1h start(high+1) ->Yhl start -> (forall b,reached QG.entry_call start YaM b ->YlE YaM b(YjA start)Y8g) -> (forall entry,reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry ->YdQR start entry) ->Yl24 start ->Yl23 start(high+1) ->reached QG.entry_call start YaM b ->reached YaM b Yfs last ->lreach Yfs last Yyg e ->high+1<=clock e ->exists bo idx he,reached QG.entry_call start Yyg e/\Yn e he/\w2n he<=w2n Yy/\ FLOOKUP(globals e)(strlit "bo")=Some(ValWord bo) /\ w2n bo+88<=w2n he/\ w2n idx<=8/\ Yl e bo 64=panSem.Word idx/\ w2n YG<=w2n bo/\ Y2w start(bo+n2w 64)%w.
Proof.
intros D start U P Seeds Withdraw Pairs Calls Inputs List Exit Rb Tail Way Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Rb Tail)as At.
pose proof(path_mapped _ _ _ _ M At)as Ml.
assert(Cl:clock e<=clock last)by exact(Yas _ _ _ _(Y8 _ _ _ _ Way)).
destruct(Exit b last Rb Tail ltac:(lia))as(bo&arr&pl&rows&n&bs&c&raw&stable&rcs&nib&data&m&cap&VecAt&Pl&Nib&Nib0&NibC&NibPl&Count&Loop&Apart&Rows).
destruct(loop_tail_to_requests input ctxt s0 k high b last e bo arr pl rows n bs c raw stable rcs nib D U P Seeds Withdraw VecAt Rb Tail Pl Nib Nib0 NibC NibPl Count Loop Apart Way Cut)as(z&Rz&Wz&Small&Req&Step).
pose proof Step as(Lz&Kz).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Rb Rz))as Mz.
pose proof Rows as(hl&Hl&Raw&RawLo& ((V0&V8&V16) &Pos&Fit&Room&Lim) &Each).
assert(Hz:exists hz,Yn z hz).
{ destruct(Yl1n _ _ _ _ _ _ _ _ _ _ _ z Lz)as(? & ? & ? & ? & ? & ? &h&Hh&_);exists h;exact Hh. }
destruct Hz as(hz&Hz).
destruct(Yl2F input ctxt s0 k b z e bo arr pl rows n bs c raw stable rcs hz D Pairs Calls Inputs List(proj1 VecAt)Rb Rz Hz Lz Wz)as(Ae& (he&He&Hze&Le) &Rec&Area).
assert(Floor:exists h,FLOOKUP(globals e)(strlit "heap_ptr")=Some(ValWord h) /\w2n hl<=w2n h<=w2n Yy).
{ refine(Yqf bloom_binding Yfs last e Yyg(w2n hl)bloom_binding_writers(proj1 Ml)tail_floor _(Y8 _ _ _ _ Way)_).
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
{ rewrite(proj2(Yaf _ _(proj1 block_output_name_checked)Yfs last Yyg e(proj1 Ml)ltac:(vm_compute;reflexivity)(Y8 _ _ _ _ Way)));exact BoL. }
split;[lia|split;[exact Bound|]].
split.
{ unfold Yl in*;rewrite Rec;[exact Cell| |];rewrite Yq by(pose proof(w2n_lt arr);lia);lia. }
destruct(proj1 VecAt)as(b1&_&_&_&_&Sw&Low&_&_&BoLo).
assert(KeyNow:FLOOKUP(globals z)(strlit "bs")=Some(ValWord bs)).
{ destruct Lz as((rd&rn&rc&sd&sn&sc&_&_&_&top&_& (_&Cat&_) &_) &_);exact(proj1(proj1 Cat)). }
split;[lia|].
refine(Yl2E input ctxt s0 k z bs _ D(reached_trans _ _ _ _ _ _ Rb Rz)KeyNow _).
rewrite Yq by(pose proof(w2n_lt arr);lia);lia.
Qed.
End QdtD.
Module QdtE.
Import Q4x Qab.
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
Import Qas QT QQ QJ QG Q4l Q7m Qae Q2O Qa9 Q4x Qad QAW QTJ Q3k Q2B Q2N Qti QlT Q0C Qcj6 QKs Q0l QN QaT Qc9j QVC Qat QdO Qq5 Qcpz Qcq5 Qcps Qcq6 QcqG QcqD Qq2 Q7r QPz QcqI QXq QdBx QdBy QdBz QdC9 QJ9 QtP.
Import HostMemory.
Import QQj QWc QPv QVm QUK QAW QV2 QJ9 QqH QBj QBs.
Import QUQ QWk QVt QH9 QGa QWD Q7m.
Import Q9B.
Import Q69 Q2O QciA QM1 Qcj6 Qcng Qcnr Qcj9 QR3 QVQ Q4x.
Import QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QaX Qax QhI Qja Qi7 QiW Qi5 Qb8 QiE QjQ QjT QjC QgC QfS Qbe QlT QJK QCf QlO QiF Qnj Qha QgV Qkb QiP.
Import Qah Qaw.
Import QKL.
Import QXL QX6.
Import QYm.
Import QM4 QYB QfA QYO QT4 QtR Qp1 QbY Qac QeV QeP QdO Qab QdK Qe8 Qd5 QaQ QT QU Qan QlG QQ QJ QN QED Qat QiN Qas QG QY Qae QaT Qad QDm Qtp QNq QWZ QmO QYJ QWm Q0M Qr1 Q0U Qa9.
Import Qc3c.
Import Qcpv Qcpt Qcpu.
Import Qcpy Qcq0 QTs QEc QUL Qcq4 Q4l QcjD Qcns QcjB QKs QVC Qcq6 QcqA QcqC Q0D QPq Qt5 QcqD Qcps Qcq5 Qcpz Qq5 Q7a QQb Qyj Qqh QtP QTJ Q3k QQf Q2B Q0C Qti Qc9j Q2N QpH Q7R QmH.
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
Import QT QU Qan QKn QQ QJ Qab QY Qat QG Qae Qa9.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QDm QcY4 QYX Qac.
Local Opaque evaluate guestAst.
Import QDm QQ Qad Qq5 QY9 Qcpr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdO Qqh QJ Qae Qaw Qab Qan QQ QG QN QT Qac Qad QeP QlO QvG QfA QvP Qb8 QgC.
Open Scope N_scope.
Import Qh5 QxA Qa9 Qat QaT Q3p QCB QIB Q38.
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
Import Qah QTl Qe0 QJ SiteTracker QU QG QQ QN QT QY Qaw Qb6 Qad Qae Qax.
Import Qan QbY Qac Qdc QgI QaM Qab QY6 QIB QaQ Q0N Q0Y.
Import Q0x ProtectedGlobal.
Import HostMemory.
Import Q2Y Q4k Qat QCB QDX Q37.
Import Q1f Qas QJX QJs QOJ QkM QlS Q5x Q42 QPa QPC QbF Qby Q26 QTg Qda Qnu Q5J Q5y Q5L ReceiptHistoryRelocationStep Q35 ReceiptHistoryCoveredDestroy Q4y QcG QkY QfZ Q3K Q1Z QFq QUm Q5c Q48 Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 Q5U Q5G Q36 QFu Q5w Q5V Q2F Q5s QXz Q5H Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r QqO QGc.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import Q4z QGI QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QuY QJc Qd5 Q1L Qtp Qr1 QlG.
Import alist.
Import QdK Qe8.
Import panLang.
Open Scope N_scope.
Import QDo QvG QBc Qxs QBb Qd3V QC6.
Open Scope N_scope.
Import QuY QgC QfS.
Local Opaque evaluate Yi guestAst.
Import Qcrl Qat.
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
Import QT QU Qan Qah QQ QbF Qac QJ Qnu QY QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q7A QaM QcmW QcmU QaT QlS Qas Qat Qhl Qad Qnu QkM Qccb Qab Q1K.
Import Q92 Qcqk QPa QchU QOJ Qby ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q06 Qbnb Qcqp QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqq Qcqr Qcqs Qcqt Qcqu Qcqw Qcqx Qcqy Qcqz Qcr0 Qcr1 Qcr2 Qcr3 Qcr4 Qcr5 Qcr6 Qcr7 Qcr8 Qcr9 QcrA QcrE QcrC Qcrm Q82 Qcmc QaM.
Import Q82 Qcrn Qcro Qwr Qab Qd2r Qd2s Qaw Qd2t Qxs QBb QBc QvG QVz QcG QN Q5S QHx QJ3 QX8 Qd2y QCD Qd2z Q8z Qd3Q Qae Qat QQk Qcsz Q7S QcsI QaT Qan QcsE QcsH QSw Qcn3 Q8k Qcn2 Qcn4 QmO QlT Qac QA2 QR3 QfA Q7a QQ QGs QqO Qti Qcnd Qcne QFF Qq5 QtP QVQ QJ9.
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
Import Qas QeN QT QU Qan QH9 QJ Qab QpH QqH QPv QBj QGa QQj QBs QN Qat QG QAW Qae QG2 QHj Qyp QaX.
Import extra.
Import QWc QmH QlO QVm QUK QV2 Qa9 QKs QBZ QdO QEc QUQ QTs QWk QVt QaT QWD QVg QH1 Qsj Qhv QqH QY QEL QTJ Q5S QkM QA2 QtP Qq5 Q4l Qcox Qab QCD.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QEL QHx Qcsz QVg QA2 Qae QcsJ Q7S QGc Qan QcsE QcsH.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT QU Qan Qtp QlG Qqh QQ QJ QN Qat QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import Qr1 Qat Qa9 QaQ QaM QY QJ Qab QQ Qac Qad QvP Qh5 QyK.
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
Import QaM QQ QbF Qac QJ QN QG QUY.
Open Scope N_scope.
Import Qhv Qsj QQu QA2 QH1 QmO QpH QlT QqH Qq2 Qyj Qq5 QC6 Qaw Qah Qti QmH QEL QRP QFF Qb8 QfA Qcrt QEQ QW3 Qcrr QDX Qyp QqO QGs QQk Qcs4 QcsL Qcs3 QPI QuY Qd5 QSB Qcsy Qcss QvG QHx QzJ QY QkV.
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
Import QG QN QQ QaM Qb8 QqO QcJ QJ Qab QyK QDo Qct6 QFH QX8 Qxs Q8W.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qq2 QuY Qaw Qah Qac QcvP QcvQ QAk QEQ QPI QVg Qhv Qsj QfA QW3 QDX Qd2o QQk Qd2p Qd3R Qd3Q Q8z Qd2n Q52 Q9D Qd2m Qd3U QJ3 QDo QvG Qxs QBb QBc Qd2z QCD QHx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdO Qqh QJ Qae Qaw Qab Qan QQ QG QN QT Qac Qad QeP QlO QvG QfA QvP Qb8 QgC.
Open Scope N_scope.
Import Qh5 QxA Qa9 Qat QaT Q3p QCB QIB Q38.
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
Import Qah QTl Qe0 QJ SiteTracker QU QG QQ QN QT QY Qaw Qb6 Qad Qae Qax.
Import Qan QbY Qac Qdc QgI QaM Qab QY6 QIB QaQ Q0N Q0Y.
Import Q0x ProtectedGlobal.
Import HostMemory.
Import Q2Y Q4k Qat QCB QDX Q37.
Import Q1f Qas QJX QJs QOJ QkM QlS Q5x Q42 QPa QPC QbF Qby Q26 QTg Qda Qnu Q5J Q5y Q5L ReceiptHistoryRelocationStep Q35 ReceiptHistoryCoveredDestroy Q4y QcG QkY QfZ Q3K Q1Z QFq QUm Q5c Q48 Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 Q5U Q5G Q36 QFu Q5w Q5V Q2F Q5s QXz Q5H Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r QqO QGc.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import Q4z QGI QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QuY QJc Qd5 Q1L Qtp Qr1 QlG.
Import alist.
Import QdK Qe8.
Import panLang.
Open Scope N_scope.
Import QDo QvG QBc Qxs QBb Qd3V QC6.
Open Scope N_scope.
Import QuY QgC QfS Qd3W Qd3k QTO Qhv Qq2 QPz QXq QKn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3l QDo QvG Q1L Qd3W Q9C QTi Qhv QPI QUh QdK QSB QcIL Q5P QuY Qsj Qq2 Qd5 Qe8 Qac QQ.
Import QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QaX Qax QhI Qja Qi7 QiW Qi5 Qb8 QiE QjQ QjT QjC QgC QfS Qbe QmH QlT QJK QCf QlO QiF Qnj Qha QgV Qkb QiP QPq.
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
Import Qaw Qan QeP.
Import alignment.
Import extra.
Import option.
Import Qas Qt5.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKL.
Import QXL QX6.
Import QYm.
Import QNq QM4 QYB QfA QYO QT4 QtR Qp1 QbY Qac QeV QeP QdO Qab QdK Qe8 Qd5 QaQ QT QU Qan QlG QQ QJ QN QED Qat QiN Qas QG QY Qa9 Qae QaT Qad Qr1 QDm Qqh Qtp.
Import HostMemory.
Import Qt5 QNq QWZ QmO QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qr1 Q0U Qa9 Qqh QQb QcqP QG QJ QN QT QU QQ Qac QY Qaw Qah QdK QbY Qp1 QlG QtR QAV Qae Qad QeV QxA Qh5 QcqL QcqM.
Import QPz QAV QtR Qp1 Qq2 QY9 QcqI.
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
Import QdO Qqh QJ Qae Qaw Qab Qan QQ QG QN QT Qac Qad QeP QlO QvG QfA QvP Qb8 QgC.
Open Scope N_scope.
Import Qh5 QxA Qa9 Qat QaT Q3p QCB QIB Q38.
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
Import Qah QTl Qe0 QJ SiteTracker QU QG QQ QN QT QY Qaw Qb6 Qad Qae Qax.
Import Qan QbY Qac Qdc QgI QaM Qab QY6 QIB QaQ Q0N Q0Y.
Import Q0x ProtectedGlobal.
Import HostMemory.
Import Q2Y Q4k Qat QCB QDX Q37.
Import Q1f Qas QJX QJs QOJ QkM QlS Q5x Q42 QPa QPC QbF Qby Q26 QTg Qda Qnu Q5J Q5y Q5L ReceiptHistoryRelocationStep Q35 ReceiptHistoryCoveredDestroy Q4y QcG QkY QfZ Q3K Q1Z QFq QUm Q5c Q48 Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 Q5U Q5G Q36 QFu Q5w Q5V Q2F Q5s QXz Q5H Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r QqO QGc.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import Q4z QGI QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QuY QJc Qd5 Q1L Qtp Qr1 QlG.
Import alist.
Import QdK Qe8.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3R Qd2y QvG QBc QkV Qd2p Qd2m Qd3o QDo QCD Qhv Qsj QTi QHx QcJ.
Import Qd3t Q8z Qd3q Qd3p Qd3n Qd3m Qd3l Q52 Q9D Qd3U Qd3W Qxs QBb Qd3V Q7r QcvZ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdCB QdC7 QdEh QdEp Qd3u QdEg.
Import Qd3P Qd3U QBb QTC Q1r QBc Qd3m QdBz QdC8 QdCC QdCD QdCE Qc3Z QcqI.
Import QN QT QJ QaM ProtectedGlobal.
Import QQ QY Qad Qah QaT QG Qaw QU Qax Qac QaX QeV Qd5 Qe8 Qab QdK QaYu QlG.
Import QaYw Qp1.
Import Qc3m.
Import Qc3o Qc3k QaZc QiE QaYF Qae QeP Qc3l.
Import Qc3W Qc3T Qc3Y Qc3X Qc3c Qc3q Qan Qlc Qdc Qc3p.
Import Qr5 QKn QxA Qc3x Qhv QcvZ QXq QcqK QPz QcqJ QcJ QdEZ QdEY QTO QdEa QdEb QdG8 QcqD Qyj Qqh Qb8.
Import QdO QFD Qc3a Qc3r QWm QcYC QlT QQb Qq2 Qq5 QY9 QtP QcqH.
Import QdCA QcqG Qcps QdSf QdSg QdSh QdSi QdSj QdSk QdSl.
Local Opaque evaluate Yi guestAst.
Import Qax.
Import QdEg QdEh SiteTracker QagH QbY Qp1.
Import QagR QTl QsO Qb6.
Import QdSm QdSn Qdc.
Import Parameters.
Import QdSo Qdt5 Qage QagR QdSn Qcg.
Lemma Ylfz key size q(s e:S)hp:w2n(n2w size:word 64)=size ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->lreach(YdSG key size q)s Ylfk e ->exists u,lreach(YdSG key size q)s q u/\lreach q u Ylfk e/\mapped u/\Ya u(strlit key)hp/\ memory u=memory s/\Yn u(Yac hp(n2w size)) /\ w2n hp+size<=w2n(Yac hp(n2w size)) /\w2n(Yac hp(n2w size))<=w2n Yy.
Proof.
intros Off M Hp Cap Path;pose proof(proj1 M)as C.
destruct(Qkm.Yfy _ _ _ _ _ _ _ _ Path)as[(Bad&_)|(body&ls&rt&val&z&Entry&Run&Shape&Srt&Rest)];[discriminate Bad|].
assert(A:extra.OPT_MMAP(eval s)[Const(n2w size)]=Some[ValWord(n2w size)])by reflexivity.
destruct(Yo1 s _ _ _ _ _ _ _ _ _ C Yey Entry A)as(-> & ->).
pose proof(YI _ _ _ _ Run M)as Mz.
lazymatch type of Run with evaluate(_,?en)=_=>destruct(Yd8 en z _ val C eq_refl Run)as(ptr&P&Space&Limit& -> &Mem&G)end.
change(Yn s ptr)in P;unfold Yn in Hp,P;rewrite Hp in P;injection P as<-.
lazymatch type of Rest with lreach _ ?next _ _=>exists next end.
split;[eapply lrs;[apply lr0|eapply l_cont;[exact Entry|exact Run|exact Shape|exact Srt]]|].
split;[exact Rest|split;[exact Mz|split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit key=strlit key));congruence|split;[exact Mem|split;[|split;[specialize(Space Cap);rewrite Off in Space;exact Space|exact Limit]]]]]].
unfold Yn;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
Definition Ylg0:=match QagH.withdrawal_root_allocation with DecCall _ _ _ _(Seq _(DecCall _ _ _ _(Seq _ q)))=>q|_=>panLang.Skip end.
Definition wa:exp 64:=Var Global(strlit "wd_rlp_slices").
Definition wb:exp 64:=panLang.Load One(Op asm.Add[loc "pl";Const(n2w 56)]).
Definition trie:=YdSH[wa;wb;loc "wroot"].
Lemma Ylg1:QagH.withdrawal_root_allocation=YdSG "wroot" 32(Seq trie(YdSG "rqh" 32(Seq Ylfk Ylg0))).
Proof. vm_compute;reflexivity. Qed.
Definition seek:=Qkm.hasc(strlit "compute_requests_hash").
Lemma Ylg2 a b(s e:S):seek a=false ->lreach(Seq a b)s Ylfk e ->exists w,evaluate(a,s)=(None,w) /\ lreach b w Ylfk e.
Proof.
intros Off Path;destruct(Qe0.lreach_seq _ _ _ _ _ Path)as[(Eq&_)|[L|X]];[discriminate Eq| |exact X].
exfalso;unfold seek in Off;rewrite(Qkm.YeOb(strlit "compute_requests_hash")_ _ _ _ L ltac:(vm_compute;reflexivity))in Off;discriminate.
Qed.
Lemma Ylg3(s e:S):lreach(Seq Ylfk Ylg0)s Ylfk e ->e=s.
Proof.
intro Path;destruct(Qe0.lreach_seq _ _ _ _ _ Path)as[(Eq&_)|[L|(w&_&R)]];[discriminate Eq| |].
- destruct(lreach_first _ _ _ _ L)as[(_&A)|(q&t&Edge&_)];[congruence|inversion Edge].
- pose proof(Qkm.YeOb(strlit "compute_requests_hash")_ _ _ _ R ltac:(vm_compute;reflexivity))as Bad;vm_compute in Bad;discriminate.
Qed.
Lemma Ylg4:floor_ok YwW=true.
Proof. vm_compute;reflexivity. Qed.
Import Qage QagR QdSn Qcg QdSo Qdt5.
Theorem Ylg5 input ctxt s0 k(s e:S)hp a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start -> (forall entry,reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry ->YdQR start entry) ->reached QG.entry_call start Yyg s ->lreach Yyg s Ylfk e ->Yn s hp ->w2n hp<=w2n Yy ->w2n YG<=w2n a ->w2n a+8<=w2n hp ->Y2w start a ->memory e a=memory s a.
Proof.
intros D start Pairs Inputs At Path H Cap Low High Key.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as Base.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct final_execution_builder_shapes as(_&_&Shape).
rewrite Shape in At,Path.
destruct(Ylfz "bloom" 256 _ s e hp eq_refl Ms H Cap Path)as(u&U&Wu&Mu&Out&Mem&Hu&Du&Lu).
destruct(Ylg2 YwW _ _ _ eq_refl Wu)as(z&Bloom&Wz).
pose proof(reached_trans _ _ _ _ _ _ At(Y8 _ _ _ _ U))as Au.
assert(B:reached QG.entry_call start YwW u)by(eapply reached_child;[exact Au|apply seq_left_run]).
set(F:=Yl2D(fun x=>x=a)(memory s)).
assert(Phys:w2n Yy<=heapEnd)by(vm_compute;discriminate||reflexivity).
assert(HeldZ:holds F(memory z)).
{ refine(YdTB start u z(panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]))hp(Yac hp(n2w 256))F M Base B Out Hu Lu ltac:(lia)_ _ Bloom).
- intros x Cx;change(x=a)in Cx;subst x;lia.
- rewrite Mem;intros x _;reflexivity. }
assert(Az:reached QG.entry_call start QagH.withdrawal_root_allocation z)by(eapply reached_child;[exact Au|apply seq_right_run;exact Bloom]).
pose proof(YI _ _ _ _ Bloom Mu)as Mz.
assert(HU:has_heap u)by(exists 0,(Yac hp(n2w 256));split;[exact Hu|lia]).
destruct(YdS YwW u z None Ylg4 Mu HU Bloom eq_refl)as(R&l&hz&Hz&_&Lz).
rewrite(Ytr u _ Hu Lu),(Ytr z _ Hz Lz)in R.
rewrite Ylg1 in Az,Wz.
destruct(Ylfz "wroot" 32 _ z e hz eq_refl Mz Hz Lz Wz)as(w&Pw&Ww&Mw&Ow&Memw&Hw&Dw&Lw).
destruct(Ylg2 trie _ _ _ eq_refl Ww)as(t&Build&Wt).
pose proof(reached_trans _ _ _ _ _ _ Az(Y8 _ _ _ _ Pw))as Aw.
assert(Ac:reached QG.entry_call start trie w)by(eapply reached_child;[exact Aw|apply seq_left_run]).
destruct(YdSc input ctxt s0 k w t wa wb(strlit "wroot")hz(Yac hz(n2w 32))F D Pairs Ac)as(Ht&Pt).
- intros ls Enter;apply Inputs;eapply reached_child;[exact Ac|apply called_run with(rt:=One);exact Enter].
- exact Ow.
- exact Hw.
- pose proof(w2n_lt(Yac hz(n2w 32)));lia.
- intros x Cx;change(x=a)in Cx;subst x;split;[exact Low|split;[lia|split;[exact Key|left;lia]]].
- rewrite Memw;exact HeldZ.
- exact Build.
- destruct(Ylfz "rqh" 32 _ t e(Yac hz(n2w 32))eq_refl(YI _ _ _ _ Build Mw)Pt Lw Wt)as(y&_&Wy&_&_&Memy&_).
rewrite(Ylg3 _ _ Wy),Memy;exact(Ht a eq_refl).
Qed.
End QdtE.
Module QdtF.
Import Q4x Qab.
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
Import Qas QT Qag QQ QJ QG Q4l Q7m Q2O Qa9 Q4x QAW QTJ Q3k Q2B Q2N Qti QlT Q0C Qcj6 QKs Q0l QN QaT Qc9j QVC Qat QdO Qq5 Qcpz Qcq5 Qcps Qcq6 QcqG QcqD Qq2 Q7r QPz QcqI QXq QdBx QdBy QdBz QdC9 QJ9 QtP QZ Qaa.
Import HostMemory.
Import QQj QWc QPv QVm QUK QAW QV2 QJ9 QqH QBj QBs.
Import QUQ QWk QVt QH9 QGa QWD Q7m.
Import Q9B.
Import Q69 Q2O QciA QM1 Qcj6 Qcng Qcnr Qcj9 QR3 QVQ Q4x.
Import QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QaX QhI Qi7 QiW Qi5 Qb8 QiE QjQ QjT QjC QgC QfS Qbe QlT QJK QCf QlO QiF Qnj Qha QgV Qkb QiP.
Import Qah Qaw.
Import QKL.
Import QXL QX6.
Import QYm.
Import QM4 QYB QfA QYO QT4 QtR Qp1 QbY Qac QaI QeV QeP QdO Qab QdK Qe8 Qd5 QaQ QT Qag QlG QQ QJ QN QED Qat QiN QZ Qaa Qas QG QaT QDm Qtp QNq QWZ QmO QYJ QWm Q0M Qr1 Q0U Qa9.
Import Qc3c.
Import Qcpv Qcpt Qcpu.
Import Qcpy Qcq0 QTs QEc QUL Qcq4 Q4l QcjD Qcns QcjB QKs QVC Qcq6 QcqA QcqC Q0D QPq Qt5 QcqD Qcps Qcq5 Qcpz Qq5 Q7a QQb Qyj Qqh QtP QTJ Q3k QQf Q2B Q0C Qti Qc9j Q2N QpH Q7R QmH.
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
Import QZ QT Qag Qaa QKn QQ QJ Qab Qat QG Qa9.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QDm QcY4 QYX Qac.
Local Opaque evaluate guestAst.
Import QDm QQ Qq5 QY9 Qcpr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdO Qqh QJ Qaa Qaw QaI Qab QQ QG QN QT Qac Qag QeP QlO QvG QfA QvP Qb8 QgC.
Open Scope N_scope.
Import QZ Qh5 QxA Qa9 Qat QaT Q3p QCB QIB Q38.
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
Import Qah Qe0 QJ SiteTracker QG QQ QN QT Qaw Qcy Qb6.
Import QZ QgG Qag Qaa QbY Qac Qdc QgI QaM Qab QY6 QIB QaQ Q0N Q0Y.
Import Q0x ProtectedGlobal.
Import HostMemory.
Import Qag Q2Y Q4k Qat QCB QDX Q37.
Import Q1f Qas QJX QJs QOJ QkM QlS Q5x Q42 QPa QPC QbF Qby Q26 QTg Q5J Q5y Q5L ReceiptHistoryRelocationStep Q35 ReceiptHistoryCoveredDestroy Q4y QcG QkY QfZ Q3K Q1Z QFq QUm Q5c Q48 Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 Q5U Q5G Q36 QFu Q5w Q5V Q2F Q5s QXz Q5H Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r QqO QGc.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import QbL Q4z QGI QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QuY QJc Qd5 Q1L Qtp Qr1 QlG.
Import alist.
Import QdK Qe8.
Import panLang.
Open Scope N_scope.
Import QDo QvG QBc Qxs QBb Qd3V QC6.
Open Scope N_scope.
Import QuY QgC QfS.
Local Opaque evaluate Yi guestAst.
Import Qcrl Qat.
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
Import QZ QT Qag Qah QQ QbF Qac QJ QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q7A QaM QcmW QcmU QaT QlS Qas Qat Qhl QkM Qccb Qab Q1K.
Import Q92 Qcqk QPa QchU QOJ Qby Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q06 Qbnb Qcqp.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqq Qcqr Qcqs Qcqt Qcqu Qcqw Qcqx Qcqy Qcqz Qcr0 Qcr1 Qcr2 Qcr3 Qcr4 Qcr5 Qcr6 Qcr7 Qcr8 Qcr9 QcrA QcrE QcrC Qcrm Q82 Qcmc QaM.
Import Q82 Qcrn Qcro Qwr Qab Qd2r Qd2s Qaw Qd2t Qxs QBb QBc QvG QVz QcG QN Q5S QHx QJ3 QX8 Qd2y QCD Qd2z Q8z Qd3Q Qat QQk Qcsz Q7S QcsI QaT QcsE QcsH QSw QaI Qcn3 Q8k Qcn2 Qcn4 QmO QlT Qac QA2 QR3 Qaa QfA Q7a QQ QGs QqO Qti Qcnd Qcne QFF Qq5 QtP QVQ QJ9 QZ.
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
Import Qas QeN QT QH9 QJ Qab QpH QqH QPv QBj QGa QQj QBs QN Qat QG QAW QG2 QHj Qyp QaX.
Import extra.
Import QWc QmH QlO QVm QUK QV2 Qa9 QKs QBZ QdO QEc QUQ QTs QWk QVt QaT QWD QVg QH1 Qsj Qhv QqH Qag QEL QTJ Q5S QkM QA2 QtP Qq5 Q4l Qcox Qab QCD.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QEL QHx Qcsz QVg QA2 QcsJ Q7S QGc QcsE QcsH.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QZ QT Qag Qtp QlG Qqh QQ QJ QN Qat QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import Qr1 Qat Qa9 QZ QaQ QaM QJ Qab QQ Qac QvP Qh5 QyK.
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
Import QZ QaM QQ QbF Qac QJ QN QG QUY.
Open Scope N_scope.
Import Qhv Qsj QQu QA2 QH1 QmO QpH QlT QqH Qq2 Qyj Qq5 QC6 Qaw Qah Qti QmH QEL QRP QFF Qag Qb8 QfA Qcrt QEQ QW3 Qcrr QDX Qyp QgG Qaa QqO QGs QQk Qcs4 QcsL Qcs3 QPI QuY Qd5 QSB Qcsy Qcss QvG QHx QzJ QbL QaI QkV.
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
Import QG QN QQ QZ QaM Qb8 QqO QcJ QJ Qab QyK QDo Qct6 QFH QX8 Qxs Q8W.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qq2 QuY Qaw Qah Qac QcvP QcvQ QAk QEQ QPI QVg Qhv Qsj QfA QW3 QDX Qd2o QQk Qd2p Qd3R Qd3Q Q8z Qd2n Q52 Q9D Qd2m Qd3U QJ3 QDo QvG Qxs QBb QBc Qd2z QCD QHx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdO Qqh QJ Qaa Qaw QaI Qab QQ QG QN QT Qac Qag QeP QlO QvG QfA QvP Qb8 QgC.
Open Scope N_scope.
Import QZ Qh5 QxA Qa9 Qat QaT Q3p QCB QIB Q38.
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
Import Qah Qe0 QJ SiteTracker QG QQ QN QT Qaw Qcy Qb6.
Import QZ QgG Qag Qaa QbY Qac Qdc QgI QaM Qab QY6 QIB QaQ Q0N Q0Y.
Import Q0x ProtectedGlobal.
Import HostMemory.
Import Qag Q2Y Q4k Qat QCB QDX Q37.
Import Q1f Qas QJX QJs QOJ QkM QlS Q5x Q42 QPa QPC QbF Qby Q26 QTg Q5J Q5y Q5L ReceiptHistoryRelocationStep Q35 ReceiptHistoryCoveredDestroy Q4y QcG QkY QfZ Q3K Q1Z QFq QUm Q5c Q48 Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 Q5U Q5G Q36 QFu Q5w Q5V Q2F Q5s QXz Q5H Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r QqO QGc.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import QbL Q4z QGI QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QuY QJc Qd5 Q1L Qtp Qr1 QlG.
Import alist.
Import QdK Qe8.
Import panLang.
Open Scope N_scope.
Import QDo QvG QBc Qxs QBb Qd3V QC6.
Open Scope N_scope.
Import QuY QgC QfS Qd3W Qd3k QTO Qhv Qq2 QPz QXq QKn QbL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3l QDo QvG Q1L Qd3W Q9C QTi Qhv QPI QUh QdK QSB QbL QcIL Q5P QuY Qsj Qq2 Qd5 Qe8 Qac QQ.
Import QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QaX QhI Qi7 QiW Qi5 Qb8 QiE QjQ QjT QjC QgC QfS Qbe QmH QlT QJK QCf QlO QiF Qnj Qha QgV Qkb QiP QPq.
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
Import Qaw QZ QeP.
Import alignment.
Import extra.
Import option.
Import Qas Qt5.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKL.
Import QXL QX6.
Import QYm.
Import QNq QM4 QYB QfA QYO QT4 QtR Qp1 QbY Qac QaI QeV QeP QdO Qab QdK Qe8 Qd5 QaQ QT Qag QlG QQ QJ QN QED Qat QiN QZ Qaa Qas QG Qa9 QaT Qr1 QDm Qqh Qtp.
Import HostMemory.
Import Qt5 QNq QWZ QmO QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qr1 Q0U Qa9 Qqh QQb QcqP QG QJ QN QT QQ Qac Qaw Qah QaI QdK QbY Qp1 QlG QtR QAV QZ QeV QxA Qh5 QcqL QcqM.
Import QPz QAV QtR Qp1 Qq2 QY9 QcqI.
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
Import QdO Qqh QJ Qaa Qaw QaI Qab QQ QG QN QT Qac Qag QeP QlO QvG QfA QvP Qb8 QgC.
Open Scope N_scope.
Import QZ Qh5 QxA Qa9 Qat QaT Q3p QCB QIB Q38.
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
Import Qah Qe0 QJ SiteTracker QG QQ QN QT Qaw Qcy Qb6.
Import QZ QgG Qag Qaa QbY Qac Qdc QgI QaM Qab QY6 QIB QaQ Q0N Q0Y.
Import Q0x ProtectedGlobal.
Import HostMemory.
Import Qag Q2Y Q4k Qat QCB QDX Q37.
Import Q1f Qas QJX QJs QOJ QkM QlS Q5x Q42 QPa QPC QbF Qby Q26 QTg Q5J Q5y Q5L ReceiptHistoryRelocationStep Q35 ReceiptHistoryCoveredDestroy Q4y QcG QkY QfZ Q3K Q1Z QFq QUm Q5c Q48 Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 Q5U Q5G Q36 QFu Q5w Q5V Q2F Q5s QXz Q5H Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r QqO QGc.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import QbL Q4z QGI QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QuY QJc Qd5 Q1L Qtp Qr1 QlG.
Import alist.
Import QdK Qe8.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3R Qd2y QvG QBc QkV Qd2p Qd2m Qd3o QDo QCD Qhv Qsj QTi QHx QcJ.
Import Qd3t Q8z Qd3q Qd3p Qd3n Qd3m Qd3l Q52 Q9D Qd3U Qd3W Qxs QBb Qd3V Q7r QcvZ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdCB QdC7 QdEh QdEp Qd3u QdEg.
Import Qd3P Qd3U QBb QTC Q1r QBc Qd3m QdBz QdC8 QdCC QdCD QdCE Qc3Z QcqI.
Import QN QT QJ QaM Qag ProtectedGlobal.
Import QQ Qah QaT QG Qaw Qaa Qac QaX QeV Qd5 Qe8 Qab QdK QaI QaYu QlG.
Import QaYw Qp1.
Import Qc3m.
Import Qc3o Qc3k QaZc QiE QaYF QeP Qc3l.
Import Qc3W Qc3T Qc3Y Qc3X Qc3c Qc3q QZ Qlc Qdc Qc3p.
Import Qr5 QKn QxA Qc3x Qhv QcvZ QXq QcqK QPz QcqJ QcJ QdEZ QdEY QTO QgG QdEa QdEb QdG8 QcqD Qyj Qqh Qb8.
Import QdO QFD Qc3a Qc3r QWm QcYC QlT QQb Qq2 Qq5 QY9 QtP QcqH.
Import QdCA QcqG Qcps QdSf QdSg QdSh QdSi QdSj QdSk QdSl.
Local Opaque evaluate Yi guestAst.
Import QdEg QdEh SiteTracker QagH QbY Qp1.
Import Qafk QsO Qb6.
Import QdSm QdSn Qdc.
Import QCY.
Import Qf9 QaP Qcs Qap Qbp QaX.
Import QpE Qab.
Import QaN5 Qaw Qcy Qa3.
Import Qfy QaH QeG Qa2 QQ QG QT QN QJ Qah Qgr Qb6 QmN Qb8.
Import QDK QahP Qafk.
Import Qcn QxJ Qej Qfl IRBackCapBuilderShift QaI SiteTracker Qahu QdSo.
Import QcrS QcrH QcrG QdP5 QdSp QdSw QdT1 QdT2 Qay.
Local Opaque evaluate Yi guestAst source_work.
Import QdT3 Qdt5 Qdt7 QdtD QdtE QdT5.
Theorem Ylg6 d:2<=d ->covered_exit_facts_late d ->YjL Ylfk Ylfq.
Proof.
intros Two Exits;refine(Ykil d _ _ _).
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ YkLD(Yab _ _ Yei Exits)))).
intros input ctxt s0 k(D& (Funds&Output&Next&Steps&Writers&Arrays&Withdrawals&Layout) & (Meter&_) &Exit)Late s r t j As Ms E Ok W.
unfold start_setup in D;cbv zeta in Meter.
set(start:=set_clock k s0)in*.
assert(Roots:YdYT start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n&Pot&_);exists n;exact Pot).
pose proof(Ydz2 input ctxt s0 k D Roots Next)as Records.
destruct(YhsN input ctxt s0 k D Output Layout Records)as(Sites&Zero).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
assert(Entries:Y7y start).
{ apply(YdWa input ctxt s0 k D Sites(Arrays Sites)).
exact(Withdrawals Sites). }
pose proof(YdYQ input ctxt s0 k D Sites Entries)as Inputs.
destruct(Yfa start M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd QG.entry_call start 0 U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as((_&Inside) &_);destruct(Inside(N.le_0_l _))as((Seeds&_) &_).
destruct(Ylfn start s M As)as(b&last&e&Rb&Tail&Way&Rest).
assert(Ce:1+1<=clock e).
{ pose proof(Ykim d s0 k _ s r t Late As E)as X.
pose proof(evaluate_clock _ _ _ _ E)as Y;pose proof(Yas _ _ _ _(Y8 _ _ _ _ Rest))as Z;lia. }
destruct(Ylfy input ctxt s0 k 1 b last e D U1 P1 Seeds(Yl2b input ctxt s0 k 1 D U1 P1)Sites Writers Inputs(fun u z x y ls v bo arr pl rows n bs c raw stable rcs vs p ls1 rt rv hp=>Yl2e start u z x y ls v bo arr pl rows n bs c raw stable rcs vs p ls1 rt rv hp M B) (Exit Late)Rb Tail Way Ce)as(bo&idx&he&Ae&He&Le&Bo&Bound&Small&Cell&Low&Key).
assert(Bs:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo)).
{ pose proof(path_mapped _ _ _ _ M Ae)as Me.
rewrite(proj2(Yaf _ _(proj1 block_output_name_checked)Yyg e Ylfk s(proj1 Me)ltac:(vm_compute;reflexivity)(Y8 _ _ _ _ Rest)));exact Bo. }
refine(hash_entry s bo idx Ms Bs _ Small r t j E Ok W).
unfold Yl in*;refine(eq_trans(Ylg5 input ctxt s0 k e s he(bo+n2w 64)%w D Sites Inputs Ae Rest He Le _ _ Key)Cell);rewrite Yq by(pose proof(w2n_lt he);lia);lia.
Qed.
End QdtF.
Module QdtG.
Import Q4x Qab.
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
Import Qas QT QQ QJ QG Q4l Q7m Qae Q2O Qa9 Q4x Qad QAW QTJ Q3k Q2B Q2N Qti QlT Q0C Qcj6 QKs Q0l QN QaT Qc9j QVC Qat QdO Qq5 Qcpz Qcq5 Qcps Qcq6 QcqG QcqD Qq2 Q7r QPz QcqI QXq QdBx QdBy QdBz QdC9 QJ9 QtP.
Import HostMemory.
Import QQj QWc QPv QVm QUK QAW QV2 QJ9 QqH QBj QBs.
Import QUQ QWk QVt QH9 QGa QWD Q7m.
Import Q9B.
Import Q69 Q2O QciA QM1 Qcj6 Qcng Qcnr Qcj9 QR3 QVQ Q4x.
Import QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QaX Qax QhI Qja Qi7 QiW Qi5 Qb8 QiE QjQ QjT QjC QgC QfS Qbe QlT QJK QCf QlO QiF Qnj Qha QgV Qkb QiP.
Import QaY Qah Qaw.
Import QKL.
Import QXL QX6.
Import QYm.
Import QM4 QYB QfA QYO QT4 QtR Qp1 QbY Qac QaI QeV QeP QdO Qab QdK Qe8 Qd5 QaQ QT QU Qan QlG QQ QJ QN QED Qat QiN Qas QG Qae QaT Qad QDm Qtp QNq QWZ QmO QYJ QWm Q0M Qr1 Q0U Qa9.
Import Qc3c.
Import Qcpv Qcpt Qcpu.
Import Qcpy Qcq0 QTs QEc QUL Qcq4 Q4l QcjD Qcns QcjB QKs QVC Qcq6 QcqA QcqC Q0D QPq Qt5 QcqD Qcps Qcq5 Qcpz Qq5 Q7a QQb Qyj Qqh QtP QTJ Q3k QQf Q2B Q0C Qti Qc9j Q2N QpH Q7R QmH.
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
Import QT QU Qan QKn QaY QQ QJ Qab Qat QG Qae Qa9.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QDm QcY4 QYX Qac.
Local Opaque evaluate guestAst.
Import QDm QQ Qad Qq5 QY9 Qcpr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdO Qqh QJ Qae Qaw QaI Qab Qan QQ QG QN QT Qac Qad QeP QlO QvG QfA QvP Qb8 QgC.
Open Scope N_scope.
Import Qh5 QxA Qa9 Qat QaT Q3p QCB QIB Q38.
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
Import Qah Qe0 QJ SiteTracker QU QG QQ QN QT Qaw Qcy Qb6 Qad Qae Qax.
Import Qan QbY Qac Qdc QgI QaM Qab QY6 QIB QaQ Q0N Q0Y.
Import Q0x ProtectedGlobal.
Import HostMemory.
Import Q2Y Q4k Qat QCB QDX Q37.
Import Q1f Qas QJX QJs QOJ QkM Q5x Q42 QPa QPC QbF Qby Q26 QTg Qda Qnu Q5J Q5y Q5L ReceiptHistoryRelocationStep Q35 ReceiptHistoryCoveredDestroy Q4y QcG QkY Q3K Q1Z QFq QUm Q5c Q48 Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 Q5U Q5G Q36 QFu Q5w Q5V Q2F Q5s QXz Q5H Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r QqO QGc.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import QbL Q4z QGI QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QuY QJc Qd5 Q1L Qtp Qr1 QlG.
Import alist.
Import QdK Qe8.
Import panLang.
Open Scope N_scope.
Import QDo QvG QBc Qxs QBb Qd3V QC6.
Open Scope N_scope.
Import QuY QgC QfS.
Local Opaque evaluate Yi guestAst.
Import Qcrl Qat.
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
Import QT QU Qan Qah QQ QbF Qac QJ Qnu QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q7A QaM QcmW QcmU QaT Qas Qat Qhl Qad Qnu QkM Qccb Qab Q1K.
Import Q92 Qcqk QPa QchU QOJ Qby ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q06 Qbnb Qcqp QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqq Qcqr Qcqs Qcqt Qcqu Qcqw Qcqx Qcqy Qcqz Qcr0 Qcr1 Qcr2 Qcr3 Qcr4 Qcr5 Qcr6 Qcr7 Qcr8 Qcr9 QcrA QcrE QcrC Qcrm Q82 Qcmc QaM.
Import Q82 Qcrn Qcro Qwr Qab Qd2r Qd2s Qaw Qd2t Qxs QBb QBc QvG QVz QcG QN Q5S QHx QJ3 QX8 Qd2y QCD Qd2z Q8z Qd3Q Qae Qat QQk Qcsz Q7S QcsI QaT Qan QcsE QcsH QSw QaI Qcn3 Q8k Qcn2 Qcn4 QmO QlT Qac QA2 QR3 QfA Q7a QQ QGs QqO Qti Qcnd Qcne QFF Qq5 QtP QVQ QJ9.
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
Import Qas QeN QT QU Qan QH9 QJ Qab QpH QqH QPv QBj QGa QQj QBs QN Qat QG QAW Qae QG2 QHj Qyp QaX.
Import extra.
Import QWc QmH QlO QVm QUK QV2 Qa9 QKs QBZ QdO QEc QUQ QTs QWk QVt QaT QWD QVg QH1 Qsj Qhv QqH QEL QTJ Q5S QkM QA2 QtP Qq5 Q4l Qcox Qab QCD.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QEL QHx Qcsz QVg QA2 Qae QcsJ Q7S QGc Qan QcsE QcsH.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT QU Qan Qtp QlG Qqh QQ QJ QN Qat QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import Qr1 Qat Qa9 QaQ QaM QJ Qab QQ Qac Qad QvP Qh5 QyK.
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
Import QaM QQ QbF Qac QJ QN QG QUY.
Open Scope N_scope.
Import Qhv Qsj QQu QA2 QH1 QmO QpH QlT QqH Qq2 Qyj Qq5 QC6 Qaw Qah Qti QmH QEL QRP QFF Qb8 QfA Qcrt QEQ QW3 Qcrr QDX Qyp QqO QGs QQk Qcs4 QcsL Qcs3 QPI QuY Qd5 QSB Qcsy Qcss QvG QHx QzJ QbL QaI QkV.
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
Import QG QN QQ QaM Qb8 QqO QcJ QJ Qab QyK QDo Qct6 QFH QX8 Qxs Q8W.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qq2 QuY Qaw Qah Qac QcvP QcvQ QAk QEQ QPI QVg Qhv Qsj QfA QW3 QDX Qd2o QQk Qd2p Qd3R Qd3Q Q8z Qd2n Q52 Q9D Qd2m Qd3U QJ3 QDo QvG Qxs QBb QBc Qd2z QCD QHx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdO Qqh QJ Qae Qaw QaI Qab Qan QQ QG QN QT Qac Qad QeP QlO QvG QfA QvP Qb8 QgC.
Open Scope N_scope.
Import Qh5 QxA Qa9 Qat QaT Q3p QCB QIB Q38.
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
Import Qah Qe0 QJ SiteTracker QU QG QQ QN QT Qaw Qcy Qb6 Qad Qae Qax.
Import Qan QbY Qac Qdc QgI QaM Qab QY6 QIB QaQ Q0N Q0Y.
Import Q0x ProtectedGlobal.
Import HostMemory.
Import Q2Y Q4k Qat QCB QDX Q37.
Import Q1f Qas QJX QJs QOJ QkM Q5x Q42 QPa QPC QbF Qby Q26 QTg Qda Qnu Q5J Q5y Q5L ReceiptHistoryRelocationStep Q35 ReceiptHistoryCoveredDestroy Q4y QcG QkY Q3K Q1Z QFq QUm Q5c Q48 Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 Q5U Q5G Q36 QFu Q5w Q5V Q2F Q5s QXz Q5H Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r QqO QGc.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import QbL Q4z QGI QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QuY QJc Qd5 Q1L Qtp Qr1 QlG.
Import alist.
Import QdK Qe8.
Import panLang.
Open Scope N_scope.
Import QDo QvG QBc Qxs QBb Qd3V QC6.
Open Scope N_scope.
Import QuY QgC QfS Qd3W Qd3k QTO Qhv Qq2 QPz QXq QKn QbL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3l QDo QvG Q1L Qd3W Q9C QTi Qhv QPI QUh QdK QSB QbL QcIL Q5P QuY Qsj Qq2 Qd5 Qe8 Qac QQ.
Import QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QaX Qax QhI Qja Qi7 QiW Qi5 Qb8 QiE QjQ QjT QjC QgC QfS Qbe QmH QlT QJK QCf QlO QiF Qnj Qha QgV Qkb QiP QPq.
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
Import Qaw Qan QeP.
Import alignment.
Import extra.
Import option.
Import Qas Qt5.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKL.
Import QXL QX6.
Import QYm.
Import QNq QM4 QYB QfA QYO QT4 QtR Qp1 QbY Qac QaI QeV QeP QdO Qab QdK Qe8 Qd5 QaQ QT QU Qan QlG QQ QJ QN QED Qat QiN Qas QG Qa9 Qae QaT Qad Qr1 QDm Qqh Qtp.
Import HostMemory.
Import Qt5 QNq QWZ QmO QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qr1 Q0U Qa9 Qqh QQb QcqP QG QJ QN QT QU QQ Qac Qaw Qah QaI QdK QbY Qp1 QlG QtR QAV Qae Qad QeV QxA Qh5 QcqL QcqM.
Import QPz QAV QtR Qp1 Qq2 QY9 QcqI.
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
Import QdO Qqh QJ Qae Qaw QaI Qab Qan QQ QG QN QT Qac Qad QeP QlO QvG QfA QvP Qb8 QgC.
Open Scope N_scope.
Import Qh5 QxA Qa9 Qat QaT Q3p QCB QIB Q38.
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
Import Qah Qe0 QJ SiteTracker QU QG QQ QN QT Qaw Qcy Qb6 Qad Qae Qax.
Import Qan QbY Qac Qdc QgI QaM Qab QY6 QIB QaQ Q0N Q0Y.
Import Q0x ProtectedGlobal.
Import HostMemory.
Import Q2Y Q4k Qat QCB QDX Q37.
Import Q1f Qas QJX QJs QOJ QkM Q5x Q42 QPa QPC QbF Qby Q26 QTg Qda Qnu Q5J Q5y Q5L ReceiptHistoryRelocationStep Q35 ReceiptHistoryCoveredDestroy Q4y QcG QkY Q3K Q1Z QFq QUm Q5c Q48 Q5e QVz Q6d QBb Qxs QBc.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q5W Q51 Q5U Q5G Q36 QFu Q5w Q5V Q2F Q5s QXz Q5H Qdx QJ3.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q6r QqO QGc.
Import panLang.
Import Q6G Q5R.
Import panLang.
Import QbL Q4z QGI QAi QRa QTV QhK QcJ QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QuY QJc Qd5 Q1L Qtp Qr1 QlG.
Import alist.
Import QdK Qe8.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3R Qd2y QvG QBc QkV Qd2p Qd2m Qd3o QDo QCD Qhv Qsj QTi QHx QcJ.
Import Qd3t Q8z Qd3q Qd3p Qd3n Qd3m Qd3l Q52 Q9D Qd3U Qd3W Qxs QBb Qd3V Q7r QcvZ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdCB QdC7 QdEh QdEp Qd3u QdEg.
Import Qd3P Qd3U QBb QTC Q1r QBc Qd3m QdBz QdC8 QdCC QdCD QdCE Qc3Z QcqI.
Import QN QT QJ QaM ProtectedGlobal.
Import QQ Qad Qah QaT QG Qaw QU Qax Qac QaX QeV Qd5 Qe8 Qab QdK QaI QaYu QlG.
Import QaYw Qp1.
Import Qc3m.
Import Qc3o Qc3k QaZc QiE QaYF Qae QeP Qc3l.
Import Qc3W Qc3T Qc3Y Qc3X Qc3c Qc3q Qan Qlc Qdc Qc3p.
Import Qr5 QKn QxA Qc3x Qhv QcvZ QXq QcqK QPz QcqJ QcJ QdEZ QdEY QTO QdEa QdEb QdG8 QcqD Qyj Qqh Qb8.
Import QdO QFD Qc3a Qc3r QaY QWm QcYC QlT QQb Qq2 Qq5 QY9 QtP QcqH.
Import QdCA QcqG Qcps QdSf QdSg QdSh QdSi QdSj QdSk QdSl.
Local Opaque evaluate Yi guestAst.
Import Qax.
Import QdEg QdEh SiteTracker QagH QbY Qp1.
Import Qafk QsO Qb6.
Import QdSm QdSn Qdc.
Import QCY.
Import Qf9 QaP Qcs Qap Qbp QaX.
Import QpE QU Qab.
Import QaN5 Qaw Qcy Qa3.
Import Qfy QaH QeG Qa2 QQ QG QT QN QJ Qah Qgr Qb6 QmN Qb8.
Import QDK QahP Qafk.
Import Qcl Qcn QxJ Qej Qfl IRBackCapBuilderShift QaI SiteTracker Qahu Qagd QdSo QdoH.
Import QcrS QcrH QcrG QdP5 QdSp QdSw QdT1 QdT2 Qay Qao.
Local Opaque evaluate Yi guestAst source_work.
  Import Qdoy.
Definition bloom_price:N:=180000000000000000000.
Lemma bloom_lookup:FLOOKUP Yi(strlit "logs_bloom")=Some([(strlit "logs",One);(strlit "out",One)],(Yh guestFn_logs_bloom,One)).
Proof. vm_compute;reflexivity. Qed.
Example no_bloom_table:forallb(fun d:funname*(list(varname*shape)*(prog 64*shape))=>negb(YDL(fst(snd(snd d)))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Transparent Yi.
Lemma no_bloom_body f ps p sh:FLOOKUP Yi f=Some(ps,(p,sh)) ->YDL p=false.
Proof.
intro D;unfold Yi in D;pose proof no_bloom_table as T.
rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _)as[v|]eqn:E;[|discriminate D];injection D as ->.
apply ALOOKUP_In,List.in_rev in E;rewrite forallb_forall in T;specialize(T _ E);cbn[fst snd]in T.
now apply Bool.negb_true_iff in T.
Qed.
Local Opaque Yi.
  Definition at_call(s:S)(p:prog 64)(u:S):=(p=YwW/\u=s) \/exists ls rt,QJ.entry_call s(strlit "logs_bloom")[panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]);loc "bloom"]p ls rt/\u=set_locals ls(dec_clock s).
Definition bloom_only(f:mlstring):option N:=if bool_decide(f=strlit "logs_bloom")then Some bloom_price else None.
Definition bloom_call_price:N:=YA YwW+bloom_price.
Lemma call_quote:Qa8.normal_quote_using(fun _ _=>None)bloom_only YwW=Some bloom_call_price.
Proof. vm_compute;reflexivity. Qed.
Lemma bloom_call_work(s:S): (forall p ls rt,QJ.entry_call s(strlit "logs_bloom")[panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]);loc "bloom"]p ls rt ->QbT.Ybq(set_locals ls(dec_clock s))p bloom_price) ->mapped s ->QbT.Ybq s YwW bloom_call_price.
Proof.
intros Body M r t k E Ok W.
refine(QJ.YaMx(at_call s)YDL _(fun _ _=>None)bloom_only _ YwW bloom_call_price _ call_quote s r t k(or_introl(conj eq_refl eq_refl))M E Ok W).
- intros p u q v Safe _[(-> & ->)|(ls&rt&En& ->)]Step.
+right;unfold YwW,discard in Step;inversion Step;subst;do 2 eexists;split;[eassumption|reflexivity].
+exfalso;destruct En as(vs&_&L&_);rewrite(proj1 M)in L.
pose proof bloom_lookup as Fn.
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
clear -Safe;vm_compute in Safe;discriminate Safe.
- intros f ps p sh n D Q u r1 t1 k1 V Mu E1 Ok1 W1;unfold bloom_only in Q;destruct(bool_decide(f=strlit "logs_bloom"));[injection Q as<-|discriminate Q].
destruct V as[(-> & ->)|(ls&rt&En& ->)].
+exfalso.
pose proof(no_bloom_body f ps YwW sh D)as X;clear -X;vm_compute in X;discriminate X.
+exact(Body p ls rt En r1 t1 k1 E1 Ok1 W1).
- split;[vm_compute;reflexivity|exact I].
Qed.
Lemma loaded_value(s:S)addr p w v:eval s addr=Some(ValWord p) ->memory s p=panSem.Word w ->eval s(panLang.Load One addr)=Some v ->v=ValWord w.
Proof.
intros A R E;cbn[eval]in E;rewrite A in E;cbn[ValWord mem_load mem_load_f]in E.
destruct(is_wf_shape _ _)in E;try discriminate E;destruct(classical_dec _)in E;try discriminate E.
rewrite R in E;injection E as<-;reflexivity.
Qed.
Example call_not_later:forallb(fun p=>negb(YDL p))(Qca.subs withdrawal_root_allocation)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma layout_order(t:S)raw safe:Yl21 t raw safe ->Yl2L t raw safe.
Proof.
intros(A&B&C&R);split;[exact A|split;[exact B|split;[exact C|]]].
intros i I;cbv zeta;rewrite(N.mul_comm i 8);exact(R i I).
Qed.
  Theorem bloom_call_entry(start e s:S)he bo raw data m cap:mapped start ->base_addr start=n2w 2701131776 ->reached QG.entry_call start Yyg e ->reached QG.entry_call start YwW s ->Yn e he ->w2n he<=w2n Yy ->FLOOKUP(globals e)(strlit "bo")=Some(ValWord bo) ->m<=8388608 ->Yl1z e bo raw data m cap ->lreach Yyg e YwW s ->QbT.Ybq s YwW bloom_call_price.
Proof.
intros M Base Ae As He Le Bo Small Rows R.
pose proof(path_mapped _ _ _ _ M Ae)as Me;pose proof(path_mapped _ _ _ _ M As)as Ms.
pose proof(YdTA start s YwW M Base ltac:(vm_compute;reflexivity)As)as Scratch.
rewrite(proj2(proj2 final_execution_builder_shapes))in R.
destruct(Qe0.YmD _ _ _ _ _ _ _ _ R)as[(Bad&_)|(pc&ls&sh&val&z& (vs&Args&Look&_) &Call&_&Rest)];[discriminate Bad|].
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Me),Yey in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Yd8 en z(n2w 256)val(proj1 Me)eq_refl Call)as(p&Hp&Room&Limit& -> &Mem&Gl)end.
change(Yn e p)in Hp;unfold Yn in He,Hp;rewrite He in Hp;injection Hp as<-;specialize(Room Le).
change(w2n(n2w 256:word 64))with 256 in Room.
lazymatch type of Rest with lreach _ ?x _ _=>set(b:=x)in*end.
assert(Sb:s=b).
{ destruct(Qe0.lreach_seq _ _ _ _ _ Rest)as[(Bad&_)|[Left|(w&_&Right)]];[discriminate Bad| |].
- destruct(Qe0.lreach_first _ _ _ _ Left)as[(_&E)|(q&u&E&_)];[exact E|inversion E].
- exfalso;pose proof(Qca.lreach_sub _ _ _ _ Right)as X;pose proof call_not_later as Y;rewrite forallb_forall in Y;specialize(Y _ X);vm_compute in Y;discriminate Y. }
rewrite Sb in*;clear Sb s.
assert(Lb:Ya b(strlit "bloom")he)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Gb:globals b=globals e|+(strlit "heap_ptr",ValWord(Yac he(n2w 256))))by(unfold b;cbn[set_var set_locals globals];exact Gl).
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
match goal with|- QbT.Ybq ?x _ _=>set(entry:=x)end.
assert(O:Ya entry(strlit "out")he)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(L:Ya entry(strlit "logs")raw)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hb:Yn entry(Yac he(n2w 256))).
{ change(FLOOKUP(globals b)(strlit "heap_ptr")=Some(ValWord(Yac he(n2w 256))));rewrite Gb,FLOOKUP_UPDATE;reflexivity. }
assert(Setup:YOy entry(Yac he(n2w 256))he YcZ YcY YG).
{ unfold YOy;split;[exact Ms|split;[exact O|split;[exact Hb|split;[exact Scratch|split;[exact Limit|split;[|exact Room]]]]]].
refine(N.le_trans _ _ _ Le _);apply N.leb_le;vm_compute;reflexivity. }
destruct(Yl22 e entry bo raw data m cap he He Rows(fun a _ _=>eq_trans(eq_refl:memory entry a=memory b a) (f_equal(fun mem=>mem a)Mb)))as(Count&_&Cells).
refine(priced_short_bloom entry _ he _ _ _ raw Setup L(layout_order _ _ _ Cells)_).
rewrite Count.
destruct Rows as(h&_&_&Front& (_&_&Fits&Low&High&Top) &_).
change(w2n Yy)with 2952790016 in Top.
change(w2n YG)with 2701132496 in Front;lia.
Qed.
Definition covered_exit_facts_late d:=covered_starts(fun _ _ s0 k=>Yfi d s0 k ->YlYS(set_clock k s0)(1+1)).
Theorem covered_bloom_call_late d:2<=d ->covered_exit_facts_late d ->YjL YwW bloom_call_price.
Proof.
intros Two Exits;refine(Ykil d _ _ _).
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ YkLD(Yab _ _ Yei Exits)))).
intros input ctxt s0 k(D& (Funds&Output&Next&Steps&Writers&Arrays&Withdrawals&Layout) & (Meter&_) &Exit)Late s r t j As Ms E Ok W.
unfold start_setup in D;cbv zeta in Meter.
set(start:=set_clock k s0)in*.
assert(Roots:YdYT start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n&Pot&_);exists n;exact Pot).
pose proof(Ydz2 input ctxt s0 k D Roots Next)as Records.
destruct(YhsN input ctxt s0 k D Output Layout Records)as(Sites&Zero).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
assert(Entries:Y7y start).
{ apply(YdWa input ctxt s0 k D Sites(Arrays Sites)).
exact(Withdrawals Sites). }
pose proof(YdYQ input ctxt s0 k D Sites Entries)as Inputs.
destruct(Yfa start M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd QG.entry_call start 0 U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as((_&Inside) &_);destruct(Inside(N.le_0_l _))as((Seeds&_) &_).
destruct(Yl2K start s M As)as(b&last&e&Rb&Tail&Way&Rest).
assert(Ce:1+1<=clock e).
{ pose proof(Ykim d s0 k _ s r t Late As E)as X.
pose proof(evaluate_clock _ _ _ _ E)as Y;pose proof(Yas _ _ _ _(Y8 _ _ _ _ Rest))as Z;lia. }
destruct(YlYT input ctxt s0 k 1 b last e D U1 P1 Seeds(Yl2b input ctxt s0 k 1 D U1 P1)Sites Writers Inputs(fun u z x y ls v bo arr pl rows n bs c raw stable rcs vs p ls1 rt rv hp=>Yl2e start u z x y ls v bo arr pl rows n bs c raw stable rcs vs p ls1 rt rv hp M B) (Exit Late)Rb Tail Way Ce)as(bo&raw&data&m&cap&he&Ae&He&Le&Bo&Small&Rows).
exact(bloom_call_entry start e s he bo raw data m cap M B Ae As He Le Bo Small Rows Rest r t j E Ok W).
Qed.
End QdtG.
Module QdtH.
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
Import QaP QeQ Qay QbM QT QN Qds QrN QA0 QBr QdJJ Qjc QoT Q7t Qbx QbY Qq4 QJ QrR Qhj Qfl QdPp QdKK QwD.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import QdPq QkT QdSn.
  Import Qdo8 Qdeo Qdo9 Qdsv Qdt9.
Definition final_sites:=List.map strlit["build_block_access_list_rlp";"validate_block_access_list_gas_limit";"compute_state_root";"build_mpt_indexed"].
Definition Ylft:N:=Eval vm_compute in match marked_open Ylfs(fun _ _=>None)known_symbol YHG with Some(n,_)=>n|None=>0 end.
Print Ylft.
Lemma Ylg7:marked_open Ylfs(fun _ _=>None)known_symbol YHG=Some(Ylft,final_sites).
Proof. vm_compute;reflexivity. Qed.
Theorem Ylfu cost:region_quote Ylfs silent(known_env cost)YHG=Some(open_value cost(Ylft,final_sites)).
Proof.
refine(marked_correct _ _ _ _ _ _ _ _ _ _ Ylg7).
- intros g b t H;discriminate H.
- intro f;unfold known_symbol,known_env;destruct(existsb _ _);[apply named_quote|apply Yamh].
Qed.
End QdtH.
Module QdtI.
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
Import QN QT QQ QaQ Qad Qae QJ QY QG QaT Qlc QbY Qac Qar QdJZ QaF1 QiF Qay Qao Qab Qai Qaj.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QdJa Qdqq QB1 Qdqr.
Definition row_bytes:=28368.
Theorem iteration_grows {F}(start st u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start YdC st ->evaluate(YdC,st)=(None,u) ->sourceBase<=YUh st/\YUh st+row_bytes<=YUh u<=w2n Yy.
Proof.
intros M B U P At Run;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YkVJ start st 0 M B U P(N.le_0_l _)At)as(h&fp&sp&Ptr&Ord).
pose proof(proj1 Ptr)as Ph;pose proof Ord as(Low&High&_);change(Yn st h)in Ph.
destruct(Yaz YA YdC st)as(k&W).
destruct(YaiA st u k(proj1 Ms)Run W)as(decode&dend&entry&z&tx&rv&d&j&Dec&_&De&Dd&Dc&Dg&Eg&Tg&Tx&Ce&_&To&_).
pose proof(f_equal snd Dg)as G1;pose proof(f_equal snd Eg)as G2;pose proof(f_equal snd Tg)as G3;cbn[Yx snd]in G1,G2,G3.
assert(Hd:Yn decode h)by(unfold Yn;rewrite G1;exact Ph).
assert(Pd:YaH decode h fp sp)by(unfold YaH;rewrite G1;exact Ptr).
assert(Md:mapped decode)by(split;[exact(eq_trans Dc(proj1 Ms))|rewrite Dd;exact(proj2 Ms)]).
destruct(YcqR decode dend h fp sp tx(n2w 0)Md Pd Ord ltac:(change(0+8<=w2n h);change(2701131776<=w2n h)in Low;lia)Dec)as(h1& (H1&_) &_&Grow1&_).
pose proof(reached_trans _ _ _ _ _ _ At To)as En.
destruct(YkV9 start entry 0 M B U P(N.le_0_l _)En)as(h2&fp2&sp2&Ptr2&Ord2).
assert(h2=h1).
{ pose proof(proj1 Ptr2)as X;change(Yn entry h2)in X;unfold Yn in X;rewrite G2 in X;rewrite H1 in X;now injection X. }
subst h2.
destruct(body_grows start entry z h1 fp2 sp2 rv M B U P En(path_mapped _ _ _ _ M En)Ptr2 Ord2 Tx)as(h3&H3&Grow3).
assert(Hu:Yn u h3)by(unfold Yn;rewrite G3;exact H3).
rewrite(YkVM _ _ Ph),(YkVM _ _ Hu);split;[exact Low|change(w2n h1+27968<=w2n h3<=w2n Yy)in Grow3;unfold row_bytes;lia].
Qed.
  Definition heap_rank {F}(s:state 64 F):=(w2n Yy-N.max sourceBase(YUh s))/row_bytes.
Lemma heap_rank_step {F}(s u:state 64 F):sourceBase<=YUh s ->YUh s+row_bytes<=YUh u<=w2n Yy ->heap_rank u+1<=heap_rank s.
Proof.
unfold heap_rank,row_bytes;change(w2n Yy)with 2952790016;unfold sourceBase;intros A B.
rewrite !N.max_r by lia.
rewrite<-(N.div_add(2952790016-YUh u)1 28368)by lia.
apply N.Div0.div_le_mono;lia.
Qed.
End QdtI.
Module QdtJ.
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
Import QT Qao QQ QN QbM Qay.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem Qzm.
Import QaS Qe3 QJ QeQ Qao QaN Qg2 QaP Qm0 Qcz Qce QbH Qav Qfd.
Import Classical.
Open Scope N_scope.
Local Opaque evaluate Yi root_lookup.
  Definition resumes(r:option(panSem.result 64)):bool:=match r with Some Error|Some TimeOut|Some(FinalFFI _)=>false|_=>true end.
Definition has_heap {F} (s:state 64 F):=exists low,YaJ low(globals s).
Definition floor_ok(p:prog 64):bool:=check_marks[]p&&Yg8 p&&excludes_site Ynb Yno p.
Import Qcg.
Section VariableRounds.
Context {F:Type}.
Variable C:N.
Theorem Ylg8 root(start:state 64 F)g body(inv:state 64 F ->N ->Prop): (forall s n v r u,reached root start(While g body)s ->mapped s ->has_heap s ->inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->exists price,YdR C(dec_clock s)body price/\ match r with None|Some panSem.Continue=>exists m,m<n/\ inv u m/\ YA(While g body)+price+m<=n|_=>price<=n end) ->forall n s,reached root start(While g body)s ->mapped s ->has_heap s ->inv s n ->YdR C s(While g body) (YA(While g body)+n).
Proof.
intros step;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s Re M H I r t k E good W.
rewrite YaO in W;cbn[work_layer]in W;unfold Yam in W.
pose proof(evaluate_eqn(While g body)s)as E0;rewrite E in E0;cbn[evaluate_body]in E0;rewrite fix_clock_evaluate in E0.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E0,W;[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|intros _;exact H]|].
destruct(clock s=?0)eqn:K;[injection E0 as -> ->;contradiction|apply N.eqb_neq in K].
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E0 as ->_;contradiction).
destruct(step _ _ _ _ _ Re M H I G Nz ltac:(lia)B nt)as(price&Pay&next).
destruct(Yaz YA body(dec_clock s))as[j J].
destruct(Pay _ _ _ B nt J)as(X&Y);change(room(dec_clock s))with(room s)in X.
rewrite<-YaO,J in W.
destruct res as[res|];[destruct res|];cbn[Ykh]in W;cbn[owed resumes]in X;try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];nia|first[discriminate|intros _;exact(Y eq_refl)]]].
all:destruct next as(m&smaller&next&cost);destruct(Yaz YA(While g body)u)as[h Hw];destruct(IH _ smaller u(reached_child _ _ _ _ _ _ Re(while_next_run g body s v _ u G Nz K B ltac:(auto))) (YI _ _ _ _ B M) (Y eq_refl)next _ _ _(eq_sym E0)good Hw)as(X2&Y2);rewrite Hw in W;injection W as<-;split;[nia|exact Y2].
Qed.
End VariableRounds.
End QdtJ.
Module QdtK.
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
Import QT Qa7 Qa3C Qa3D.
Open Scope N_scope.
Import Qda.
Definition Ylg9(gas:word 64):=N.min 16777216(w2n gas).
Definition YlgA(limit:N)(a b gas:word 64):=w2n a+Ylg9 gas<=limit/\ w2n b+w2n gas<=limit.
Definition charge(gas left bank sg floor:word 64):=YSh false(gas-left-bank-sg)%w floor.
Definition allowance(limit:N)(a b:word 64):=2*limit-(w2n a+w2n b).
  Lemma YlgB limit(a b gas left bank sg floor intrinsic regular:word 64)spill:limit<=200000000 ->YlgA limit a b gas ->w2n intrinsic<=w2n gas ->w2n regular<=w2n intrinsic ->w2n regular<=16777216 ->w2n floor<=Ylg9 gas ->let launch:=w2n(Yadl gas intrinsic regular)in let reserve:=w2n(Yadm gas intrinsic regular)in w2n bank<=reserve+w2n intrinsic ->w2n left+w2n bank<=w2n gas ->w2n left+spill<=launch+w2n regular ->w2n sg=reserve+(w2n intrinsic-w2n regular)+spill-w2n bank ->let u:=launch-w2n left in let a':=(a+charge gas left bank sg floor)%w in let b':=(b+sg)%w in u<=16777216/\w2n a'<=limit/\w2n b'<=limit/\ allowance limit a' b'+u<=allowance limit a b.
Proof.
intros Low(A&B)Paid Part Cap Floor launch reserve Bank Left Rem State u x y.
destruct(Yadn _ _ _ Paid Cap)as(L&G);fold launch reserve in L,G.
unfold Ylg9 in A,Floor.
assert(Used:w2n(gas-left-bank)%w=w2n gas-w2n left-w2n bank).
{ rewrite !word_sub_w2n by(apply WORD_LS;try rewrite word_sub_w2n by(apply WORD_LS;lia);lia);lia. }
assert(Net:w2n sg<=w2n(gas-left-bank)%w)by(clear - Rem Left Used G State Part;lia).
assert(C:w2n(charge gas left bank sg floor)=N.max(w2n(gas-left-bank)%w-w2n sg)(w2n floor)).
{ unfold charge;rewrite Yadc,word_sub_w2n by(apply WORD_LS;lia);reflexivity. }
assert(Max:w2n(charge gas left bank sg floor)<=N.min 16777216(w2n gas))by(clear - L G State Part C Used Floor Cap;lia).
assert(Regular:w2n a+w2n(charge gas left bank sg floor)<=limit)by(clear - A Max;lia).
assert(Storage:w2n b+w2n sg<=limit)by(clear - B Used Net;lia).
assert(Charge:u<=w2n(charge gas left bank sg floor)+w2n sg).
{ unfold u;clear - C Used G Bank;lia. }
assert(Small:u<=16777216)by(unfold u;clear - L;lia).
clear - Low Regular Storage Small Charge.
unfold allowance,x,y;rewrite !QrN.sum_value by(unfold QrN.wrap;lia);lia.
Qed.
End QdtK.
Module QdtL.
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
Import QT Qa7 Qa3C Qa3D.
Open Scope N_scope.
Definition YlgC(w:word 64):word 64:=if word_lt w(n2w 0)then n2w 0 else w.
Lemma YlgD(w bank:word 64)n:w2n bank<=200000000 ->n<=200000000 ->(w+bank)%w=n2w n ->w2n(YlgC w)=n-w2n bank.
Proof.
intros B Cap Sum.
assert(L:word_lt w(n2w 0)=(2^63<=?w2n w)).
{ pose proof(WORD_LT w(n2w 0))as L;rewrite !word_msb_w2n in L;change(INT_MIN 64)with(2^63)in L;change(w2n(n2w 0:word 64))with 0 in L;change(2^63<=?0)with false in L.
destruct(2^63<=?w2n w),(word_lt w(n2w 0));try reflexivity;exfalso.
- assert(X:false=true)by(apply(proj2 L);right;split;[reflexivity|intro H;discriminate H]);discriminate X.
- destruct(proj1 L eq_refl)as[(_&H)|(H&_)];[lia|discriminate H]. }
unfold YlgC;rewrite L.
pose proof(QrN.YhwD w bank)as Cases.
rewrite Sum,w2n_n2w,!N.mod_small in Cases by(change(dimword 64)with 18446744073709551616;lia).
unfold QrN.wrap in Cases;clear Sum;pose proof(w2n_lt w)as Lt;change(dimword 64)with 18446744073709551616 in Lt.
change(2^63)with 9223372036854775808.
destruct(N.leb_spec 9223372036854775808(w2n w));[change(w2n(n2w 0:word 64))with 0|];lia.
Qed.
End QdtL.
Module QdtM.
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
Import QT QN QU Qam Qa7 Qa3C Qa3D QaO QZ Qaj.
Open Scope N_scope.
Import Qdh QJ QaM.
  Theorem YlgE {F} (s t:state 64 F)bo before state_gas floor tail ret:code s=Yi ->FLOOKUP(globals s) (strlit "bo")=Some(ValWord bo) ->Ya s(strlit "used_before_refund")before ->Ya s(strlit "tx_state_gas_nat")state_gas ->eval s(RField 2(Var Local(strlit "intrinsic")))=Some(ValWord floor) ->evaluate(Yadg tail,s)=(Some(panSem.Return ret),t) ->exists(v last:state 64 F)a b,Yl s bo 0=panSem.Word a/\Yl s bo 8=panSem.Word b/\ reached(Yadg tail)s tail v/\ evaluate(tail,v)=(Some(panSem.Return ret),last) /\ FLOOKUP(globals v)(strlit "bo")=Some(ValWord bo) /\ Yl v bo 0=panSem.Word(a+YSh false(before-state_gas)%w floor)%w/\ Yl v bo 8=panSem.Word(b+state_gas)%w.
Proof.
intros C Bo Before State Floor E.
destruct(Yz3 _ _ _ _ _ _ _ _ _ _(reached_root _ s)E)as(args&p&ls&sh&val&z&last&A&L&_&Max&At&Body).
rewrite C in L.
assert(V:val=ValWord(YSh false(before-state_gas)%w floor)).
{ assert(Sub:eval s(Op Sub[Var Local(strlit "used_before_refund");Var Local(strlit "tx_state_gas_nat")])=Some(ValWord(before-state_gas)%w))by(cbn[eval extra.OPT_MMAP];rewrite Before,State;reflexivity).
pose proof A as H;unfold Yadf in H;cbn[extra.OPT_MMAP]in H;rewrite Sub,Floor in H;injection H as<-.
exact(Yadb false _ _ _ _ _(dec_clock s)_ _ L Max). }
subst val;set(charged:=YSh false(before-state_gas)%w floor)in*.
pose proof(Yadj _ _ _ _ L(set_locals ls(dec_clock s))_ _ C Max)as Inv;unfold Yx in Inv;injection Inv as M G.
lazymatch type of Body with evaluate(_,?start)=_=>set(entry:=start)in*end.
assert(Bo':FLOOKUP(globals entry)(strlit "bo")=Some(ValWord bo))by(change(FLOOKUP(globals z) (strlit "bo")=Some(ValWord bo));rewrite G;exact Bo).
assert(Ch:Ya entry(strlit "tx_regular_gas")charged)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Sg:Ya entry(strlit "tx_state_gas_nat")state_gas)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact State).
destruct(Yc4 _ _ _ _ _ _ Body)as(u&First&Rest).
destruct(Yc4 _ _ _ _ _ _ Rest)as(v&Second&End).
destruct(Yadi _ _ _ _ _ _ Bo' Ch First)as(a&Old&NewCell&Other).
destruct(Ybr _ _ _ _ First)as(Loc&Gl).
assert(Bu:FLOOKUP(globals u) (strlit "bo")=Some(ValWord bo))by(rewrite Gl;exact Bo').
assert(Su:Ya u(strlit "tx_state_gas_nat")state_gas)by(unfold Ya;rewrite Loc;exact Sg).
destruct(Yadi _ _ _ _ _ _ Bu Su Second)as(b&Old' &NewCell' &Other').
assert(D:(bo+n2w 0)%w<>(bo+n2w 8)%w)by(intro X;apply(proj1(YdI bo 0 8 ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)))in X;discriminate).
exists v,last,a,b.
split;[unfold Yl;rewrite<-M;exact Old|].
split;[unfold Yl;rewrite<-M;unfold Yl in Old';rewrite Other in Old' by congruence;exact Old'|].
split.
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;exact First]|apply seq_right_run;exact Second]. }
split;[exact End|].
split;[rewrite(proj2(Ybr _ _ _ _ Second));exact Bu|].
split;[unfold Yl;rewrite Other' by exact D;exact NewCell|exact NewCell'].
Qed.
End QdtM.
Module QdtN.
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
Import QT QN QU Qa7 Qa3C Qa3D QZ.
Open Scope N_scope.
Import Qdh QJ QaM Qda QdtK QdtL QdtM.
Definition counters {F} (s:state 64 F)bo a b:=FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\ Yl s bo 0=panSem.Word a/\Yl s bo 8=panSem.Word b.
Definition YlgF(gas left bank intrinsic regular sg:word 64):=let launch:=w2n(Yadl gas intrinsic regular)in let reserve:=w2n(Yadm gas intrinsic regular)in w2n bank<=reserve+w2n intrinsic/\ w2n left+w2n bank<=w2n gas/\ exists spill(raw:word 64),w2n left+spill<=launch+w2n regular/\ (raw+bank)%w=n2w(reserve+(w2n intrinsic-w2n regular)+spill) /\ sg=YlgC raw.
Lemma YlgG {F} limit(s t:state 64 F)bo a b gas left bank sg floor intrinsic regular ret:limit<=200000000 ->YlgA limit a b gas ->w2n intrinsic<=w2n gas ->w2n regular<=w2n intrinsic ->w2n regular<=16777216 ->w2n floor<=Ylg9 gas ->YlgF gas left bank intrinsic regular sg ->code s=Yi ->counters s bo a b ->Ya s(strlit "used_before_refund") (gas-left-bank)%w ->Ya s(strlit "tx_state_gas_nat")sg ->eval s(RField 2(Var Local(strlit "intrinsic")))=Some(ValWord floor) ->evaluate(Yadg charge_tail,s)=(Some(panSem.Return ret),t) ->let u:=w2n(Yadl gas intrinsic regular)-w2n left in exists v last a' b',reached(Yadg charge_tail)s charge_tail v/\ evaluate(charge_tail,v)=(Some(panSem.Return ret),last) /\counters v bo a' b' /\ u<=16777216/\ w2n a'<=limit/\w2n b'<=limit/\ allowance limit a' b'+u<=allowance limit a b.
Proof.
intros Low Room Paid Part Cap Floor(Bank&Left&spill&raw&Rem&Eq& ->)C(Bo&A&B)Gross State Fl E u.
destruct(YlgE _ _ _ _ _ _ _ _ C Bo Gross State Fl E)as(v&last&x&y&X&Y&R&End&Bv&Xv&Yv).
rewrite A in X;rewrite B in Y;injection X as<-;injection Y as<-.
exists v,last;do 2 eexists;split;[exact R|split;[exact End|split;[exact(conj Bv(conj Xv Yv))|]]].
refine(YlgB _ _ _ _ _ _ _ _ _ _ spill Low Room Paid Part Cap Floor Bank Left Rem _).
apply YlgD;[| |exact Eq];destruct Room as(_&G);pose proof(proj2(Yadn _ _ _ Paid Cap));lia.
Qed.
End QdtN.
Module QdtO.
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
Import QT QN QU Qa7 Qa3C Qa3D QZ.
Open Scope N_scope.
Import Qdh QJ QaM Qda QdtK QRq Qak QbY QG QdtN QU.
Local Opaque evaluate Yi.
Section Rows.
Context {F:Type} (start:state 64 F) (limit:N) (debit:state 64 F ->N ->Prop).
Definition YlgH(s:state 64 F):=reached QG.entry_call start Yeb s.
Definition residual(s:state 64 F)left:=forall bo a b,counters s bo a b ->allowance limit a b<=left.
Definition charge_site s t entry pay:=YlgH s/\ reached QG.entry_call start YdC(dec_clock s) /\ evaluate(YdC,dec_clock s)=(None,t) /\ reached YdC(dec_clock s)Yae entry/\reached Yae entry(Yadg charge_tail)pay.
Definition charge_inputs:=forall s t entry pay settled out gas left bank sg floor,charge_site s t entry pay ->reached Yae entry Yao5 settled ->Ya settled(strlit "gas")gas ->Ya settled(strlit "out")out ->Yl settled out 0=panSem.Word left ->Yl settled out 56=panSem.Word bank ->Ya pay(strlit "used_before_refund") (gas-left-bank)%w ->Ya pay(strlit "tx_state_gas_nat")sg ->eval pay(RField 2(Var Local(strlit "intrinsic")))=Some(ValWord floor) ->exists bo a b intrinsic regular,counters pay bo a b/\YlgA limit a b gas/\ w2n intrinsic<=w2n gas/\w2n regular<=w2n intrinsic/\w2n regular<=16777216/\ w2n floor<=Ylg9 gas/\YlgF gas left bank intrinsic regular sg/\ debit(dec_clock s) (w2n(Yadl gas intrinsic regular)-w2n left).
End Rows.
End QdtO.
Module QdtP.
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
Import QT QU Qa7 Qa3C Qa3D.
Open Scope N_scope.
Import Qdh QJ QaM QRq Qak Qda QdtL.
Definition YlgI:prog 64:=If(Cmp Less(loc "tx_state_gas")(panLang.Const(n2w 0))) (Assign Local(strlit "tx_state_gas_nat")(panLang.Const(n2w 0)))panLang.Skip.
Definition YlgJ:exp 64:=Op Add[RField 1(loc "intrinsic");Yao2 72].
Definition YlgK:=Dec(strlit "tx_state_gas")One YlgJ(Dec(strlit "tx_state_gas_nat")One(loc "tx_state_gas")(Seq YlgI(Yadg charge_tail))).
Lemma YlgL:prefix_target(Yaeu "tx_state_gas") [strlit "used_before_refund";strlit "out";strlit "intrinsic"]Yao4=Some YlgK.
Proof. reflexivity. Qed.
Lemma YlgM {F} (s t:state 64 F)w:Ya s(strlit "tx_state_gas")w ->Ya s(strlit "tx_state_gas_nat")w ->evaluate(YlgI,s)=(None,t) ->Ya t(strlit "tx_state_gas_nat")(YlgC w) /\memory t=memory s/\ forall k,k<>strlit "tx_state_gas_nat" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof.
intros R S E;destruct(Qjy.YdHQ _ _ _ _ _ E)as(v&G&Eq).
unfold loc in G;cbn[eval]in G;unfold Ya in R;rewrite R in G.
change(Some(ValWord(if word_lt w(n2w 0)then n2w 1 else n2w 0:word 64))=Some(ValWord v))in G.
injection G as<-;unfold YlgC.
destruct Eq as[(Z& ->)|(NZ&x&X& ->)].
- destruct(word_lt w(n2w 0));[discriminate Z|auto].
- destruct(word_lt w(n2w 0));[|congruence];injection X as<-.
unfold Ya;cbn[set_var set_locals memory locals];rewrite FLOOKUP_UPDATE.
split;[reflexivity|split;[reflexivity|intros k K;rewrite FLOOKUP_UPDATE;destruct(decide _);congruence]].
Qed.
End QdtP.
Module QdtQ.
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
Import QT QU Qa7 QeL Qa1 Qa3C Qa3D QZ.
Open Scope N_scope.
Import Qdh QJ QaM QRq Qak Qda QaB QdtL.
Import QdtP QgI.
Theorem YlgN {F} (s t:state 64 F)ret:evaluate(Yae,s)=(Some(panSem.Return ret),t) ->exists(settled charge last:state 64 F)out gas left bank state_fee delta,reached Yae s Yao5 settled/\ Ya settled(strlit "gas")gas/\ Ya settled(strlit "out")out/\ Yl settled out 0=panSem.Word left/\ Yl settled out 56=panSem.Word bank/\ reached Yae s(Yadg charge_tail)charge/\ Ya charge(strlit "used_before_refund") (gas-left-bank)%w/\ Ya charge(strlit "out")out/\Yl charge out 72=panSem.Word delta/\ eval charge(RField 1(loc "intrinsic"))=Some(ValWord state_fee) /\ Ya charge(strlit "tx_state_gas_nat") (YlgC(state_fee+delta)%w) /\ evaluate(Yadg charge_tail,charge)=(Some(panSem.Return ret),last).
Proof.
intro Run;destruct(checked_prefix _ _ _ _ settlement_path _ _ _ _ _(reached_root _ s)Run)as(u&z&R&_&D).
destruct(YDA _ _ _ _ _ _ _ _ _ R D)as(v&endst&V&_&Reach&Tail).
destruct(Yyk _ _ _ _ V)as(used& ->).
destruct(Ya8W _ _ _ _ V)as(mid&bank&A&B& ->).
destruct(Ya8W _ _ _ _ A)as(gas&left&G&L& ->).
destruct(FLOOKUP(locals u)(strlit "out"))as[[[out]| | ]|]eqn:Ptr;try solve[unfold Yao2,increment in L;cbn[eval extra.OPT_MMAP is_wf_shape]in L;rewrite Ptr in L;discriminate].
destruct(checked_prefix _ _ _ _ YlgL _ _ _ _ _ Reach Tail)as(b&z1&At&Kept&Raw).
assert(Out:Ya b(strlit "out")out).
{ unfold Ya;rewrite(Kept _(or_intror(or_introl eq_refl)));cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ptr. }
destruct(YDA _ _ _ _ _ _ _ _ _ At Raw)as(val&z2&Add&_&Next&Run2).
destruct(YB5 _ _ _ _ Add)as(fee&delta&Fee&DeltaRead& ->).
pose proof(YlY _ _ _ _(Ybj b _ _(n2w 72)Out)DeltaRead)as Cell.
destruct(YDA _ _ _ _ _ _ _ _ _ Next Run2)as(v&last&Val&_&SeqAt&Run3).
unfold loc in Val;cbn[eval set_var set_locals locals]in Val;rewrite FLOOKUP_UPDATE in Val.
change(Some(ValWord(fee+delta)%w)=Some v)in Val;injection Val as<-.
destruct(YaG YlgI _ _ _ _ eq_refl Run3)as(charge&Clip&End).
destruct(YlgM(set_var(strlit "tx_state_gas_nat")(ValWord(fee+delta)%w)(set_var(strlit "tx_state_gas")(ValWord(fee+delta)%w)b))charge(fee+delta)%w ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)Clip)as(Sg&Mem&Slots).
exists u,charge,last,out,gas,left,bank,fee,delta;repeat first[assumption|split].
- exact(YlY _ _ _ _(Ybj u _ _(n2w 0)Ptr)L).
- exact(YlY _ _ _ _(Ybj u _ _(n2w 56)Ptr)B).
- eapply reached_child;[exact SeqAt|apply seq_right_run;exact Clip].
- unfold Ya;rewrite Slots by discriminate;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(FLOOKUP(locals b)(strlit "used_before_refund")=Some(ValWord(gas-left-bank)%w));rewrite(Kept _(or_introl eq_refl));cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold Ya;rewrite Slots by discriminate;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Out.
- unfold Yl;rewrite Mem;exact Cell.
- unfold loc;cbn[eval];rewrite Slots by discriminate;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fee.
Qed.
End QdtQ.
Module QdtR.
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
Import QT QN Qa7 Qa3C Qa3D.
Open Scope N_scope.
Import QJ QaM Qda QdtL QbY QdtN.
Local Opaque evaluate Yi.
Import QdtL.
Definition on_return(gas left bank intrinsic regular fee delta:word 64):=w2n fee=w2n intrinsic-w2n regular/\ w2n bank<=w2n(Yadm gas intrinsic regular)+w2n intrinsic/\ w2n left+w2n bank<=w2n gas/\ exists spill,w2n left+spill<=w2n(Yadl gas intrinsic regular)+w2n regular/\ (delta+bank)%w=n2w(w2n(Yadm gas intrinsic regular)+spill).
Lemma YlgO gas left bank intrinsic regular fee delta:on_return gas left bank intrinsic regular fee delta ->YlgF gas left bank intrinsic regular(YlgC(fee+delta)%w).
Proof.
intros(E&B&L&spill&Rem&S).
split;[exact B|split;[exact L|exists spill,(fee+delta)%w;split;[exact Rem|split;[|reflexivity]]]].
rewrite<-WORD_ADD_ASSOC,S.
rewrite<- (n2w_w2n fee)at 1;rewrite word_add_n2w,E;f_equal;lia.
Qed.
Section Rows.
Context {F:Type} (start:state 64 F) (limit:N) (debit:state 64 F ->N ->Prop).
End Rows.
End QdtR.
Module QdtS.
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
Import QT QN QJ QB1 QbY Qay Qao Qaj Qac QQ Qar Qai Qdc Qaa Qak QG.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q0e Qv0 QdtN QZ QaZa QlY Qi2 Qag.
Theorem YlgP {F}(start s t:state 64 F)lower k:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YdC s ->lower<=clock s ->evaluate(YdC,s)=(None,t) ->source_work YA YdC s=Some k ->exists entry z rv,reached YdC s Yae entry/\ evaluate(Yae,entry)=(Some(panSem.Return rv),z) /\ (forall bo a b,counters entry bo a b<->counters s bo a b) /\Yx t=Yx z.
Proof.
intros M B Prior Saved At Time Run Work.
destruct(YS9 Yewf YdC start s lower decoder_after_block_record M B Prior Saved At Time)as(bo&initial&Bo&_).
destruct(Yewg start s lower bo M B Prior Saved At Time Bo)as(hp&fp&sp&Ptr&Ord&Room).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YaiA s t k(proj1 Ms)Run Work)as(d&dz&en&z&tx&rv&cost&proc&Decode&_&_&Dom&Code&InMem&OutMem&EndMem&Exec&_&_&Reach&_).
assert(Md:mapped d)by(split;[rewrite Code;apply Ms|rewrite Dom;apply Ms]).
assert(Pd:YaH d hp fp sp)by(unfold YaH;rewrite(f_equal snd InMem:globals d=globals s);exact Ptr).
exists en,z,rv;split;[exact Reach|split;[exact Exec|split;[|exact EndMem]]].
assert(Ge:FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo)).
{ rewrite(f_equal snd OutMem:globals en=globals dz).
rewrite(Yao _ _(proj1 output_tail_keeps_record) (_,d)(proj1 Md)(eq_refl:keeps_key(strlit "bo")YcwF Yln=true)_ _ Decode).
rewrite<-(f_equal snd InMem:globals d=globals s)in Bo;exact Bo. }
assert(Con:forall off,off+8<=88 ->Yl en bo off=Yl s bo off).
{ intros off Small;unfold Yl.
destruct(YcqR d dz hp fp sp tx(bo+n2w off)%w Md Pd Ord ltac:(rewrite Yq by(pose proof(w2n_lt hp);lia);lia)Decode)as(_&_&_&_&Keep).
rewrite(f_equal fst OutMem:memory en=memory dz),Keep.
exact(f_equal(fun g=>fst g(bo+n2w off)%w)InMem). }
intros p a b;unfold counters;rewrite Ge,Bo;split;intros(H&A&B0);injection H as<-; [rewrite(Con 0 ltac:(lia))in A;rewrite(Con 8 ltac:(lia))in B0|rewrite(Con 0 ltac:(lia)),(Con 8 ltac:(lia))];auto.
Qed.
End QdtS.
Module QdtT.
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
Import QT QN Qa7 Qa3C Qa3D.
Open Scope N_scope.
Import Qdh QJ QaM QdtK Qak QbY QG QdtN.
Local Opaque evaluate Yi.
Import Parameters.
Section LocalCharge.
Context {F:Type} (start:state 64 F) (limit:N) (debit:state 64 F ->N ->Prop).
Definition body_tail:=forall entry z ret pay last v fin bo a b,reached QG.entry_call start Yae entry ->evaluate(Yae,entry)=(Some(panSem.Return ret),z) ->reached Yae entry(Yadg charge_tail)pay ->evaluate(Yadg charge_tail,pay)=(Some(panSem.Return ret),last) ->reached(Yadg charge_tail)pay charge_tail v ->evaluate(charge_tail,v)=(Some(panSem.Return ret),fin) ->counters v bo a b ->counters z bo a b.
Definition funded(s:state 64 F)fuel:=exists bo a b,counters s bo a b/\ w2n a<=limit/\ w2n b<=limit/\ allowance limit a b<=fuel.
End LocalCharge.
End QdtT.
Module QdtU.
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
Import QT QN Qa7 Qa3C Qa3D.
Open Scope N_scope.
Import QJ QaM QbY.
Local Opaque evaluate Yi.
Import Parameters.
Import QPM.
Import extra.
Lemma YlgQ {F}(s t:state 64 F):evaluate(YdC,dec_clock s)=(None,t) ->2<=clock s.
Proof.
intros E;destruct(N.eq_dec(clock(dec_clock s))0)as[Zero|Pos];[|change(clock s-1<>0)in Pos;lia].
unfold YdC in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate E].
rewrite Zero in E;discriminate E.
Qed.
Section History.
Context {F:Type} (start:state 64 F) (limit:N) (debit:state 64 F ->N ->Prop).
End History.
End QdtU.
Module QdtV.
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
Import QN QT QU QQ QaQ Qad QJ QG QaT Qlc QbY Qac QaF1 QiF Qay Qao Qab Qai.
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
Import QN QT QG QQ QJ Qai Qem Qgc QeN Qfl QMv.
Open Scope N_scope.
Import QN QT QG QQ QJ Qai Qem Qgc QeN QMv QdJG QdJH Qfl QaP QbM QdJa Qcz Qcg.
Open Scope N_scope.
Local Opaque inner_limit YgN evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import Qad.
Import Qdqv QdJa Qdqr QdtI.
Definition env:=state 64 HostMemory.HostMemory.
Import QII QaP QcQ.
Local Opaque evaluate.
Lemma YlgR(start s t:env)ds js:mapped start ->base_addr start=n2w 2701131776 ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->block_transactions s t ds js ->reached QG.entry_call start Yeb s ->N.of_nat(List.length ds)+heap_rank t<=heap_rank s.
Proof.
intros M B U P Trace;induction Trace;intro At.
- cbn[List.length N.of_nat];lia.
- unfold Yam in H.
destruct(eval s tx_guard)as[[[w]| | ]|]eqn:G;try discriminate H.
apply Bool.andb_true_iff in H as[Nz Tick].
apply Bool.negb_true_iff in Nz,Tick;apply N.eqb_neq in Tick.
assert(Ne:w<>n2w 0)by(intro Eq;subst w;discriminate Nz).
assert(Row:reached QG.entry_call start YdC(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;eassumption||lia]).
assert(Next:reached QG.entry_call start Yeb u).
{ eapply reached_child;[exact At|eapply while_next_run with(w:=w)(r:=None);[exact G|exact Ne|lia|exact H0|left;reflexivity]]. }
destruct(iteration_grows start(dec_clock s)u M B U P Row H0)as(Lo&Up).
pose proof(heap_rank_step s u Lo Up).
specialize(IHTrace Next);cbn[List.length];rewrite Nat2N.inj_succ;lia.
Qed.
Theorem YlgS input ctxt s0 k s t n:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->base_addr start=n2w 2701131776 ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start Yeb s ->evaluate(Yeb,s)=(None,t) ->Ya s(strlit "i") (n2w 0) ->Ya s(strlit "ntx")n ->YeS n - YeS(n2w 0)<=8279.
Proof.
intros D start M Base U P At Run I Ntx.
destruct(Yaz YA Yeb s)as[j Work].
destruct(proj2(YaiC s t None j(proj1(path_mapped _ _ _ _ M At))Run Work)eq_refl)as(ds&js&Trace&_).
rewrite<-(YcpP _ _ _ _ _ _ Trace I Ntx).
pose proof(YlgR _ _ _ _ _ M Base U P Trace At)as Bound.
destruct(YldI input ctxt s0 k s D M U P At)as(hp&Ph&Low&High).
assert(Cap:heap_rank s<=8279).
{ unfold heap_rank,row_bytes;rewrite(YkVM s hp Ph);change(w2n Yy)with 2952790016.
transitivity((2952790016-2717909712)/28368);[apply N.Div0.div_le_mono;lia|vm_compute;discriminate]. }
lia.
Qed.
End QdtV.
Module QdtW.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qagk QJ SiteTracker QG Qah QQ Qb6 Qcy QU Qaw QT QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import lemmas.
Import finite_map.
Import panLang.
Import QdtV QaXV QnE QbY QcQ QaN.
Theorem YlgT input ctxt s0 k init last w:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->reached QG.entry_call start(Seq Yeb Yfs)init ->evaluate(Yeb,init)=(None,last) ->Ya last(strlit "ntx")w ->w2n w<=8279.
Proof.
intros D start Sites At Run End.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Yfa start M(Yaa _ _ _ D)(Yfb _(proj1 M)Sites))as[Pr Sv].
destruct(Ycpa start init M At)as(u&Pub&_&Eq).
assert(Ntx:Ya init(strlit "ntx")w).
{ unfold Ya in End;rewrite(Ybg(strlit "ntx")Yeb eq_refl init last None Run I)in End;exact End. }
assert(N:Ya u(strlit "ntx")w)by(unfold Ya;rewrite<-Eq;exact Ntx).
pose proof(YcpT start init M At)as First.
assert(Head:reached QG.entry_call start Yeb init)by(eapply reached_child;[exact At|apply seq_left_run]).
pose proof(YlgS input ctxt s0 k init last w D M(Yaa _ _ _ D)Pr Sv Head Run First Ntx)as Small.
destruct(YdTc start u w M Pub N)as(s&si&AtS&Late&Si&Transfer).
destruct(YdTe input ctxt s0 k 0 D Pr Sv s si AtS(N.le_0_l _)Si)as(hp&fp&sp&pl&P&O&SiFit&Obj&PlFit&n&Bound&Word).
pose proof(Transfer _ _ _ _ P O SiFit Obj PlFit)as Stored;unfold Yl in Stored;rewrite Word in Stored;injection Stored as<-.
clear -Small Bound. change(YeS(n2w 0))with 9223372036854775808 in Small. unfold YeS in Small.
change(INT_MIN 64)with 9223372036854775808 in Small.
change(dimword 64)with 18446744073709551616 in Small.
rewrite !w2n_n2w in*;change(dimword 64)with 18446744073709551616 in*.
change(2^32)with 4294967296 in Bound.
rewrite(N.mod_small n)in Small by lia. rewrite N.mod_small in Small by lia.
rewrite N.mod_small by lia;lia.
Qed.
End QdtW.
Module QdtX.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QJ SiteTracker QG Qb6 QU QT.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import lemmas.
Import finite_map.
Import panLang.
Import QbY QaN.
Import QdtW Qdt0 Qdeo QaX.
Definition YlgU(p:prog 64):=match p with|Seq panLang.Skip(DecCall _ _ f _ _)=>bool_decide(f=strlit "build_block_access_list_rlp") |_=>false end.
Definition rights:=List.repeat seq_second 5.
Lemma list_route:unique_route(seq_second::rights)YlgU(Seq Yeb Yfs)YHG.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition before(j:nat):=match rest_after j Yfs with Seq a _=>a|_=>panLang.Skip end.
Lemma YlgV {F} p q ds(s u:state 64 F):framed(strlit "ntx")p=true ->follows_route(seq_second::ds) (Seq p q)s YHG u ->Ylfb s ->exists t,follows_route ds q t YHG u/\Ylfb t.
Proof.
intros Frame(body&t&Eq&Step&Rest)Small.
change(Some q=Some body)in Eq;injection Eq as<-.
exists t;split;[exact Rest|].
inversion Step;subst;try assumption.
intros w Ntx;apply Small;unfold Ya in*.
match goal with Run:evaluate(_,_)= (None,_) |- _=>rewrite<-(Ybg _ _ Frame _ _ None Run I);exact Ntx end.
Qed.
Theorem YlgW input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->reached QG.entry_call start YHG u ->Ylfb u.
Proof.
intros D start Sites Site.
destruct(YeX _ _ _ _ start u list_route(evaluate_decls_functions _ guestAst s0 D)Site)as(init&At&body&last&Eq&Edge&Tail).
change(Some Yfs=Some body)in Eq;injection Eq as<-.
assert(Run:evaluate(Yeb,init)=(None,last))by(inversion Edge;subst;assumption).
assert(Small:Ylfb last)by(intros w W;exact(YlgT input ctxt s0 k init last w D Sites At Run W)).
destruct(YlgV(before 0%nat) (rest_after 1%nat Yfs) (List.repeat seq_second 4)_ _ eq_refl Tail Small)as(t1&R1&S1).
destruct(YlgV(before 1%nat) (rest_after 2%nat Yfs) (List.repeat seq_second 3)_ _ eq_refl R1 S1)as(t2&R2&S2).
destruct(YlgV(before 2%nat) (rest_after 3%nat Yfs) (List.repeat seq_second 2)_ _ eq_refl R2 S2)as(t3&R3&S3).
destruct(YlgV(before 3%nat) (rest_after 4%nat Yfs) (List.repeat seq_second 1)_ _ eq_refl R3 S3)as(t4&R4&S4).
destruct(YlgV(before 4%nat) (rest_after 5%nat Yfs) (List.repeat seq_second 0)_ _ eq_refl R4 S4)as(t5&R5&S5).
change(YHG=YHG/\ t5=u)in R5;destruct R5 as(_& ->);exact S5.
Qed.
End QdtX.
Module QdtY.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QcN Qac QhI QaI QbY Qd5 Qb8 QhY QdK Qab Qcd Qaz QhJ QaZY QeP QaZb QaE.
Definition journal_output_regions key log bo arr b n:=YLt key bo arr b n \/ (b=log/\n=YP).
Import QkP.
Definition YlgX {F}(start:state 64 F):=forall b bs,reached QG.entry_call start YaM b ->FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) ->w2n bs<=2732371776.
Theorem journal_floor input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->forall st,reached QG.entry_call start YaM st ->YaJ 2717909712(globals st) /\ (YlgX start \/YaJ 2749148992(globals st)).
Proof.
intros D start Sys Cut U P st Seen;destruct(Ycxl input ctxt s0 k sys lower D Sys Cut U P)as(b&hdr&bo&arr&Visit&Next&Layout&Gap&Out).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Ycu9 Yk2 Yof b sys(path_mapped _ _ _ _ M Visit)Next)as(first&At&Frame&Which).
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Root.
assert(L:YK3 first hdr bo)by(change(YK3(Yj first)hdr bo);rewrite Frame;exact Layout).
assert(O:YpS first bo(w2n arr+128)[(56,arr);(64,n2w 0)])by(change(YpS(Yj first)bo(w2n arr+128)[(56,arr);(64,n2w 0)]);rewrite Frame;exact Out).
destruct L as(Bog&Low&Floor&Table).
destruct(Ym5 input ctxt s0 k first _ first D Root(reached_root _ _))as(bs&B&K).
pose proof Table as(q&tab&G&Slot&Sp&TabGap&Fit&_&Tight&Empty);rewrite B in G;injection G as<-.
set(key:=YE bs)in*.
assert(Initial:YcO first key)by(exists bs,tab;exact(conj B(conj Slot(conj Sp(conj TabGap(conj Tight(conj Empty(conj Tight Empty)))))))).
destruct(proj1(proj2(proj2 O)))as(hp&H&Fits&High).
destruct(Ycxs input ctxt s0 k first lower D Root ltac:(destruct Which as[->|(v&m&u&R&_&Eq&_&Reach)];[exact Cut|pose proof(evaluate_clock _ _ _ _ R);pose proof(Yas _ _ _ _ Reach);lia])U P)as(key0&log&bo0&Sk&J&Cap&Bo0&Before&Past).
rewrite K in Sk;injection Sk as<-;rewrite Bog in Bo0;injection Bo0 as<-.
pose proof(YeT start st b(proj1 M)Seen Visit)as ->.
assert(Limit:w2n log+16777216<=w2n bo)by exact Past.
assert(HighFloor:YaJ 2717909712(globals b)).
{ change(YaJ 2717909712(globals(Yj b)));rewrite<-Frame.
exists hp;split;[exact H|split;[|exact High]].
change(2701132496<=w2n bs)in Sp;lia. }
split;[exact HighFloor|]. destruct(N.le_gt_cases(w2n bs)2732371776)as[Small|Large].
- left;intros x r X R. pose proof(YeT start x b(proj1 M)X Visit)as ->.
change(FLOOKUP(globals(Yj b))(strlit "bs")=Some(ValWord r))in R;rewrite<-Frame in R.
change(FLOOKUP(globals first)(strlit "bs")=Some(ValWord r))in R;rewrite B in R;injection R as<-;exact Small.
- right;change(YaJ 2749148992(globals(Yj b)));rewrite<-Frame.
exists hp;split;[exact H|split;[lia|exact High]].
Qed.
End QdtY.
Module QdtZ.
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
Import QU QZ Qab QaM QaX QaQ Qat QaCs ProtectedGlobal Qao Qay.
Import QN QT QQ QJ Qem QeN Qfl Qv6.
Open Scope N_scope.
Import QN QT QQ QJ Qem QeN Qv6 QdJ6 QdJG QdJH Qfl.
Open Scope N_scope.
Import QbY QdJG QdJI QdJO Qhj Qa8 FrameIterationWork.
Import QU QQ QdIz ProtectedGlobal Qao Qay QbM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Qa9 Qat QT QU QQ QN Qha Qab QaT QJ.
Import Qef.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import QiN QZ QaQ.
Import QbX QaM.
Import QbT QnS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation listing:=(listed(YkRo++YkRm)).
Import QkT Qaso QRM Qj2.
Open Scope N_scope.
  Import QdXi.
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
Definition union_sites(n:N):Prop:=forall u,reached merge_program s YxV u ->exists src c,Ya u(strlit "src")src/\Yl u src 24=panSem.Word c/\w2n c<=n.
Lemma merge_env:n<2^63 ->union_sites n ->@Yhi F merge_program s(merge_callee(union_counted n)).
Proof.
intros Small Sites f ps p sh k D P;destruct(decide(f=strlit "htab_union_into"))as[->|N].
- unfold merge_callee in P;destruct(decide _)as[_|X]in P;[injection P as<-|contradiction].
assert(E:p=YxV).
{ assert(D0:FLOOKUP Yi(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(YxV,One)))by(vm_compute;reflexivity).
rewrite D0 in D;injection D as _<- _;reflexivity. }
subst p;intros u r t k At M;destruct(Sites u At)as(src&c&Src&C&Le).
exact(counted_union_work u src c n M Src C Le Small r t k).
- exact(Ydr _ _ _ _(YFD _ _ _ _ _ D(merge_listing f k _ P N))).
Qed.
Definition outer_entries(M:N):Prop:=forall u v,reached merge_program s merge_stage u ->eval u(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)]))=Some v ->exists c,v=ValWord c/\w2n c<=M.
Lemma round_quote x:exists k,region_quote no_marks no_loops(merge_callee x)merge_round=Some k/\k+4<=merge_step+x.
Proof.
eexists;split;[cbv -[N.max N.add N.mul];reflexivity|unfold merge_step;lia].
Qed.
Lemma round_budget:n<2^63 ->union_sites n ->YbZ merge_program s merge_round(merge_step+union_counted n-4).
Proof.
intros Small Sites;destruct(round_quote(union_counted n))as(k&Q&Le).
intros u r t j At M E Good W.
pose proof(YP2 merge_program s no_marks _ _ _(merge_env Small Sites)(unmarked _ _)Q u r t j At M E Good W);lia.
Qed.
Lemma stage_budget M:n<2^63 ->union_sites n ->outer_entries M ->YbZ merge_program s merge_stage(20+(merge_step+union_counted n)*M).
Proof.
intros Small Sites Outer u r t k At Map;revert r t k.
assert(Go:QbT.Ybq u merge_stage(20+(merge_step+union_counted n)*M));[|exact Go].
pose proof At as At0;rewrite merge_stage_shape in At0|-*.
set(row:=merge_step+union_counted n)in*.
assert(Exact:QbT.Ybq u(Dec(strlit "cap")One(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)])) (Dec(strlit "i")One(Const(n2w 0))(Seq(While merge_guard merge_round)finish))) ((1+operand_steps(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)]):exp 64))+((1+operand_steps(Const(n2w 0):exp 64))+ (1+((YA(While merge_guard merge_round)+(YA(While merge_guard merge_round)+(row-4))*M)+2))))).
{ apply YkTS;intros v V.
destruct(Outer u v At V)as(c& -> &Le).
pose proof(reached_child _ _ _ _ _ _ At0(dec_run _ _ _ _ _ _ V eq_refl))as A1.
apply YkTS;intros z Z;cbn[eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ A1(dec_run(strlit "i")One(Const(n2w 0))(Seq(While merge_guard merge_round)finish)(set_var(strlit "cap")(ValWord c)u)(ValWord(n2w 0))eq_refl eq_refl))as A2.
set(x:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord c)u))in*.
assert(Mx:mapped x)by exact Map.
apply(YGO _ finish _ 2 x Mx);[|exact(@YdY F _ YFD finish 2 eq_refl)].
intros r t k Run Good W.
pose proof(reached_child _ _ _ _ _ _ A2(seq_left_run _ _ _))as A3.
eapply N.le_trans;[|apply N.add_le_mono_l,N.mul_le_mono_l;exact(N.le_trans _ _ _(Ye63 c)Le)].
refine(@Ye64 F merge_program s(strlit "i")(strlit "cap")merge_round(row-4)(fun _=>True)_ _ _ _ x t(n2w 0)c r k A3 Mx Logic.I _ _ _ Run Good W).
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
assert(S3:YA(While merge_guard merge_round)=4)by reflexivity.
rewrite S1,S2,S3 in B;assert(4<=row)by(unfold row,merge_step;lia).
replace(4+(row-4))with row in B by lia;lia.
Qed.
Definition stage_mark(k:N)(p:prog 64):option N:=if cap_stage p then Some k else None.
Lemma program_quote k x:exists m,region_quote(stage_mark k)no_loops(merge_callee x)merge_program=Some m/\m<=80+5*x+k.
Proof.
eexists;split;[cbv -[N.max N.add N.mul];reflexivity|lia].
Qed.
  Theorem merge_counted_work M:mapped s ->n<2^63 ->union_sites n ->outer_entries M ->QbT.Ybq s merge_program(merge_counted n M).
Proof.
intros Map Small Sites Outer r t j E Good W.
set(k:=20+(merge_step+union_counted n)*M).
destruct(program_quote k(union_counted n))as(m&Q&Le).
assert(Marks:region_checks(reached merge_program s)(stage_mark k)merge_program).
{ apply YS4;intros q c In.
assert(L:marked_regions(stage_mark k)merge_program=[(merge_stage,k)])by reflexivity.
rewrite L in In;destruct In as[X|[]];injection X as<- <-;exact(stage_budget M Small Sites Outer). }
pose proof(YP2 merge_program s(stage_mark k)_ _ _(merge_env Small Sites)Marks Q s r t j(reached_root _ _)Map E Good W)as B.
unfold merge_counted,k in*;lia.
Qed.
End Count.
End QdtZ.
Module Qdta.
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
Import Qkb QN QT QJ.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_merge_tx_into_block).
Import asm.
Import QarJ QED Qas9 QKV Qef.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QV6 QaT Qa0 QED QeN QaM Qab Q3l QQ Qcx Qat Qa9.
Local Opaque Yi evaluate.
Import Qwm Qaz QhN QdQz QdR1 QdLF QdLK QG QbT Qac.
Theorem wd_merge_bound {F}(initial x:state 64 F)bs pl rows n bo arr tx log builder:mapped initial ->reached QG.entry_call initial merge_program x ->Ya6 x bs pl rows n bo arr tx log builder ->Ypx x ->Ybq x merge_program QdXi.YlAV.
Proof.
intros M A Tables Empty.
destruct(Ykym x bs pl rows n bo arr tx log builder Tables)as(hp&old&fresh&Top&_).
pose proof(Ykyt initial x hp _ bs tx _ old fresh M A Top Empty)as Zero.
pose proof(YkiP initial x hp _ bs tx _ old fresh M A Top Zero)as Sites.
exact(QdtZ.merge_counted_work x 3145727 0(path_mapped _ _ _ _ M A)ltac:(vm_compute;reflexivity)Sites Zero).
Qed.
End Qdta.
Module Qdtb.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbn Qao QT QU Qa8 Qbx Qds QeC Qhc Qfo QmY Qkw QmX QdKr.
Open Scope N_scope.
Import QNZ Qay QbM Qao QT Qbn Qa8 Qbx Qsy Qni QKR Qaso QaM QU Qgc QJ QeN Qu6 QyL.
Open Scope N_scope.
  Definition credited:=YoX|+ (strlit "ws_account_leaf",QdYY.leaf_steps) |+ (strlit "decode_account_from_leaf",QdZG.leaf_cost) |+ (strlit "htab_set",QdVR.YJ9) |+ (strlit "get_code",QdjL.code_price).
Lemma credited_good F:@Ydq F(YaI credited).
Proof.
unfold credited.
eapply QDN.YkTG;[|vm_compute;reflexivity|exact(@QdjL.code_budget F)].
eapply QDN.YkTG;[|vm_compute;reflexivity|exact(QdVR.YWs F)].
eapply QDN.YkTG;[| |exact(@QdZG.account_price F)].
- eapply QDN.YkTG;[exact YHQ| |exact(QdYY.YRQ F)].
vm_compute;reflexivity.
- vm_compute;reflexivity.
Qed.
Definition account_plan:list step:=[Sink 300 "ws_get_account_optional";Row 40 "u256_byte_length" [top];Sink 300 "htab_item";Sink 300 "lst_new";Sink 300 "lst_push";Sink 300 "bal_ensure_account";Row 40 "memcpy" [top;top;(40,40)];Row 40 "memcpy" [top;top;(24,24)];Row 40 "memcpy" [top;top;(16,16)];Row 60 "lst_upsert_idx" [top;(40,40);top];Row 60 "lst_upsert_idx" [top;(24,24);top];Row 60 "bal_list_remove_idx" [top;(40,40);top];Row 60 "bal_list_remove_idx" [top;(16,16);top];Row 60 "bal_list_remove_idx" [top;(24,24);top];Row 60 "bal_remove_change" [top;(16,16);(40,40);top];Row 60 "bal_remove_change" [top;(24,24);(16,16);top];Row 60 "bal_remove_change" [top;(32,32);(24,24);top];Sink 300 "add_balance_change";Sink 300 "add_nonce_change";Sink 300 "add_code_change";Sink 300 "bal_remove_change";Sink 300 "get_pre_tx_account";Sink 300 "idx_start_account"].
Definition accounted:state2:=List.fold_left(Ykg1 trial_text)account_plan(credited,sharp_rows).
Definition row_price:option N:=option_map rc(cost(known(fst accounted) (snd accounted)) (Ykfz trial_text(fst accounted) (snd accounted)60)60 YbX[]).
Definition account_row_price:N:=Eval vm_compute in match row_price with Some n=>n|None=>0 end.
Print account_row_price.
Lemma row_price_checked:match row_price with Some n=>n=?account_row_price|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque account_plan YoX sharp_rows cost known Ykfz YbX.
Lemma row_price_eq:row_price=Some account_row_price.
Proof. pose proof row_price_checked as H;destruct row_price as[n|];[|discriminate H];apply N.eqb_eq in H;rewrite H;reflexivity. Qed.
Lemma accounted_good F:good F accounted.
Proof. unfold accounted;apply(Ykg3 F _(trial_text_ok F));split;[exact(credited_good F)|exact(YSl F)]. Qed.
Theorem account_row_work F:@Yb1 F YA YbX account_row_price.
Proof.
intros s r t k M E Nt W;pose proof row_price_eq as Q;unfold row_price in Q;destruct(cost _ _ _ _ _)as[o|]eqn:C;[|discriminate Q];cbn[option_map]in Q;injection Q as<-.
destruct(accounted_good F)as[Env All].
exact(proj1(cost_sound _ _ 60%nat _ s[]o(known_ok F _ _ Env All) (Ykg0 F _ 60%nat _ _(trial_text_ok F)Env All)M(knows_none F s)C r t k E Nt W)).
Qed.
Local Opaque evaluate source_work Ybf.
  Definition account_region_price tail:N:=YA YLS+(YA Y08+(1+(Ye6H account_row_price(YDs 24)YbX+tail))).
Theorem account_region_at {F} root(start:state 64 F)tail:builder_counts root start ->YDP(YPZ root start)Ybf tail ->YDP(YPZ root start)YLS(account_region_price tail).
Proof.
intros Tables Tail;intros s r t k[R A]M;destruct(account_count_bound _ _ Tables _ R M A)as(tab&pos&Aw&Slot&Count).
unfold account_region_price;rewrite account_scan_shape in R|-*.
eapply(Y10 _ _ _ _ _ _ _ _ _ _ _ R);intros v V AfterCap u res j.
pose proof(YLq _ _ _ _ _ Aw Slot V)as ->.
eapply(Y10 _ _ _ _ _ _ _ _ _ _ _ AfterCap);intros z Z BeforeLoop finish exit_ h.
cbn[eval]in Z;injection Z as<-.
apply(@Ye6I F root start _ YbX Ybf pos account_row_price tail(YDs 24)).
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
Definition builder_price tail:N:=YA YhQ+(YA YKn+account_region_price tail).
Theorem builder_at {F} root(start:state 64 F)tail:builder_counts root start ->YDP(YPZ root start)Ybf tail ->YDP(YPZ root start)YhQ(builder_price tail).
Proof.
intros Tables Tail s r t k[R A]M;unfold builder_price;rewrite builder_entry_shape in R|-*.
eapply(Y10 _ _ _ _ _ _ _ _ _ _ _ R);intros v V AfterIdx u res j.
eapply(Y10 _ _ _ _ _ _ _ _ _ _ _ AfterIdx);intros z Z AtAccount finish exit_ h.
exact(account_region_at _ _ tail Tables Tail _ exit_ finish h(conj AtAccount A)M).
Qed.
End Qdtb.
Module Qdtc.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qao QT Qds QeC Qhc Qfo QmY QdKr.
Open Scope N_scope.
Import QNZ QbM Qao QT Qsy Qni QKR Qaso QaM QJ QeN Qu6.
Open Scope N_scope.
Import Qdtb Qwk QsZ QWd.
Definition wd_tail_cost:=YA Ybf+YkMk 0.
Lemma widen_empty {F} root(start:state 64 F)p key n:count_at_site root start p key 0 ->count_at_site root start p key n.
Proof.
intros Z s At M A;destruct(Z _ At M A)as(tab&pos&H&S&L);exists tab,pos;split;[exact H|split;[exact S|lia]].
Qed.
Theorem wd_builder {F} root(start:state 64 F):count_at_site root start YLS(strlit "aw") (YDs 24) ->YkMi root start 0 ->YkNG root start 0 ->YDP(YPZ root start)YhQ(builder_price wd_tail_cost).
Proof.
intros Acc Out Inn;apply builder_at.
- constructor;[exact Acc|apply widen_empty;exact Out|apply widen_empty;exact Inn].
- intros s r t k[R A]M;unfold wd_tail_cost;rewrite storage_tail_shape in R|-*.
eapply(Y10 _ _ _ _ _ _ _ _ _ _ _ R);intros v V Rc u res j.
exact(YkMs root start 0 Out _ res u j(conj Rc A)M).
Qed.
Definition YlgY:=Eval vm_compute in builder_price wd_tail_cost.
Print YlgY.
Example wd_builder_price:builder_price wd_tail_cost=YlgY.
Proof. vm_compute;reflexivity. Qed.
End Qdtc.
Module Qdtd.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qay QbM Qkn Qbq Qe4 Qsy Qa5f Qa5g Qxg Qfk QaM Qa5e QeN QJ Qni.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qwk QWd Qdtc QbT QKR QdLF.
Lemma wd_env {F} (valid:prog 64 ->state 64 F ->Prop)b c:YDP valid(Yh guestFn_update_builder_from_tx)b ->YDP valid merge_program c ->YaMu valid(YbrM b c).
Proof.
intros B C f ps p sh n L Q;unfold YbrM in Q;destruct(decide _)as[->|other].
- injection Q as<-.
assert(D:FLOOKUP Yi(strlit "update_builder_from_tx")=Some([],(Yh guestFn_update_builder_from_tx,One)))by(vm_compute;reflexivity).
rewrite D in L;injection L as _<- _;exact B.
- destruct(decide _)as[->|];[injection Q as<-|discriminate].
assert(D:FLOOKUP Yi(strlit "merge_tx_into_block")=Some([],(Yh guestFn_merge_tx_into_block,One)))by(vm_compute;reflexivity).
rewrite D in L;injection L as _<- _;exact C.
Qed.
Definition wd_inc_price:N:=6+YlgY+QdXi.YlAV.
Example wd_inc_checked:Ym4(YbrM YlgY QdXi.YlAV)0 Yid=Some wd_inc_price.
Proof. vm_compute;reflexivity. Qed.
Theorem wd_inc_work {F} root(start:state 64 F):count_at_site root start YLS(strlit "aw") (YDs 24) ->YkMi root start 0 ->YkNG root start 0 -> (forall st,reached root start merge_program st ->Ybq st merge_program QdXi.YlAV) ->YDP(YPZ root start)Yid wd_inc_price.
Proof.
intros Ac Out Inn Price.
pose proof(wd_builder root start Ac Out Inn)as B;rewrite wd_builder_price in B.
assert(C:YDP(YPZ root start)merge_program QdXi.YlAV).
{ intros s r t k[At _]_;exact(Price s At r t k). }
refine(@QJ.YaMx F(YPZ root start) (arena_check YXe)_(counted_loop_extra(YbrM YlgY QdXi.YlAV)0)_(wd_env _ _ _ B C)Yid _ _ wd_inc_checked).
- intros a st b u S Ms[R A]Step;split;[eapply reached_child;eassumption|exact(@YauA F YXe _ _ _ _ YauE S Ms A Step)].
- apply YauB;[|exact(f_equal snd incorporation_arena_checks)].
intros g b Safe extra L st res u j _ Ms Run Ok Work;exact(YaEA _ _ _ _ st j L(proj1 Ms)Work).
Qed.
End Qdtd.
Module Qdte.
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
Import Qds QeC Qhc Qfo QmY QjS QJ QN QT.
Open Scope N_scope.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Import Qdm1 QdQr Qdtd QbPN Qc4.
Definition wd_rates:=[(strlit "create_ether",wd_credit_price);(strlit "incorporate_tx_into_block",wd_inc_price)].
Definition wd_iter_rate:N:=wd_credit_price+796.
Definition wd_end_rate:N:=wd_inc_price+4.
Example wd_rates_ok:wd_cost wd_rates withdrawal_iteration=Some wd_iter_rate/\ wd_cost wd_rates wtail=Some wd_end_rate/\wd_cost wd_rates Qc4.fresh_tx_call=Some 3706.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque wd_cost.
Theorem wd_parts {F} root(start:state 64 F):YbZ root start credit_body wd_credit_price ->YbZ root start(Yh guestFn_incorporate_tx_into_block)wd_inc_price ->YbZ root start withdrawal_iteration wd_iter_rate/\ YbZ root start wtail wd_end_rate/\ YbZ root start Qc4.fresh_tx_call 3706.
Proof.
intros Credit Inc.
assert(G:List.Forall(YaW root start)wd_rates).
{ constructor.
- intros ps p sh Lookup.
assert(E:FLOOKUP Yi(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
cbn[fst]in Lookup;rewrite E in Lookup;injection Lookup as<- <- <-;exact Credit.
- constructor;[|constructor].
intros ps p sh Lookup;cbn[fst]in Lookup;rewrite inc_lookup in Lookup;injection Lookup as<- <- <-;exact Inc. }
destruct wd_rates_ok as(A&B&C).
split;[exact(wd_cost_sound _ _ _ _ _ G A)|split;[exact(wd_cost_sound _ _ _ _ _ G B)|exact(wd_cost_sound _ _ _ _ _ G C)]].
Qed.
End Qdte.
Module Qdtf.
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
Import QbP8 QED Qab3 QiN QEC.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qcn1 QbPN Qdo QaM QaIw Qd0 QdR7 QJ.
Import QdR8 SiteTracker QsI Qe0.
Import QdR9 QYg QbT Qbn Qao QQ.
Local Abbreviation body:=withdrawal_iteration.
Local Abbreviation loop:=(While withdrawal_guard body).
Definition wd_loop_cost price:=YA loop+(YA loop+price)*710000.
Lemma wd_loop_price {F} root(start s:state 64 F)price n:mapped start ->YbZ root start body price ->reached root start loop s ->Ya s(strlit "nwd")(n2w n) ->Ya s(strlit "i")(n2w 0) ->n<=710000 ->Ybq s loop(wd_loop_cost price).
Proof.
intros M Price At N0 I0 Cap.
set(I:=fun x d=>reached root start loop x/\Ya x(strlit "nwd")(n2w n) /\exists j,Ya x(strlit "i")(n2w j) /\j<=n/\n-j<=d).
assert(Base:I s 710000)by(split;[exact At|split;[exact N0|exists 0;split;[exact I0|change(n<=710000)in Cap;lia]]]).
intros r t k Run Good W.
refine(Yos YA withdrawal_guard body I price _ _ _ _ _ Base Run Good k W).
intros x mid res flag0 y Inv G Nz Tick Body Ok.
destruct Inv as(Site&Nw&j&Iw&Bound&Slack).
assert(Guard:n<=2^32)by(change(n<=4294967296);lia).
pose proof(Yc8l x "nwd" j n res Bound Guard Iw Nw G Nz)as Live.
assert(T:clock x<>0)by lia.
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz T))as Here.
split;[intros h;exact(Price _ flag0 y h Here(path_mapped _ _ _ _ M Here)Body Ok)|].
destruct flag0 as[z|].
- pose proof(YfU withdrawal_iteration eq_refl _ _ _ Body)as Ordinary;destruct z;try lia;contradiction.
- pose proof(YhI(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock x)(n2w j)Iw)as Inc.
pose proof(YhI(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock x)(n2w n)Nw)as Count.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count.
exists(n-(j+1));split;[lia|unfold I;split;[exact(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz T Body(or_introl eq_refl)))|]].
split;[exact Count|exists(j+1);split;[exact Inc|lia]].
Qed.
End Qdtf.
Module Qdtg.
Import Qbg Qai Qaa.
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
Import Qaw QZ QeP.
Import alignment.
Import extra.
Import option.
Import Qcb Qas Qt5.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKL.
Import QXL QXC QRu QX5 QX6.
Import QYm.
Import QNq QYB QYO QT4 QtR Qp1 QbY Qac QeV QeP QdO Qab QdK Qe8 Qd5 QaQ QT QU Qcb QlG QQ Qc4 QJ QN QjP QED Qat QiN QZ Qaa Qas QG Qa9 Qai QaT Qr1 Qqh Qtp.
Import HostMemory.
Import Qt5 QNq QYJ.
Import QUL Q3l.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQr SiteTracker QsI Qe0 QbPN.
Import Qdte QdSa Qdm1 Qdtd QbT Qu6 Qao.
Import Qdtf.
Definition withdrawal_cost:=1+(3706+((1+operand_steps(panLang.Load One(panLang.Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 56)]:exp 64)))+ ((1+operand_steps(panLang.Load One(panLang.Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 48)]:exp 64)))+ ((1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+(wd_loop_cost wd_iter_rate+wd_end_rate)))))).
Theorem wd_local_work input ctxt s0 k bo arr pl rows n bs cell s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start wb s ->Ya s(strlit "pl")pl ->YbR s bo arr pl rows n bs cell ->YbZ wb s(Yh guestFn_create_ether)wd_credit_price ->YbZ wb s(Yh guestFn_incorporate_tx_into_block)wd_inc_price ->w2n n<=710000 ->Ybq s wb withdrawal_cost.
Proof.
intros D start U P Site Pls CatS Credit Inc Nlim.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yaa _ _ _ D).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(wd_parts wb s Credit Inc)as(Iter&EndWork&FreshWork).
destruct CatS as((Bs&Low&Plend&Rlow&Rend&Rslot&Nslot) & (idx&O) &InputIndex&hp&directory&parts&records&zones&keybuf&floor&Dir&Views&HeapFloor&FloorRange&BufName&SkEnd&BRegion&CellRegion&BufRegion&SkRegion).
rewrite wb_shape;unfold withdrawal_cost;apply Yxw.
{ intros r t j;apply(FreshWork s r t j);[eapply reached_child;[apply reached_root|rewrite wb_shape;apply seq_left_run]|exact Ms]. }
intros mid New.
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call s)by(eapply reached_child;[exact Site|rewrite wb_shape;apply seq_left_run]).
assert(Cut0':0<=clock s)by lia.
destruct(Yg0n start s mid 0 bo arr idx M Base Fresh U P Cut0' New O)as(w&suffix&stop&W&Passive).
destruct(Ys3 start s mid 0 M Base Fresh U P Cut0' New)as(base&H&T&G&Dom&Byte&Older).
pose proof W as(mid_heap&a&d&e&Hm&Al&Hi&SkW&J&Cap&Bb&Ts&_&_&_&_&_&_&Bgap&Btend&Lr&Lw&Ls&End&_);rewrite G,Bs in Bb;injection Bb as Eq;rewrite T in Ts;injection Ts as Ts.
assert(Field:forall off,off<=56 ->Yl mid pl off=Yl s pl off).
assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia).
{ intros off Bound;unfold Yl;apply Older;rewrite Yq by(pose proof(w2n_lt base);lia);lia. }
assert(Plm:Ya mid(strlit "pl")pl)by(unfold Ya;rewrite(Yil _ _ _ _ New);exact Pls).
assert(At:reached wb s wrest mid)by(eapply reached_child;[apply reached_root|rewrite wb_shape;apply seq_right_run;exact New]).
destruct wrest_shape as(e1&e2&Sh& -> & ->);rewrite Sh in At|-*.
intros r t j;eapply(Y10 _ _ _ _ _ _ _ _ _ _ _ At);intros cnt ReadN A1 y res h.
pose proof(withdrawal_field_read mid pl 56 n cnt Plm(eq_trans(Field 56 ltac:(lia))Nslot)ReadN)as ->.
eapply(Y10 _ _ _ _ _ _ _ _ _ _ _ A1);intros ptr ReadP A2 y2 res2 h2.
eapply(Y10 _ _ _ _ _ _ _ _ _ _ _ A2);intros i Zv A3 y3 res3 h3.
cbn[eval]in Zv;injection Zv as<-.
match type of A3 with reached _ _ _ ?st=>set(b:=st)in*end.
assert(Nw:Ya b(strlit "nwd")(n2w(w2n n)))by(rewrite n2w_w2n;unfold b;repeat first[apply YaS|apply Yat;[discriminate|]]).
assert(Lp:reached wb s(While withdrawal_guard withdrawal_iteration)b)by(eapply reached_child;[exact A3|apply seq_left_run]).
refine(Yxw _ _ b _ _(wd_loop_price wb s b wd_iter_rate(w2n n)Ms Iter Lp Nw ltac:(unfold b;apply YaS)Nlim)_ res3 y3 h3).
intros last Stop rr tt jj;assert(AtEnd:reached wb s wtail last)by(eapply reached_child;[exact A3|apply seq_right_run;exact Stop]).
exact(EndWork last rr tt jj AtEnd(path_mapped _ _ _ _ Ms AtEnd)).
Qed.
End Qdtg.
