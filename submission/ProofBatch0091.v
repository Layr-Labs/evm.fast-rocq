From Candidate Require Import ProofBatch0012 ProofBatch0002 ProofBatch0003 ProofBatch0034 ProofBatch0054 ProofBatch0062 ProofBatch0056 ProofBatch0047 ProofBatch0065 ProofBatch0055 ProofBatch0011 ProofBatch0006 ProofBatch0000 ProofBatch0040 ProofBatch0090 ProofBatch0051 ProofBatch0058 ProofBatch0057 ProofBatch0023 ProofBatch0046 ProofBatch0052 ProofBatch0037 ProofBatch0071 ProofBatch0069 ProofBatch0044 ProofBatch0053 ProofBatch0021 ProofBatch0007 ProofBatch0013 ProofBatch0001 ProofBatch0024 ProofBatch0039 ProofBatch0068 ProofBatch0045 ProofBatch0029 ProofBatch0038 ProofBatch0025 ProofBatch0041 ProofBatch0049 ProofBatch0067 ProofBatch0063 ProofBatch0014 ProofBatch0070 ProofBatch0005 ProofBatch0036 ProofBatch0032 ProofBatch0018 ProofBatch0035 ProofBatch0042 ProofBatch0028 ProofBatch0050 ProofBatch0043 ProofBatch0022 ProofBatch0020 ProofBatch0010 ProofBatch0074 ProofBatch0026 ProofBatch0060 ProofBatch0061 ProofBatch0059 ProofBatch0004 ProofBatch0076 ProofBatch0008 ProofBatch0077 ProofBatch0083 ProofBatch0084 ProofBatch0082 ProofBatch0033 ProofBatch0064 ProofBatch0075 ProofBatch0066 ProofBatch0009 ProofBatch0030 ProofBatch0073 ProofBatch0072 ProofBatch0089 ProofBatch0087 ProofBatch0078 ProofBatch0081 ProofBatch0031 ProofBatch0017 ProofBatch0019 ProofBatch0080 ProofBatch0088.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From InitE.InitE Require SourceSemantics Parameters Challenge NatE SubmissionModel Observations SourceAllocation.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src Require list.
From Stdlib Require ZArith Relations.Relation_Operators Relations.
Module QbPt.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL Qab Qan Qgo Qat.
Open Scope N_scope.
Import Qpl QcU QZ QU QlN Qfu Qa9 Qau Qaa Qgy QaT QbPh Qbm Qcq Qcx Qae.
Import alignment.
Import QsA QlN QT QbPi QQ Qhl Qaa QU Qau Qag Qo3 QgP Qa9.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QKw QbPs QKI QbO.
Theorem Yg1q {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder hp item key value ret:Ya6 s bs pl rows n bo arr tx log builder ->Yn s hp ->Yan s bs 72(Yo item) ->YaT s hp item ->Yaw item=20 ->Yxz s bs pl rows n bo arr tx log builder key 20 ->w2n key+20<=dimword 64 ->mapped s ->Ya s(strlit "t")(Yo item) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->YjA start s ->YjA start t.
Proof.
intros Active H Slot R Size Query Fit M T K V Run((old&ws&lo&hi&base&storage&Old&Layout) &Order).
pose proof Active as(front&_&_&Ptr0&Al&Lim&_&_&Bs&_).
unfold Yn in Ptr0;rewrite H in Ptr0;injection Ptr0 as<-.
pose proof Layout as(_&_&Floor&Hi&_&Ws&_&B&BsFit&_&St&_).
rewrite Bs in B;injection B as<-.
unfold Yn in H,Old;rewrite H in Old;injection Old as<-.
destruct(Order _ _ _ Ws Bs St)as(Early&_&Above);specialize(Above _ Slot).
destruct(YqA s t hp ret M H Al Lim Run)as(_&stop&Ptr&_&Grow).
pose proof(Yg1p s bs pl rows n bo arr tx log builder hp item key Active H Slot R Size Query Fit)as Q.
destruct(YeA5 s t bs pl rows n bo arr tx log builder YaL(Yo item)key value ret M Active ltac:(apply in_or_app;right;now left) (proj2 Slot)T K V Fit Query Run)as(New&Words&Counts).
assert(After:exists target,Yo target=Yo item/\Yaw target=Yaw item/\YaT t stop target).
{ destruct(YeIx s t hp item key value ret R H Al Lim ltac:(rewrite Size;exact Q)M T K V Run)as[Same|(ns&ord&ht&Ht&_&Moved)].
- exists item;split;[reflexivity|split;[reflexivity|exact(YrR t hp stop item(proj1 Grow)Same)]].
- unfold Yn in Ht,Ptr;rewrite Ptr in Ht;injection Ht as<-.
lazymatch type of Moved with YaT _ _ ?r=>exists r;exact(conj eq_refl(conj eq_refl Moved))end. }
destruct After as(target&Addr&Width&Done).
assert(Control:forall a,Yg1Z ws hi bs a ->memory t a=memory s a).
{ intros a A;apply(Words(n2w 88)(w2n bs+80-88)a).
- left;unfold YbE;right;right;right;right;right;auto.
- unfold YD;change(w2n(n2w 88:word 64))with 88;change(w2n YG)with 2701132496 in Floor.
destruct A as[->|[(L&U)|[->| ->]]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Linked:YcB t bs).
{ exists stop,target;split;[exact Ptr|split;[rewrite Addr;destruct Slot as(Dom&S);split;[now rewrite D|unfold Yl;rewrite Control;[exact S|unfold Yg1Z;auto]]|exact(conj Done(eq_trans Width Size))]]. }
apply(Yg1f start s t hp stop ws lo hi bs storage Ptr Grow Layout Order(Yg1e t stop bs pl rows n bo arr tx log builder Ptr New)Linked D Byte);[| |exact Control].
- exact(Yao _ _(proj1 decoder_keeps_ws) (setter,s)(proj1 M)eq_refl _ _ Run).
- exact(Yao _ _(proj1 block_pointer_after_init) (setter,s)(proj1 M)eq_refl _ _ Run).
Qed.
End QbPt.
Module QbPu.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL Qab Qat.
Open Scope N_scope.
Import Qpl QcU QU Qfu Qa9 QaoK Qgy QaT Qbm Qcq Qcx Qae.
Import alignment.
Import QT QQ Qhl QU Qa9.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qrz QbPn Qpl.
Local Abbreviation mark:= (Yh guestFn_record_pre_state_read).
Import QKI QbPt.
Theorem Yg1r {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder key ret:Ya6 s bs pl rows n bo arr tx log builder ->mapped s ->Yxz s bs pl rows n bo arr tx log builder key 20 ->w2n key+20<=dimword 64 ->Ya s(strlit "addr")key ->evaluate(mark,s)=(Some(panSem.Return ret),t) ->YjA start s ->YjA start t.
Proof.
intros Active M Query Fit Arg Run Own;pose proof Active as(hp&_&_&H&Al&Lim&_&_&Bs&_).
pose proof Own as((h&ws&lo&hi&base&storage&_&_&_&_&_&_&Ws&_&B&_& (top&item&Ptr&Slot&Row&Size) &St&_) &Order).
rewrite Bs in B;injection B as<-. unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(Order _ _ _ Ws Bs St)as(_&_&Before);specialize(Before _ Slot).
destruct(Yp7 s t bs(Yo item)ret(proj1 M)Bs Slot Run)as(en&fin&rv&k&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Arg;rewrite Arg in Input;injection Input as<-.
apply(Yu3 start fin t Exit).
assert(Bg:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yj en))(strlit "bs")=Some(ValWord bs));rewrite Entry;exact Bs).
assert(Pe:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact H).
assert(Se:Yan en bs 72(Yo item))by(change(Yan(Yj en)bs 72(Yo item));rewrite Entry;exact Slot).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Ge:Ya6 en bs pl rows n bo arr tx log builder)by(change(Ya6(Yj en)bs pl rows n bo arr tx log builder);rewrite Entry;exact Active).
assert(Q:Yxz en bs pl rows n bo arr tx log builder key 20)by(change(Yxz(Yj en)bs pl rows n bo arr tx log builder key 20);rewrite Entry;exact Query).
exact(Yg1q start en fin bs pl rows n bo arr tx log builder hp item key(n2w 1)rv Ge Pe Se(YiZ s en hp item Entry Row)Size Q Fit Me T K V Body(Yu3 start s en Entry Own)).
Qed.
End QbPu.
Module QbPv.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qab Qat.
Open Scope N_scope.
Import Qpl QU Qfu Qa9 QaoK Qgy QaT Qbm Qcq Qcx.
Import alignment.
Import QT QQ Qhl QU Qa9.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qa0 QeO QbPl QbPm QbPo Qkt QHD Qc7 QbPp Qaf QJ.
Local Abbreviation opt:= (Yh guestFn_get_account_optional).
Import SourceSemantics.
Import QY Qah Qac QbPq QbPd QbPr QG Qai.
Local Abbreviation withdraw:= (Yh guestFn_process_withdrawals).
Import QKI QbPu.
Theorem Yg1s input ctxt s0 k entry s t bs pl rows n bo arr tx log builder addr rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start withdraw entry ->reached withdraw entry block_lookup_tail s ->Ya6 s bs pl rows n bo arr tx log builder ->Ya s(strlit "addr")addr ->w2n addr+20<=dimword 64 ->Yxz s bs pl rows n bo arr tx log builder addr 20 ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->evaluate(block_lookup_tail,s)=(Some(panSem.Return rv),t) ->YjA start s ->YjA start t.
Proof.
intros D start Root At G Addr Fit Query U P Run Own.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Lookup.
destruct(YqK block_lookup_tail s s t addr rv(reached_root _ _) (YN _ _(proj1 M)_ _ Lookup)Addr Run)as[Fr|(en&fin&before&last&val&Visit&Eq&Arg&Mark&Back&_&Reach&Read&Exit)].
- exact(Yu3 start s t Fr Own).
- assert(Ge:Ya6 en bs pl rows n bo arr tx log builder)by(change(Ya6(Yj en)bs pl rows n bo arr tx log builder);rewrite Eq;exact G).
assert(Q:Yxz en bs pl rows n bo arr tx log builder addr 20)by(change(Yxz(Yj en)bs pl rows n bo arr tx log builder addr 20);rewrite Eq;exact Query).
pose proof(Yg1r start en fin bs pl rows n bo arr tx log builder addr val Ge(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Lookup Visit))Q Fit Arg Mark(Yu3 start s en Eq Own))as R.
destruct(Yg1P input ctxt s0 k entry _ before D Root(reached_trans _ _ _ _ _ _ At Reach))as(nib&Now&Initial).
exact(Yu3 start last t Exit(Yg1o input ctxt s0 k before last nib rv D(reached_trans _ _ _ _ _ _ Lookup Reach)Initial Now U P Read(Yu3 start fin before Back R))).
Qed.
End QbPv.
Module QbPw.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL Qab Qan QaJ Qat.
Open Scope N_scope.
Import Qpl Qfu Qa9 Qau Qaa QbPg QaT QbPh Qbi Qbm Qcq.
Import alignment.
Import QT Qhl Qaa Qau Qa9.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qa0 QbE QcF Qbi.
Section Protect.
Context {F:Type}(s:state 64 F)(hp ws:word 64)(hi:N)(bs:word 64)(storage index:table_instance).
Lemma Yg1t old fresh owns(covered:word 64->N->Prop):List.Forall2(YaU s bs)(block_rows++[YaL])old ->Yeq s hp owns(old++fresh) ->Yan s bs 32(Yo storage) ->Ybl s hp storage ->Yan s bs 72(Yo index) ->Ybl s hp index ->w2n YG<=hi ->hi<=w2n ws ->w2n ws+8<=w2n bs ->w2n bs+80<=w2n hp ->covered(n2w 88)(w2n bs+80-88) -> (forall r b len,List.In r old ->YV r b len ->covered b len) ->forall a,Yg1Z ws hi bs a \/Yg1Y storage a \/Yg1Y index a ->exists b len,covered b len/\YD b len a.
Proof.
intros Block Group St Ready Ix Link Floor Hi Early BsFit Prefix Segments.
assert(OldMember:forall spec peer,List.In spec(block_rows++[YaL]) ->Yan s bs(record_offset spec)(Yo peer) ->Ybl s hp peer ->List.In peer old).
{ intros spec peer I(_&S)P;destruct(Ybv s bs _ _ spec Block I)as(before&p&after&E& ((_&S') &_)).
assert(InP:List.In p old)by(rewrite E;apply in_or_app;right;now left).
destruct(Y8M s hp _ _ Group)as(Items&_).
assert(Eq:peer=p)by(apply(Yba s hp hp peer p P(proj1(Items p ltac:(apply in_or_app;now left))));congruence).
now rewrite Eq. }
assert(StIn:List.In storage old)by(apply(OldMember(Build_record_table 32 20 24 32)storage);[cbn[block_rows List.app List.In];tauto|exact St|exact Ready]).
assert(IxIn:List.In index old)by(apply(OldMember YaL index);[apply in_or_app;right;now left|exact Ix|exact Link]).
intros addr[Control|Rows].
- exists(n2w 88),(w2n bs+80-88);split;[exact Prefix|].
unfold YD;change(w2n(n2w 88:word 64))with 88;change(w2n YG)with 2701132496 in Floor.
destruct Control as[->|[(L&U)|[->| ->]]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- destruct Rows as[(b&len&Seg&Cell)|(b&len&Seg&Cell)];exists b,len;split;try exact Cell; [exact(Segments storage b len StIn Seg)|exact(Segments index b len IxIn Seg)].
Qed.
End Protect.
End QbPw.
Module QbPx.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qab Qad Qat.
Open Scope N_scope.
Import Qpl Qfu Qa9 Qau Qgy QaT QbPh Qbi Qbm Qcq Qae.
Import alignment.
Import QT Qhl Qau Qa9.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qa0 Qbi QbPw.
Theorem Yg1u {F}(start s t:state 64 F)hp stop bs old fresh owns(protected:word 64->N->Prop):Yn s hp ->Yn t stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->List.Forall2(YaU s bs)(block_rows++[YaL])old ->Yeq s hp owns(old++fresh) ->protected(n2w 88)(w2n bs+80-88) -> (forall r b len,List.In r old ->YV r b len ->protected b len) ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") -> (forall b len a,protected b len ->YD b len a ->memory t a=memory s a) ->YjA start s ->YjA start t.
Proof.
intros H P Span Bs Block Group Prefix Sep Dom Byte Ws1 Bs1 Keep((prev&ws&lo&hi&base&storage&Old&Layout) &Order).
pose proof Layout as(_&_&Floor&Hi&_&Ws&_&B&BsFit& (top&index&Ptr&Ix&Link&IdxSize) &St&Ready&_).
rewrite Bs in B;injection B as<-. unfold Yn in Ptr,H,Old;rewrite H in Ptr,Old;injection Ptr as<-;injection Old as<-.
destruct(Order _ _ _ Ws Bs St)as(Early&_).
apply(Yg1b start s t hp stop ws lo hi bs storage index P Span Layout Order Ix Link IdxSize Dom Byte Ws1 Bs1).
intros a Cell;destruct(Yg1t s hp ws hi bs storage index old fresh owns protected Block Group St Ready Ix(proj1 Link)ltac:(lia)Hi Early BsFit Prefix Sep a Cell)as(b&len&R&In).
exact(Keep b len a R In).
Qed.
End QbPx.
Module QbPy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas QDG Qat Qa9 Qau Qaa Qc2 QbO Qa0 Qdq QaT Qbm Qcx QQ QG QJ Qaf Qab QU QT Qag QpZ.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import Parameters.
Import Qas8 QM4 Qef QaQ Qag QG QvW Qav Qa6 QzS.
Local Abbreviation YhH:=(YhT false).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import Qnr QWr QatU QatW Qpl Qau Qag QatX Qaum Qaun Qfi Qlc Qkl Qaup QI0 Qaue QdO QEf QbPx Qgy Qo3 QgP.
Example alloc_preserves_replay_globals:keeps_key(strlit "ws")YmX YhH=true/\ keeps_key(strlit "bs")YdE YhH=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yg1v {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf rv:let region:=BuilderKeyBuffer buf in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial YhH s ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->Ya6 s bs pl rows n bo arr tx log region ->YF0 s bs pl rows n bo arr tx log region buf ->evaluate(YhH,s)=(Some(panSem.Return rv),t) ->YjA initial s ->YjA initial t.
Proof.
intros region M Base Root Low Before Hi Align KB(hp&old&fresh&H&A&Max&BL&TL&Bs&Ts&B&T&Unique&Gr&Bounds)Index Run.
destruct(Index hp old fresh H B T Gr)as(r&Global&Width&Order&Ready&Apart&Scratch).
set(owns:=YPu bs tx(old++fresh)).
assert(Sep:Yau(YuR owns buf)r).
{ intros b k c len[O|O]Seg;[exact(Apart b k c len O Seg)|exact(Scratch b k c len O Seg)]. }
assert(Range:forall b k,YuR owns buf b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n hp).
{ intros b k[[(-> & ->)|[(-> & ->)|(q&In&Seg)]]|(-> & ->)].
- change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
- unfold sourceBase in Low;lia.
- destruct(proj1(proj1 Gr q In))as(L&W&Wide&Content);exact(Yh1 s hp _ _ _ _ Content L Wide b k Seg).
- unfold sourceBase in Low;lia. }
destruct(YeBx initial s t hp r buf rv owns M Base Root H A ltac:(lia)Max Width Ready Sep Range Align ltac:(pose proof(w2n_lt hp);lia)KB Global Run)as(top&arrays&Ptr&Al&Span&New&Away&Origin&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
refine(Yg1u initial s t hp top bs old fresh _ owns H Ptr Span Bs B Gr(or_introl(conj eq_refl eq_refl))_ D Byte _ _ _).
- intros q b k In Seg;right;right;exists q;split;[apply in_or_app;auto|exact Seg].
- exact(Yao _ _(proj1 decoder_keeps_ws)(YhH,s)(YN _ _(proj1 M)_ _ Root)(proj1 alloc_preserves_replay_globals)_ _ Run).
- exact(Yao _ _(proj1 block_pointer_after_init)(YhH,s)(YN _ _(proj1 M)_ _ Root)(proj2 alloc_preserves_replay_globals)_ _ Run).
- intros b k x O Cell;apply(Words b k x O Cell);unfold YD in Cell.
destruct O as[(-> & ->)|[(-> & ->)|(q&In&Seg)]].
+change(w2n(n2w 88:word 64))with 88 in Cell;unfold sourceBase in Low;lia.
+lia.
+assert(Buf:YdP(YbE bs pl rows n log bo arr region tx)tx buf 64).
{ left;unfold YbE,region;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
pose proof(proj2(proj1 Gr q In)buf 64 b k Buf Seg);unfold YU in*;lia.
Qed.
End QbPy.
Module QbPz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qa0 Qdq QaT Qbm Qcx QQ QG QJ QY Qab QT QpZ.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QeO QED.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QKI QM4.
Import SourceSemantics.
Import QWS QUC QWW Qkt Qc7 Qai Qan Qc1 Qah.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qaw QWr QW7 QWX Qev Qc7 QavK QavL QatX QatU Qat Qas.
Import alignment.
Import Parameters.
Import QavM QavN QavP Qkv QWe QdO Qgq QeX QeH QTm QavQ QbPk QbPv QbPy Qgy QaoK.
Theorem Yg1w input ctxt s0 k entry s t bs pl rows n bo arr tx log buf nib(cell:word 64)pins rv hp directory segments records zones floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start(Yh guestFn_process_withdrawals)entry ->reached(Yh guestFn_process_withdrawals)entry index_body s ->FLOOKUP(globals s)Ybm=Some(ValWord buf) ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n cell ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->w2n bs+80<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n tx ->Y57 pins ->Ya6 s bs pl rows n bo arr tx log builder ->Yvp s tx pins ->Yrl s bs pl rows n bo arr tx log builder buf segments records zones ->YcW s hp directory segments records zones ->Ymp s hp bs pl rows n bo arr tx log builder segments records zones ->YcP segments records zones buf 64 ->YxE directory records zones floor ->w2n nib+64<=floor ->w2n YG<=floor ->YeDH s bs pl rows n bo arr tx log builder ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->evaluate(index_body,s)=(Some(panSem.Return rv),t) ->YjA start s ->YjA start t.
Proof.
intros D start builder Root At KB Nib NL Floor Before Low Align Hi Off G Pin Index Dir Snap BufOwned FloorHeap NibHeap SpongeHeap Source U P Run Own.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YeDP input ctxt s0 k s t bs pl rows n bo arr tx log buf nib cell pins 0 rv hp directory segments records zones floor(YjA start)D Full KB Nib NL Floor Before Low Align Hi Off G Pin Index Dir Snap BufOwned FloorHeap NibHeap SpongeHeap Source U P Run(N.le_0_l _) (Yu3 start s(Yj s)eq_refl Own))as Transfer.
apply(Yu3 start(Yj t)t eq_refl).
refine(proj1(Transfer _ _ _)).
- intros p x y Piece Mx Key Active Do O;apply(Yu3 start y(Yj y)eq_refl).
exact(Yg1h start x y p buf bs pl rows n bo arr tx log Piece Mx Key Low Hi Active Do(Yu3 start(Yj x)x eq_refl O)).
- intros x y addr val Visit Active Arg Fit Q Read O;apply(Yu3 start y(Yj y)eq_refl).
exact(Yg1s input ctxt s0 k entry x y bs pl rows n bo arr tx log builder addr val D Root(reached_trans _ _ _ _ _ _ At Visit)Active Arg Fit Q U P Read(Yu3 start(Yj x)x eq_refl O)).
- intros x y val Visit Key Active Ix Alloc O;apply(Yu3 start y(Yj y)eq_refl).
refine(Yg1v start x y bs pl rows n bo arr tx log buf val M(Yaa _ _ _ D)(reached_trans _ _ _ _ _ _ Full Visit)_ Low Hi Align Key Active Ix Alloc(Yu3 start(Yj x)x eq_refl O)).
change(w2n YG)with 2701132496 in Floor;unfold sourceBase;lia.
Qed.
End QbPz.
Module QbQ0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qa0 Qdq QaT Qbm Qcx QZ QQ QG QJ Qaf QY Qab QU QT QN Qag QpZ.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QeO QED.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QKI QM4.
Import SourceSemantics.
Import QWS QUC QWW Qkt Qc7 Qai Qan Qc1 Qah.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import QW7 QWX Qc7 QWr QYk QU5 QUP QVj QkH Qjp Qev Qef QbU Qcv QED Qai Qag QeN QavM QTG Qas.
Import alignment.
Import QavQ Qkv QdO Qgq QeX QeH QTm QbPz Qgy.
Theorem Yg1x input ctxt s0 k body en w pl rows n bo arr idx buf(cell:word 64)pins nib b x u z val hp directory segments records zones floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_withdrawals)body ->reached(Yh guestFn_process_withdrawals)body YaY en ->withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->w2n YG<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached YaY en Ybb b ->reached Ybb b YbX x ->reached YbX x index_body u -> (forall aw,Ya x(strlit "aw")aw ->Yl x(w_ts w)16=Word aw) ->evaluate(index_body,u)=(Some(panSem.Return val),z) ->Ya6 u(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->Yvp u(w_ts w)pins ->Yrl u(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf segments records zones ->YcW u hp directory segments records zones ->Ymp u hp(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)segments records zones ->YcP segments records zones buf 64 ->YxE directory records zones floor ->w2n nib+64<=floor ->w2n YG<=floor ->YjA start u ->YjA start z.
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P B It Visit Aw Run G Pin Index Dir Snap Owned HeapFloor NibFloor SpongeFloor Own.
pose proof(reached_trans _ _ _ _ _ _ It Visit)as Site.
pose proof(reached_trans _ _ _ _ _ _ B Site)as Hit;pose proof(reached_trans _ _ _ _ _ _ At Hit)as Full.
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ Cs _ _ Root)as Ce;pose proof(YN _ _ Ce _ _ At)as Cm.
assert(Key:FLOOKUP(globals u)Ybm=Some(ValWord buf)).
{ rewrite(YeB7 body u _ Ce Full),<-(YeB7 body en _ Ce At);exact KB. }
assert(Ni:FLOOKUP(globals u)YaF=Some(ValWord nib)).
{ rewrite(proj2(Yaf _ _(proj1 nibble_key_checked)_ _ _ _ Cm(eq_refl:keeps_key YaF YsS YaY=true)Hit));exact Nib. }
destruct(Y2G en bo arr idx w W(YIt input ctxt s0 k body _ en D Root At))as(Id&First&Last).
destruct W as(frontier&aa&dd&ee&_&_&_&_&_&_&_&_&_&KeyEnd&LogEnd&OutEnd&_).
rewrite<-Id in First.
refine(Yg1w input ctxt s0 k body u z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf nib cell pins val hp directory segments records zones floor D Root Full Key Ni NL Floor Before ltac:(lia)Align Hi(Ye4t pins Off)G Pin Index Dir Snap Owned HeapFloor NibFloor SpongeFloor _ U P Run Own).
- intros pre HH;pose proof G as(h&xs&ys&_&_&_&_&Fit&_).
assert(M:mapped start)by(split;[exact Cs|exact(YQ guestAst _ s0 D)]).
exact(YeBc start x u pre(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf M(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ B It)))Visit Aw Key eq_refl Hi ltac:(pose proof(w2n_lt h);lia)HH).
Qed.
End QbQ0.
Module QbQ1.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qab Qat.
Open Scope N_scope.
Import Qpl Qfu Qa9 Qgy QaT Qbm Qcq Qcx.
Import alignment.
Import QT Qhl Qa9.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qa0 Qio Qaz Qbe QbPj.
Theorem Yg1y {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder:let buf:=YE bs in Ya6 s bs pl rows n bo arr tx log builder ->w2n bs+80<=w2n buf ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->Yeh s t(w2n buf)52 ->YjA start s ->YjA start t.
Proof.
intro buf;apply(Yg1g start s t bs pl rows n bo arr tx log builder buf 52).
- exact(active_key_region bs pl rows n bo arr tx log builder).
- lia.
Qed.
End QbQ1.
Module QbQ2.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU QhI QbY Qab Qaz Qat QfS Qa0 Qa9 QcH Qau.
Import alignment.
Import Qc2 QbO QeO QbE Qcx Qio Qaz.
Import alignment.
Import QbPl QaoK Qgy.
Theorem Yg1z {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder:mapped s ->Ya6 s bs pl rows n bo arr tx log builder ->let addr:=YE bs in w2n addr+64<=dimword 64 ->Ya s(strlit "k")addr ->evaluate(Yep 40 "k",s)=(None,t) ->YjA start s ->YjA start t.
Proof.
intros M G addr FitKey Addr Run Own;pose proof G as(hp&old&fresh&H&Al&End&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybv s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Ymj s t 40 "k" tx(Yo item)addr(proj1 M)Ts Slot Addr Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Ge:Ya6 en bs pl rows n bo arr tx log builder)by(change(Ya6(Yj en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yl en tx(record_offset row)=Word(Yo item))by(change(Yl(Yj en)tx(record_offset row)=Word(Yo item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Covered:forall a,YcI addr(record_key_size row)a ->exists b len,YdP(YbE bs pl rows n log bo arr builder tx)tx b len/\YD b len a).
{ intros cell(j&J& ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold YD;rewrite(YoW addr 52 j ltac:(lia)J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
apply(Yu3 start fin t Exit).
exact(Yg1i start en fin bs pl rows n bo arr tx log builder row(Yo item)addr(n2w 1)rv Ge Member Se Me T K V ltac:(change(w2n addr+52<=dimword 64);lia)Covered Body(Yu3 start s en Entry Own)).
Qed.
End QbQ2.
Module QbQ3.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeO QaT Qab QU QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import QaB Qax.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qbg Qak Q7M QP8 Qbf Qaj Qac Qeu QcZ QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 Qac6 Qio Qcx Qaz QD1 QbQ1 QbQ2 QaoK Qgy Qao8.
Lemma Yg20 {F}(start s t:state 64 F):Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->YjA start s ->YjA start t.
Proof.
intros Same D B(Live&O);injection Same as Mem G;split.
- apply(YdsA start s t Mem D B);[intros;now rewrite G|exact Live].
- apply(Ydsm s t);try now rewrite G.
+intros bs off tab _ _(H&V);split;[now rewrite<-D|unfold Yl in*;now rewrite Mem in V].
+exact O.
Qed.
Import Qe7.
Theorem Yg21 {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder ret:let buf:=YE bs in mapped s ->Ya6 s bs pl rows n bo arr tx log builder ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->YjA start s ->YjA start t.
Proof.
intros buf M G Buf Lo Floor Run Own.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(YP0 _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- exact(Yg20 start s t Data Dom Byte Own).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(active_same_data s en bs pl rows n bo arr tx log builder G Before De Be)as Ge0.
pose proof(Yg20 start s en Before De Be Own)as Oe.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfI val(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YQ6 entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);destruct(YjU entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz&Around);pose proof(Y9m entry z bs pl rows n bo arr tx log builder Ge0 Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0;pose proof(Yg1y start entry z bs pl rows n bo arr tx log builder Ge0 Lo Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around(Yu3 start en entry eq_refl Oe))as Oz end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaG(Yep 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
pose proof(Yg1z start u mid bs pl rows n bo arr tx log builder Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia)Key Write(Yu3 start z u eq_refl Oz))as Om.
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdJ _(Yb3 8)YJD(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
apply(Yg20 start mid t All);[now rewrite(proj2 Mt),(proj2 Mm)| |exact Om].
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write))))as Bm;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))as Bz.
rewrite Byte,Bm;change(be s=be z);rewrite Bz;exact(eq_sym Be).
Qed.
End QbQ3.
Module QbQ4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qau Qa0 Qdq QaT Qbm QQ QG QJ Qaf QY Qab Qac QU Qad QT QN QpZ.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import Parameters.
Import Qas8 QM4 Qef QatG QaQ QG Qcv Qasg QbU QGx Qaue Qas Qav8 Qkv QeX Qgq QdO QavI Qauw Qav7 Q2p Qatr QKI QTm Qav9 Qats Qav2.
Theorem Yg22 {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log builder hp directory segments records zones frame f(vs:list(panSem.v 64))cmd ls rt rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaY en ->List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YaY en Ybb b ->reached Ybb b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->YcW u hp directory segments records zones ->aligned 3 hp ->96<=w2n hp<=w2n Yy ->Ymp u hp bs pl rows n bo arr tx log builder segments records zones -> (forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\Yxz u bs pl rows n bo arr tx log builder key 20) -> (forall a,cells frame a ->exists base len,YcP segments records zones base len/\YD base len a) ->forall a,cells frame a ->memory z a=memory u a.
Proof.
intros M Base Root Names Look Bsite At Run Dir A Bound Snapshot Operand Geometry.
pose proof(reached_trans _ _ _ _ _ _ Root Bsite)as ToB;pose proof(path_mapped _ _ _ _ M ToB)as Mb;pose proof(YN _ _(proj1 Mb)_ _ At)as C.
assert(Vec:List.In f Ye5m)by(change(List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"add_storage_write";"bal_remove_change";"remove_storage_write"]));cbn[map List.In]in*;tauto).
assert(Full:List.In f QGx.YLL)by(cbn[QGx.YLL map List.In]in*;tauto).
pose proof(Ye7b f vs cmd ls rt Full Vec Look)as Vbody.
assert(Key:exists key,Ya u(strlit "addr")key).
{ destruct Vbody as[<-|[<-|[<-|[<-|[]]]]].
- destruct(YeD4 en u(YN _ _(proj1 M)_ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key&_&K&_&_);eauto.
- destruct(YeD5 en u(YN _ _(proj1 M)_ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key&_&_&K&_&_);eauto.
- destruct(YeD6 en u(YN _ _(proj1 M)_ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key&_&K&_&_);eauto.
- destruct(YeD7 en u(YN _ _(proj1 M)_ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key&_&K&_);eauto. }
destruct Key as(key&K);destruct(Operand key K)as(Fit&Words).
destruct Snapshot as(old&fresh&Bl&Tx&Group&Sep).
assert(EntryDir:Ye8z u frame).
{ refine(YeCr u hp directory key segments(YNG records zones)frame bs pl rows n bo arr tx log builder old fresh(Ye94 u hp directory segments records zones Dir)A Bound K Fit Words Bl Tx Group _ _ _).
- intros r base len In Sg;apply(proj1(Sep r ltac:(apply in_or_app;now right)base len Sg)).
- intros x X;destruct(Geometry x X)as(base&len&R&Cell);exact(proj1(YeAP _ _ _ _ _ _ R Cell)).
- intros x X;destruct(Geometry x X)as(base&len&R&Cell);exact(proj2(YeAP _ _ _ _ _ _ R Cell)). }
assert(Setup:forall x,reached cmd u(Yh guestFn_bal_ensure_account)x ->Ye8z x frame)by(intros x Here;exact(YeCT cmd u x _ frame Vbody C EntryDir Here(or_introl eq_refl))).
assert(Removal:forall x,reached cmd u(YeCM false)x ->Ye8x x frame)by(intros x Here;apply Ye90;exact(YeCT cmd u x _ frame Vbody C EntryDir Here(or_intror eq_refl))).
refine(YeCb start b u z frame f vs cmd ls rt rv hp M Base ToB Names Look At(proj1 Dir) (proj2 Bound)Setup _ Run).
intros x Here;exact(YeCn cmd start en u x frame Vbody(proj1 M)Root(reached_trans _ _ _ _ _ _ Bsite At)Removal Here).
Qed.
End QbQ4.
Module QbQ5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qau Qae Qa0 Qdq QaT Qbm QQ QG QJ Qaf QY Qab Qac QU Qad QT QN Qag QpZ.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import Parameters.
Import Qas8 QM4 Qef QaQ QbH Qe3 Qag Qcw Qce QG Qfd Qcv QvW Qav Qa6 Qasg QatS QbU Qaue Qas Qav8 Qkv QeX Qgq QdO QavI QKI QTm QbQ4 Qo3.
Theorem Yg23 {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log builder hp directory segments records zones f(vs:list(panSem.v 64))cmd ls rt rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaY en ->List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YaY en Ybb b ->reached Ybb b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->YcW u hp directory segments records zones ->aligned 3 hp ->96<=w2n hp<=w2n Yy ->Ymp u hp bs pl rows n bo arr tx log builder segments records zones -> (forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\Yxz u bs pl rows n bo arr tx log builder key 20) ->exists stop,Yn z stop/\w2n hp<=w2n stop<=w2n Yy/\ FLOOKUP(globals z)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") /\ FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals u)(strlit "bs") /\ forall base len a,YcP segments records zones base len ->YD base len a ->memory z a=memory u a.
Proof.
intros M Base Root Names Look Bsite At Run Dir A Bound Snapshot Operand.
pose proof(reached_trans _ _ _ _ _ _ Root Bsite)as ToB;pose proof(path_mapped _ _ _ _ M ToB)as Mb;pose proof(YN _ _(proj1 Mb)_ _ At)as C.
assert(Vec:List.In f Ye5m)by(change(List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"add_storage_write";"bal_remove_change";"remove_storage_write"]));cbn[map List.In]in*;tauto).
assert(Safe:check_marks[]cmd=true/\Yg8 cmd=true/\excludes_site Ynb Yno cmd=true/\ keeps_key(strlit "bs")YdE cmd=true/\keeps_key(strlit "ws")YmX cmd=true).
{ destruct Vec as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];first[lookup_merge_table_body Look(Yh guestFn_add_balance_change) |lookup_merge_table_body Look(Yh guestFn_add_nonce_change) |lookup_merge_table_body Look(Yh guestFn_add_code_change) |lookup_merge_table_body Look(Yh guestFn_add_storage_write) |lookup_merge_table_body Look(Yh guestFn_bal_remove_change) |lookup_merge_table_body Look(Yh guestFn_remove_storage_write)];repeat split;reflexivity. }
destruct Safe as(Marks&Pure&NoInit&Block&Ws).
destruct(Yie cmd u z(w2n hp)rv C Marks Pure NoInit(ex_intro _ hp(conj(proj1 Dir)(conj(N.le_refl _)(proj2 Bound))))Run)as(stop&Ptr&Grow).
exists stop;split;[exact Ptr|split;[exact Grow|split;[exact(Yao _ _(proj1 decoder_keeps_ws)(cmd,u)C Ws _ _ Run)|split;[exact(Yao _ _(proj1 block_pointer_after_init)(cmd,u)C Block _ _ Run)|]]]].
intros q len a Reg In.
set(frame:=Ye84(YD q len)(memory u)).
refine(Yg22 start en b u z bs pl rows n bo arr tx log builder hp directory segments records zones frame f vs cmd ls rt rv M Base Root Names Look Bsite At Run Dir A Bound Snapshot Operand _ a In).
intros addr Inside;exists q,len;exact(conj Reg Inside).
Qed.
End QbQ5.
Module QbQ6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qa0 Qdq QaT Qbm QQ QG QJ Qab QU Qad QT QN QpZ.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import Parameters.
Import Qas8 QM4 Qef QaQ QG Qcv QbU Qaue Qas Qav8 Qkv QeX Qgq QdO QavI QKI QTm QbQ4 QbQ5 QbPx Qgy.
Theorem Yg24 {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log builder hp directory segments records zones f(vs:list(panSem.v 64))cmd ls rt rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaY en ->List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YaY en Ybb b ->reached Ybb b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->YcW u hp directory segments records zones ->aligned 3 hp ->96<=w2n hp<=w2n Yy ->Ymp u hp bs pl rows n bo arr tx log builder segments records zones -> (forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\Yxz u bs pl rows n bo arr tx log builder key 20) ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->YcP segments records zones(n2w 88)(w2n bs+80-88) ->YjA start u ->YjA start z.
Proof.
intros M Base Root Names Look Bsite At Run Dir A Bound Snapshot Operand Bs Prefix Own.
destruct(Yg23 start en b u z bs pl rows n bo arr tx log builder hp directory segments records zones f vs cmd ls rt rv M Base Root Names Look Bsite At Run Dir A Bound Snapshot Operand)as(stop&Ptr&Grow&Ws&B&Keep).
destruct Snapshot as(old&fresh&Bl&Tx&Group&Sep).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
refine(Yg1u start u z hp stop bs old fresh _(YcP segments records zones) (proj1 Dir)Ptr Grow Bs Bl Group Prefix _ D Byte Ws B Keep Own).
intros r base len I Seg;apply(Sep r);[apply in_or_app;now left|exact Seg].
Qed.
End QbQ6.
Module QbQ7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qa0 Qdq QaT Qbm QQ QG QJ Qab QU Qad QT QN QpZ.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import Parameters.
Import Qas8 QM4 Qef QaQ QG Qcv QbU Qaue Qas Qav8 Qkv Qgq QdO QavI QKI QTm QbQ4 QbQ5 Qgy QbQ6 QUE QeH.
Theorem Yg25 {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log builder hp directory segments records zones floor f(vs:list(panSem.v 64))cmd ls rt rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaY en ->List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YaY en Ybb b ->reached Ybb b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->YcW u hp directory segments records zones ->aligned 3 hp ->96<=w2n hp<=w2n Yy ->Ymp u hp bs pl rows n bo arr tx log builder segments records zones -> (forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\Yxz u bs pl rows n bo arr tx log builder key 20) ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->96<=w2n bs ->w2n bs+80<=floor<=w2n hp ->YxE directory records zones floor ->YjA start u ->YjA start z.
Proof.
intros M Base Root Names Look Bsite At Run Dir A Bound Snap Operand Bs Low Range Floor.
set(prefix:=n2w 88:word 64);set(len:=w2n bs+80-88).
assert(L:w2n prefix=88)by reflexivity.
destruct(YeZ8 u hp directory segments records zones floor prefix len Dir Floor ltac:(lia)ltac:(unfold len;lia)ltac:(unfold len;lia) (proj2 Range))as(Directory&Prefix).
refine(Yg24 start en b u z bs pl rows n bo arr tx log builder hp directory(YeZ6 segments prefix len)records zones f vs cmd ls rt rv M Base Root Names Look Bsite At Run Directory A Bound _ Operand Bs Prefix).
destruct Snap as(old&fresh&Bl&Tx&Group&Sep);exists old,fresh;split;[exact Bl|split;[exact Tx|split;[exact Group|]]].
intros item I q k Sg;destruct(Sep item I q k Sg)as((p&n0&Part&Lo&Hi) &Outside).
split;[exists p,n0;exact(conj(or_introl Part)(conj Lo Hi))|exact Outside].
Qed.
End QbQ7.
Module QbQ8.
Import Qas.
Import Base.
Import words.
Import panSem.
Import Qbi Qat QaT QbE.
Lemma Yg26 {F}(s:state 64 F)bs specs items:List.Forall2(YaU s bs)specs items ->List.NoDup(map Yo items) ->forall x y,List.In x specs ->List.In y specs ->x<>y ->exists r q,List.In r items/\List.In q items/\YaU s bs x r/\YaU s bs y q/\Yo r<>Yo q.
Proof.
intros P;induction P as[|spec item more rest Bind Rows IH];intros Unique x y X Y Ne;[contradiction|].
inversion Unique as[|addr addrs Outside Tail];subst.
destruct X as[<-|X],Y as[<-|Y];[contradiction| | |].
- destruct(QbE.Ybv s bs more rest y Rows Y)as(pre&q&post&Eq&By).
assert(In:List.In q rest)by(rewrite Eq;apply in_or_app;right;left;reflexivity).
exists item,q;split;[left;reflexivity|split;[right;exact In|split;[exact Bind|split;[exact By|]]]].
intro E;apply Outside;rewrite E;now apply in_map.
- destruct(QbE.Ybv s bs more rest x Rows X)as(pre&r&post&Eq&Bx).
assert(In:List.In r rest)by(rewrite Eq;apply in_or_app;right;left;reflexivity).
exists r,item;split;[right;exact In|split;[left;reflexivity|split;[exact Bx|split;[exact Bind|]]]].
intro E;apply Outside;rewrite<-E;now apply in_map.
- destruct(IH Tail x y X Y Ne)as(r&q&Ir&Iq&Bx&By&Apart).
exists r,q;split;[right;exact Ir|split;[right;exact Iq|auto]].
Qed.
Open Scope N_scope.
End QbQ8.
Module QbQ9.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL Qab QaJ Qat.
Open Scope N_scope.
Import Qpl QZ Qfu Qa9 QaT Qbi Qbm Qcq.
Import alignment.
Import QT Qhl Qa9.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qa0 QcF Qbi QbQ8.
Lemma Yg27 {F}(s:state 64 F)bs specs items pre item post row spec peer hp owns:List.Forall2(YaU s bs)specs items ->List.NoDup(map Yo items) ->Yeq s hp owns items ->items=pre++item::post ->List.In row specs ->List.In spec specs ->row<>spec ->Yl s bs(record_offset row)=Word(Yo item) ->Yan s bs(record_offset spec)(Yo peer) ->Ybl s hp peer ->List.In peer(pre++post).
Proof.
intros Rows ND Group Split Ir Is Ne Slot(_&Bind)Ready.
destruct(Yg26 s bs specs items Rows ND row spec Ir Is Ne)as(x&y&Ix&Iy& ((_&X) &_) & ((_&Y) &_) &Diff).
rewrite Slot in X;injection X as Ex;rewrite Bind in Y;injection Y as Ey.
destruct(Y8M s hp owns items Group)as(G&_).
assert(E:peer=y)by(apply(Yba s hp hp peer y Ready(proj1(G y Iy)));congruence).
subst peer;rewrite Split in Iy;apply in_app_or in Iy as[L|[E|R]];[apply in_or_app;auto|subst y;congruence|apply in_or_app;auto].
Qed.
End QbQ9.
Module QbQA.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL Qab Qan QaJ Qat.
Open Scope N_scope.
Import Qpl QZ QU Qfu Qa9 Qau Qaa Qgy QaT QbPh Qbm Qcq Qcx Qae.
Import alignment.
Import QT QQ Qhl Qaa QU Qau Qag Qo3 QgP Qa9.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qa0 QbO Qc2 QbE QDG QbQ9 QG Qaf QJ.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Theorem Yg28 {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder br tr dst src ret:let owns:=YdP(YbE bs pl rows n log bo arr builder tx)tx in mapped start ->reached QG.entry_call start union_body s ->Ya6 s bs pl rows n bo arr tx log builder ->List.In br(block_rows++[YaL]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->record_offset br<>32 ->record_offset br<>72 ->Yl s bs(record_offset br)=Word dst ->Yl s tx(record_offset tr)=Word src ->Ya s(strlit "dst")dst ->Ya s(strlit "src")src ->evaluate(union_body,s)=(Some(panSem.Return ret),t) ->YjA start s ->YjA start t.
Proof.
intros owns M At(hp&old&fresh&H&Al&Limit&BsFit&TxFit&Bs&Ts&Block&Tx&Unique0&Group&Bounds)Bin Tin Sizes NotSt NotIx D S Dst Src Run((prev&ws&lo&hi&base&storage&Old&Layout) &Order).
pose proof Layout as(_&_&Floor&Hi&_&Ws&_&B&_& (top&index&Ptr&Ix&Link&IdxSize) &St&Ready&_).
rewrite Bs in B;injection B as<-. unfold Yn in Ptr,H,Old;rewrite H in Ptr,Old;injection Ptr as<-;injection Old as<-.
destruct(Order _ _ _ Ws Bs St)as(Early&_).
assert(Subset:forall r,List.In r old ->List.In r(old++fresh))by(intros;apply in_or_app;auto).
assert(OG:Yeq s hp owns old)by(split;[intros r I;exact(proj1 Group r(Subset r I))|intros r q I J;exact(proj2 Group r q(Subset r I)(Subset q J))]).
assert(ND:List.NoDup(map Yo old))by(rewrite map_app in Unique0;now apply NoDup_app_remove_r in Unique0).
destruct(Ybv s bs _ _ br Block Bin)as(pre&item&post&OldEq& ((_&Dptr) &Dsize&_)).
destruct(Ybv s tx _ _ tr Tx Tin)as(before&other&after&FreshEq& ((_&Sptr) &Ssize&_)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Peer:List.In other(pre++(post++fresh)))by(apply in_or_app;right;apply in_or_app;right;rewrite FreshEq;apply in_elt).
pose proof Unique0 as Unique;rewrite ListEq in Group,Unique.
destruct(Ye4a start s hp owns pre item(post++fresh)other M At ltac:(congruence)ltac:(congruence)Peer ltac:(congruence)Unique Bounds t ret H Al Limit Group Run)as(stop&a&P&Align&Span&Kept&Keep).
assert(Peers:forall spec peer,List.In spec(block_rows++[YaL]) ->br<>spec ->Yan s bs(record_offset spec)(Yo peer) ->Ybl s hp peer ->List.In peer(pre++(post++fresh))).
{ intros spec peer Member Ne Slot Ready0.
pose proof(Yg27 s bs _ old pre item post br spec peer hp owns Block ND OG OldEq Bin Member Ne ltac:(congruence)Slot Ready0)as InP.
apply in_app_or in InP as[L|R];apply in_or_app;[now left|right;apply in_or_app;now left]. }
assert(StIn:List.In storage(pre++(post++fresh)))by(apply(Peers(Build_record_table 32 20 24 32));[cbn[block_rows List.app List.In];tauto|intros ->;apply NotSt;reflexivity|exact St|exact Ready]).
assert(IxIn:List.In index(pre++(post++fresh)))by(apply(Peers YaL);[apply in_or_app;right;now left|intros ->;apply NotIx;reflexivity|exact Ix|exact(proj1 Link)]).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yg1b start s t hp stop ws lo hi bs storage index P Span Layout Order Ix Link IdxSize Dom Byte).
- exact(Yao _ _(proj1 decoder_keeps_ws) (union_body,s)(YN _ _(proj1 M)_ _ At)eq_refl _ _ Run).
- exact(Yao _ _(proj1 block_pointer_after_init) (union_body,s)(YN _ _(proj1 M)_ _ At)eq_refl _ _ Run).
- intros addr[Control|Rows].
+apply(Keep(n2w 88)(w2n bs+80-88)addr);[left;left;unfold YbE;right;right;right;right;right;auto|].
unfold YD;change(w2n(n2w 88:word 64))with 88;change(w2n YG)with 2701132496 in Floor.
destruct Control as[->|[(L&U)|[->| ->]]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+destruct Rows as[(b&len&Seg&Cell)|(b&len&Seg&Cell)];apply(Keep b len addr);try exact Cell;right;[exists storage|exists index];auto.
Qed.
End QbQA.
Module QbQB.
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
Import QDG Qat Qa9 Qa0 Qdq QbE QaT Qbm Qcx QZ QQ QG QJ Qaf Qab QT QpZ.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QGd QUI QV6 QVv QbQA QaoK Qgy.
Theorem Yg29 {F}(initial s t:state 64 F)bs pl rows n bo arr tx log builder off:mapped initial ->reached QG.entry_call initial(YNB off)s ->List.In off[24;8;40;16;48] ->Ya6 s bs pl rows n bo arr tx log builder ->evaluate(YNB off,s)=(None,t) ->YjA initial s ->YjA initial t.
Proof.
intros M At In G Run Own.
pose proof G as(hp&old&fresh&Ptr&A&Max&BFit&TFit&B&T&Block&Tx&ND&Rest).
destruct(YeGX off In)as(br&tr&Br&Tr&Bo&To&Width).
assert(Brow:List.In br(block_rows++[YaL]))by(apply in_or_app;auto).
destruct(Ybv s bs _ _ br Block Brow)as(pre&target&post&_& (DS&_)).
destruct(Ybv s tx _ _ tr Tx Tr)as(pre1&source&post1&_& (SS&_)).
rewrite Bo in DS;rewrite To in SS.
destruct(YcQW s t off bs tx(Yo source)(Yo target)(YN _ _(proj1 M)_ _ At)B T DS SS Run)as(en&end_&val&Edge&Dst&Src&Entry&Body&Exit).
assert(Ge:Ya6 en bs pl rows n bo arr tx log builder)by(change(Ya6(Yj en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(De:Yl en bs(record_offset br)=Word(Yo target))by(change(Yl(Yj en)bs(record_offset br)=Word(Yo target));rewrite Entry,Bo;exact(proj2 DS)).
assert(Se:Yl en tx(record_offset tr)=Word(Yo source))by(change(Yl(Yj en)tx(record_offset tr)=Word(Yo source));rewrite Entry,To;exact(proj2 SS)).
apply(Yu3 initial end_ t Exit).
apply(Yg28 initial en end_ bs pl rows n bo arr tx log builder br tr(Yo target) (Yo source)val M(reached_child _ _ _ _ _ _ At Edge)Ge Brow Tr Width);try assumption.
- rewrite Bo;cbn[List.In]in In;intuition congruence.
- rewrite Bo;cbn[List.In]in In;intuition congruence.
- exact(Yu3 initial s en Entry Own).
Qed.
End QbQB.
Module QbQC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 QaL Qa0 Qdq QaT Qbm Qcx QZ QQ QG QJ QY Qab QT QpZ.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QGd QUI QV6 QKV QVv QaB Qkb.
Local Abbreviation body:= (Yh guestFn_merge_tx_into_block).
Import QbQB QaoK Qgy.
Theorem Yg2A {F}(initial s t:state 64 F)bs pl rows n bo arr tx log builder storage rv:mapped initial ->reached QG.entry_call initial body s ->Ya6 s bs pl rows n bo arr tx log builder ->96<=w2n bs ->Yan s tx 32 storage ->Yl s storage 24=Word(n2w 0) ->evaluate(body,s)=(Some(panSem.Return rv),t) ->YjA initial s ->YjA initial t.
Proof.
intros M Root G Prior Slot Count R Own.
assert(Start:reached body s body s)by(apply reached_root).
do 5(let mid:=fresh "mid" in lazymatch type of R with evaluate(?pg,?st)=_=>let h:=eval hnf in pg in lazymatch h with Seq ?p0 ?q0=>destruct(YaG p0 q0 _ _ _ eq_refl R)as(mid&Run&Rest)end end;lazymatch type of Run with evaluate((panLang.Call _ _ ?args),?st)=_=>lazymatch args with context[panLang.Const(n2w ?off)]=>assert(At:reached body s(YNB off)st)by(eapply reached_child;[exact Start|apply seq_left_run]);pose proof(Yg29 initial st mid bs pl rows n bo arr tx log builder off M(reached_trans _ _ _ _ _ _ Root At)ltac:(cbn[List.In];tauto)G Run Own)as NextReplay;destruct(YeGY initial st mid bs pl rows n bo arr tx log builder(n2w 88)storage off M(reached_trans _ _ _ _ _ _ Root At)ltac:(cbn[List.In];tauto)G ltac:(reflexivity)Prior Slot Count Run)as(New&NewSlot&NewCount&K);clear Own G Slot Count K At;rename NextReplay into Own,New into G,NewSlot into Slot,NewCount into Count end end;lazymatch type of Rest with evaluate(?q,mid)=_=>assert(Next:reached body s q mid)by(eapply reached_child;[exact Start|apply seq_right_run;exact Run])end;clear Start R Run;rename Next into Start,Rest into R).
lazymatch type of R with evaluate(_,?u)=_=>assert(Outer:Ypx u)end.
{ exists tx,storage;destruct G as(h&old&fresh&_&_&_&_&_&_&T&_);exact(conj T(conj Slot Count)). }
exact(Yu3 initial _ t(Ye4g _ t rv Outer R)Own).
Qed.
End QbQC.
Module QbQD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 QaL Qae Qa0 Qdq QbE QaT Qbm Qcx QZ QQ QG QJ Qaf QY Qab Qac QU QT QpZ.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QeO QED.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QKI QM4.
Import SourceSemantics.
Import QWS QWW Qkt Qc7 Qai Qan Qc1 Qah.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qaw QW7 QWX Qc7 QWr QU5 QUP Qev Qef QbU Qcv Qki QED Qai QTG QGx QeN QYq Qas QTW Qfc QYj QBZ Qwv QXB QKV QYk.
Import alignment.
Import Qx6 QXQ QYr QTm QYs QOQ QcF QcC QWe Qaz QdO Qgq QiL QeH Qkv Qab.
Import Qe2 QbQ0 QbQ3 QbQ7 QbQC Qgy QaoK.
Theorem Yg2B input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib directory floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_withdrawals)body ->reached(Yh guestFn_process_withdrawals)body YaY en ->withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->w2n YG<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->evaluate(YaY,en)=(None,fin) ->Ya6 en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->Yvp en(w_ts w)pins ->withdrawal_scan_catalog en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor ->w2n nib+64<=floor ->w2n YG<=floor ->w2n(w_bs w)+80<=floor ->YjA start en ->YjA start fin.
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Group Pin Catalog NibFloor SpongeFloor PrefixBound Own.
set(bs:=w_bs w)in*;set(tx:=w_ts w)in*;set(log:=w_log w)in*;set(builder:=BuilderKeyBuffer buf)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Root At)as ToMerge.
pose proof(YN _ _(proj1 M)_ _ ToMerge)as C.
assert(Low:88<=w2n cell)by(change(w2n YG)with 2701132496 in Floor;lia).
destruct(YXM en fin C Merge)as(b&next&tail&z&val&B&Build&B0&E&E0&TailRun&Last&Clock).
pose proof(YN _ _ C _ _ B)as Cb.
destruct(YeAx b next Cb Build)as(first&mid&Here&Entry&Loop&Tail&Exit).
pose proof Group as(hp0&old&fresh&_&_&_&_&_&_&Ts&Bl&Tx&_&Gr&_).
destruct(Ybv en tx tx_rows fresh(Build_record_table 16 20 24 32)Tx(or_intror(or_introl eq_refl)))as(pre&item&post&Row&Slot&Width&_).
assert(Tb:FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(Yj b))(strlit "ts")=Some(ValWord tx));rewrite B0;exact Ts).
assert(SlotB:Yan b tx 16(Yo item))by(change(Yan(Yj b)tx 16(Yo item));rewrite B0;exact Slot).
assert(Peer:YNF en bs pl rows n bo arr tx log builder item).
{ split;[exact(proj2 Slot)|exists hp0,old,fresh;split;[exact Bl|split;[exact Tx|split;[exact Gr|]]]].
rewrite Row;apply in_or_app;right;left;reflexivity. }
assert(FrameId:forall x:state 64 HostMemory.HostMemory,Yj(Yj x)=Yj x)by(intros[];reflexivity).
destruct(Y2G en bo arr idx w W(YIt input ctxt s0 k body _ en D Root At))as(KeyId&KeyLow&KeyEnd).
change(w2n bs+80<=w2n(YE bs))in KeyLow.
change(w2n(YE bs)+64<=w2n tx)in KeyEnd.
assert(KeyEarly:w2n(YE bs)+64<=w2n arr+128).
{ pose proof W as(_&_&_&_&_&_&_&_&_&_&_&_&_&Bound&Log&Out&_).
change(w_buf w=YE bs)in KeyId;rewrite<-KeyId;lia. }
set(Q:=fun y:state 64 HostMemory.HostMemory=>YjA start y/\Ya6 y bs pl rows n bo arr tx log builder/\Yvp y tx pins/\ YNF y bs pl rows n bo arr tx log builder item/\memory y cell=memory en cell/\ withdrawal_scan_catalog y bs pl rows n bo arr tx log buf cell directory floor).
assert(Start:Q(Yj first)).
{ rewrite Entry,B0;split;[exact(Yu3 start en(Yj en)eq_refl Own)|];split;[exact Group|split;[exact Pin|split;[exact Peer|split;[reflexivity|]]]].
exact(withdrawal_scan_catalog_frame en(Yj en)bs pl rows n bo arr tx log buf cell directory floor(FrameId en)Catalog). }
assert(Step:YHg Ybb b Q YbX).
{ intros x out r It Body Good Init.
pose proof Init as(_&Gx&_&Px&_&_).
assert(Aw:forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw).
{ pose proof(YeBY b x tx(Yo item)Cb Tb SlotB It)as Saved.
intros aw Loc;unfold Ya in Loc,Saved;rewrite Saved in Loc;injection Loc as<-;exact(proj1 Px). }
pose proof(YN _ _ Cb _ _ It)as Cx.
refine(YNH YbX x Q Cx(fun _=>false)account_scan_writer(YeAy _ x Q Cx _)ltac:(intros q X;discriminate X)YbX ltac:(vm_compute;reflexivity)x out r(reached_root _ _)Body Good Init).
intros f vs cmd ls rt Check Lookup u result v Visit Run(InitialReplay&Gu&Pu&Present&Cell&Current).
unfold Ysy in Check;apply existsb_exists in Check as(name&Inside&Id);apply bool_decide_spec in Id;subst name.
pose proof(reached_trans _ _ _ _ _ _ It Visit)as Under.
destruct(withdrawal_scan_catalog_frame(Yj u)u bs pl rows n bo arr tx log buf cell directory floor(eq_sym(FrameId u))Current)as(h&parts&records&zones&Dir&Snapshot&Iu&HeapFloor&FloorBound&Regions).
pose proof Regions as(BlockOwned&TxOwned&CellOwned&BufOwned&CodeOwned).
pose proof Gu as(h' &_&_&Ptr&AlignU&LimitU&_&FitTx&BsU&_).
unfold Yn in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
assert(Change:YjA start result/\exists top more rs zs,w2n h<=w2n top/\YpJ h parts records zones more rs zs/\ YcW result top directory more rs zs/\Ymp result top bs pl rows n bo arr tx log builder more rs zs/\ Ya6 result bs pl rows n bo arr tx log builder/\ Yrl result bs pl rows n bo arr tx log builder buf more rs zs/\ (forall a,YFf tx cell pins a ->memory result a=memory u a) /\YKN u result bs pl rows n bo arr tx log builder).
{ destruct(classical_dec(f=strlit "get_code"))as[->|NCode].
- lookup_merge_table_body Lookup(Yh guestFn_get_code).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ ToMerge B)Under))as Mu.
destruct(YIt input ctxt s0 k body _ u D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ B Under)))as(bs' &Name&Key).
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in BsU.
rewrite BsU in Name;injection Name as<-.
split;[exact(Yg21 start u result bs pl rows n bo arr tx log builder v Mu Gu Key KeyLow KeyEnd Run(Yu3 start(Yj u)u eq_refl InitialReplay))|].
destruct(YeC9 u result h directory parts records zones bs pl rows n bo arr tx log builder buf v Mu Dir Gu Iu Snapshot Key KeyLow KeyEnd KeyEarly(proj1 CodeOwned)(proj2 CodeOwned)Run)as(top&more&Grow&Progress&Final&Tables&GroupResult&Ix&Write).
pose proof(YeBl input ctxt s0 k body en bo arr idx w pl rows n builder cell pins b u result v buf D Root At W Low Before Off B Under Run Gu Pu(Y8O u bs pl rows n bo arr tx log builder buf parts records zones Iu))as(_&_&Keep).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
- destruct(classical_dec(f=strlit "idx_start_account"))as[->|NIdx].
+lookup_merge_table_body Lookup(Yh guestFn_idx_start_account).
split;[exact(Yg1x input ctxt s0 k body en w pl rows n bo arr idx buf cell pins nib b x u result v h directory parts records zones floor D Root At W KB Arr Align Hi Floor Before Nib NL Off U P B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor(Yu3 start(Yj u)u eq_refl InitialReplay))|].
destruct(YeDS input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib 0 b x u result v h directory parts records zones floor D Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge(N.le_0_l _)B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor)as(top&more&Grow&Progress&GroupResult&Ix&Final&Tables&Keep&Write).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
+assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))by(cbn[YLL map List.In]in*;intuition congruence).
assert(Target:List.In(f,cmd)Yqi).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Lookup(Yh guestFn_add_balance_change)|lookup_merge_table_body Lookup(Yh guestFn_add_nonce_change)|lookup_merge_table_body Lookup(Yh guestFn_add_code_change)|lookup_merge_table_body Lookup(Yh guestFn_bal_remove_change)];cbn[Yqi List.In];tauto. }
assert(Query:forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\Yxz u bs pl rows n bo arr tx log builder key 20).
{ intros key Key.
refine(YeDj start x u f cmd key bs pl rows n bo arr tx log builder(proj1 M) (reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ ToMerge B)It)Target Visit Key Aw Gx _).
intros h0 xs ys q X Y All Member SlotQ WidthQ.
assert(EqAddr:Yo q=Yo item).
{ pose proof(proj1 Px)as SlotI;change(Yl x tx 16=Word(Yo item))in SlotI.
rewrite SlotQ in SlotI;injection SlotI;auto. }
assert(InI:List.In item ys)by(exact(YeAE x h0 bs pl rows n bo arr tx log builder xs ys item Px X Y All)).
pose proof(proj1(proj1 All q(in_or_app _ _ _(or_intror Member))))as Qready.
pose proof(proj1(proj1 All item(in_or_app _ _ _(or_intror InI))))as Iready.
pose proof(Yba x h0 h0 q item(YaQ x h0 q Qready) (YaQ x h0 item Iready)EqAddr)as ->.
exact(proj2 Present). }
split.
*refine(Yg25 start en b u result bs pl rows n bo arr tx log builder h directory parts records zones floor f vs cmd ls rt v M(Yaa _ _ _ D)ToMerge Names Lookup B Under Run Dir AlignU _ Snapshot Query BsU ltac:(lia)ltac:(lia)HeapFloor(Yu3 start(Yj u)u eq_refl InitialReplay));lia.
*refine(YeDA start en b u result bs pl rows n bo arr tx log buf cell pins h directory parts records zones f vs cmd ls rt v M(Yaa _ _ _ D)ToMerge Floor Before Off Names Lookup B Under Run Gu Iu Pu Dir Snapshot BlockOwned TxOwned CellOwned Query). }
destruct Change as(Replay&top&more&rs&zs&Grow&Progress&Final&Tables&GroupResult&Ix&Keep&Write).
split;[exact(Yu3 start result(Yj result)eq_refl Replay)|];split;[exact GroupResult|split;[exact(Ye4q u result tx cell pins Pu(proj1(evaluate_invariants _ _ _ _ Run))Keep)|split]].
- exact(Write item Present).
- split;[change(memory result cell=memory en cell);rewrite(Keep _(or_introl eq_refl));exact Cell|].
apply(withdrawal_scan_catalog_frame result(Yj result)bs pl rows n bo arr tx log buf cell directory floor(FrameId result)).
exists top,more,rs,zs;split;[exact Final|split;[exact Tables|split;[exact Ix|split]]].
+exact(YeA1 h directory parts records zones more rs zs floor HeapFloor FloorBound Progress).
+split;[lia|].
exact(YeDk h parts records zones more rs zs bs tx buf cell Progress ltac:(lia)FitTx ltac:(lia)ltac:(lia)ltac:(lia)Regions). }
pose proof(Ybl8 Ybb b Q outer_guard YbX Step first mid None Here Loop Logic.I Start)as Out.
destruct Out as(ReplayM&Gm&Pins&_&Value&_).
assert(Outer:List.In 32(map fst pins))by(rewrite Off;cbn[List.In];tauto).
apply in_map_iff in Outer as([off tab] &Eq&Inside);cbn in Eq;subst off.
destruct(Pins 32 tab Inside)as(Slot32&Zero).
assert(Empty:Ypx mid).
{ destruct Gm as(h&xs&ys&_&_&_&_&_&_&T&_);exists tx,tab;exact(conj T(Pins 32 tab Inside)). }
pose proof(eq_trans E0(Exit Empty))as EqTail.
apply(Yu3 start z fin Last).
refine(Yg2A start tail z bs pl rows n bo arr tx log builder tab val M(reached_trans _ _ _ _ _ _ ToMerge E)ltac:(change(Ya6(Yj tail)bs pl rows n bo arr tx log builder);rewrite EqTail;exact Gm)ltac:(lia)ltac:(change(Yan(Yj tail)tx 32 tab);rewrite EqTail;exact Slot32)ltac:(change(Yl(Yj tail)tab 24=Word(n2w 0));rewrite EqTail;exact Zero)TailRun _).
apply(Yu3 start(Yj mid)tail);[rewrite FrameId;exact EqTail|exact ReplayM].
Qed.
End QbQD.
Module QbQE.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qab Qat.
Open Scope N_scope.
Import Qpl QU Qfu Qa9 Qgy QaT Qbm Qcq Qcx.
Import alignment.
Import QT QQ Qhl QU Qa9.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qa0 QeO QbPl QbPm QbPo Qkt QHD Qc7 QbPp QJ.
Local Abbreviation opt:= (Yh guestFn_get_account_optional).
Import SourceSemantics.
Import QY Qah Qac QbPq QbPd QbPr QG Qai.
Local Abbreviation withdraw:= (Yh guestFn_process_withdrawals).
Theorem Yg2C input ctxt s0 k entry s t bs pl rows n bo arr tx log builder key rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start withdraw entry ->reached withdraw entry opt s ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->Ya6 s bs pl rows n bo arr tx log builder ->96<=w2n key ->w2n key+20<=w2n bs ->Ya s(strlit "addr")key ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->YjA start s ->YjA start t.
Proof.
intros D start Root Opt Prior Saved G Low Fit Arg Run Own.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root Opt)as At.
apply(Yg1m start s t bs pl rows n bo arr tx log builder key rv(path_mapped _ _ _ _ M At)G Low Fit Arg);try assumption.
intros before last v Visit _ _ Ready End _.
destruct(Yg1P input ctxt s0 k entry _ before D Root(reached_trans _ _ _ _ _ _ Opt Visit))as(nib&Now&Initial).
exact(Yg1o input ctxt s0 k before last nib v D(reached_trans _ _ _ _ _ _ At Visit)Initial Now Prior Saved End Ready).
Qed.
End QbQE.
Module QbQF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qak.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QDE QbC QaB QaS Qag Qu2 QgP Qc6 QJ Qo3 Qfv Qgy Qao9 QaoK.
Theorem Yg2D {F} root(start owner s t:state 64 F)ret:mapped s ->reached root start(Yh guestFn_get_account)s ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) -> (forall args ls rt val z,extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some args ->lookup_code(code s)(strlit "get_account_optional")args=Some(Yh guestFn_get_account_optional,(ls,rt)) ->reached root start(Yh guestFn_get_account_optional)(set_locals ls(dec_clock s)) ->evaluate(Yh guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->YjA owner z) ->YjA owner t.
Proof.
intros Map Site Run Optional.
rewrite YxI in Site,Run.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Site Run)as(args&pc&ls&rt&val&z&last&A&L&At&Get&Next&Tail&Exit&_).
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
pose proof(Yal s _ _ _ _ _ _ _ _(proj1 Map)Fn L)as ->.
pose proof(Optional args ls rt val z A L At Get)as Z.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
pose proof(Yu3 owner z b eq_refl Z)as B.
pose proof B as((hp&ws&lo&hi&bs&storage&Hp&Hi&_) &_).
destruct(YaG(If YrW Yg7 panLang.Skip)_ _ _ _ eq_refl Tail)as(u&Test&End).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval u _)in End;[|discriminate End];destruct(_<=?_)in End;[injection End as _<-|discriminate End].
apply(Yu3 owner u t Exit).
destruct(YrC _ _ _ _ Test)as[(flag&_&_&Call)| ->];[|exact B].
assert(Mb:mapped b)by exact(YI _ _ _ _ Get Map).
destruct(Yqo _(Yts(w2n hp))_(YbWM(w2n hp))Yg7 eq_refl b u None Mb(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Call Logic.I)as(stop&H&Bounds).
destruct(evaluate_invariants _ _ _ _ Call)as(D&_&Byte&_).
pose proof(Yao _ _(proj1 decoder_keeps_ws) (Yg7,b)(proj1 Mb)eq_refl _ _ Call)as WS.
pose proof(Yao _ _(proj1 block_pointer_after_init) (Yg7,b)(proj1 Mb)eq_refl _ _ Call)as BS.
assert(W:forall a,w2n a+8<=w2n hp ->memory u a=memory b a)by(intros a Old;apply(YcbN b u hp Mb Hp Hi Call);lia).
apply(Ydsn owner b u hp Hp D WS BS W B).
exact(YdsE owner b u hp stop Hp H(proj1 Bounds)(proj2 Bounds)D Byte WS BS W(proj1 B)).
Qed.
End QbQF.
Module QbQG.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qab Qat.
Open Scope N_scope.
Import Qpl QU Qfu Qa9 QaoK Qgy QaT Qbm Qcq Qcx.
Import alignment.
Import QN QT QQ Qhl QU Qa9.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qa0 QeO QbPl QbPm QbPo Qkt QHD Qc7 QbPp QJ.
Local Abbreviation opt:= (Yh guestFn_get_account_optional).
Import SourceSemantics.
Import QY Qah Qac QbPq QbPr QG Qai.
Local Abbreviation withdraw:= (Yh guestFn_process_withdrawals).
Import QbQE QbQF.
Theorem Yg2E input ctxt s0 k entry s t bs pl rows n bo arr tx log builder key rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start withdraw entry ->reached withdraw entry(Yh guestFn_get_account)s ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->Ya6 s bs pl rows n bo arr tx log builder ->96<=w2n key ->w2n key+20<=w2n bs ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->YjA start s ->YjA start t.
Proof.
intros D start Root Visit Prior Saved Gr Lo Hi Arg Run Own.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Visit))as Ms.
apply(Yg2D withdraw entry start s t rv Ms Visit Run).
intros args ls rt val z A L At Get.
cbn[extra.OPT_MMAP eval]in A;unfold Ya in Arg;rewrite Arg in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(opt,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <-|discriminate L].
lazymatch type of Get with evaluate(_,?en)=_=>exact(Yg2C input ctxt s0 k entry en z bs pl rows n bo arr tx log builder key val D Root At Prior Saved Gr Lo Hi eq_refl Get(Yu3 start s en eq_refl Own))end.
Qed.
End QbQG.
Module QbQH.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL Qab Qad QaJ Qat.
Open Scope N_scope.
Import Qpl Qfu Qa9 Qau Qaa Qgy QbPg QaT QbPh Qbm Qcq Qcx Qae.
Import alignment.
Import QT Qhl Qaa Qau Qa9.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qa0 QbE QcF QaE QiN QbPr.
Theorem Yg2F {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder hp next:Ya6 s bs pl rows n bo arr tx log builder ->w2n bs+80<=w2n log ->Yn s hp ->Yn t next ->w2n hp<=w2n next<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->Yy8 s t hp log ->YjA start s ->YjA start t.
Proof.
intros(h&old&fresh&H&Al&Limit&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Group&Bounds)Log Hp Next Span D Byte W B Journal((prev&ws&lo&hi&base&storage&Old&Layout) &Order).
pose proof Layout as(_&_&Floor&Hi&WsEnd&Ws&_&Bg&Fit& (top&index&Ptr&Ix&Link&IdxSize) &St&Ready&_).
rewrite Bs in Bg;injection Bg as<-. unfold Yn in Ptr,Hp,Old,H;rewrite Hp in Ptr,Old,H;injection Ptr as<-;injection Old as<-;injection H as<-.
destruct(Order _ _ _ Ws Bs St)as(Early&_).
assert(OldMember:forall spec peer,List.In spec(block_rows++[YaL]) ->Yan s bs(record_offset spec)(Yo peer) ->Ybl s hp peer ->List.In peer old).
{ intros spec peer I(_&S)P;destruct(Ybv s bs _ _ spec Block I)as(before&p&after&E& ((_&S') &_)).
assert(InP:List.In p old)by(rewrite E;apply in_or_app;right;now left).
destruct(Y8M s hp _ _ Group)as(Items&_).
assert(Eq:peer=p)by(apply(Yba s hp hp peer p P(proj1(Items p ltac:(apply in_or_app;now left))));congruence).
now rewrite Eq. }
assert(StIn:List.In storage old)by(apply(OldMember(Build_record_table 32 20 24 32)storage);[cbn[block_rows List.app List.In];tauto|exact St|exact Ready]).
assert(IxIn:List.In index old)by(apply(OldMember YaL index);[apply in_or_app;right;now left|exact Ix|exact(proj1 Link)]).
assert(Away:forall row,List.In row old ->forall a,Yg1Y row a ->~(w2n log<=w2n a<w2n log+YP)).
{ intros row In a(b&len&Seg&Cell)Contact.
destruct(proj1 Group row ltac:(apply in_or_app;now left))as(_&Apart).
pose proof(Apart log YP b len ltac:(left;right;right;right;left;right;auto)Seg)as Dis.
unfold YD in Cell;unfold YU in Dis;lia. }
apply(Yg1b start s t hp next ws lo hi bs storage index Next Span Layout Order Ix Link IdxSize D Byte W B).
intros a[Control|[S|I]].
- apply Journal;destruct Control as[->|[(L&U)|[->| ->]]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- apply Journal;[exact(proj2(Yg1n s hp storage a Ready S))|exact(Away _ StIn a S)].
- apply Journal;[exact(proj2(Yg1n s hp index a(proj1 Link)I))|exact(Away _ IxIn a I)].
Qed.
End QbQH.
Module QbQI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 QaNv QNn QaNw Qnb QaNx QaNz QPX Qt3 QaT Qa0 QaQ QaZf QbV QaZg Qa9 Qat QED QdY QhX QiN Qaaw Qaax QlH Qac QEC Qcx QavU QbQH QbPl QaoK Qgy QbE.
Theorem Yg2G {F}(start s t:state 64 F)bo arr idx w key val ret pl rows n builder:mapped s ->withdrawal_tables s bo arr idx w ->Ya6 s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder ->w2n(w_bs w)+80<=w2n(w_log w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->Ya s(strlit "t")(w_wr w) ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->YjA start s ->YjA start t.
Proof.
intros M State Passive Log Lo Bound T K V Run Own.
pose proof State as(hp&a&d&e&H&_&Hi&_&J&Cap&_&_&_&_&Past&_).
destruct(Y2i(Yh guestFn_jset)s s t hp(w_log w)(w_wr w)key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&count&Site&Call&Frame&Clock&Te&Ke&Ve&Al&Span&_&G&D&B&Write).
assert(Gl:Y6N s en).
{ intros k Mem;rewrite G;cbn[Yys List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:Yn en next)by(unfold Yn;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(Yd3A s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(YeDu s en pl rows n bo arr idx w builder hp next Passive State H Hn Al Span Gl D B Write)as Entry.
assert(WS:FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals s)(strlit "ws"))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
assert(BS:FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(Yg2F start s en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder hp next Passive Log H Hn Span D B WS BS Write Own)as Pre.
pose proof In as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Wr&_).
set(spec:=Build_record_table 16 20 24 32).
assert(Member:List.In spec tx_rows)by(right;left;reflexivity).
pose proof Entry as(_&_&_&_&_&_&Room&_).
assert(Fit:w2n(w_bs w)+80<=dimword 64)by(pose proof(w2n_lt(w_ts w));lia).
apply(Yu3 start fin t Frame).
exact(Yg1i start en fin(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder spec(w_wr w)key val rv Entry Member(proj2 Wr)(path_mapped _ _ _ _ M Site)Te Ke Ve ltac:(change(w2n key+20<=dimword 64);lia)(Yzg(w_bs w)pl rows n(w_log w)bo arr builder(w_ts w)key 20 ltac:(unfold sourceBase in Lo;lia)ltac:(lia)Fit)Call Pre).
Qed.
End QbQI.
Module QbQJ.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qab Qat.
Open Scope N_scope.
Import Qpl QU Qfu Qa9 QaT Qbm Qcq.
Import alignment.
Import QT QQ Qhl QU Qa9.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qa0 QeO QbPl Qax QRR QEC Qab3 Qbf QbC Qic QaY QaB.
Section Commit.
Context {F:Type}(P:state 64 F->Prop)(addr:word 64).
Hypothesis Data:Yd3R P.
Hypothesis Put:forall s t e1 e2 val,mapped s ->P s ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->evaluate(YGm TransactionWrite e1 e2,s)=(None,t) ->P t.
Hypothesis Clear:forall s t rv,mapped s ->P s ->evaluate(Yh guestFn_destroy_storage,s)=(Some(panSem.Return rv),t) ->P t.
Local Lemma frame s t:Yj t=Yj s ->P s ->P t.
Proof. intros E;apply(Data s t(f_equal(@memory _ _)E)(f_equal(@globals _ _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)). Qed.
Local Lemma set_call s t val e1 e2:mapped s ->P s ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->evaluate(YBA(strlit "set_account")[e1;e2],s)=(None,t) ->P t.
Proof.
intros M W A V Run;destruct(Yd3X s t(strlit "set_account")e1 e2(Yh guestFn_set_account)addr val(proj1 M)ltac:(vm_compute;reflexivity)A V Run)as(en&fin&rv&E&K&Va&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
destruct(YaG(YGm TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a")))_ en fin rv eq_refl E)as(u&Call&End).
exact(frame u t(eq_trans Exit(Ykz _ _ _ _ End))(Put en u(Var Local(strlit "addr"))(Var Local(strlit "a"))val Me(frame s en Entry W)K Va Call)).
Qed.
Local Lemma Yg2H s t ret:mapped s ->P s ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_destroy_account,s)=(Some(panSem.Return ret),t) ->P t.
Proof.
intros M S A Run.
destruct(YaG(YBA(strlit "destroy_storage")[Var Local(strlit "addr")])_ s t ret eq_refl Run)as(u&ClearRun&Rest).
destruct(Yd3W s u(strlit "destroy_storage") (Var Local(strlit "addr")) (strlit "addr")(Yh guestFn_destroy_storage)addr(proj1 M)ltac:(vm_compute;reflexivity)A ClearRun)as(en&fin&v&E&Key&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
pose proof(frame fin u Exit(Clear en fin v Me(frame s en Entry S)E))as U.
assert(Ku:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yil _ _ _ _ ClearRun);exact A).
destruct(YaG(YBA(strlit "set_account")[Var Local(strlit "addr");Const(n2w 1)])_ u t ret eq_refl Rest)as(z&SetIt&End).
apply(frame z t(Ykz _ _ _ _ End));exact(set_call u z(n2w 1)(Var Local(strlit "addr"))(Const(n2w 1)) (YI _ _ _ _ ClearRun M)U Ku eq_refl SetIt).
Qed.
Theorem Yg2I s t val ret:mapped s ->P s ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->evaluate(Yh guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->P t.
Proof.
intros M S A V Run;destruct(YaG(YBA(strlit "set_account")[Var Local(strlit "addr");Var Local(strlit "a")])_ s t ret eq_refl Run)as(u&Write&Rest).
pose proof(set_call s u val(Var Local(strlit "addr"))(Var Local(strlit "a"))M S A V Write)as U.
pose proof(YI _ _ _ _ Write M)as Mu.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yil _ _ _ _ Write);exact A).
destruct(Ybd _ _ _ _ _ _ _ _ Rest)as(vs&pc&ls&sh&v&mid&last&Args&L&Call&Tail& ->).
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 Mu)Call)as Reads end.
injection Reads as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D&_&B&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Up:P b)by(exact(Data u b Mem G D B U)).
assert(Ab:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Au).
assert(Mb:mapped b)by(exact(YI _ _ _ _ Call Mu)).
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(YaG p q b last ret eq_refl Tail)as(z&Test&End)end.
lazymatch goal with|- P ?fin=>apply(frame last fin eq_refl)end;apply(frame z last(Ykz _ _ _ _ End)).
destruct(YrC _ _ _ _ Test)as[(bit&_&_&Destroy)| ->];[|exact Up].
destruct(Yd3W b z(strlit "destroy_account") (Var Local(strlit "addr")) (strlit "addr")(Yh guestFn_destroy_account)addr(proj1 Mb)ltac:(vm_compute;reflexivity)Ab Destroy)as(en&fin&v0&E&Addr&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mb).
exact(frame fin z Exit(Yg2H en fin v0 Me(frame b en Entry Up)Addr E)).
Qed.
End Commit.
End QbQJ.
Module QbQK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qab QU QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 QaNv QNn QaNw Qnb QaNx QaNz QPX Qt3 QZ QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY QhX QiN Qaaw Qaax QEC Qab3 QaA Qcx QaoK Qgy QbQI Qab2 QbPA QbQJ QD1 Q3u Qab Qao8 Qas.
Section CommitReplay.
Context {F:Type}(start:state 64 F) (pl rows n bo arr idx:word 64)(w:withdrawal_addresses)(builder:builder_region).
Local Definition group(s:state 64 F):=Ya6 s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder.
Local Definition P(s:state 64 F):=withdrawal_tables s bo arr idx w/\group s/\YjA start s.
Local Lemma stable:Yd3R P.
Proof.
intros s t Mem G D B(St&Gr&Live&O);split;[exact(Yd3S bo arr idx w s t Mem G D B St)|split;[apply(active_same_data s t _ _ _ _ _ _ _ _ _ Gr);[change((memory t,globals t)=(memory s,globals s));now rewrite Mem,G|exact D|exact B]|split]].
- apply(YdsA start s t Mem D B);[intros;now rewrite G|exact Live].
- apply(Ydsm s t);try now rewrite G.
+intros bs off tab _ _(Dom&Field);split;[now rewrite<-D|unfold Yl in*;now rewrite Mem in Field].
+exact O.
Qed.
Local Lemma put s t e1 e2 key val:w2n(w_bs w)+80<=w2n(w_log w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->mapped s ->P s ->eval s e1=Some(ValWord key) ->eval s e2=Some(ValWord val) ->evaluate(YGm TransactionWrite e1 e2,s)=(None,t) ->P t.
Proof.
intros Log Lo Hi M(St&Gr&Own)E1 E2 Run.
split;[exact(Yd3V s t bo arr idx w TransactionWrite e1 e2 key val M St Lo Hi E1 E2 Run)|split;[exact(Yg0O s t bo arr idx w TransactionWrite e1 e2 key val pl rows n builder M St Gr Lo Hi E1 E2 Run)|]].
pose proof St as(_&_&_&_&_&_&_&_&_&_&_&Ts&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Wr&_).
assert(Dst:eval s(YGo TransactionWrite)=Some(ValWord(w_wr w)))by(eapply YEi;[exact Ts|exact Wr]).
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Body&_& ->).
change(extra.OPT_MMAP(eval s)[YGo TransactionWrite;e1;e2]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,E1,E2 in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup TransactionWrite)in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>let fin:=match goal with|- YjA _ ?fin=>fin end in exact(Yu3 start z fin eq_refl(Yg2G start en z bo arr idx w key val rv pl rows n builder M(Yd3S bo arr idx w s en eq_refl eq_refl eq_refl eq_refl St)Gr Log Lo Hi eq_refl eq_refl eq_refl Body(Yu3 start s en eq_refl Own)))end.
Qed.
Theorem Yg2J s t key val ret:w2n(w_bs w)+80<=w2n(w_log w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->mapped s ->withdrawal_tables s bo arr idx w ->group s ->YjA start s ->Ya s(strlit "addr")key ->Ya s(strlit "a")val ->evaluate(Yh guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->YjA start t.
Proof.
intros Log Lo Hi M St Gr Own Arg V Run.
assert(Empty:forall u z rv,mapped u ->P u ->evaluate(Yh guestFn_destroy_storage,u)=(Some(panSem.Return rv),z) ->P z).
{ intros u z rv Mu H Eval;pose proof(YSH u z rv Mu(Yd3Q _ _ _ _ _(proj1 H))Eval)as Same;injection Same as Mem G.
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);exact(stable u z Mem G D B H). }
exact(proj2(proj2(Yg2I P key stable(fun u z e1 e2 v=>put u z e1 e2 key v Log Lo Hi)Empty s t val ret M(conj St(conj Gr Own))Arg V Run))).
Qed.
End CommitReplay.
End QbQK.
Module QbQL.
Import QY Qas.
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
Import Qagq Qbf QaB QT Qaaz QU QQ Qac QJ Qab Qfv Qbj QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import Qagr QbPL QW1 QbP8 QhX QED Qai QG Qb9 Qah QiN QRR QEC QaO Qic.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QbQG QbPM QbQK QaoK Qao9 Qgy.
Local Abbreviation withdraw:= (Yh guestFn_process_withdrawals).
Theorem Yg2K input ctxt s0 k out entry s t bo arr idx w addr rv pl rows count builder:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out withdraw entry ->reached withdraw entry credit_body s ->let layout:=ActiveLayout pl rows count builder in withdrawal_complete_tables_layout layout s bo arr idx w ->w2n(w_bs w)+80<=w2n(w_log w) ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->YjA start s ->YjA start t.
Proof.
intros D start Out Parent Site layout Input Log Order Lo HiKey Akey U P Run Own.
pose proof(reached_trans _ _ _ _ _ _ Parent Site)as All.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo;pose proof(path_mapped _ _ _ _ Mo All)as Ms.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&ret&z&fin&A&L&Enter&Look&Next&Rest&End&Cfin).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in A;cbn[extra.OPT_MMAP eval]in A;unfold Ya in Akey;rewrite Akey in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
change(evaluate(Yd3J,b)=(Some(panSem.Return rv),fin))in Rest.
pose proof(reached_trans _ _ _ _ _ _ Parent Next)as NextO.
clear Next;rename NextO into Next.
assert(Zs:(withdrawal_complete_tables_layout layout)z bo arr idx w).
{ apply((output_withdrawal_account_complete_layout layout)input ctxt s0 k out _ z bo arr idx w addr 0 ret D Out(reached_trans _ _ _ _ _ _ Parent Enter) ((complete_tables_at_frame_layout layout)s _ _ _ _ _ eq_refl Input)Order Lo HiKey eq_refl U P Look).
apply N.le_0_l. }
lazymatch type of Look with evaluate(_,?en)=_=>pose proof(Yg2E input ctxt s0 k entry en z(w_bs w)pl rows count bo arr(w_ts w)(w_log w)builder addr ret D(reached_trans _ _ _ _ _ _ Out Parent)Enter U P(proj2 Input)ltac:(unfold sourceBase in Lo;lia)ltac:(lia)eq_refl Look(Yu3 start s en eq_refl Own))as Rz end.
pose proof((complete_tables_at_frame_layout layout)z b _ _ _ _ eq_refl Zs)as State.
pose proof(proj1 State)as(hp&Ye6r&read_arrays&write_arrays&H&Al&Hi&_).
destruct(YaG Y03 YZJ b fin rv eq_refl Rest)as(u&Copy&Add).
pose proof(path_mapped _ _ _ _ Mo Next)as Mb.
destruct(YdUJ b u hp Mb H Hi Copy)as(Ac&Range&Fr).
assert(AtU:reached Yaq out YZJ u)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(Yfw _ _ _ _ _ _ _ _ _ _ AtU Add)as(args&add&l&sh&nb&sum&post&Args&Lk&SumAt&Plus&St&Rem&Finish&Cpost).
pose proof(YUQ _ _ _ _ _ u fin rv args add l sh nb sum Add Args Lk Plus)as Shape.
pose proof(path_mapped _ _ _ _ Mo AtU)as Mu;rewrite(proj1 Mu)in Lk.
lazymatch type of Plus with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "u256_add")ltac:(vm_compute;reflexivity)args add l sh Lk en sum _(proj1 Mu)Plus)as Data end.
lazymatch type of Rem with evaluate(_,?en)=_=>set(st:=en)in*end.
assert(Word:Ya st(strlit "a")hp)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ac).
assert(Nb:FLOOKUP(locals st)(strlit "nb")=Some nb)by(unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaG(Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))Ywk st post rv eq_refl Rem)as(mid&StoreRun&After).
assert(AtMid:reached Yaq out Ywk mid)by(eapply reached_child;[exact St|apply seq_right_run;exact StoreRun]).
destruct(Yd3L st mid hp nb Word Nb Shape ltac:(pose proof(w2n_lt(Yac hp(n2w 56)));lia)StoreRun)as(Gm&Keep).
assert(Fm:YdUH b mid hp(Yac hp(n2w 56))).
{ destruct Fr as(G&W);injection Data as Md Gd;split;[rewrite Gm;change(globals sum=globals b|+(strlit "heap_ptr",ValWord(Yac hp(n2w 56))));rewrite Gd;exact G|intros a Old;rewrite Keep by exact Old;change(memory sum a=memory b a);rewrite Md;exact(W a Old)]. }
destruct(evaluate_invariants _ _ _ _ Copy)as(Du&_&Bu&_);destruct(evaluate_invariants _ _ _ _ Plus)as(Ds&_&Bs&_);destruct(evaluate_invariants _ _ _ _ StoreRun)as(Dm&_&Bm&_).
assert(Sm:(withdrawal_complete_tables_layout layout)mid bo arr idx w).
{ destruct Fm as(G&Old);apply(complete_tables_across_journal_layout layout b mid bo arr idx w hp(Yac hp(n2w 56))State H).
- unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity.
- unfold Yac;apply aligned_align.
- lia.
- intros key In;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst key;cbv[Yys List.map List.In]in In;intuition discriminate|reflexivity].
- rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du.
- rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu.
- intros x Before _;exact(Old x Before).
- exact Logic.I. }
assert(Kb:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Akey).
destruct(Ydh b u(Some(strlit "a"))(strlit "acct_copy")_ Copy)as(pc0&ls0&rt0&val0&f0&_&_&_&Loc).
assert(Ku:Ya u(strlit "addr")addr)by(unfold Ya;rewrite Loc;cbn[YFM];rewrite FLOOKUP_UPDATE;exact Kb).
assert(Ks:Ya st(strlit "addr")addr)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ku).
pose proof(proj1(Ybr _ _ _ _ StoreRun))as Lmid.
destruct(YaG(YBA(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")])_ mid post rv eq_refl After)as(n&Commit&R).
pose proof(path_mapped _ _ _ _ Mo AtMid)as Mm.
destruct(Yd3X mid n(strlit "modify_state_commit")(Var Local(strlit "addr"))(Var Local(strlit "a"))commit_body addr hp(proj1 Mm)ltac:(vm_compute;reflexivity)ltac:(cbn[eval];rewrite Lmid;exact Ks)ltac:(cbn[eval];rewrite Lmid;exact Word)Commit)as(en&f&v&Ev&K&Val&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mm).
assert(Rb:YjA start b)by exact(Yu3 start z b eq_refl Rz).
destruct Fm as(Gl&Older);assert(Hn:Yn mid(Yac hp(n2w 56)))by(unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Ws:FLOOKUP(globals mid)(strlit "ws")=FLOOKUP(globals b)(strlit "ws"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Bs0:FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals b)(strlit "bs"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Dom:memaddrs mid=memaddrs b)by(rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du).
assert(Byte:be mid=be b)by(rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu).
assert(Rmid:YjA start mid).
{ apply(Ydsn start b mid hp H Dom Ws Bs0 Older Rb).
exact(YdsE start b mid hp _ H Hn ltac:(lia)(proj2 Range)Dom Byte Ws Bs0 Older(proj1 Rb)). }
pose proof((complete_tables_at_frame_layout layout)mid en bo arr idx w Entry Sm)as Sen.
apply(Yu3 start f t(eq_trans End(eq_trans Finish(eq_trans(Ykz _ _ _ _ R)Exit)))).
exact(Yg2J start pl rows count bo arr idx w builder en f addr hp v Log Lo HiKey Me(proj1 Sen)(proj2 Sen)(Yu3 start mid en Entry Rmid)K Val Ev).
Qed.
End QbQL.
Module QbQM.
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
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QW1 QbP8 QED Qai QG Qaf Qb9 QaA QiN QRR QEC.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QbPM QbPN QhC QaM QaIw QY.
Local Lemma credit_call_clock {F} f args(s t:state 64 F):evaluate(Call(Some(None,None))f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]in E;[|discriminate].
destruct(lookup_code(code s)f vs)as[[p[ls sh]]|]in E;[|discriminate].
rewrite Z in E;discriminate.
Qed.
Import QbQL QaoK Qgy QXR.
Local Abbreviation withdraw:= (Yh guestFn_process_withdrawals).
Theorem Yg2L input ctxt s0 k out entry s t bo arr idx w rows j count pl envrows n builder:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out withdraw entry ->reached withdraw entry withdraw_credit_call s ->let layout:=ActiveLayout pl envrows n builder in withdrawal_complete_tables_layout layout s bo arr idx w ->w2n(w_bs w)+80<=w2n(w_log w) ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->Ya s(strlit "w")(Yg1 rows(n2w j)44) ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->evaluate(withdraw_credit_call,s)=(None,t) ->YjA start s ->YjA start t.
Proof.
intros D start Out Parent Site layout State Log Order Lo Size Active Row U P Run Own.
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=Yi)by(exact(YN _ _ Code _ _(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Parent Site)))).
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&v&z&Args&L&Body&_& ->).
set(addr:=withdrawal_row_address rows j).
assert(K:eval s(Op asm.Add[Var Local(strlit "w");Const(n2w 16)])=Some(ValWord addr))by(exact(Ybj s _ _ _ Row)).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite K in Args;destruct(eval s(Var Local(strlit "wei")))as[amount|]eqn:Amount;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Path:reached withdraw entry credit_body en).
{ eapply reached_child;[exact Site|unfold withdraw_credit_call,YBA;apply called_run with(rt:=One);exists[ValWord addr;amount];split;[cbn[extra.OPT_MMAP];rewrite K,Amount;reflexivity|split;[exact Lookup|exact(credit_call_clock _ _ _ _ Run)]]]. }
destruct(withdrawal_row_in_input rows(w_bs w)j count Lo Size Active)as(Begin&End).
lazymatch goal with|- YjA _ ?fin=>apply(Yu3 start z fin eq_refl)end.
exact(Yg2K input ctxt s0 k out entry en z bo arr idx w addr v pl envrows n builder D Out Parent Path((complete_tables_at_frame_layout layout)s en bo arr idx w eq_refl State)Log Order Begin End eq_refl U P Body(Yu3 start s en eq_refl Own)).
Qed.
End QbQM.
Module QbQN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QN QT QJ SiteTracker QaQ Qae Qdc Qab QiZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qao9.
Local Abbreviation decode:=(Yh guestFn_decode_transaction).
Import QaoA QaoD QcK QaoB QaoC QaoE QaoL Qgy QaoK.
Local Abbreviation fresh:=(Yh guestFn_state_fresh_tx).
Local Abbreviation withdraw:= (Yh guestFn_process_withdrawals).
Definition Yg2M f:=bool_decide(f=strlit "create_ether" \/f=strlit "incorporate_tx_into_block").
Local Definition allowed f:=bool_decide(f=strlit "state_fresh_tx") ||returning_frame_reader 8 f||Yg2M f.
Local Definition journal(p:prog 64):=match p with Assign Global k _=>bool_decide(k=strlit "journal_n")|_=>false end.
Lemma Yg2N {F}(start s t:state 64 F)e r:evaluate(Assign Global(strlit "journal_n")e,s)=(r,t) ->YjA start s ->YjA start t.
Proof.
intros E Own;destruct Own as[Live Order];pose proof Live as(hp&ws&lo&hi&bs&storage&Ptr&Bound&_).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);try destruct(is_valid_value _ _ _ _);injection E as<- <-;try exact(conj Live Order).
lazymatch goal with|- YjA _ ?fin=>apply(Ydsn start s fin hp Ptr eq_refl);try reflexivity;try exact(conj Live Order);apply(YdsE start s fin hp hp Ptr);try reflexivity;try exact Bound;try exact Live end.
all:try(unfold Yn in*;cbn[set_kvar set_global set_var set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
all:try(cbn[set_kvar set_global set_var set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
all:try(intros;reflexivity).
all:match goal with|- ?G=>idtac G end.
Qed.
End QbQN.
Module QbQO.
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
Import QW1 QbP8 QED Qai QG Qb9 Qah QZ QiN QEC.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QbPM QbPN Qasy QhC Qk6 QaZ QaM QaIw QY QXR QbQM QbQN Qgy Qao8 QaoK.
Local Abbreviation withdraw:= (Yh guestFn_process_withdrawals).
Theorem Yg2O input ctxt s0 k out entry s t bo arr idx w rows j n pl envrows count builder:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out withdraw entry ->reached withdraw entry withdrawal_iteration s ->let layout:=ActiveLayout pl envrows count builder in(withdrawal_complete_tables_layout layout)s bo arr idx w ->w2n(w_bs w)+80<=w2n(w_log w) ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->evaluate(withdrawal_iteration,s)=(None,t) ->YjA start s ->YjA start t.
Proof.
intros D start Out Parent Site layout W Log Order Lo Span Live Rows Iw U P Run Own.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YwI _ _ _ _ _ _ _ _ Site Run)as(raw&u&V&A1&B1& ->).
change(eval s(indexed_address(strlit "wd")(strlit "i")44)=Some raw)in V;rewrite(Yvy s _ _ _ _ 44 Rows Iw)in V;injection V as<-.
destruct(YwI _ _ _ _ _ _ _ _ A1 B1)as(amt&z&_&A2&B2& ->).
lazymatch type of B2 with evaluate(_,?YRx)=_=>set(b:=YRx)in*end.
assert(Mb:mapped b)by(exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Parent A2)))).
destruct(Ye6t _ _ _ _ _ _(strlit "u256_mul")_ _(proj1 Mb)ltac:(vm_compute;reflexivity)A2 B2)as(v&en&last&A3&L&B3&Mem&G&Dom&Byte&Exit&Clock).
destruct(Ya5 _ _ _ _ B3)as(mid&Credit&Rest).
assert(R:Ya en(strlit "w")(Yg1 rows(n2w j)44)).
{ unfold Ya;rewrite L;unfold b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(We:(withdrawal_complete_tables_layout layout)en bo arr idx w)by(exact((complete_tables_same_layout layout)bo arr idx w b en Mem G Dom Byte((complete_tables_at_frame_layout layout)s b _ _ _ _ eq_refl W))).
assert(At:reached withdraw entry withdraw_credit_call en)by(eapply reached_child;[exact A3|apply seq_left_run]).
assert(E:YjA start en).
{ destruct(Yu3 start s b eq_refl Own)as(Lb&Ob);split.
- apply(YdsA start b en Mem Dom Byte);[intros;now rewrite G|exact Lb].
- apply(Ydsm b en);try now rewrite G.
+intros bs off tab _ _(H&V);split;[now rewrite<-Dom|unfold Yl in*;now rewrite Mem in V].
+exact Ob. }
pose proof(Yg2L input ctxt s0 k out entry en mid bo arr idx w rows j n pl envrows count builder D Out Parent At We Log Order Lo Span Live R U P Credit E)as Mid.
destruct(Ya5 _ _ _ _ Rest)as(after&Clear&Inc).
pose proof(Yg2N start mid after _ _ Clear Mid)as Cl.
assert(F:Yj last=Yj after).
{ rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc;destruct(eval after _)as[val|]in Inc;[|discriminate Inc];destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as<-;reflexivity|discriminate Inc]. }
eapply(Yu3 start z);[reflexivity|]. exact(Yu3 start last _ Exit(Yu3 start after last F Cl)).
Qed.
End QbQO.
Module QbQP.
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
Import QW1 QbP8 QED Qai QG Qb9 QiN QEC.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QbPM QbPN Qdo QaM QaIw Qd0 QY QXR QbQO QaoK Qgy.
Local Abbreviation withdraw:= (Yh guestFn_process_withdrawals).
Theorem Yg2P input ctxt s0 k out entry bo arr idx w rows n pl envrows count builder:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out withdraw entry ->let layout:=ActiveLayout pl envrows count builder in w2n(w_bs w)+80<=w2n(w_log w) ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->n<=2^32 ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->forall s t j,reached withdraw entry(While withdrawal_guard withdrawal_iteration)s -> (withdrawal_complete_tables_layout layout)s bo arr idx w ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "nwd")(n2w n) ->j<=n ->evaluate(While withdrawal_guard withdrawal_iteration,s)=(None,t) ->YjA start s ->YjA start t.
Proof.
intros D start Out Parent layout Log Order Lo Size Cap U P s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t j Site W Rows Iw Nw Bound Run Own;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s withdrawal_guard)as[[[flag]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On in Run;[|injection Run as<-;exact Own].
assert(Nz:flag<>n2w 0)by(intro Eq;subst;discriminate On).
pose proof(Yc8l s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
destruct(evaluate(withdrawal_iteration,dec_clock s))as[[r|]mid]eqn:Body in Run.
- pose proof(YfU withdrawal_iteration eq_refl _ _ _ Body)as Ordinary;destruct r;try discriminate;contradiction.
- pose proof(evaluate_clock _ _ _ _ Run)as Past.
pose proof(withdrawal_iteration_complete_layout layout input ctxt s0 k out(dec_clock s)mid bo arr idx w rows j n 0 D Out(reached_trans _ _ _ _ _ _ Parent Here) ((complete_tables_at_frame_layout layout)s _ _ _ _ _ eq_refl W)Order Lo Size Live Rows Iw U P Body ltac:(lia))as Mid.
pose proof(Yg2O input ctxt s0 k out entry(dec_clock s)mid bo arr idx w rows j n pl envrows count builder D Out Parent Here((complete_tables_at_frame_layout layout)s _ _ _ _ _ eq_refl W)Log Order Lo Size Live Rows Iw U P Body(Yu3 start s(dec_clock s)eq_refl Own))as Kept.
assert(L:clock mid<clock s)by(pose proof(evaluate_clock _ _ _ _ Body)as Cl;change(clock mid<=clock s-1)in Cl;lia).
pose proof(YhI(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock s)(n2w j)Iw)as Inc.
pose proof(YhI(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock s)(n2w n)Nw)as Count.
pose proof(YhI(strlit "wd")withdrawal_iteration 0 eq_refl(dec_clock s)rows Rows)as Array.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count,Array.
exact(IH(clock mid)L mid eq_refl t(j+1)(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz Tick Body(or_introl eq_refl)))Mid Array Inc Count ltac:(lia)Run Kept).
Qed.
End QbQP.
Module QbQQ.
Import Base.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics.
Import QG QT QJ QED QU5 QUP.
Open Scope N_scope.
Theorem Yg2Q input ctxt s0 k entry p s bo arr idx w:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_withdrawals)entry ->reached(Yh guestFn_process_withdrawals)entry p s ->withdrawal_tables s bo arr idx w ->w2n(w_bs w)+80<=w2n(w_log w).
Proof.
intros D start Root Site Tables.
destruct(Y2G s bo arr idx w Tables(YIt input ctxt s0 k entry p s D Root Site))as(Key&Above&_).
rewrite<-Key in Above.
destruct Tables as(hp&a&d&e&_&_&_&_&_&_&_&_&_&Ahead&_);lia.
Qed.
End QbQQ.
Module QYP.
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
Import QG QN QT QJ QQ Qac QaT Qc4 QaA Qq9 Qab Qan Qe7 Qar Qai Qcc QiZ.
Import words.
Import QN QT QJ QG QQ QaT Qab QiP Qe7 QaYY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QcN Qan.
Definition block_prefix_frame {F}(s t:state 64 F)(hp:word 64):=FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\memaddrs t=memaddrs s/\be t=be s/\older_words s t hp.
Lemma sponge_prefix_frame {F}(s t:state 64 F)limit hp:block_prefix_frame s t hp ->w2n limit<=w2n hp ->YcO s limit ->YcO t limit.
Proof.
intros(G&Dom&End&Mem)Fit L;apply(YqT s t limit limit L(N.le_refl _)G Dom).
intros a Low High;apply Mem;[assert(88<=w2n YG)by(vm_compute;discriminate);lia|lia].
Qed.
Import QaoL QaoK Qgy.
Theorem Yg2R {F}(start s t:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc4.fresh_tx_call s ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->evaluate(Qc4.fresh_tx_call,s)=(None,t) ->YjA start s ->YjA start t.
Proof.
intros M B Site U P Run Own;pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Arenas:YZ s).
{ refine(Yld fresh_tx_site start s Qc4.fresh_tx_call 0(proj1 fresh_call_visible)fresh_tx_init_exclusion eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&v&z&Args&Look&Exec&_& ->).
change(Some[]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "state_fresh_tx")=Some([],(Yh guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>lazymatch goal with|- YjA _ ?fin=>exact(Yu3 start z fin eq_refl(Ydsq start en z v Ms Arenas Exec(Yu3 start s en eq_refl Own)))end end.
Qed.
End QYP.
Module QbQR.
Import QUP QU5.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaT Qab QU Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import QaB.
Import panLang.
Import Qag.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 Qan QaNv QNn QaNw Qnb QaNx QaNz QPX QjP Qc4 Qai Qa6 Qaf QG Qaw Qt3 Qaa QcM QeA QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY Qag QhX QiN Qaaw Qaax Qab1 QZ QEC QaY QRR Qab2 Qic QY Qq9.
Import SourceSemantics.
Import QmK Qasp Qb9 Qah.
Local Opaque guestAst Yi.
Import Qasq QIp Qbg QaB Qr7.
Import QaB Qic Qab QJ QaX.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qasu Qasv Qasw Qasx QaIw QaM.
Import alist.
Import Qasy Qasz QaZ QXC Qd0 Qu4 QjP Qe7 QfU QRu QYb QX5 QXR QW1 QVj Qev QbP8.
Import QI0 QhF Qas.
Import QKd Qp9 QX6 QXL QdO QeX QeH Qkv QM4 Qaz QbQD QbQP QbQQ QYP QaoK Qgy QbPd.
Theorem Yg2S input ctxt s0 k out s t bo arr idx pl rows n bs rv cell hp directory parts records zones keybuf floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_process_withdrawals)s ->YE9 s bo arr idx ->withdrawal_inputs s pl rows n bs ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->evaluate(Yh guestFn_process_withdrawals,s)=(Some(panSem.Return rv),t) ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord cell) ->YJT s bs pl rows n bo arr ->YcW s hp directory parts records zones ->Y66 s hp bs parts records zones ->YxE directory records zones floor ->w2n arr+128<=floor<=w2n hp ->FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf) ->w2n(YE bs)+64<=w2n arr+128 ->YcP parts records zones bs 80 ->YcP parts records zones cell 8 ->YcP parts records zones keybuf 64 ->YcP parts records zones(YE bs)52 ->YjA start s ->YjA start t.
Proof.
intros D start Out Site O(Pl&Bs&Low&Plend&Rlow&Rend&Rslot&Nslot)U P Run Wcell InputIndex Dir Views HeapFloor FloorRange BufName SkEnd BRegion CellRegion BufRegion SkRegion Own.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yaa _ _ _ D).
destruct(YaG Qc4.fresh_tx_call _ s t rv eq_refl Run)as(mid&New&Rest).
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call s)by(eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Out Site)|apply seq_left_run]).
pose proof Own as((oldhp&ws&lo&hi&base0&storage&Old&Layout) &Ord).
pose proof Layout as(_&_&Above&BefWs&_&Ws&Registry&Base0&_&_&Storage&_).
rewrite Wcell in Ws;injection Ws as<-. rewrite Bs in Base0;injection Base0 as<-.
destruct(Ord _ _ _ Wcell Bs Storage)as(CellEnd&_).
assert(Front:w2n YG<=w2n cell)by lia.
pose proof(Yg2R start s mid M Base Fresh U P New Own)as NewReplay.
destruct(Yg0n start s mid 0 bo arr idx M Base Fresh U P(N.le_0_l _)New O)as(w&suffix&stop&W&Passive).
destruct(Ys3 start s mid 0 M Base Fresh U P(N.le_0_l _)New)as(base&H&T&G&Dom&Byte&Older).
pose proof W as(mid_heap&a&d&e&Hm&Al&Hi&Sk&J&Cap&Bb&Ts&_&_&_&_&_&_&Bgap&Btend&Lr&Lw&Ls&End&_);rewrite G,Bs in Bb;injection Bb as Eq;rewrite T in Ts;injection Ts as Ts.
assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia).
assert(Field:forall off,off<=56 ->Yl mid pl off=Yl s pl off).
{ intros off Bound;unfold Yl;apply Older;rewrite Yq by(pose proof(w2n_lt base);lia);lia. }
assert(Plm:Ya mid(strlit "pl")pl)by(unfold Ya;rewrite(Yil _ _ _ _ New);exact Pl).
assert(At:reached(Yh guestFn_process_withdrawals)s(match Yh guestFn_process_withdrawals with Seq _ q=>q|_=>Skip end)mid)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact New]).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ At Rest)as(cnt&z&ReadN&A1&E1& ->).
pose proof(withdrawal_field_read mid pl 56 n cnt Plm(eq_trans(Field 56 ltac:(lia))Nslot)ReadN)as ->.
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A1 E1)as(ptr&y&ReadP&A2&E2& ->).
lazymatch type of ReadP with eval ?st _=_=>pose proof(withdrawal_field_read st pl 48 rows ptr ltac:(apply Yat;[discriminate|exact Plm]) (eq_trans(Field 48 ltac:(lia))Rslot)ReadP)as ->end.
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A2 E2)as(i&x& [= <-] &A3&E3& ->).
lazymatch type of E3 with evaluate(_,?st)=_=>set(b:=st)in*end.
change(evaluate(Seq(While withdrawal_guard withdrawal_iteration)(Seq withdrawal_merge(panLang.Return(Const(n2w 0)))),b)=(Some(panSem.Return rv),x))in E3.
rewrite evaluate_eqn in E3;cbn[evaluate_body]in E3;rewrite fix_clock_evaluate in E3;destruct(evaluate(While withdrawal_guard withdrawal_iteration,b))as[[r|]en]eqn:Loop in E3.
{ pose proof(YfU(While withdrawal_guard withdrawal_iteration)eq_refl _ _ _ Loop)as Flow;injection E3 as -> <-;exact(False_rect _ Flow). }
rename E3 into Tail.
assert(BodyLoop:reached(Yh guestFn_process_withdrawals)s(While withdrawal_guard withdrawal_iteration)b)by(eapply reached_child;[exact A3|apply seq_left_run]).
pose proof(reached_trans _ _ _ _ _ _ Site BodyLoop)as Here.
pose proof(YCq mid b _ _ _ _ eq_refl W)as Wb.
assert(Nlim:w2n n<=2^32)by(change(w2n mid_heap<=2952790016)in Hi;change(w2n n<=4294967296);rewrite Eq in Rend;lia).
assert(Nw:Ya b(strlit "nwd")(n2w(w2n n)))by(rewrite n2w_w2n;unfold b;repeat first[apply YaS|apply Yat;[discriminate|]]).
assert(Rw:Ya b(strlit "wd")rows)by(unfold b;apply Yat;[discriminate|apply YaS]).
assert(We:Yg0U suffix stop en bo arr idx w).
{ apply(Yg0l suffix stop input ctxt s0 k out bo arr idx w rows(w2n n)0 D Out(Ye6w input ctxt s0 k out _ b bo arr idx w D Out Here Wb)Rlow ltac:(rewrite Eq in Rend;exact Rend)Nlim U P b en 0 Here(conj Wb Passive)Rw ltac:(unfold b;apply YaS)Nw ltac:(lia)Loop).
apply N.le_0_l. }
destruct(YaG withdrawal_merge _ en x rv eq_refl Tail)as(fin&Merge&Done).
assert(Before:w2n cell+8<=w2n(w_bs w))by(now rewrite<-Eq).
assert(Order:w2n(w_bs w)<=w2n bo)by(exact(Ye6w input ctxt s0 k out _ b bo arr idx w D Out Here Wb)).
assert(Src:sourceBase<=w2n bs)by(lia).
assert(WordBefore:w2n cell+8<=w2n bs)by(rewrite Eq;exact Before).
destruct(YeEF start s mid 0 bs pl rows n bo arr hp directory parts records zones keybuf cell floor M Base Fresh U P(N.le_0_l _)New Src Bs InputIndex Dir Views HeapFloor(proj2 FloorRange)BufName WordBefore SkEnd BRegion CellRegion BufRegion SkRegion)as(tx&log&Start&J0&Align&ArrB&Fit&Group&Catalog).
pose proof Group as(h&old&fresh&_&_&_&_&_&_&Ts0&_).
pose proof W as(h0&aa&dd&ee&_&_&_&_&Jw&_&_&Tw&_).
rewrite Tw in Ts0;injection Ts0 as<-.
destruct journal_globals_fixed as[(_&Fixed)_].
assert(J1:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite(Yao _ _ Fixed(_,s)(YN _ _(proj1 M)_ _ Fresh)(eq_refl:keeps_key(strlit "journal")YdE Qc4.fresh_tx_call=true)_ _ New);exact J0).
rewrite Jw in J1;injection J1 as<-.
rewrite Eq in Group,Catalog,SkEnd.
assert(MidIndex:YF0 mid(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer keybuf)keybuf).
{ destruct Catalog as(top&more&rs&zs&_&_&I&_).
exact(Y8O mid(w_bs w)pl rows n bo arr(w_ts w) (w_log w) (BuilderKeyBuffer keybuf)keybuf more rs zs I). }
assert(Initial:Yg0a b bo arr idx w pl rows n keybuf cell directory floor).
{ apply(Y7a bo arr idx w pl rows n keybuf cell directory floor mid b eq_refl).
exact(conj(conj W(conj Group MidIndex))Catalog). }
pose proof W as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&LogEnd&OutEnd&ArrBeforeTx&_).
assert(Complete:Yg0a en bo arr idx w pl rows n keybuf cell directory floor).
{ exact(Yg0y bo arr idx w pl rows n keybuf cell directory floor ltac:(lia)Before Fit ltac:(lia)ltac:(lia)input ctxt s0 k out rows(w2n n)0 D Out Order Rlow ltac:(now rewrite<-Eq)Nlim U P b en 0 Here Initial Rw ltac:(unfold b;apply YaS)Nw ltac:(lia)Loop(N.le_0_l _)). }
assert(MergeSite:reached(Yh guestFn_process_withdrawals)s withdrawal_merge en)by(eapply reached_child;[eapply reached_child;[exact A3|apply seq_right_run;exact Loop]|apply seq_left_run]).
assert(MergeKey:FLOOKUP(globals en)Ybm=Some(ValWord keybuf))by(rewrite(YeB7 s en _(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Out Site))MergeSite);exact BufName).
pose proof(proj2 We)as(_&_&_&Source&_).
destruct(Ye4r en w suffix stop Source)as(pins&Offsets&Pin).
destruct(Yg1P input ctxt s0 k s _ en D(reached_trans _ _ _ _ _ _ Out Site)MergeSite)as(nib&Nib&Nib0).
pose proof Registry as(_&_&_&Nibble&_);specialize(Nibble nib Nib0).
pose proof(Yg2Q input ctxt s0 k s _ b bo arr idx w D(reached_trans _ _ _ _ _ _ Out Site)BodyLoop Wb)as LogBound.
assert(Replay:YjA start en).
{ refine(Yg2P input ctxt s0 k out s bo arr idx w rows(w2n n)pl rows n(BuilderKeyBuffer keybuf)D Out Site LogBound Order Rlow _ Nlim U P b en 0 BodyLoop(conj Wb Group)Rw _ Nw(N.le_0_l _)Loop(Yu3 start mid b eq_refl NewReplay)).
- now rewrite<-Eq.
- unfold b;apply YaS. }
assert(KeyLower:w2n(w_bs w)+80<=w2n(YE(w_bs w))).
{ destruct(Y2G en bo arr idx w(proj1 We) (YIt input ctxt s0 k s _ en D(reached_trans _ _ _ _ _ _ Out Site)MergeSite))as(_&K&_);exact K. }
pose proof(Yg2B input ctxt s0 k s en fin w pl rows n bo arr idx keybuf cell pins nib directory floor D(reached_trans _ _ _ _ _ _ Out Site)MergeSite(proj1 We)MergeKey ArrB Align Fit Front Before Nib ltac:(lia)Offsets U P Merge(proj1(proj2(proj1 Complete)))Pin(proj2 Complete)ltac:(lia)ltac:(lia)ltac:(lia)Replay)as After.
eapply(Yu3 start x);[reflexivity|].
exact(Yu3 start fin x(Ykz _ _ _ _ Done)After).
Qed.
End QbQR.
Module QbQS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QN QT QJ Qaf Qaq SiteTracker QaQ Qdc Qab QiZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation decode:=(Yh guestFn_decode_transaction).
Import QaoA QaoD QcK QaoB QaoE QaoL Qbt.
Local Abbreviation fresh:=(Yh guestFn_state_fresh_tx).
Local Abbreviation ancestor:=(Yh guestFn_track_ancestor_access).
Import QU QaW Qd7 Qp1 Qab.
Import extra.
Import finite_map.
Example withdrawal_unique_call:Ye1(Qd7.invokes_name(strlit "process_withdrawals"))QG.entry_call=[Yh8].
Proof. vm_compute;reflexivity. Qed.
Theorem Yg2T {F}(start caller:state 64 F)site args body ls rt pl:code start=Yi ->reached QG.entry_call start site caller ->YJ site(strlit "process_withdrawals")args ->entry_call caller(strlit "process_withdrawals")args body ls rt ->Ya caller(strlit "pl")pl ->site=Yh8/\args=[Var Local(strlit "pl")] /\body=Yh guestFn_process_withdrawals/\ Ya(set_locals ls(dec_clock caller))(strlit "pl")pl.
Proof.
intros C At Here Enter Pl.
assert(Hit:Qd7.invokes_name(strlit "process_withdrawals")site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as(-> & ->);reflexivity. }
pose proof(Yc7 _ _ _ _ _ C At Hit)as In;rewrite withdrawal_unique_call in In;destruct In as[<-|[]].
change(strlit "process_withdrawals"=strlit "process_withdrawals" /\[Var Local(strlit "pl")]=args)in Here.
destruct Here as(_& <-). destruct Enter as(vs&Args&Found&Tick).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Pl;rewrite Pl in Args;injection Args as<-.
rewrite(YN _ _ C _ _ At)in Found.
assert(Fn:FLOOKUP Yi(strlit "process_withdrawals")=Some([(strlit "pl",One)],(Yh guestFn_process_withdrawals,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Fn Found)as(m&E&Arg& ->);injection E as<-.
exact(conj eq_refl(conj eq_refl(conj eq_refl Arg))).
Qed.
End QbQS.
Module QsO.
Import QcK QdO Ql7 Qqh Qe7 QaQ.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QN QT QJ QQ QG Qai Qaw Qp1 QY Qah Qab.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QRu QfU QED.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import Qv0 QXU QT4 QbQR QaoK Qgy.
Import QbQS Qot QdG Qb8 Qaq SiteTracker.
Definition YZi f:=Y8g f&&negb(bool_decide(f=strlit "process_withdrawals")).
Theorem Yg2U input ctxt s0 k b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start YaM b -> (forall s ws,lreach YaM b Yh8 s ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->YjA start s ->YeYg s ws) ->YlE YaM b(YjA start)YZi ->YlE YaM b(YjA start)Y8g.
Proof.
intros D start U P Outer Supply Other site caller f args body ls rt Here Calls Mark Enter z v Body Own.
destruct(classical_dec(f=strlit "process_withdrawals"))as[->|Diff].
2:{ refine(Other site caller f args body ls rt Here Calls _ Enter z v Body Own);unfold YZi;rewrite Mark;destruct(bool_decide(f=strlit "process_withdrawals"))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Outer(Y8 _ _ _ _ Here))as At.
assert(Is:site=Yh8).
{ assert(Hit:Qd7.invokes_name(strlit "process_withdrawals")site=true)by(destruct site;cbn[YJ]in Calls;try contradiction;destruct Calls as(-> & ->);reflexivity).
pose proof(QaW.Yc7 _ _ _ _ _(proj1 M)At Hit)as In;rewrite withdrawal_unique_call in In;destruct In as[<-|[]];reflexivity. }
subst site;pose proof(Yu3 start(Yj caller)caller eq_refl Own)as Pre.
pose proof Pre as((upper&cell&lo&hi&base&row&Old&Layout) &_).
pose proof Layout as(_&_&_&_&_&Ws&_).
destruct(Supply caller cell Here Ws Pre)as(bo&arr&idx&pl&rows&n&bs&Journal& (Pl&Fields) &Index&hp&directory&parts&records&zones&keybuf&floor&Dir&Views&Address&Floor&Buf&KeyEnd&Block&Cell&Buffer&KeyReg).
destruct(Yg2T start caller Yh8 args body ls rt pl(proj1 M)At Calls Enter Pl)as(_&Args& -> &Arg).
destruct(YS9 YeYf Yh8 start caller 0 withdrawal_after_block_record M(Yaa _ _ _ D)U P At(N.le_0_l _))as(b0&out&_&Out&_&CallSite).
set(en:=set_locals ls(dec_clock caller)).
pose proof(Ybz _ _ _ _ _ _ _ _ _ CallSite Calls Enter)as Visit.
assert(Input:QfU.withdrawal_inputs en pl rows n bs)by(split;[exact Arg|exact Fields]).
assert(Same:Yj en=Yj caller)by(reflexivity).
pose proof(YuX caller en hp directory parts records zones Same Dir)as E.
assert(Older:older_words caller en hp)by(unfold older_words;intros a _ _;reflexivity).
assert(Header:88<=w2n bs/\w2n bs+80<=w2n hp).
{ pose proof Fields as(_&PlBase&PlEnd&_).
pose proof(proj1 Block)as(base1&len&R&Lo&Hi).
pose proof(proj1(proj2(proj2(proj2 Dir)))base1 len R)as(_&_&Top).
lia. }
pose proof(YeAX caller en hp hp bs(N.le_refl _)eq_refl eq_refl Older Header eq_refl pl rows n bo arr parts records zones(proj1 Dir)Index Views)as V.
pose proof(YeAW caller en hp hp bs(N.le_refl _)eq_refl eq_refl Older Header eq_refl pl rows n bo arr(proj1 Dir) (proj1 E)eq_refl eq_refl Index)as I.
apply(Yu3 start z(Yj z)eq_refl).
exact(Yg2S input ctxt s0 k out en z bo arr idx pl rows n bs v cell hp directory parts records zones keybuf floor D Out Visit Journal Input U P Body Ws I E V Address Floor Buf KeyEnd Block Cell Buffer KeyReg(Yu3 start caller en Same Pre)).
Qed.
End QsO.
Module QbQT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QN QT QJ Qaf SiteTracker Qab Qb8 Qp1 QdK Qd5 Qe8 Qe0 QeS Qbj Qak.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation withdraw_name:= (strlit "process_withdrawals").
Local Abbreviation YcS9:= (strlit "process_unchecked_system_transaction").
Local Abbreviation sysbody:= (Yh guestFn_process_unchecked_system_transaction).
Lemma Yg2V {F}(s caller:state 64 F)a q:allcalls withdraw_name a=[] ->lreach(Seq a q)s Yh8 caller ->exists mid,evaluate(a,s)=(None,mid) /\lreach q mid Yh8 caller.
Proof.
intros No R;destruct(lreach_seq _ _ _ _ _ R)as[(Bad&_)|[Left|Done]];[discriminate Bad| |exact Done].
pose proof(Ygi withdraw_name a s Yh8 caller[Var Local(strlit "pl")]Left(conj eq_refl eq_refl))as I;rewrite No in I;contradiction.
Qed.
Definition Yg2W {F} root(start s t:state 64 F):=exists en z v,reached root start sysbody en/\Yj en=Yj s/\ evaluate(sysbody,en)=(Some(panSem.Return v),z) /\Yj t=Yj z.
Lemma Yg2X {F} root(start s caller:state 64 F)args tail:let site:=Seq(panLang.Call(Some(None,None))YcS9 args)tail in code start=Yi ->reached root start site s ->lreach site s Yh8 caller ->exists t,evaluate(panLang.Call(Some(None,None))YcS9 args,s)=(None,t) /\Yg2W root start s t/\ locals t=locals s/\reached root start tail t/\lreach tail t Yh8 caller.
Proof.
intros site C At Path.
destruct(Yg2V s caller(panLang.Call(Some(None,None))YcS9 args)tail eq_refl Path)as(t&Run&Rest).
destruct(Ydh s t None YcS9 args Run)as(body&ls&rt&v&z&Enter&Eval&Exit&Loc).
assert(Fn:FLOOKUP Yi YcS9=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yal _ _ _ _ _ _ _ _ _(YN _ _ C _ _ At)Fn Found)as ->.
exists t;split;[exact Run|split].
- exists(set_locals ls(dec_clock s)),z,v;split;[|exact(conj eq_refl(conj Eval Exit))].
eapply reached_child;[eapply reached_child;[exact At|apply seq_left_run]|apply called_run with(rt:=rt);exact Enter].
- split;[exact Loc|split;[eapply reached_child;[exact At|apply seq_right_run;exact Run]|exact Rest]].
Qed.
End QbQT.
Module QbQU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QN QT QJ Qaf SiteTracker QQ Qab Qb8 Qp1 QdK Qd5 Qe8 Qe0 Qaj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation withdraw_name:= (strlit "process_withdrawals").
Local Abbreviation YcS9:= (strlit "process_unchecked_system_transaction").
Local Abbreviation sysbody:= (Yh guestFn_process_unchecked_system_transaction).
Import Qc0 Qdb QbQT.
Theorem Yg2Y {F}(start b caller:state 64 F):mapped start ->reached QG.entry_call start YaM b ->lreach YaM b Yh8 caller ->exists a h v,evaluate(YjF,b)=(None,a) /\Yg2W QG.entry_call start b a/\locals a=locals b/\ reached QG.entry_call start Yof a/\ reached QG.entry_call start Yja h/\ memory h=memory a/\globals h=globals a/\memaddrs h=memaddrs a/\be h=be a/\ FLOOKUP(locals h)(strlit "pl")=FLOOKUP(locals a)(strlit "pl") /\ evaluate(Ygk,h)=(None,v) /\Yg2W QG.entry_call start h v/\locals v=locals h/\ reached QG.entry_call start Yhd v/\lreach Yhd v Yh8 caller.
Proof.
intros M Outer Path.
destruct(Yg2X QG.entry_call start b caller Yk2 Yof(proj1 M)Outer Path)as(a&Beacon&First&L&At&Rest).
destruct history_prefix_shape as(Shape&_&Pure);rewrite Shape in Rest.
destruct(lreach_first _ _ _ _ Rest)as[(Bad&_)|(q&m&Edge&R)];[discriminate Bad|].
inversion Edge;subst.
lazymatch type of R with lreach _ ?st _ _=>set(u:=st)in*end.
destruct(Yg2V u caller YCB Yja eq_refl R)as(h&Hash&Later).
assert(Cs:code u=Yi)by exact(YN _ _(proj1 M)_ _ At).
destruct(evaluate_invariants _ _ _ _ Hash)as(D&_&Byte&_).
pose proof(YgH _(@Yh3 F)_ Pure u h None Cs Hash)as MG.
assert(HAt:reached QG.entry_call start Yja h).
{ eapply reached_child;[eapply reached_child;[exact At|rewrite Shape;apply Ys6;exact Edge]|apply seq_right_run;exact Hash]. }
destruct(Yg2X QG.entry_call start h caller YcuA Yhd(proj1 M)HAt Later)as(v&History&Second&Lv&Last&Visit).
exists a,h,v;split;[exact Beacon|];refine(conj First(conj L(conj At(conj HAt(conj(f_equal fst MG)(conj(f_equal snd MG)(conj D(conj Byte(conj _(conj History(conj Second(conj Lv(conj Last Visit))))))))))))).
rewrite(YeO(strlit "pl")(YCB,u)eq_refl _ _ Hash(or_introl eq_refl));unfold u;cbn[set_var set_locals locals];try reflexivity;try now rewrite FLOOKUP_UPDATE.
Qed.
End QbQU.
Module QbQV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import Qcb QT4 Qp1 QlG QbY Qak Qc0 QU Qac QQ QG QN QT QJ Qai QeV QeP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QtR Qe0 QeS SiteTracker.
Local Abbreviation withdraw_name:= (strlit "process_withdrawals").
Local Abbreviation operand:= ([Var Local(strlit "pl")]).
Lemma Yg2Z {F}(s caller:state 64 F)a q:allcalls withdraw_name a=[] ->lreach(Seq a q)s Yh8 caller ->exists mid,evaluate(a,s)=(None,mid) /\lreach q mid Yh8 caller.
Proof.
intros No R;destruct(lreach_seq _ _ _ _ _ R)as[(Bad&_)|[Left|Done]];[discriminate Bad| |exact Done].
pose proof(Ygi withdraw_name a s Yh8 caller operand Left(conj eq_refl eq_refl))as I;rewrite No in I;contradiction.
Qed.
Lemma Yg2a {F}(s caller:state 64 F)bo arr pl rows n bs cell:mapped s ->lreach Yfs s Yh8 caller ->Ya s(strlit "pl")pl ->YbR s bo arr pl rows n bs cell ->YeYg caller cell.
Proof.
intros M R Pl State;set(wsite:=Seq Yh8(Seq panLang.Skip request_site)).
destruct(Yg2Z s caller YDJ(Seq panLang.Skip wsite)eq_refl R)as(u&Run&Rest).
destruct(Yg2Z u caller panLang.Skip wsite eq_refl Rest)as(v&Sk&Last);rewrite evaluate_eqn in Sk;injection Sk as<-.
destruct(lreach_seq _ _ _ _ _ Last)as[(Bad&_)|[Left|(post&Do&Right)]];[discriminate Bad| |].
- destruct(lreach_first _ _ _ _ Left)as[(_& <-)|(q&m&Edge&_)];[|inversion Edge].
apply(YeYh caller bo arr pl rows n bs cell).
+exact(eq_trans(YeO(strlit "pl")(YDJ,s)eq_refl _ _ Run(or_introl eq_refl))Pl).
+exact(YeYi s caller bo arr pl rows n bs cell M Run State).
- pose proof(Ygi withdraw_name _ _ _ _ operand Right(conj eq_refl eq_refl))as Bad.
change(List.In(operand:list(exp 64)) [])in Bad;contradiction.
Qed.
Theorem Yg2b {F}(start entry caller:state 64 F)bo arr pl rows n bs cell:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 -> (forall en last v,reached QG.entry_call start Yae en ->evaluate(Yae,en)=(Some(panSem.Return v),last) ->YbR en bo arr pl rows n bs cell ->YbR last bo arr pl rows n bs cell) ->reached QG.entry_call start(Seq Yeb Yfs)entry ->lreach(Seq Yeb Yfs)entry Yh8 caller ->Ya entry(strlit "pl")pl ->YbR entry bo arr pl rows n bs cell ->YeYg caller cell.
Proof.
intros M Base U P Tx Path R Pl Catalog.
destruct(Yg2Z entry caller Yeb Yfs eq_refl R)as(fin&Run&Tail).
assert(Loop:reached QG.entry_call start Yeb entry)by(eapply reached_child;[exact Path|apply seq_left_run]).
assert(End:reached QG.entry_call start Yfs fin)by(eapply reached_child;[exact Path|apply seq_right_run;exact Run]).
apply(Yg2a fin caller bo arr pl rows n bs cell(path_mapped _ _ _ _ M End)Tail).
- exact(eq_trans(YeO(strlit "pl")(Yeb,entry)eq_refl _ _ Run(or_introl eq_refl))Pl).
- refine(YeAk start entry fin 0 bo arr pl rows n bs cell M Base U P _ Loop Run(N.le_0_l _)Catalog).
intros x z val Site Do _;exact(Tx x z val Site Do).
Qed.
End QbQV.
Module QbQW.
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
Import Qcb Qqh QT4 QtR Qp1 QlG QbY Qak Qc0 QU Qac QQ QG QN QT QJ Qai QeV QeP QdO Qab QdK Qe8 Qd5 Qc4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QbQV QAV Qe0 SiteTracker.
Theorem Yg2c {F}(start s caller:state 64 F)bo arr pl rows n bs cell:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 -> (forall en last v,reached QG.entry_call start Yae en ->evaluate(Yae,en)=(Some(panSem.Return v),last) ->YbR en bo arr pl rows n bs cell ->YbR last bo arr pl rows n bs cell) ->reached QG.entry_call start Yhd s ->lreach Yhd s Yh8 caller ->Ya s(strlit "pl")pl ->YbR s bo arr pl rows n bs cell ->YeYg caller cell.
Proof.
intros M B U P Tx At R Payload Catalog.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Yg2Z s caller panLang.Skip _ eq_refl R)as(u&SkipRun&Ru).
rewrite evaluate_eqn in SkipRun;injection SkipRun as<-.
assert(Root1:reached QG.entry_call start(Seq Qc4.fresh_tx_call(Seq YpM YtN))s)by(eapply reached_child;[exact At|apply seq_right_run;reflexivity]).
destruct(Yg2Z s caller Qc4.fresh_tx_call(Seq YpM YtN)eq_refl Ru)as(v&Fresh&Rv).
assert(Root2:reached QG.entry_call start(Seq YpM YtN)v)by(eapply reached_child;[exact Root1|apply seq_right_run;exact Fresh]).
assert(FreshAt:reached QG.entry_call start Qc4.fresh_tx_call s)by(eapply reached_child;[exact Root1|apply seq_left_run]).
pose proof(YeAl start s v 0 bo arr pl rows n bs cell M B U P(N.le_0_l _)FreshAt Fresh Catalog)as PostFresh.
destruct(Yg2Z v caller YpM YtN eq_refl Rv)as(t&Anc&Rt).
assert(Root:reached QG.entry_call start YtN t)by(eapply reached_child;[exact Root2|apply seq_right_run;exact Anc]).
pose proof(path_mapped _ _ _ _ M Root)as Mt.
pose proof(YeYj v t bo arr pl rows n bs cell(path_mapped _ _ _ _ M Root2)Anc PostFresh)as Ct.
assert(Plt:Ya t(strlit "pl")pl).
{ unfold Ya in*.
pose proof(YeO(strlit "pl")(YpM,v)eq_refl _ _ Anc(or_introl eq_refl))as K1.
pose proof(YeO(strlit "pl")(Qc4.fresh_tx_call,s)eq_refl _ _ Fresh(or_introl eq_refl))as K2.
exact(eq_trans K1(eq_trans K2 Payload)). }
destruct(lreach_first _ _ _ _ Rt)as[(Bad&_)|(q&m&E&Next)];[discriminate Bad|].
change YtN with(Dec(strlit "ptxs")One(panLang.Load One(Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 32)])) (Dec(strlit "i")One(panLang.Const(n2w 0))(Seq Yeb Yfs)))in E.
inversion E;subst.
destruct(lreach_first _ _ _ _ Next)as[(Bad&_)|(q&m&E2&Next2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of Next2 with lreach _ ?st _ _=>set(entry:=st)in*end.
assert(LoopAt:reached QG.entry_call start(Seq Yeb Yfs)entry)by(eapply reached_child;[eapply reached_child;[exact Root|apply Ys6;exact E]|apply Ys6;exact E2]).
assert(Loop:reached QG.entry_call start Yeb entry)by(eapply reached_child;[exact LoopAt|apply seq_left_run]).
assert(PlEntry:Ya entry(strlit "pl")pl)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Plt).
pose proof(Yx6 t entry bo arr pl rows n bs cell Mt eq_refl Ct)as State.
exact(Yg2b start entry caller bo arr pl rows n bs cell M B U P Tx LoopAt Next2 PlEntry State).
Qed.
End QbQW.
Module QbQX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q4i Qcb QG Qb8 QaiF Qcd QQ Qah QJ QN QT Qac Qab QY QU Qai Qan Qaz QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QkP QaoY.
Theorem Yg2d input ctxt s0 k b sys:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b ->reached YaM b(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->exists bo arr pl rows n bs cell,FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) /\Ya b(strlit "pl")pl/\ w2n YG<=w2n cell/\w2n cell+8<=w2n bs/\YbR b bo arr pl rows n bs cell.
Proof.
intros D start At Body U P;pose proof(reached_trans _ _ _ _ _ _ At Body)as Sys.
destruct(YeFT input ctxt s0 k sys 0 D Sys(N.le_0_l _)U P)as(b' &first&bo&arr&pl&rows&n&bs&At' &FirstBody&Same&Which&J&W&Index&hp&directory&parts&keybuf&Dir&Floor&Range&Key&Views&Block&Buffer&KeyReg&Cell).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YeT start b b'(proj1 M)At At')as<-.
destruct(YdtH input ctxt s0 k sys 0 D Sys(N.le_0_l _)U P)as(b0&top&ws&lo&hi&base0&r&Site&_&H&Layout&O).
pose proof(YeT start b b0(proj1 M)At Site)as<-.
pose proof Layout as(_&_&Front&Early&_&Ws&_&Base&_).
destruct W as(Pl&B&Lo&PlEnd&Rlo&Rend&Row&Count).
rewrite B in Base;injection Base as<-.
pose proof O as(Before&_).
pose proof(reached_trans _ _ _ _ _ _ At FirstBody)as First.
assert(Bfirst:FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yj first))(strlit "bs")=Some(ValWord bs));rewrite Same;exact B).
destruct(Ym5 input ctxt s0 k first _ first D First(reached_root _ _))as(owner&Owner&Sk).
rewrite Bfirst in Owner;injection Owner as<-.
assert(KeyEnd:w2n(YE bs)+64<=w2n arr+128).
{ pose proof J as(h0&key&log&_&tab&_&K&_&_&_&LoLog&JEnd&OEnd&_).
rewrite Sk in K;injection K as<-;lia. }
exists bo,arr,pl,rows,n,bs,ws;split;[exact Ws|split;[exact Pl|split;[lia|split;[exact Before|]]]].
apply(Yx6 first b bo arr pl rows n bs ws(path_mapped _ _ _ _ M First)(eq_sym Same)).
split.
- split;[exact Bfirst|split;[exact Lo|split;[exact PlEnd|split;[exact Rlo|split;[exact Rend|]]]]].
change(Yl(Yj first)pl 48=Word rows/\Yl(Yj first)pl 56=Word n).
rewrite Same;exact(conj Row Count).
- split;[exists(n2w 0);exact J|split;[exact Index|]].
exists hp,directory,parts,(fun _=>False),(fun _ _ _ _=>False),keybuf,(w2n arr+128).
split;[exact Dir|split;[exact Views|split;[exact Floor|split;[lia|split;[exact Key|]]]]].
exact(conj KeyEnd(conj Block(conj(Cell ws ltac:(lia)Before)(conj Buffer KeyReg)))).
Qed.
End QbQX.
Module QbQY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qcb QG Qd5 Qb8 QdK Qag QQ Qah QJ QN QT Qac Qab QU Qaw Qai.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QT4 QbQT QbQU QbQW QbQX SiteTracker Qp1 Qe8 QdK Qag Qo3 QbY.
Import Qak Qav Qae.
Theorem Yg2e input ctxt s0 k b caller:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b ->lreach YaM b Yh8 caller ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 -> (forall bo arr pl rows n bs cell t,evaluate(YjF,b)=(None,t) ->Yg2W YaM b b t ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->YbR b bo arr pl rows n bs cell ->YbR t bo arr pl rows n bs cell) -> (forall bo arr pl rows n bs cell s t,reached QG.entry_call start Yja s ->evaluate(Ygk,s)=(None,t) ->Yg2W QG.entry_call start s t ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->YbR s bo arr pl rows n bs cell ->YbR t bo arr pl rows n bs cell) -> (forall bo arr pl rows n bs cell s t rv,reached QG.entry_call start Yae s ->evaluate(Yae,s)=(Some(panSem.Return rv),t) ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->YbR s bo arr pl rows n bs cell ->YbR t bo arr pl rows n bs cell) ->forall cell,FLOOKUP(globals caller)(strlit "ws")=Some(ValWord cell) ->YeYg caller cell.
Proof.
intros D start Outer Path U P Beacon History Tx cell Ws.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Outer)as Mb.
destruct(Yg2Y start b caller M Outer Path)as(a&h&v&RunBeacon& (first&end1&rv&First&Frame1&Run1&Exit1) &L1&At&HAt&Mem&Gl&Dom&Byte&Pl0&RunHistory& (second&end2&ret&Second&Frame2&Run2&Exit2) &L2&Last&Visit).
destruct(Yg2X YaM b b caller Yk2 Yof(proj1 Mb)(reached_root _ _)Path)as(a' &LocalRun&Returned&_).
change(evaluate(YjF,b)=(None,a'))in LocalRun.
rewrite RunBeacon in LocalRun;injection LocalRun as<-.
pose proof Returned as(f&z&r&LocalFirst&_).
destruct(Yg2d input ctxt s0 k b f D Outer LocalFirst U P)as(bo&arr&pl&rows&n&bs&ws&Wb&Pl&Front&Before&Cb).
assert(Stable:keeps_key(strlit "ws")YmX YaM=true)by(vm_compute;reflexivity).
rewrite(proj2(Yaf _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Mb)Stable(Y8 _ _ _ _ Path))),Wb in Ws;injection Ws as<-.
pose proof(Beacon bo arr pl rows n bs ws a RunBeacon Returned Wb Pl Before Cb)as Ca.
pose proof Ca as(_& (idx&Journal) &_&hp&directory&parts&records&zones&keybuf&floor&Dir&_).
destruct Journal as(h0&key&log&owner&tab&Ha&_&_&_&_&_&_&_&Out&_).
destruct Out as(_&_& (q&Alloc&Range) &_).
pose proof(proj1 Dir)as H;unfold Yn in H,Ha;rewrite H in Ha,Alloc;injection Alloc as<-.
assert(Ch:YbR h bo arr pl rows n bs ws).
{ apply(YeAi a h bo arr pl rows n bs ws hp hp(path_mapped _ _ _ _ M At)H ltac:(unfold Yn;now rewrite Gl) (conj(N.le_refl _)(proj2 Range))Dom Byte).
- intros x _ _;now rewrite Mem.
- intros;now rewrite Gl.
- exact Ca. }
pose proof(History bo arr pl rows n bs ws h v HAt RunHistory(ex_intro _ second(ex_intro _ end2(ex_intro _ ret(conj Second(conj Frame2(conj Run2 Exit2))))))Wb Pl Before Ch)as Cv.
apply(Yg2c start v caller bo arr pl rows n bs ws M(Yaa _ _ _ D)U P(fun s t rv X Y=>Tx bo arr pl rows n bs ws s t rv X Y Wb Pl Before)Last Visit).
- unfold Ya in*;now rewrite L2,Pl0,L1.
- exact Cv.
Qed.
End QbQY.
Module Qt8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb8 QaQ QJ SiteTracker QbY QG Qak QU QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qdc Qav Qaf Qe0 QT QaQ QaM QahO QdG Qp1 Qai QED Qe8 QdK QsO QbQY QbQX QT4 QbQT Qd5 Qag Qo3 Qgy Qot Qcb Qak.
Definition Yg2f {F}(start b:state 64 F):= (forall bo arr pl rows n bs cell t,evaluate(YjF,b)=(None,t) ->Yg2W YaM b b t ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->YbR b bo arr pl rows n bs cell ->YbR t bo arr pl rows n bs cell) /\ (forall bo arr pl rows n bs cell s t,reached QG.entry_call start Yja s ->evaluate(Ygk,s)=(None,t) ->Yg2W QG.entry_call start s t ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->YbR s bo arr pl rows n bs cell ->YbR t bo arr pl rows n bs cell) /\ (forall bo arr pl rows n bs cell s t rv,reached QG.entry_call start Yae s ->evaluate(Yae,s)=(Some(panSem.Return rv),t) ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->YbR s bo arr pl rows n bs cell ->YbR t bo arr pl rows n bs cell).
Definition Yg2g {F}(start:state 64 F):=forall b u,reached QG.entry_call start YaM b ->lreach YaM b Yh8 u ->exists cell,FLOOKUP(globals u)(strlit "ws")=Some(ValWord cell) /\YeYg u cell.
Theorem Yg2h input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start 0 ->YB QG.entry_call start 0 -> (forall b,reached QG.entry_call start YaM b ->Yg2f start b) ->Yg2g start.
Proof.
intros D start U P History b u Outer Path.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
pose proof(YN _ _ C _ _ Outer)as Cb.
destruct(Yg2X YaM b b u Yk2 Yof Cb(reached_root _ _)Path)as(a&LocalRun& (f&z&r&First&_) &_).
destruct(Yg2d input ctxt s0 k b f D Outer First U P)as(bo&arr&pl&rows&n&bs&ws&Wb&_).
assert(Wu:FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws)).
{ rewrite(proj2(Yaf _ _(proj1 decoder_keeps_ws)_ _ _ _ Cb(eq_refl:keeps_key(strlit "ws")YmX YaM=true)(Y8 _ _ _ _ Path)));exact Wb. }
destruct(History b Outer)as[Beacon[Hist Tx]];exists ws;split;[exact Wu|].
exact(Yg2e input ctxt s0 k b u D Outer Path U P Beacon Hist Tx ws Wu).
Qed.
Theorem Yg2i input ctxt s0 k b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start YaM b ->Yg2g start ->YlE YaM b(YjA start)YZi ->YlE YaM b(YjA start)Y8g.
Proof.
intros D start U P Outer Cats Other;apply(Yg2U input ctxt s0 k b D U P Outer);[|exact Other].
intros u ws Path Name _;destruct(Cats b u Outer Path)as(cell&Name' &Cat);rewrite Name in Name';now injection Name' as<-.
Qed.
End Qt8.
Module QbQZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qfh Qmy Qak Qaq QaV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qdx Qat QQR Qa2 Qb4j Qmx Qg0 QZL.
Import FrameIterationWork Qf4 Qvj Qgp Qea QJU Qfh Qmy.
Lemma Yg2j {F}(origin s:state 64 F)ev rec site f args cost:Ytk f=Some cost ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YJ site f args ->forall p ls rt r z,YTD origin s ev rec/\Yeu origin s ev rec ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yah r ->YTD origin z ev rec/\Yeu origin z ev rec.
Proof.
intros Price M Fr Gap Here p ls rt r z(Live&Watch)Entry Body Good.
split;[exact(YerQ origin site s ev rec f args cost Price M Fr Here p ls rt r z Live Entry Body Good)|].
intros a(Observe&Other);rewrite<-(Watch a(conj Observe Other)).
pose proof(proj1(proj1 Live))as Ev.
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
pose proof(YdzQ ev rec a Gap Observe)as Away.
pose proof Entry as(vs&Args&Look&_);set(en:=set_locals ls(dec_clock s))in*.
unfold Ytk in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f;pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)QJU.YHu Look)as ->.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
+destruct(YEV en ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp&Read).
destruct(YGT en z ev sp v Ev Read Body)as(_&_&Cells).
exact(Cells a(YWr ev a 16 Away Roof ltac:(lia))).
+exact(f_equal(fun d=>fst d a)(YR8 en z tag ex(proj1 M)Body)).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst;rewrite(proj1 M)in Look;exfalso;exact(Yn9 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Look en z ex(proj1 M)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
apply(proj2(Yxy en z ev v(proj1 M)Ev ltac:(lia)Body)).
unfold Yaxv in Away;lia.
Qed.
End QbQZ.
Module Q8y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap Qaa QZ QaG QeG QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QZ Qaa Qak QaV QaF Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qdx Qat QQR Qa2 Qb4j Qmx Qg0 Qb4r QZL QmE.
Import QJU.
Import QbQZ QmM Qgp Qvj Qb1 QZt QuV Qbv QAx FrameIterationWork Qbp.
Lemma Yg2k {F}(s:state 64 F)ev rec f args cost p ls rt r z:Ytk f=Some cost ->mapped s ->YH ev ->YF s ev ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yah r ->Yv8 s ev rec ->Yv8 z ev rec.
Proof.
intros Price M Fr Ev Entry Run Good Bank;pose proof Entry as(vs&Args&Look&_).
set(en:=set_locals ls(dec_clock s))in*;unfold Ytk in Price.
destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f;pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)QJU.YHu Look)as ->.
exact(YdzN en z ev rec r M Ev Fr Run Good Bank).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst;rewrite(proj1 M)in Look;exfalso;exact(Yn9 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Look en z ex(proj1 M)Run). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
assert(Fit:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
destruct(Yxy en z ev v(proj1 M)Ev ltac:(lia)Run)as(G&Words).
assert(Keep:forall i,i<=232 ->Yl z ev i=Yl s ev i)by(intros;unfold Yl;apply Words;left;rewrite Yq by lia;lia).
destruct Bank as(base&cap&top&B&C&T&Geo);exists base,cap,top;rewrite !Keep,G by lia;auto.
Qed.
Lemma Yg2l {F}(s t:state 64 F)ev rec(b:word 8):mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Ybw s ev 16<YvA(w2w b) ->eval s Yar=Some(ValWord(w2w b)) ->evaluate(Yz,s)=(None,t) ->YdX s t ev rec.
Proof.
intros M Fr Gap(St&Bank&Record)Short Fetch Run;apply(Y7D s t ev rec _ Fetch M Fr Gap);[|exact Run].
intros z r Step Flow;set(en:=Ya2 s(w2w b))in*.
set(P:=fun x:state 64 F=>(YTD s x ev rec/\Yeu s x ev rec) /\Yv8 x ev rec).
assert(Data:forall x y,Yx y=Yx x ->P x ->P y).
{ intros x y Eq((Live&Watch) &B);split;[split;[exact(Ye1r s x y ev rec Eq Live)|]|exact(Ydfe x y ev rec Eq B)].
intros a A;rewrite(f_equal fst Eq:memory y=memory x);exact(Watch a A). }
assert(Initial:P en)by(exact(conj(conj(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))(fun _ _=>eq_refl))Bank)).
assert(Body:P z).
{ refine(YerP ev rec P(fun x H=>proj1(proj1(proj1 H)))Data _ en z(w2w b)r Short eq_refl M Fr Initial Step Flow).
intros site x f args cost Price Mx Fx Here p ls rt o last(Live&B)Entry Call Good;split.
- exact(Yg2j s x ev rec site f args cost Price Mx Fx Gap Here p ls rt o last Live Entry Call Good).
- exact(Yg2k x ev rec f args cost p ls rt o last Price Mx Fx(proj1(proj1(proj1 Live)))Entry Call Good B). }
destruct Body as(((Live&_) &Watch) &B);split;[split;[exact Live|split;[exact B|]]|exact Watch].
destruct Record as(e&c&E&C&Fe&Low&G&Old).
unfold YF in E;rewrite(proj1 St)in E;injection E as<-;rewrite(proj1(proj2 St))in C;injection C as<-.
exists ev,rec;split;[exact(proj1 Live)|split;[exact(proj1(proj2 Live))|split;[exact Fr|split;[exact Low|split;[exact Gap|]]]]].
assert(W:forall i,i<64 ->i<>32 ->Yl z rec i=Yl s rec i).
{ intros i Bound Diff;apply Watch;split;[left;exists i;auto|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt ev);lia);lia]. }
unfold load_table;change(theWord(memory z(rec+n2w 48)%w))with(theWord(Yl z rec 48));change(theWord(memory z(rec+n2w 56)%w))with(theWord(Yl z rec 56));rewrite !W by lia;exact Old.
Qed.
End Q8y.
Module QDh.
Import Base.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QGp QQ QT.
Open Scope N_scope.
Import QaG Qaj Q8y Qf4 Qam FrameIterationWork QbS QeG QaF Qcm QmM Qgp Qb1 QaH Qao Qay Qap Qar.
Definition Yg2m {F}(s:state 64 F):=exists pc(b:word 8),eval s(Ybc(strlit "ev")0)=Some pc/\ eval(Ybp(YaZ s)pc)Yar=Some(ValWord(w2w b)) /\Ys1 s b.
Lemma Yg2n {F}(s t:state 64 F)ev rec j:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->evaluate(YR,s)=(None,t) ->source_work YA YR s=Some j -> ~YbS s t j ->YZ s ->Yg2m s ->YdX s t ev rec.
Proof.
intros M Fr Gap L Run Work NC _(pc&b&Pc&Fetch&child&Active&Short).
unfold YF in Active;rewrite(proj1(proj1 L))in Active;injection Active as<-.
destruct(Ym9 s t j(proj1 M)Run Work)as[Clean|(p&u&byte&h&P0&B0&Call&W&End&_)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
pose proof(Yg2l(Ybp(YaZ s)pc)u ev rec b M Fr Gap L Short Fetch Call)as Seen.
exact(YsT s u t ev rec(f_equal(@Yx _)End)Seen).
Qed.
Definition Ysv {F}(s t:state 64 F)j:=YfUD s t j/\ (YbS s t j \/ ~Yg2m s).
End QDh.
Module Ql8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q17 Qgk Q0u QcK Qap QG QT QJ QZ Qab QHK QyN Qaq QaH Qdg QcI.
Open Scope N_scope.
Definition Yg2o {F}(en:state 64 F)msg addr:=forall te count,Yl en msg 8=panSem.Word te ->Yl en te 152=panSem.Word count ->count<>n2w 0 ->forall entry,reached Ya4 en YcL entry ->forall site s f args b ls rt,reached YcL entry site s ->YJ site f args ->Ybq6 f=true ->f<>strlit "keccak256" ->QJ.entry_call s f args b ls rt ->YfJ b(set_locals ls(dec_clock s))addr.
End Ql8.
Module QbQa.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import QN QT QZ Qap QQ Qge Qa7 QaG.
Open Scope N_scope.
Import Qgp Qvj Qbe Qa2.
Import asm.
Import extra.
Import Qaeg Qarr QJ Qac.
Import QbDY QBV Qdx QbK ProtectedGlobal Qaq Qaj.
Import QHv Qfv Qer Qzo Qa2 QbDV Qab Qgz QaB QaA Qcf.
Lemma Yg2p {F} root(start origin s t:state 64 F)ev rec key q rv:let node:=DecCall key quad(strlit "stack_pop")[]q in mapped start ->YH ev ->w2n rec+104<=w2n ev ->reached root start node s ->Ykx origin s ev rec ->evaluate(node,s)=(Some(panSem.Return rv),t) ->exists x z,reached root start q x/\Ykx origin x ev rec/\spendable x ev=spendable s ev/\ evaluate(q,x)=(Some(panSem.Return rv),z) /\Yj t=Yj z.
Proof.
intros node M Fr Gap At Live E.
destruct(Yfw root start s t _ _ _ _ _ rv At E)as(vs&p&ls&rt&val&mid&last&A&Look&_&Run&Visit&Tail&End&_).
assert(Enter:QJ.entry_call s(strlit "stack_pop")[]p ls rt)by(exists vs;split;[exact A|split;[exact Look|exact(YaoZ _ _ _ _ _ _ _ _ E)]]).
assert(Here:YJ node(strlit "stack_pop")[])by exact(conj eq_refl eq_refl).
pose proof(YfMk root start origin ev rec node(strlit "stack_pop")[]M Fr Gap eq_refl Here s p ls rt _ mid At Live Enter Run I)as B.
pose proof(YfKK root start ev rec(spendable s ev)M Fr node(strlit "stack_pop")[]eq_refl Here s p ls rt _ mid At(conj(proj1(proj1(proj1 Live)))eq_refl)Enter Run I)as(_&Bal).
exists(set_var key val(set_locals(locals s)mid)),last;split;[exact Visit|split;[exact(YFs origin mid _ ev rec eq_refl B)|split;[exact Bal|exact(conj Tail End)]]].
Qed.
Definition Yg2q f:=Ydz(map strlit["stack_pop";"pc_add"])f.
Import QbDk.
Lemma Yg2r wide:Yjk(YfMw wide)Yg2q(YfMz wide)=true.
Proof. destruct wide;vm_compute;reflexivity. Qed.
Import QTM.
Lemma Yg2s {F} wide(origin s x t:state 64 F)ev rec cur gas rv:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YF s ev ->Yl s ev 32=Word cur ->Yl s ev 64=Word gas ->YfMc wide s cur gas ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->reached(YfMv wide)s(YfMz wide)x ->Ykx origin x ev rec ->evaluate((YfMz wide),x)=(Some(panSem.Return rv),t) ->spendable t ev=spendable x ev.
Proof.
intros M Fr Gap Ev Len Gas Bound Align Roof At Live E.
set(P:=fun y:state 64 F=>Ykx origin y ev rec/\spendable y ev=spendable x ev).
assert(T:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v D _ _(B&A);split;[exact(YFs origin u v ev rec D B)|].
unfold spendable,Qa2.Ybw,Yl;rewrite(f_equal fst D:memory v=memory u);exact A. }
assert(Helpers:forall site f args,Yg2q f=true ->YJ site f args ->YcR(YfMv wide)s P site f args).
{ intros site f args H Here u p ls rt r z Hit(B&Bal)Enter Run Good.
assert(S:YfMi f=true)by(apply Ync in H;destruct H as[<-|[<-|[]]];reflexivity).
assert(N:YAS f=true)by(apply Ync in H;destruct H as[<-|[<-|[]]];reflexivity).
split;[exact(YfMk(YfMv wide)s origin ev rec site f args M Fr Gap S Here u p ls rt r z Hit B Enter Run Good)|].
exact(proj2(YfKK(YfMv wide)s ev rec(spendable x ev)M Fr site f args N Here u p ls rt r z Hit(conj(proj1(proj1(proj1 B)))Bal)Enter Run Good)). }
assert(W:forall q,(YfMw wide)q=true ->Yez(YfMv wide)s P q).
{ intros q Mark u r v Hit(B&Bal)Step Good.
destruct(YfN3 wide origin s ev rec cur gas M Fr Gap Ev Len Gas Bound Align Roof q Mark u r v Hit B Step Good)as(K&G).
exact(conj K(eq_trans G Bal)). }
exact(proj2(YCA(YfMv wide)s P T Yg2q Helpers M(YfMw wide)W(YfMz wide) (Yg2r wide)x _ t At(conj Live eq_refl)E I)).
Qed.
Import Qb1s.
Local Opaque evaluate Yi guestAst.
Lemma Yg2t {F}(s:state 64 F) (base:word 64)args p ls rt:mapped s ->QJ.entry_call s(strlit "charge_with_memory")(panLang.Const base::args)p ls rt ->FLOOKUP ls(strlit "base")=Some(ValWord base).
Proof.
intros M Enter.
apply(Yegx s(strlit "charge_with_memory")(panLang.Const base)args(strlit "base")base[(strlit "start",quad);(strlit "size",quad)]One(Yh guestFn_charge_with_memory)One p ls rt(proj1 M)eq_refl eq_refl ltac:(vm_compute;reflexivity)Enter).
Qed.
Theorem Yg2u {F} wide(s t:state 64 F)ev rec cur gas rv:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Ykx s s ev rec ->Yl s ev 32=Word cur ->Yl s ev 64=Word gas ->YfMc wide s cur gas ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->evaluate((YfMv wide),s)=(Some(panSem.Return rv),t) ->spendable t ev+3<=spendable s ev.
Proof.
intros M Fr Gap Live Len Gas Fund Align Roof E.
pose proof E as FirstRun;rewrite YfN2 in FirstRun.
pose proof(proj1(proj1(proj1(proj1 Live))))as Ev.
destruct(Yg2p(YfMv wide)s s s t ev rec(strlit "start")(YfN1 wide)rv M Fr Gap ltac:(rewrite<-YfN2;apply reached_root)Live FirstRun)as(x&z&At1&L1&Bal1&End1&Z1).
destruct(Yg2p(YfMv wide)s s x z ev rec(strlit "value")(YfN0 wide)rv M Fr Gap At1 L1 End1)as(y&u&At2&L2&Bal2&End2&Z2).
unfold YfN0 in End2,At2.
destruct(YaG(YfMy wide) (YfMz wide)y u rv eq_refl End2)as(after&Charge&End).
assert(Visit:reached(YfMv wide)s(YfMz wide)after)by(eapply reached_child;[exact At2|apply seq_right_run;exact Charge]).
unfold YfMy in Charge.
destruct(YbP _ _ _ _ _ Charge I)as(vs&pc&ls&rt&val&mid&A&Look&Exec&_& ->).
lazymatch type of Charge with evaluate(panLang.Call _ _ ?args,_) =_=>set(argv:=args)in*end.
assert(Enter:QJ.entry_call y(strlit "charge_with_memory")argv pc ls rt)by(exists vs;split;[exact A|split;[exact Look|eapply Yerq;exact Charge]]).
pose proof(path_mapped _ _ _ _ M At2)as My.
pose proof(YfMh s y mid ev rec argv pc ls rt _ My Fr Gap L2 Enter Exec I)as B3.
pose proof(Yg2s wide s s _ u ev rec cur gas rv M Fr Gap Ev Len Gas Fund Align Roof Visit(YFs s mid _ ev rec eq_refl B3)End)as Bal3.
destruct(YfLY y argv pc ls rt My Enter)as(-> &base&a&b&c&d&h&i&j&k&Base&Start&Size).
assert(Three:FLOOKUP ls(strlit "base")=Some(ValWord(n2w 3)))by(eapply Yg2t;[exact My|exact Enter]).
rewrite Three in Base;injection Base as<-.
destruct L2 as(B&Buf&Arena).
pose proof(proj1(YfLT(set_locals ls(dec_clock y))mid val ev rec(n2w 3)a b c d h i j k My Fr Buf(proj1(proj1 B))Arena Three Start Size Exec))as Pay.
change(spendable mid ev+3<=spendable y ev)in Pay.
change(spendable u ev=spendable mid ev)in Bal3.
change(spendable(Yj t)ev+3<=spendable s ev);rewrite Z1,Z2;change(spendable u ev+3<=spendable s ev);lia.
Qed.
End QbQa.
Module QbQb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QZ QeG QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QZ QaF.
Local Opaque Yi guestAst evaluate dispatcher.
Import QbS Qa7 QEx Qvj QwK Qkz Qa2 Qbu QPT Qgp Qj5 Qbp QaP Qa3.
Import SourceSemantics.
Import QR7 QfQ Qvx Qge Qxi QbQa QHv QHV QTM.
Theorem Yg2v {F} wide(s t:state 64 F)(b:word 8)price ev rec cur gas:w2n b=YfN5 wide ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Ykx s s ev rec ->Yl s ev 32=Word cur ->Yl s ev 64=Word gas ->YfMc wide s cur gas ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->Ytx s t(opcode_returned b price) ->spendable t ev+3<=spendable s ev.
Proof.
intros Byte M Fr Gap Live Len Gas Cap Al Limit(pc&z&rv&Pc&Fetch&Grade&Body&End).
set(en:=Ya2(Ybp(YaZ s)pc)(w2w b))in Body.
assert(Route:exists cost,Ygr(w2w b:word 64)dispatcher=Some(cost,Some(Ykv(YfN6 wide)))).
{ change(w2w b:word 64)with(n2w(w2n b):word 64);rewrite Byte;apply YfN7. }
destruct Route as(cost&R);destruct(Yl2 _ _ _ R en eq_refl)as(_&Eq&_);rewrite Eq in Body.
pose proof(YfN8 wide)as Fn.
destruct(YaSz _ _ en z rv(proj1 M) (Yx4 _ _ Fn)Body)as(v&last&E&Mem&G).
pose proof(Yg2u wide(set_locals FEMPTY(dec_clock en))last ev rec cur gas v M Fr Gap Live Len Gas Cap Al Limit E)as Debit.
change(spendable(Yj t)ev+3<=spendable s ev);rewrite End;change(spendable z ev+3<=spendable s ev).
unfold spendable,Qa2.Ybw,Yl;rewrite Mem;exact Debit.
Qed.
Theorem Yg2w {F} wide(s t:state 64 F)(b:word 8)price ev rec cur gas:w2n b=YfN5 wide ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Ykx s s ev rec ->Yl s ev 32=Word cur ->Yl s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->Ytx s t(opcode_returned b price) ->spendable t ev+3<=spendable s ev.
Proof. intros;eapply(Yg2v wide s t b price ev rec cur gas);eauto;now left. Qed.
End QbQb.
Module QbQc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QbQ Qay Qao.
Local Opaque Yi guestAst evaluate dispatcher.
Import QbP Qcm QbS Qa7 QEx Qvj QwK Qkz Qa2 Qbu QPT Qgp Qj5 Qcc Qbp QG Qaw QaP Qah Qa3.
Import SourceSemantics.
Import Qkz Qa3 QkN Qcc QeG QBl Qgm QWw Qiu Qb6 Qcy QbEa QyA Q4q QlE QbP QuZ Q2q QbD QGp Qku QbQb QHV Qee.
Theorem Yg2x wide input ctxt s0 k s t e d n j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YPs start ->Yhl start ->reached QG.entry_call start Yce s ->mapped s ->Ym1 s ->clock s<>0 ->evaluate(YR,dec_clock s)=(None,t) ->Ytx(dec_clock s)t e ->source_work YA YR(dec_clock s)=Some j -> ~YbS(dec_clock s)t j ->YfU6 wide(dec_clock s) ->YBo d s=Some n ->exists depth,YcCk depth t n=true.
Proof.
intros D start Banks Sites At M On Tick Run Event Work NC Mem Input.
pose proof(proj1 Mem)as Fetch.
destruct(YfEg _ _(YfTM input ctxt s0 k D Banks Sites s At On Tick))as(ev&rec&tail&origin&stack&Live&Nest&Spill&_).
pose proof Live as((Es&Rs&_) &_).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct(Yfa start M0(Yaa _ _ _ D)(Yfb _(proj1 M0)Sites))as(U&P).
pose proof(Yme start s Yce 0 M0(Yaa _ _ _ D)U P eq_refl At(N.le_0_l _))as Arena.
destruct(YfU9 wide(dec_clock s)t ev rec j M Fr Gap Live Run Work NC Arena Mem)as(Next&Watch).
destruct Next as((Et&Rt&_) &_).
destruct(YEO(dec_clock s)t j Run Work)as[Finish|Ready];[contradiction|].
destruct Fetch as(addr&Pc0&B0).
set(byte:=(n2w(YfN5 wide):word 8)).
assert(ByteCast:(w2w byte:word 64)=n2w(YfN5 wide))by(destruct wide;reflexivity).
rewrite<-ByteCast in B0.
assert(Em:empty_word s)by exact(Ye8 input ctxt s0 k _ _ s(strlit "evm_empty")D At ltac:(cbn;auto)).
assert(Pay:Y5n(dec_clock s)t ev rec e=true).
{ destruct e as[q|b q|b q h].
- exfalso;apply NC;exact(YCC(dec_clock s)t j q(proj1 M)Run Work Event).
- pose proof Event as(pc&z&rv&Pc&Fetch&_).
assert(Byte:w2n b=w2n byte)by exact(YiD(dec_clock s)pc addr b byte Pc Pc0 Fetch B0).
assert(ByteEq:w2n b=YfN5 wide)by(destruct wide;exact Byte).
destruct(proj2 Mem ev Es)as(Buf0&Al&Checked).
destruct(YfU8 wide(dec_clock s)ev rec Fr(proj1 Live)Buf0 Al Checked)as(cur&gas&Len&Gas&Cap&Align&Roof).
pose proof(Yg2v wide(dec_clock s)t b q ev rec cur gas ByteEq M Fr Gap(conj(conj Live(fun _ _=>eq_refl))(conj Buf0 Arena))Len Gas Cap Align Roof Event)as Debit.
unfold Y5n;apply orb_true_iff;left;apply N.ltb_lt;lia.
- destruct(YfTO(dec_clock s)t(opcode_failed b q h)j ev rec M Em Fr Gap Et Rt Run Work Event NC)as[Keep|Burn].
+exfalso;destruct Event as(pc&z&ex&Pc&Fetch&_);destruct Keep as(p&u&P0&Raise).
rewrite Pc in P0;injection P0 as<-;pose proof(YfTR(Ybp(YaZ(dec_clock s))pc)_ b(proj1 M)Raise)as Revert.
pose proof(YiD(dec_clock s)pc addr b byte Pc Pc0 Fetch B0)as Byte;assert(w2n byte<>253)by(destruct wide;discriminate);lia.
+unfold Y5n;apply orb_true_iff;right;apply andb_true_iff;split;[apply N.leb_le;rewrite Burn;lia|reflexivity]. }
pose proof(YfTx(dec_clock s)t ev rec e(Ready ev rec Es Rs)Rt Event Pay)as Drop.
exact(YfTv(dec_clock s)t ev rec tail origin stack d n Nest(conj Es(conj Rs Spill))Et Rt Watch Drop Input).
Qed.
Theorem Yg2y wide input ctxt s0 k s t e d n j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YPs start ->Yhl start ->reached QG.entry_call start Yce s ->mapped s ->Ym1 s ->clock s<>0 ->evaluate(YR,dec_clock s)=(None,t) ->Ytx(dec_clock s)t e ->source_work YA YR(dec_clock s)=Some j -> ~YbS(dec_clock s)t j ->YfU5 wide(dec_clock s) ->YBo d s=Some n ->exists depth,YcCk depth t n=true.
Proof.
intros D start Banks Sites At M On Tick Run Event Work NC Mem.
exact(Yg2x wide input ctxt s0 k s t e d n j D Banks Sites At M On Tick Run Event Work NC(YfU7 wide(dec_clock s)Mem)).
Qed.
Theorem Yg2z wide input ctxt s0 k s t e d n j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YPs start ->Yhl start ->reached QG.entry_call start Yce s ->mapped s ->Ym1 s ->clock s<>0 ->evaluate(YR,dec_clock s)=(None,t) ->Ytx(dec_clock s)t e ->source_work YA YR(dec_clock s)=Some j -> ~YbS(dec_clock s)t j ->YfU4 wide(dec_clock s) -> (forall ev,YF s ev ->Yad s ev/\YdU s ev) ->YBo d s=Some n ->n<=200000001 ->exists depth,YcCk depth t n=true.
Proof.
intros D start Banks Sites At M On Tick Run Event Work NC Fetch Placed Input Limit.
apply(Yg2y wide input ctxt s0 k s t e d n j D Banks Sites At M On Tick Run Event Work NC);[|exact Input].
split;[exact Fetch|];intros ev Active;destruct(Placed ev Active)as[Buf Align].
exact(conj Buf(Ye2o s ev d n Active Align Input Limit)).
Qed.
End QbQc.
Module QbQd.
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
Import QAw.
Open Scope N_scope.
Import QT Qab Qao.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QKq QJ QQ Qiu QRX Qa60 QE2 Qx0 QWw QCL QbJ.
Definition Yg30 {F} root(start:state 64 F) (credit:N):= (forall s t b k,reached root start Yce s ->mapped s ->Ym1 s ->clock s<>0 ->evaluate(YR,dec_clock s)=(None,t) ->Ym1 t ->Ytx(dec_clock s)t(opcode_returned b k) ->(b=n2w 0 \/b=n2w 91) ->Yayz s) /\ (forall s t b,reached root start Yce s ->mapped s ->Ym1 s ->clock s<>0 ->evaluate(YR,dec_clock s)=(None,t) ->Ym1 t ->YayC b=true ->Yayn(dec_clock s)t b ->Yaz0(Yj s)) /\ (forall s t e n,reached root start Yce s ->mapped s ->Ym1 s ->clock s<>0 ->evaluate(YR,dec_clock s)=(None,t) ->Ym1 t ->Ytx(dec_clock s)t e ->Yayv e ->Yfx s n ->n<=credit ->exists m,Yfx t m/\m<n).
Lemma Yg31 {F} root(start:state 64 F)credit:Yg30 root start credit ->Ye2q root start credit.
Proof.
intros(Basic&Rejected&Other)s t n Site M On Fuel Pot Bound Run Active.
destruct(Qay.Yaz YA YR(dec_clock s))as(j&W).
destruct(YEO(dec_clock s)t j Run W)as[Clean|Live].
{ exact(Other s t(frame_cleanup j)n Site M On Fuel Run Active Clean Logic.I Pot Bound). }
destruct(Yayo(dec_clock s)t j(proj1 M)Run W)as[Cleanup|[(b&k&Returned)|(b&k&h&Failed&Path)]].
- exact(Other s t(frame_cleanup j)n Site M On Fuel Run Active Cleanup Logic.I Pot Bound).
- destruct(classical_dec(b=n2w 0 \/b=n2w 91))as[Known|Rest].
+exact(Yayl s t b k n(proj1 M)Known(Yaz2 s Live(Basic s t b k Site M On Fuel Run Active Returned Known))Pot Returned).
+apply(Other s t(opcode_returned b k)n Site M On Fuel Run Active Returned);[split;[exact(YayE(dec_clock s)t b k Returned)|tauto]|exact Pot|exact Bound].
- destruct(YayC b)eqn:B.
+apply(Yayu(dec_clock s)t b n(proj1 M) (Yaz3(Yj s)Live(Rejected s t b Site M On Fuel Run Active B Path))).
*exact(YMr s(dec_clock s)n eq_refl eq_refl Pot).
*exact B.
*exact Path.
+exact(Other s t(opcode_failed b k h)n Site M On Fuel Run Active Failed B Pot Bound).
Qed.
End QbQd.
Module QtG.
Import Base.
Import Qd9.
Open Scope N_scope.
Import Qb0.
Definition Yg32:N:=2945228945191193617615710952465674043705812926477597500488509384424935014148916843811971614573292566335692666268673211068103536868509642123247014383858046342411.
Theorem Yg33:Ydfz YYi=Some Yg32.
Proof. vm_compute;reflexivity. Qed.
End QtG.
Module Q3U.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qay Qao.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qcm Qa7 QEx Qvj QwK Qkz Qa2 Qbu QPT Qgp Qj5 Qbp QaP Qa3.
Import SourceSemantics.
Import Qkz Qa3 QbJ QeG Qiu QbD QGp Qee QmN.
Import Submission.
Import Challenge NatE SubmissionModel.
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
Import QAw.
Open Scope N_scope.
Import QN QT Qab Qbc Qao.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QKq QJ QQ Qiu Qa60 Qx0 QbJ.
Definition Yg34 {F}(s t:state 64 F):=exists wide j,source_work YA YR(dec_clock s)=Some j/\~YbS(dec_clock s)t j/\ YfU4 wide(dec_clock s) /\forall ev,YF s ev ->Yad s ev/\YdU s ev.
Definition Yg35 {F} root(start:state 64 F) (credit:N):= (forall s t b k,reached root start Yce s ->mapped s ->Ym1 s ->clock s<>0 ->evaluate(YR,dec_clock s)=(None,t) ->Ym1 t ->Ytx(dec_clock s)t(opcode_returned b k) ->(b=n2w 0 \/b=n2w 91) ->Yayz s) /\ (forall s t b,reached root start Yce s ->mapped s ->Ym1 s ->clock s<>0 ->evaluate(YR,dec_clock s)=(None,t) ->Ym1 t ->YayC b=true ->Yayn(dec_clock s)t b ->Yaz0(Yj s)) /\ (forall s t e n,reached root start Yce s ->mapped s ->Ym1 s ->clock s<>0 ->evaluate(YR,dec_clock s)=(None,t) ->Ym1 t ->Ytx(dec_clock s)t e ->Yayv e ->Yfx s n ->n<=credit ->~Yg34 s t ->exists m,Yfx t m/\m<n).
End Q3U.
Module QbQe.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QeQ QN QT Qss Qtc FrameIterationWork QeG QHV Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaG Qbv Qa2.
Definition Yg36 {F} (s:state 64 F)(b:word 8):=exists ev wide a c d h,YF s ev/\w2n b=YfN5 wide/\ fst(evaluate(Yh guestFn_stack_pop,Yj s))=Some(panSem.Return(YjS a c d h)) /\ w2n(load_table(memory s)ev 32)<w2n(YhX a c d h)+(if wide then 32 else 1) /\ wide=true/\ dimword 64+w2n(load_table(memory s)ev 40)<w2n(YhX a c d h)+32.
Import QJ QeG QaH Qa3 FrameIterationWork.
End QbQe.
Module QbQf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QZ QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QZ.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa7 QEx Qvj QwK Qkz Qa2 Qbu QPT Qgp Qj5 Qbp QG QaP Qa3.
Import SourceSemantics.
Import Qkz Qa3 QkN QeG QBl Qgm Qiu Qb6 QGp Qku Qee QbQc QbQd QmN.
Import Submission.
Import Challenge NatE SubmissionModel.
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
Import QAw.
Open Scope N_scope.
Import QN QT Qab Qbc.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ QQ Qiu Qx0 Qbv Q3U Qku QGp QZ.
Definition Yg37 {F} root(start:state 64 F)credit:=forall s t e n,reached root start Yce s ->mapped s ->Ym1 s ->clock s<>0 ->evaluate(YR,dec_clock s)=(None,t) ->Ym1 t ->Ytx(dec_clock s)t e ->Yayv e ->Yfx s n ->200000001<n<=credit ->Yg34 s t -> (exists ev,YF s ev/\w2n(load_table(memory s)ev 64)=18446744073709551615) ->exists m,Yfx t m/\m<n.
Theorem Yg38 input ctxt s0 k credit:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YPs start ->Yhl start ->Yg35 QG.entry_call start credit ->Yg37 QG.entry_call start credit ->Yg30 QG.entry_call start credit.
Proof.
intros D start Banks Sites(Basic&Rejected&Other)Saturated;split;[exact Basic|split;[exact Rejected|]].
intros s t e n At M On Tick Run End Event Case Pot Bound.
destruct(classic(Yg34 s t))as[Aligned|Miss];[|exact(Other s t e n At M On Tick Run End Event Case Pot Bound Miss)].
destruct(proj1(Y2b s n)Pot)as(d&Read).
pose proof Aligned as(wide&j&Work&NC&Fetch&Placed).
destruct(classic(exists ev,YF s ev/\w2n(load_table(memory s)ev 64)=18446744073709551615))as[Full|Room].
- destruct(N.le_gt_cases n 200000001)as[Low|High].
+destruct(Yg2z wide input ctxt s0 k s t e d n j D Banks Sites At M On Tick Run Event Work NC Fetch Placed Read Low)as(depth&Check).
unfold YcCk in Check;destruct(YBo depth t)as[m|]eqn:Next;[|discriminate].
exists m;split;[apply Y2b;exists depth;exact Next|now apply N.ltb_lt].
+exact(Saturated s t e n At M On Tick Run End Event Case Pot(conj High Bound)Aligned Full).
- assert(Ready:YfU5 wide(dec_clock s)).
{ split;[exact Fetch|];intros ev Active;destruct(Placed ev Active)as(Buf&len&Len&Align);split;[exact Buf|].
unfold YMF;apply andb_true_iff;split.
- apply N.eqb_eq;unfold load_table,Yl in*;change(w2n(theWord(memory s(ev+n2w 32)%w))mod 32=0);now rewrite Len.
- apply N.ltb_lt;change(w2n(load_table(memory s)ev 64)<18446744073709551615).
assert(NotFull:w2n(load_table(memory s)ev 64)<>18446744073709551615)by(intro Eq;apply Room;now exists ev).
pose proof(w2n_lt(load_table(memory s)ev 64));change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Yg2y wide input ctxt s0 k s t e d n j D Banks Sites At M On Tick Run Event Work NC Ready Read)as(depth&Check).
unfold YcCk in Check;destruct(YBo depth t)as[m|]eqn:Next;[|discriminate].
exists m;split;[apply Y2b;exists depth;exact Next|now apply N.ltb_lt].
Qed.
End QbQf.
Module QbQg.
Import QxL.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qcc QBl Q87 QeG Qxo Qa2 Qiu Qa3 FrameIterationWork Qbr Qar QarF QbP QxN QQ Qah Qaw QJ QN QT Qab Qbp QaP QbQ QaH QaK5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb6 Qcy Qbu Qym QbEa QkN QPT Q3U.
Definition Yg39 {F} root(start:state 64 F)credit:=forall s t e n,reached root start Yce s ->mapped s ->Ym1 s ->clock s<>0 ->evaluate(YR,dec_clock s)=(None,t) ->Ym1 t ->Ytx(dec_clock s)t e ->YRX e ->YSa e=false ->YRJ e=false ->Yfx s n ->n<=credit ->~Yg34 s t ->exists m,Yfx t m/\m<n.
Theorem Yg3A input ctxt s0 k credit:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YPs start ->Yhl start ->Yg39 QG.entry_call start credit ->Yg35 QG.entry_call start credit.
Proof.
intros D start Banks Sites Other.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(Yfa start M0(Yaa _ _ _ D)(Yfb _(proj1 M0)Sites))as(U&P).
assert(Fields:forall s,reached QG.entry_call start Yce s ->Ym1 s ->clock s<>0 ->Yaz4 s/\Ybu2 s/\YZ s/\empty_word s).
{ intros s Hit On Tick.
destruct(YfTM input ctxt s0 k D Banks Sites s Hit On Tick)as(ev&rec&tail&root&stack&Live&Nest&Spill&_).
assert(Head:YdzY s)by(exists ev,rec,tail,root,stack;auto).
pose proof(Yme start s Yce 0 M0(Yaa _ _ _ D)U P eq_refl Hit(N.le_0_l _))as Arena.
split;[|split;[|split;[exact Arena|exact(Ye8 input ctxt s0 k QG.entry_call Yce s(strlit "evm_empty")D Hit(or_introl eq_refl))]]].
- intros child r older Ch;destruct(YcCj s child r older Ch)as(d&I);apply YcCa.
exact(proj1(YdzZ s d child r older Head I)).
- intros child r older Ch;destruct(YcCj s child r older Ch)as(d&I).
destruct Arena as(hp&fp&sp&Ptr&Ord);apply(YcCe s child r older hp fp sp Ptr Ord).
exact(proj2(proj2(YdzZ s d child r older Head I)hp fp sp Ptr)). }
split;[|split].
- intros s t b j Hit M On Tick _ _ _ _ ev rec tail Ch.
exact(Yaz6 ev rec tail(proj1(Fields s Hit On Tick)ev rec tail Ch)).
- intros s t b Hit M On Tick _ _ _ _.
destruct(Fields s Hit On Tick)as(Geo&_&_&Empty).
apply(Yaz7(Yj s)M Empty).
intros ev rec tail Ch;apply(Geo ev rec tail);exact(proj1(YtL(Yj s)s _ _ _ eq_refl Ch)).
- intros s t e n Hit M On Tick Run Active _ _ Pot Bound NoStore.
destruct(Fields s Hit On Tick)as(Geo&Ops&Arena&Empty).
refine(YdzX s t n M Empty Geo(fun _ _ _=>Ops) (fun _ _ _=>conj Ops Arena)_ Run Pot).
intros event Step Need Push Imm Input;exact(Other s t event n Hit M On Tick Run Active Step Need Push Imm Input Bound NoStore).
Qed.
End QbQg.
Module QbQh.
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
Import QAw.
Open Scope N_scope.
Import QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qab.
Local Opaque evaluate.
Import QaH Qaf QG.
Import SourceSemantics.
Import Qah Qak QcI Qaq QiB Qdx Qap.
Import asm.
Import panLang.
Import Q9i.
Import Parameters.
Import Qs5 Qah Qaw.
Import SourceSemantics Parameters.
Import QHK QyN QZJ QaQ QC8 QaMy QAl QaMx QaN4 QaMv.
Local Opaque guestAst Yi evaluate.
Definition Yg3B(p:prog 64)f:=YcPG f||bool_decide(f=strlit "mpt_fail") ||bool_decide(p=YcOv).
Example decoder_writer_sites:site_writer_check YcPE(fun _ _=>false)Yg3B decoder_body=true.
Proof.
vm_compute;repeat match goal with|-context[excluded_middle_informative ?P] =>destruct(excluded_middle_informative P);try congruence end;reflexivity.
Qed.
Theorem Yg3C input ctxt s0 k site s args b ls rt addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start site s ->YJ site(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->scratchStart<=w2n addr -> (forall q u g xs body loc sh,reached b(set_locals ls(dec_clock s))q u ->YJ q g xs ->List.In g YcP5 ->QJ.entry_call u g xs body loc sh ->YfJ body(set_locals loc(dec_clock u))addr) ->YfJ b(set_locals ls(dec_clock s))addr.
Proof.
intros D start At Here Enter Floor Rlp.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(Yaa _ _ _ D)as Base;pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof Enter as(vs&_&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _ C decoder_code Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
apply(YbRq YcPE(fun _ _=>false)Yg3B decoder_body en addr decoder_writer_sites).
- intros q u g xs body loc sh Visit Call Class Entry;unfold Yg3B in Class;repeat rewrite Bool.orb_true_iff in Class.
destruct Class as[[Read|Fail]|Clear].
+unfold YcPG in Read;apply existsb_exists in Read as(name&In&Eq);apply bool_decide_spec in Eq;subst;exact(Rlp _ _ _ _ _ _ _ Visit Call In Entry).
+apply bool_decide_spec in Fail;subst g.
assert(Fn:FLOOKUP Yi(strlit "mpt_fail")=Some([(strlit "code",One)],(Yh guestFn_mpt_fail,One)))by(vm_compute;reflexivity).
pose proof Entry as(_vs&_&Lu&_);pose proof(Yal _ _ _ _ _ _ _ _ _(YN _ en C _ _ Visit)Fn Lu)as ->.
apply(YbRq(fun _ _=>false)(fun _ _=>false)(fun _ _=>false) (Yh guestFn_mpt_fail) (set_locals loc(dec_clock u))addr eq_refl);intros;discriminate.
+apply bool_decide_spec in Clear;subst q;destruct Call as[Name Args];change(strlit "memzero"=g)in Name;subst g;subst xs.
exact(YcPB start s u site args _ ls rt body loc sh addr M Base At Here Enter Visit Entry Floor).
- intros a e u dst v Visit Class Dest Val;unfold YcPE in Class;apply Bool.orb_true_iff in Class as[Fixed|Lane].
+apply existsb_exists in Fixed as(i&Inside&Eq);apply bool_decide_spec in Eq;subst a.
destruct(YcPS start s u site args _ ls rt i e v(proj1 M) (YXh input ctxt s0 k D)At Here Enter Visit Val)as(w& ->).
exact(YcPC _ _ _ _ _ _ _ _ _ _ _ _ _ M Base At Here Enter Visit(field_fits i Inside)Floor Dest).
+apply Bool.andb_true_iff in Lane as[Eq Scalar];apply bool_decide_spec in Eq;subst a.
destruct(Yaea e u v Scalar Val)as(w& ->);split;[|exact Logic.I].
pose proof(YcPv start s site args _ ls rt M Base At Here Enter e u dst Visit Dest);intro Eq;subst;lia.
- intros;discriminate.
Qed.
End QbQh.
Module QbQi.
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
Import Qcf QAw.
Open Scope N_scope.
Import QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qab.
Local Opaque evaluate.
Import QaH Qaf QG.
Import SourceSemantics.
Import Qak QcI Qaq QiB Qdx Qap Ql1 Qav.
Import asm.
Import panLang.
Import Parameters.
Import QFM QY.
Import SourceSemantics Parameters.
Import QHK QyN QZJ QaQ QC8 QaMx QaMv QcK QbQh Qca Ql1 Qcf.
Local Opaque guestAst Yi evaluate.
Definition Yg3D:=Eval vm_compute in List.filter Y4U(subs(Yh guestFn__rlp_validate_items_body)++subs(Yh guestFn_rlp_list_to_slices)).
Definition Yg3E(q:prog 64):=match q with|Store _ _=>negb(existsb(fun p=>bool_decide(p=q))Yg3D) |StoreByte _ _=>true|_=>false end.
Definition Yg3F:=Eval vm_compute in grow_preparation 12 YcP5.
Definition Yg3G:=Ydz Yg3F.
Example rlp_writers_closed:forallb(YaD Yg3E Yg3G)(functions guestAst)=true.
Proof.
vm_compute;repeat match goal with|-context[excluded_middle_informative ?P] =>destruct(excluded_middle_informative P);try congruence end;reflexivity.
Qed.
Lemma Yg3H g:List.In g YcP5 ->Yg3G g=true.
Proof. intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Definition Yg3I {F}(en:state 64 F)addr:=forall a e u dst v,List.In(Store a e)Yg3D ->reached decoder_body en(Store a e)u ->eval u a=Some(ValWord dst) ->eval u e=Some v ->misses_words addr dst(flatten v).
Theorem Yg3J input ctxt s0 k site s args b ls rt addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start site s ->YJ site(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->scratchStart<=w2n addr ->Yg3I(set_locals ls(dec_clock s))addr ->YfJ b(set_locals ls(dec_clock s))addr.
Proof.
intros D start At Here Enter High Safe.
apply(Yg3C input ctxt s0 k site s args b ls rt addr D At Here Enter High).
intros q u g xs body loc sh Visit Call In Entry.
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ start Cs _ _ At)as C.
pose proof Enter as(vs&_&L&_);pose proof(Yal _ _ _ _ _ _ _ _ _ C decoder_code L)as ->.
set(en:=set_locals ls(dec_clock s))in*;pose proof(YN _ en C _ _ Visit)as Cu.
pose proof(YeI _ _ rlp_writers_closed u g xs body loc sh Cu Entry(Yg3H g In))as Checked.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Visit Call Entry)as AtBody.
split.
- intros a e st dst v Hit Dest Val.
pose proof(YaR _ _ rlp_writers_closed _(set_locals loc(dec_clock u))_ _ Cu Checked Hit)as Listed.
cbn[Yg3E]in Listed;apply Bool.negb_false_iff in Listed;apply existsb_exists in Listed as(p&Ip&Eq).
apply bool_decide_spec in Eq;subst p;exact(Safe a e st dst v Ip(reached_trans _ _ _ _ _ _ AtBody Hit)Dest Val).
- intros a e st dst Hit;pose proof(YaR _ _ rlp_writers_closed _(set_locals loc(dec_clock u))_ _ Cu Checked Hit);discriminate.
Qed.
End QbQi.
Module QbQj.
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
Import Qcf QAw.
Open Scope N_scope.
Import QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qab.
Local Opaque evaluate.
Import QaH Qaf.
Import SourceSemantics.
Import QcI QiB Qdx Qap QaO Ql1.
Import asm.
Import panLang.
Import Parameters.
Import Qs5 QFM.
Import SourceSemantics Parameters.
Import QHK QyN QZJ QaQ QC8 QaMx QcK QbQh Qca Ql1 Qcf.
Local Opaque guestAst Yi evaluate.
Import QbQi Qbd QbEz QNb QML Qa0O QaO.
Definition push_locals:list(varname*shape):=[(strlit "after",One);(strlit "end",One);(strlit "top",One)].
Lemma Yg3K {F}(en:state 64 F)addr:code en=Yi ->YdL0 push_locals en ->YdKt en addr ->YfJ Y4T en addr.
Proof.
intros C Loc Room;unfold Y4T.
apply(YfVF en _ _ _ _ push_locals[]24 addr C);try reflexivity.
- exact Loc.
- intros h I;contradiction.
- exact(scratch_room en(n2w 24)addr C Room).
Qed.
Definition Yg3L:=Eval vm_compute in List.filter Y4U(subs Ya8T).
Definition Yg3M(q:prog 64):=match q with Store a(Var Local k)=>match YAp(strlit "rec")a with Some _=>Ydz(map strlit["after";"end";"top"])k|_=>false end|_=>false end.
Definition Yg3N(q:prog 64):=match q with DecCall k One f[Const n]_=>bool_decide(k=strlit "rec") &&bool_decide(f=strlit "scratch_alloc") && (w2n n=?24)|_=>false end.
Definition Yg3O:=Eval vm_compute in grow_preparation 12[strlit "decode_account_from_leaf"].
Definition Yg3P:=Ydz Yg3O.
Example parser_push_cut:forallb(cut_entry Yg3N Yg3M Yg3P)(functions guestAst)=true/\ YfA Yg3N Yg3M Yg3P decoder_body=true.
Proof.
vm_compute;repeat match goal with|-context[excluded_middle_informative ?P] =>destruct(excluded_middle_informative P);try congruence end;auto.
Qed.
Import QaW.
Example push_bindings:Ye1 Yg3N decoder_body=[Y4T].
Proof. vm_compute;reflexivity. Qed.
Example marked_push_stores:forallb Yg3M Yg3L=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yg3Q:=Eval vm_compute in List.filter Y4U(subs(Yh guestFn_rlp_list_to_slices)).
Example parser_store_partition:Yg3D=Yg3L++Yg3Q.
Proof. reflexivity. Qed.
Theorem Yg3R {F}(en:state 64 F)addr:code en=Yi -> (forall x,reached decoder_body en Y4T x ->YdL0 push_locals x/\YdKt x addr) -> (forall a e u dst v,List.In(Store a e)Yg3Q ->reached decoder_body en(Store a e)u ->eval u a=Some(ValWord dst) ->eval u e=Some v ->misses_words addr dst(flatten v)) ->Yg3I en addr.
Proof.
intros C Push Slices a e u dst v Listed Visit Dest Value;rewrite parser_store_partition in Listed.
apply in_app_or in Listed as[Ip|Ip];[|exact(Slices _ _ _ _ _ Ip Visit Dest Value)].
assert(Bad:YfA Yg3N Yg3M Yg3P(Store a e)=false).
{ cbn[YfA Yg3N];assert(W:Yg3M(Store a e)=true)by(exact((proj1(forallb_forall _ _))marked_push_stores _ Ip)).
now rewrite W. }
destruct(Yfu _ _ _(proj1 parser_push_cut)_ _ _ _ C(proj2 parser_push_cut)Bad Visit)as(q&x&K&At&R).
pose proof(Yc7 Yg3N _ _ _ _ C At K)as Pick;rewrite push_bindings in Pick;destruct Pick as[<-|[]];destruct(Push x At)as(Sh&Room).
exact(proj1(Yg3K x addr(YN _ _ C _ _ At)Sh Room)a e u dst v R Dest Value).
Qed.
End QbQj.
Module QbQk.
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
Import QAw.
Open Scope N_scope.
Import QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qab.
Local Opaque evaluate.
Import QaH Qaf.
Import SourceSemantics.
Import QcI QiB Qdx Qap QaN.
Import asm.
Import panLang.
Import Parameters.
Import SourceSemantics Parameters.
Import QHK QyN QZJ QaQ QC8 QaMx QcK QbQh.
Local Opaque guestAst Yi evaluate.
Import QbQi QbEz QNb QML Qa0O.
Import alist.
Import QbQj Qs9 Qt7 QaN SiteTracker QK1 QaW.
Definition push_shape x sh:=match tab_find push_locals x with Some expected=>bool_decide(sh=expected)|None=>true end.
Lemma Yg3S {F}(s:state 64 F)x sh v:YdL0 push_locals s ->push_shape x sh=true ->shape_of v=sh ->YdL0 push_locals(set_var x v s).
Proof.
intros P Ty<- y sy w Y Found;cbn[set_var set_locals locals]in Found;rewrite FLOOKUP_UPDATE in Found.
destruct(decide _)as[->|_];[injection Found as<-;unfold push_shape in Ty;rewrite Y in Ty;now apply bool_decide_spec in Ty|exact(P _ _ _ Y Found)].
Qed.
Lemma Yg3T {F} p(s t:state 64 F)r:shape_checked p=true ->YdL0 push_locals s ->evaluate(p,s)=(r,t) ->resumes r ->YdL0 push_locals t.
Proof.
intros Check P Run Ok x sh v X V.
pose proof(YbG1 x p Check s t r Run Ok)as Same;unfold YLC in Same;rewrite V in Same.
destruct(FLOOKUP(locals s)x)as[w|]eqn:Old;[injection Same as ->;exact(P _ _ _ X Old)|discriminate].
Qed.
Lemma Yg3U {F} p(s u:state 64 F)q:shape_checked p=true ->decls_good push_shape p=true ->YdL0 push_locals s ->lreach p s q u ->YdL0 push_locals u.
Proof.
intros S D P R;assert(I:shape_checked q=true/\decls_good push_shape q=true/\YdL0 push_locals u).
{ induction R as[|a st b fin Visit IH Edge];[auto|destruct IH as(C&G&Ts)].
destruct Edge;cbn[shape_checked decls_good]in C,G;try discriminate C.
- apply andb_true_iff in G as[K G];split;[exact C|split;[exact G|eapply Yg3S;eauto]].
- apply andb_true_iff in G;apply andb_true_iff in C;tauto.
- apply andb_true_iff in G as[_ G];apply andb_true_iff in C as[K C];split;[exact C|split;[exact G|exact(Yg3T _ _ _ _ K Ts H Logic.I)]].
- apply andb_true_iff in G;apply andb_true_iff in C;destruct(negb _);tauto.
- auto.
- split;[exact C|split;[exact G|apply(Yg3T _(dec_clock s0)_ _ C Ts H2);destruct H3 as[->| ->];exact Logic.I]].
- destruct dst as[[sc nm]|];try destruct sc;discriminate C.
- apply andb_true_iff in G as[K G];split;[exact C|split;[exact G|eapply(Yg3S(set_locals(locals s0)u));eauto]].
} tauto.
Qed.
Definition Yg3V(d:funname*(list(varname*shape)*(prog 64*shape))):=match collect_sites Yg3N(fst(snd(snd d)))with[]=>true|_=>YcMp push_shape d&&shape_checked(fst(snd(snd d)))end.
Example push_owners:forallb Yg3V(functions guestAst)=true.
Proof. vm_compute;destruct(excluded_middle_informative(One=One));congruence. Qed.
Theorem Yg3W {F}(en x:state 64 F):code en=Yi ->reached decoder_body en Y4T x ->YdL0 push_locals x.
Proof.
intros C Hit;destruct(YOu _ _ _ _ Hit)as[Inside|(site&s&f&args&b&ls&rt&At&Here&Entry&Inside)].
- pose proof(ProofBatch0074.QK1.selected_lexical_site _ _ _ _ Yg3N Inside eq_refl)as Bad;change(List.In Y4T[])in Bad;contradiction.
- pose proof(ProofBatch0074.QK1.selected_lexical_site _ _ _ _ Yg3N Inside eq_refl)as Mark.
pose proof(YN _ _ C _ _ At)as Cs.
destruct Entry as(vs&Args&Look&Clock);unfold lookup_code in Look;rewrite Cs in Look.
destruct(FLOOKUP Yi f)as[[ps[body sh]]|]eqn:Fn in Look;[|discriminate Look].
destruct(_&&_)%bool eqn:OK in Look;[injection Look as<- <- <-|discriminate Look].
pose proof((proj1(forallb_forall _ _))push_owners _(guest_table_in f _ Fn))as Owner.
unfold Yg3V in Owner;cbn[fst snd]in Owner;destruct(collect_sites Yg3N body);[contradiction|].
apply andb_true_iff in Owner as[G Shape];apply andb_true_iff in G as[Body Params].
refine(Yg3U body _ x Y4T Shape Body _ Inside).
intros key sy v T L;cbn[set_locals locals]in L.
rewrite FLOOKUP_FUPDATE_LIST,FLOOKUP_EMPTY in L;destruct(ALOOKUP _ _)as[w|]eqn:A;[injection L as ->|discriminate].
apply ALOOKUP_In in A;apply List.in_rev in A;apply andb_true_iff in OK as[_ OK];apply bool_decide_spec in OK.
pose proof((proj1(forallb_forall _ _))Params _(zip_shapes ps vs key v OK A))as K.
change(push_shape key(shape_of v)=true)in K;unfold push_shape in K;rewrite T in K;now apply bool_decide_spec in K.
Qed.
Definition Yg3X {F}(en:state 64 F)addr:= (forall x,reached decoder_body en Y4T x ->YdKt x addr) /\ (forall a e u dst v,List.In(Store a e)Yg3Q ->reached decoder_body en(Store a e)u ->eval u a=Some(ValWord dst) ->eval u e=Some v ->misses_words addr dst(flatten v)).
Theorem Yg3Y {F}(en:state 64 F)addr:code en=Yi ->Yg3X en addr ->Yg3I en addr.
Proof.
intros C[Room Slices];apply(Yg3R en addr C);[|exact Slices].
intros x At;split;[exact(Yg3W en x C At)|exact(Room x At)].
Qed.
End QbQk.
Module QbQl.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qad QPo SiteTracker QK1 QaW QQ QN QJ Qaf QY QcI Qac Qs9 QKx Qyx QRz QG.
Import SourceSemantics.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.
Definition Yg3Z(q:prog 64):=match q with|Store(Op Add(Var Local arr::_))e=>bool_decide(arr=strlit "arr") &&match e with|Var Local t=>bool_decide(t=strlit "total") |Op Add[Var Local p;Var Local off]=>bool_decide(p=strlit "p") &&bool_decide(off=strlit "off") |_=>false end|_=>false end.
Definition Yg3a(d:funname*(list(varname*shape)*(prog 64*shape))):=match collect_sites Yg3Z(fst(snd(snd d)))with|[]=>true|_=>bool_decide(fst d=strlit "rlp_list_to_slices")end.
Example descriptor_owners:forallb Yg3a(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yg3b input ctxt initial k root en u de dv dst v addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)root en ->mapped en ->collect_sites Yg3Z root=[] ->Yg3Z(Store de dv)=true ->reached root en(Store de dv)u ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->scratchStart<=w2n addr ->misses_words addr dst(flatten v).
Proof.
intros Decls Origin M NoneAtRoot Mark Hit D V Gap.
destruct(YOu _ _ _ _ Hit)as[Inside|(site&s&f&args&b&ls&rt&At&Here&Entry&Inside)].
- pose proof(ProofBatch0074.QK1.selected_lexical_site _ _ _ _ _ Inside Mark)as E;rewrite NoneAtRoot in E;contradiction.
- pose proof(ProofBatch0074.QK1.selected_lexical_site _ _ _ _ _ Inside Mark)as InBody.
pose proof(YN _ _(proj1 M)_ _ At)as C;pose proof Entry as(vs&_&Look&_).
unfold lookup_code in Look;rewrite C in Look.
destruct(FLOOKUP Yi f)as[[ps[body sh]]|]eqn:Fn in Look;[|discriminate Look].
destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
pose proof((proj1(forallb_forall _ _))descriptor_owners _(guest_table_in f _ Fn))as Owner.
unfold Yg3a in Owner;cbn[fst snd]in Owner;destruct(collect_sites Yg3Z body);[contradiction|].
apply bool_decide_spec in Owner;subst f;destruct YeU5 as(rf&Lk).
destruct(entry2w s _ _ _ _ _ args body ls rt Lk C Entry)as(-> &P&Len& ->).
pose proof(reached_child _ _ _ _ _ _ At(YeQY _ _ _ _ _ _ _ Here Entry))as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
destruct(YeU7 _ u 0 P Len de dv dst v Me ltac:(cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)ltac:(cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)ltac:(intros y shape0 argv tl st Within;destruct(YdbO input ctxt initial k y shape0 argv tl st Decls(reached_trans _ _ _ _ _ _ Origin(reached_trans _ _ _ _ _ _ Re(Y8 _ _ _ _ Within))))as(hp&Ptr&_&Hi&_);exists hp;split;[exact Ptr|split;[lia|exact Hi]])Inside D V)as(_&Below&Scalar).
apply flatten_one;[exact Scalar|intro E;subst addr;change(w2n Yy)with scratchStart in Below;lia].
Qed.
End QbQl.
Module QbQm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf QmR QZz QcS Qdg Qav Qlc QiZ.
Open Scope N_scope.
Import QZC Qa0O.
Definition Yg3c(p:prog 64):=match p with|DecCall _ _ f _ _=>bool_decide(f=strlit "scratch_alloc")|_=>false end.
Example parser_outside_arena_writers:forallb(YaD Yg3c Ynx)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yg3d {F}(en st:state 64 F)cap:code en=Yi ->YeK cap(globals en) ->reached Ya4 en Y4T st ->YeK cap(globals st).
Proof.
intros Code Init To.
assert(Prior:Ybr3 en cap 0).
{ intros u sh tail At _;exact(YbrA en u cap _ Code Init At eq_refl). }
assert(Walk:forall p s,reached Ya4 en p s -> (YrL p/\YeK cap(globals s)) \/excludes_site Yg3c Ynx p=true).
{ intros p s Path;induction Path.
- left;exact(conj depth_locally_safe Init).
- pose proof(YN _ _ Code _ _ Path)as C.
destruct IHPath as[(Safe&Range)|Closed].
+destruct(YbM0 _ _ _ _ H C Safe)as[Child|Writer].
*left;split;[exact Child|exact(Ybr8 en cap 0 Code Prior _ _ _ _ Path Safe Range H(N.le_0_l _))].
*right;destruct Writer as(f&args&ls&sh&In&_&Enter&_).
exact(YeI Yg3c Ynx parser_outside_arena_writers _ _ _ _ _ _ C Enter(YbM2 f In)).
+right;exact(Yy5 Yg3c Ynx parser_outside_arena_writers _ _ _ _ C H Closed). }
destruct(Walk _ _ To)as[(_&Good)|Bad];[exact Good|].
pose proof(YaR _ _ parser_outside_arena_writers _ st _ st(YN _ _ Code _ _ To)Bad(reached_root _ _))as E.
change(true=false)in E;discriminate.
Qed.
End QbQm.
Module QbQn.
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
Import QRz QU QT QN QJ Qaf QG.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QbEz Qaa QcI QcK.
Local Opaque guestAst Yi.
Import lemmas.
Import QajO QbFC SiteTracker Qkm QjJ Qyx QDq.
Import QbFD Q17 QyN.
Import QbFE.
Import QbFI QeS QFt.
Definition Yg3e:=match YfWP with DecCall _ _ _ _ tail=>tail|_=>Skip end.
Definition Yg3f:=match Yg3e with Seq _(DecCall _ _ _ _ tail)=>tail|_=>Skip end.
Definition Yg3g:=match Yg3f with Seq(If _(DecCall _ _ _ _ tail)_)_=>tail|_=>Skip end.
Definition Yg3h:=match Yg3f with Seq _(DecCall _ _ _ _ tail)=>tail|_=>Skip end.
Definition Yg3i(k:varname)(i:N):exp 64:=Op asm.Add[Var Local k;Const(n2w i)].
Lemma Yg3j {F}(s:state 64 F)k i hp dst:Ya s k hp ->eval s(Yg3i k i)=Some(ValWord dst) ->dst=(hp+n2w i)%w.
Proof. intros H E;cbn[Yg3i eval extra.OPT_MMAP]in E;rewrite H in E;cbn in E;rewrite(proj1 WORD_ADD_0)in E;now injection E. Qed.
Theorem Yg3k input ctxt s0 k en u de dv dst v addr src n:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YfWP en ->Ya en(strlit "code")src ->Ya en(strlit "code_len")n ->scratchStart<=w2n addr ->lreach YfWP en(Store de dv)u ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->misses_words addr dst(flatten v).
Proof.
intros D start Origin Src Len High L Dest Value.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(SrcU:Ya u(strlit "code")src)by(unfold Ya;rewrite(YjI(strlit "code")YfWP en _ u eq_refl L);exact Src).
assert(LenU:Ya u(strlit "code_len")n)by(unfold Ya;rewrite(YjI(strlit "code_len")YfWP en _ u eq_refl L);exact Len).
change(lreach(DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)]Yg3e)en(Store de dv)u)in L.
apply Yfy in L;destruct L as[[Eq _]|(b&ls&rt&h&z&Entry&Run&Sh&Got&L)];[discriminate Eq|].
destruct(YeQn h Sh)as[hp ->].
set(x:=set_var(strlit "h")(ValWord hp)(set_locals(locals en)z))in*.
assert(HU:Ya u(strlit "h")hp).
{ unfold Ya;rewrite(YjI(strlit "h")Yg3e x _ u eq_refl L);unfold x;cbn[set_var set_locals locals];try rewrite FLOOKUP_UPDATE;reflexivity. }
assert(To:reached QG.entry_call start Yg3e x)by exact(reached_child _ _ _ _ _ _ Origin(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Run Sh Got)).
cbn[Yg3e YfWP Yh guestFn_set_code]in L;fold Yg3f in L.
apply YdW in L;destruct L as[[Eq _]|[L|(y&Hash&L)]];[discriminate Eq|sfree L|].
pose proof(reached_child _ _ _ _ _ _ To(seq_right_run _ _ _ _ Hash))as Mid.
apply Yfy in L;destruct L as[[Eq _]|(b1&ls1&rt1&eq&z1&E1&R1&Sh1&Got1&L)];[discriminate Eq|].
pose proof(reached_child _ _ _ _ _ _ Mid(continuation_run _ _ _ _ _ _ _ _ _ _ _ E1 R1 Sh1 Got1))as ToEq.
set(x1:=set_var(strlit "eq")eq(set_locals(locals y)z1))in*.
cbn[Yg3f Yg3e YfWP Yh guestFn_set_code]in L;fold Yg3g Yg3h in L.
apply YdW in L;destruct L as[[Eq _]|[L|(y2&Cond&L)]];[discriminate Eq| |].
- pose proof(reached_child _ _ _ _ _ _ ToEq(seq_left_run _ _ _))as IfAt.
apply YEw in L;destruct L as[[Eq _]|(w&Guard&L)];[discriminate Eq|].
pose proof(reached_child _ _ _ _ _ _ IfAt(branch_run _ _ _ _ _ Guard))as Alloc.
destruct(negb(bool_decide(w=n2w 0)))eqn:Choose in Alloc,L;[|sfree L].
apply Yfy in L;destruct L as[[Eq _]|(bs&lsl&rts&sl&zs&Es&Rs&_&_&L)];[discriminate Eq|].
destruct(YfW1 x1(n2w 16)addr(YN _ _ C0 _ _ Alloc) (YdbO input ctxt s0 k _ _ _ _ _ D Alloc)High _ _ _ _ _ Es Rs)as(base& -> &Bound&Apart).
assert(Sl:Ya u(strlit "sl")base).
{ unfold Ya;rewrite(YjI(strlit "sl")Yg3g _ _ u eq_refl L);cbn[set_var set_locals locals];try rewrite FLOOKUP_UPDATE;reflexivity. }
unfold Yg3g in L;apply YdW in L;destruct L as[[Eq _]|[L|(y3&_&L)]];[discriminate Eq| |].
+destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> &_).
change(FLOOKUP(locals u)(strlit "sl")=Some(ValWord dst))in Dest;rewrite Sl in Dest;injection Dest as<-.
change(FLOOKUP(locals u)(strlit "code")=Some v)in Value;rewrite SrcU in Value;injection Value as<-.
apply flatten_one;[eexists;reflexivity|change(w2n(n2w 16:word 64))with 16 in Apart;intro E;subst;lia].
+apply YdW in L;destruct L as[[Eq _]|[L|(last&_&L)]];[discriminate Eq| |sfree L].
destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> &_).
pose proof(Yg3j u _ 8 base dst Sl Dest)as ->.
change(FLOOKUP(locals u)(strlit "code_len")=Some v)in Value;rewrite LenU in Value;injection Value as<-.
apply flatten_one;[eexists;reflexivity|intro E;subst addr;change(w2n(n2w 16:word 64))with 16 in Bound,Apart;rewrite Yq in Apart by lia;lia].
- pose proof(reached_child _ _ _ _ _ _ ToEq(seq_right_run _ _ _ _ Cond))as Acc.
apply Yfy in L;destruct L as[[Eq _]|(ba&la&ra&va&za&Ea&Ra&Sha&Gota&L)];[discriminate Eq|].
pose proof(reached_child _ _ _ _ _ _ Acc(continuation_run _ _ _ _ _ _ _ _ _ _ _ Ea Ra Sha Gota))as Tail.
unfold Yg3h in L;apply YdW in L;destruct L as[[Eq _]|[L|(after&Copy&L)]];[discriminate Eq|sfree L|].
pose proof(reached_child _ _ _ _ _ _ Tail(seq_left_run _ _ _))as Cp.
destruct(YdbV input ctxt s0 k(strlit "a")_ after addr D Cp(YN _ _ C0 _ _ Cp)High Copy)as(base&A&Bound&_).
apply YdW in L;destruct L as[[Eq _]|[L|(last&_&L)]];[discriminate Eq| |sfree L].
destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->).
pose proof(Yg3j _ _ 48 base dst A Dest)as ->.
change(FLOOKUP(locals after)(strlit "h")=Some v)in Value;rewrite HU in Value;injection Value as<-.
apply flatten_one;[eexists;reflexivity|intro E;subst addr;rewrite Yq in High by(change scratchStart with 2952790016 in Bound;change(dimword 64)with 18446744073709551616;lia);lia].
Qed.
End QbQn.
Module QbQo.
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
Import Q17 Qj5 Qgr QG QmN Qah QQ QT QN QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst baselineSubmission YYf.
Import Qaq Qdg Qil QiK QyN QG QbQi Q17 QHK Q0u Qap Qa7 QaQ QcI QY Qaf QJ.
Import finite_map.
Import QbQk QbQj QbQl QC8 Qac QbQm QaEz QcS QaMx Qak QcK.
Example slice_descriptor_marks:forallb Yg3Z Yg3Q=true.
Proof. reflexivity. Qed.
Import QbFE QbFD QbFI QbF9 QbQn QbJ5 QbJ7 QbJO QbJN QnC QbKU QF4.
Definition Yg3l {F} site f b(en:state 64 F)addr:=f<>strlit "decode_account_from_leaf" ->if bool_decide(f=strlit "increment_nonce")then Yfj6(Yh guestFn_increment_nonce)en else if bool_decide(f=strlit "set_code")then Yfj6 YfWP en else if bool_decide(f=strlit "htab_set")then Yfi5 site=false ->YfiF site=false ->exists hp r,YGP en hp r else if bool_decide(f=strlit "recover_authority")then True else YfJ b en addr.
Lemma Yg3m {F}(start en:state 64 F)rec cap:panSem.code start=Yi ->reached QG.entry_call start Ya4 en ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec<=cap ->YeK cap(globals en).
Proof.
intros C Depth Cur Bound;destruct(YHk _ _ C Depth)as(_&actual&Name&fp&sp&Fp&Sp&Range).
rewrite Cur in Name;injection Name as<-;exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
Qed.
Theorem Yg3n input ctxt s0 k en site s args b ls rt addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ya4 en ->reached Ya4 en site s ->YJ site(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->scratchStart<=w2n addr ->YeK(w2n addr)(globals en) ->YfJ b(set_locals ls(dec_clock s))addr.
Proof.
intros D start Depth Within Here Enter Floor Order.
pose proof(reached_trans _ _ _ _ _ _ Depth Within)as At.
apply(Yg3J input ctxt s0 k site s args b ls rt addr D At Here Enter Floor).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
apply(Yg3Y(set_locals ls(dec_clock s))addr(proj1 Ms));split.
- intros x Push;pose proof Enter as(vs&_&L&_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)decoder_code L)as ->.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Within Here Enter)as Inside.
destruct(Yg3d en x(w2n addr)(Qaf.YN _ _(proj1 M)_ _ Depth)Order(reached_trans _ _ _ _ _ _ Inside Push))as(fp&sp&Fp&Sp&Range).
exists fp,sp;split;[exact Fp|split;[exact Sp|split;[lia|right;lia]]].
- intros de dv u dst val Listed Visit Dest Value.
pose proof Enter as(vs&_&L&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)decoder_code L)as ->.
exact(Yg3b input ctxt s0 k decoder_body(set_locals ls(dec_clock s))u de dv dst val addr D(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)Ms eq_refl((proj1(forallb_forall _ _))slice_descriptor_marks _ Listed)Visit Dest Value Floor).
Qed.
Example nonce_declaration:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem Yg3o input ctxt s0 k en entry site s f args b ls rt addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ya4 en ->reached Ya4 en YcL entry ->reached YcL entry site s ->YJ site f args ->QJ.entry_call s f args b ls rt ->scratchStart<=w2n addr ->YeK(w2n addr)(globals en) ->Yg3l site f b(set_locals ls(dec_clock s))addr ->YfJ b(set_locals ls(dec_clock s))addr.
Proof.
intros D start Depth Deleg Local Here Enter High Order Sites.
pose proof(reached_trans _ _ _ _ _ _ Deleg Local)as Within.
destruct(decide(f=strlit "decode_account_from_leaf"))as[->|Diff].
{ exact(Yg3n input ctxt s0 k en site s args b ls rt addr D Depth Within Here Enter High Order). }
specialize(Sites Diff);assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Depth Deleg)as Root.
destruct(bool_decide(f=strlit "increment_nonce"))eqn:Eq in Sites.
2:{ destruct(bool_decide(f=strlit "set_code"))eqn:Sc in Sites.
2:{ destruct(bool_decide(f=strlit "htab_set"))eqn:S in Sites.
2:{ destruct(bool_decide(f=strlit "recover_authority"))eqn:Rec in Sites;[|exact Sites].
apply bool_decide_spec in Rec;subst f;pose proof(reached_trans _ _ _ _ _ _ Root Local)as At.
assert(Fn:FLOOKUP Yi(strlit "recover_authority")=Some([(strlit "auth",One)],(YNm,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&Av&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _(Qaf.YN _ _ C _ _ At)Fn Look)as ->.
exact(Yfmq input ctxt s0 k _ addr D(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)High). }
apply bool_decide_spec in S;subst f;apply(Yfj0 input ctxt s0 k s args b ls rt addr D Enter(Ybz _ _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Root Local)Here Enter)High).
destruct(Yfi5 site)eqn:Mark;[exact(Yfi9 input ctxt s0 k entry site s args b ls rt D Root Local Mark Here Enter)|].
destruct(YfiF site)eqn:Rec;[exact(YfiG input ctxt s0 k entry site s args b ls rt D Root Local Rec Here Enter)|exact(Sites eq_refl eq_refl)]. }
apply bool_decide_spec in Sc;subst f.
destruct(YfVo entry s site args b ls rt(Qaf.YN _ _ C _ _ Root)Local Here Enter)as(-> &src&n&Src&Len&Small).
pose proof(Ybz _ _ _ _ _ _ _ _ _ Local Here Enter)as Inside.
apply(YfWR input ctxt s0 k entry _ n addr D Root Inside Len Small High).
{ split;[exact(Yfj8 input ctxt s0 k YfWP _ addr D(reached_trans _ _ _ _ _ _ Root Inside)High Sites)|intros de dv u dst v;exact(Yg3k input ctxt s0 k _ u de dv dst v addr src n D(reached_trans _ _ _ _ _ _ Root Inside)Src Len High)]. }
intros q u xs body loc sh Visit Call E.
exact(Yg3n input ctxt s0 k en q u xs body loc sh addr D Depth(reached_trans _ _ _ _ _ _ Deleg(reached_trans _ _ _ _ _ _ Inside Visit))Call E High Order). }
apply bool_decide_spec in Eq;subst f.
pose proof Enter as(vs&_&L&_);pose proof(Yal _ _ _ _ _ _ _ _ _(Qaf.YN _ _ C _ _(reached_trans _ _ _ _ _ _ Root Local))nonce_declaration L)as ->.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Local Here Enter)as Inside.
apply(YfW5 input ctxt s0 k _ addr D(reached_trans _ _ _ _ _ _ Root Inside)High).
apply(YfWD input ctxt s0 k entry _ addr D Root Inside High(Yfj8 input ctxt s0 k(Yh guestFn_increment_nonce)_ addr D(reached_trans _ _ _ _ _ _ Root Inside)High Sites)).
intros q u xs body loc sh Visit Call E.
exact(Yg3n input ctxt s0 k en q u xs body loc sh addr D Depth(reached_trans _ _ _ _ _ _ Deleg(reached_trans _ _ _ _ _ _ Inside Visit))Call E High Order).
Qed.
End QbQo.
Module Q4J.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import finite_map.
Import Qap QbJO QbQo QyN QY QJ Qaq Qaf QG Q0u QcK QbF9 QbFD QN QT QbFE Qak QF4.
Open Scope N_scope.
Local Opaque evaluate.
Theorem Yg3p {F}(en:state 64 F):code en=Yi ->Yfj6 YcL en ->forall site s f args b ls rt,reached YcL en site s ->YJ site f args ->Ybq6 f=true ->f<>strlit "keccak256" ->QJ.entry_call s f args b ls rt ->forall addr,Yg3l site f b(set_locals ls(dec_clock s))addr.
Proof.
intros C Layout site s f args b ls rt Visit Here Class Diff Enter addr.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Visit Here Enter)as Inside.
assert(Child:Yfj6 b(set_locals ls(dec_clock s))).
{ intros q u g xs body loc sh L H K E;exact(Layout _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Inside L)H K E). }
unfold Ybq6 in Class;apply existsb_exists in Class as(g&InG&Eq);apply bool_decide_spec in Eq;subst g.
cbn[List.map]in InG;destruct InG as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- intros _ _ _;exact(Layout site s _ args b ls rt Visit Here eq_refl Enter).
- intros _;exact Logic.I.
- intros _;destruct(YfVo _ _ _ _ _ _ _ C Visit Here Enter)as(-> &_);exact Child.
- intros _;pose proof Enter as(vs&_&L&_);pose proof(Yal _ _ _ _ _ _ _ _ _(YN _ _ C _ _ Visit)nonce_declaration L)as ->;exact Child.
- intros FalseEq;contradiction.
- contradiction.
Qed.
End Q4J.
Module QbQp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QG Qdg QbW QcT QaEv Qaf Qaq QaW QaH Qak QaEz Qaj Qab.
Local Opaque evaluate Yi guestAst.
Lemma Yg3q {F}(s t:state 64 F)v:evaluate(YbAV,s)=(Some(panSem.Return v),t) ->Yx t=Yx s.
Proof.
intro E;change(evaluate(panLang.Return(Var Global(strlit "journal_n")),s)=(Some(panSem.Return v),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(FLOOKUP _ _)in E;[|discriminate E].
destruct(_<=?_)in E;[injection E as _<-;reflexivity|discriminate E].
Qed.
Theorem Yg3r {F}(start en:state 64 F):code start=Yi ->reached QG.entry_call start Ya4 en ->exists prep,reached QG.entry_call start preparation prep/\reached preparation prep Ya4 en/\ Yx en=Yx prep.
Proof.
intros C Site;destruct depth_origins as((D&P) &Only).
destruct(Ygm _ _ _ D P QG.entry_call start en Ya4 C eq_refl eq_refl Site eq_refl)as(p&s&Seen&Edge& [Bad|(f&xs&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
assert(Inv:Ybqw p=true)by(destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_];exact Name).
pose proof(Yc7 _ _ _ _ _ C Seen Inv)as In;rewrite Only in In;destruct In as[<-|[]].
destruct checked_child_restore_parents as(_&_&_&_&A&B&D1&E&G).
destruct(YkM _ _ _ _ _ A C Seen eq_refl)as(u5&P5&X5).
destruct(YkM _ _ _ _ _ B C P5 eq_refl)as(u6&P6&X6).
destruct(YkM _ _ _ _ _ D1 C P6 eq_refl)as(u7&P7&X7).
destruct(YkM _ _ _ _ _ E C P7 eq_refl)as(u8&P8&X8).
exists u8;split;[exact P8|split].
- refine(reached_child _ _ _ _ _ _ _ Edge).
refine(reached_child _ _ _ _ _ _ _ X5).
refine(reached_child _ _ _ _ _ _ _ X6).
refine(reached_child _ _ _ _ _ _ _ X7).
exact(reached_child _ _ _ _ _ _(reached_root _ _)X8).
- assert(G5:Yx s=Yx u5)by(unfold YbAa in X5;inversion X5;subst;reflexivity).
assert(G6:Yx u5=Yx u6)by(unfold YbAb in X6;inversion X6;subst;reflexivity).
assert(G7:Yx u6=Yx u7).
{ pose proof(YN _ _ C _ _ P7)as Cu.
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(YbAV,One)))by(vm_compute;reflexivity).
unfold YbAc in X7;inversion X7;subst;match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>destruct En as(vs&Args&L&_);pose proof(Yal _ _ _ _ _ _ _ _ _ Cu Fn L)as Eq end.
- discriminate Eq.
- subst;match goal with H:evaluate(_,_)=(Some(panSem.Return _),_)|-_=>exact(Yg3q _ _ _ H)end. }
assert(G8:Yx u7=Yx u8)by(inversion X8;subst;reflexivity).
change(Yx s=Yx u8);now rewrite G5,G6,G7,G8.
Qed.
End QbQp.
Module QbQq.
Import QaH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf QU.
Import Parameters.
Import QG QbW Qaj.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbX QfF Qgk.
Import extra.
Import option.
Import asm.
Import list.
Import alist.
Import QgE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QU Qaj QaH QJ QfF QbX.
Import alist.
Import Qaf QG QgE QbW.
Import alignment.
Import extra.
Import Parameters SourceSemantics.
Import QBz Qgk QgE.
Import Qdg QbQp Q8P QaEv QbW QkY Qaf.
Theorem Yg3s {F}(start depth:state 64 F):code start=Yi ->reached QG.entry_call start Ya4 depth ->exists prep o ls rt child t msg,reached QG.entry_call start preparation prep/\ reached preparation prep Ya4 depth/\Yx depth=Yx prep/\ reached QG.entry_call start root_open o/\ QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]Yf3 ls rt/\ evaluate(Yf3,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) /\ prep=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\Ya o(strlit "msg")msg.
Proof.
intros C At;destruct(Yg3r start depth C At)as(prep&P&ToD&Same).
destruct preparation_origins as(_&Mid&Upper);destruct checked_child_restore_parents as(_&_&_&_&_&_&_&_&First).
destruct(YkM _ _ _ _ _ First C P eq_refl)as(v&Pv&Ev).
unfold QbW.after_open_site in Ev;inversion Ev;subst.
destruct(YkM _ _ _ _ _ Mid C Pv eq_refl)as(w&Pw&Ew).
unfold YQY in Ew;inversion Ew;subst.
match goal with Run:evaluate(Skip,_)=(None,_)|-_=>rewrite evaluate_eqn in Run;injection Run as<- end.
destruct(YkM _ _ _ _ _ Upper C Pw eq_refl)as(o&Ro&Edge).
pose proof(YN _ _ C _ _ Ro)as Co.
unfold root_open in Edge;inversion Edge;subst;match goal with Ent:QJ.entry_call o _ _ ?b ?ls ?rt|- _=>destruct(YedH o b ls rt Co Ent)as(Eb&msg&Msg)end.
- exfalso;assert(Mk:YbNk YQY=true)by(vm_compute;reflexivity).
rewrite Eb in Mk;vm_compute in Mk;discriminate Mk.
- subst;match goal with Sh:shape_of ?v=One|- _=>destruct(YfI v Sh)as(child& ->)end.
match goal with E:evaluate(Yf3,set_locals ?ls(dec_clock o))=(Some(panSem.Return(ValWord child)),?z),Ent:QJ.entry_call o _ _ _ ?ls ?rt|- _=>exists(set_var(strlit "child")(ValWord child)(set_locals(locals o)z)),o,ls,rt,child,z,msg end.
split;[exact P|split;[exact ToD|split;[exact Same|split;[exact Ro|split;[assumption|split;[assumption|auto]]]]]].
Qed.
End QbQq.
Module QbQr.
Import QaH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QU.
Import Parameters.
Import QG Qaj.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbX Qd7 QfF Qgk.
Import extra.
Import option.
Import asm.
Import list.
Import alist.
Import QgE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QU Qaj QaH QJ QfF QbX.
Import alist.
Import QG QgE.
Import alignment.
Import extra.
Import Parameters SourceSemantics.
Import QBz Qd7 Qgk QgE.
Import Qdg Q9H QkY QbQq Q9d Qg6 QaX Qa5.
Definition Yg3t {F}(start o:state 64 F)msg:=exists en site w,reached QG.entry_call start Ycq en/\Ya en(strlit "msg")msg/\ Yx o=Yx en/\reached Ycq en root_open o/\ reached QG.entry_call start site w/\Ya w(strlit "msg")msg/\Yx en=Yx w/\ (site=YfG \/(site=Ysd(strlit "process_message") /\exists wrapper c sc m,reached QG.entry_call start YhO wrapper/\follows_route Y2B YhO wrapper site w/\ In c[Yh5;YcT] /\reached QG.entry_call start c sc/\Ya sc(strlit "m")m/\ Ya wrapper(strlit "msg")m/\Yx wrapper=Yx sc)).
Theorem Yg3u {F}(start o:state 64 F)msg:code start=Yi ->reached QG.entry_call start root_open o ->Ya o(strlit "msg")msg ->Yg3t start o msg.
Proof.
intros C Ro Msg;destruct(Yedk start o msg C Ro Msg)as(en&Ren&Men&Gen&Path).
destruct(YbST _ _ _ _ _ start en msg process_callers C Ren Men)as(site&w&In&Rw&Mw&Gw).
exists en,site,w;do 7(split;[assumption|]).
destruct In as[<-|[<-|[]]];[left;reflexivity|right;split;[reflexivity|]].
destruct(YeX _ _ _ _ start w ordinary_route_checked C Rw)as(wrapper&R&Route).
destruct(YedI _ _ _ _ _ start wrapper route_callers C R)as(c&sc&m&I&Rc&Mc&Mw' &G).
exists wrapper,c,sc,m;auto 9.
Qed.
Theorem Yg3v {F}(start depth:state 64 F):code start=Yi ->reached QG.entry_call start Ya4 depth ->exists prep o ls rt child t msg,reached QG.entry_call start preparation prep/\ reached preparation prep Ya4 depth/\Yx depth=Yx prep/\ reached QG.entry_call start root_open o/\ QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]Yf3 ls rt/\ evaluate(Yf3,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) /\ prep=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\Ya o(strlit "msg")msg/\Yg3t start o msg.
Proof.
intros C At;destruct(Yg3s start depth C At)as(prep&o&ls&rt&child&t&msg&P&Path&Same&Ro&E&Run&Bound&Arg).
exists prep,o,ls,rt,child,t,msg;do 8(split;[assumption|]);exact(Yg3u start o msg C Ro Arg).
Qed.
End QbQr.
Module QbQs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qaa QBz QbP1 QaH Qag Qj1 Qai Qof QZ QgE QJ Qaf QG Qaj QQ QN QT QfF QbX Qae Qah QU Qaw QzZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yg3w input ctxt s0 k o ls rt t child(depth:state 64 HostMemory.HostMemory)lower msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start root_open o ->QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]Yf3 ls rt ->evaluate(Yf3,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->Yx depth=Yx t ->Ya o(strlit "msg")msg ->Yg05 o msg ->Yl depth child 112=Word msg/\Yg05 depth msg.
Proof.
intros D start U P Ro Enter Run Time Same Arg(key&hp&H&Sized&Base&End&Slot).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
set(en:=set_locals ls(dec_clock o))in*.
assert(V:reached QG.entry_call start Yf3 en).
{ eapply reached_child;[exact Ro|unfold root_open;apply bound_run with(rt:=rt);exact Enter]. }
pose proof(YY6 en t _ Run)as Step.
destruct(Y8d start en(lower+1)Map(Yaa _ _ _ D)U P V ltac:(lia))as(h&fp&sp& (Ptr&_) &_&Cap&_).
change(FLOOKUP(globals o)(strlit "heap_ptr")=Some(ValWord h))in Ptr.
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
destruct(YRZ input ctxt s0 k o ls rt t child lower D U P Ro Enter Run Time msg Arg ltac:(lia))as(Field&Keep).
assert(C:code o=Yi)by exact(YN QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _ Ro).
pose proof(Yao _ _ opening_heap_table(Yf3,set_locals ls(dec_clock o))C opening_heap_check _ t Run)as Heap.
assert(M:memory depth=memory t)by exact(f_equal fst Same).
assert(G:globals depth=globals t)by exact(f_equal snd Same).
split;[unfold Yl;rewrite M;exact Field|].
exists key,hp;split;[unfold Yn;rewrite G,Heap;exact H|].
split;[exact Sized|split;[exact Base|split;[exact End|]]].
unfold Yl;rewrite M,Keep;[exact Slot|].
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QbQs.
Module QbQt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QaH Qai Qof QZ QJ Qaf QG Qaj QQ QN QT QfF QbX Qah QU Q9x QbB Qaw QqE Qaa QaX Qqs QLa Qkf QyH Qvl Qg6 Qd7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yg3x input ctxt s0 k sc e w(o:state 64 HostMemory.HostMemory)msg lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yh5 sc ->lower<=clock sc ->Ya sc(strlit "m")msg ->reached QG.entry_call start YhO e ->Ya e(strlit "msg")msg ->Yx e=Yx sc ->follows_route Y2B YhO e(Ysd(strlit "process_message"))w ->memory o=memory w ->exists te,YhR o msg te.
Proof.
intros D start U P Rc Time Mc Re Me Same Route MemO.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YKb start sc msg lower M(Yaa _ _ _ D)Rc U P Time Mc)as(ptr&_&Region&Field).
destruct(Yd2J input ctxt s0 k sc msg lower D Rc U P Time Mc)as(te&_&TEnd&MEnd&E&Z).
assert(Gl:globals e=globals sc)by exact(f_equal snd Same).
assert(Mem:memory e=memory sc)by exact(f_equal fst Same).
pose proof(Y38 sc e msg Gl Region)as Reg.
assert(C:code e=Yi)by exact(YN _ _(proj1 M)_ _ Re).
change(follows_route(YpR++[seq_first;conditional_no])YhO e(Ysd(strlit "process_message"))w)in Route.
destruct(YHH _ _ _ _ _ _ Route)as(r&mid&Pre&Tail).
assert(Cell:Yl e msg 24=Word ptr)by(unfold Yl;rewrite Mem;exact Field).
destruct(YTc e mid r msg ptr C Me Reg Cell Pre)as(-> &_).
pose proof(YedU _ _ _ Tail)as ->.
destruct Reg as(hp&fp&sp&Ptr&Ord&Ext).
destruct(YN5 e mid Yd9 hp fp sp C Ptr Ord Pre)as(_&_&_&Keep).
exists te;split;[exact MEnd|split;[exact TEnd|]].
split;unfold Yl;rewrite MemO,Keep,Mem;[exact E|rewrite Yq by(pose proof(w2n_lt hp);lia);lia|exact Z|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
Qed.
End QbQt.
Module QbQu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QaH Qai Qof QgE QJ Qaf QG Qaj QN QT QfF QbX QU QaX Qa5 Qg6 Qd7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbQt Q9d QaNl QaKu QaI.
Definition Yg3y {F}(start o:state 64 F)msg:=exists en w,reached Ycq en root_open o/\Yx o=Yx w/\ ((reached QG.entry_call start YfG w/\Ya w(strlit "msg")msg/\reached YfG w Ycq en) \/ (exists sc e,reached QG.entry_call start YcT sc/\Ya sc(strlit "m")msg/\ reached YcT sc YhO e/\Ya e(strlit "msg")msg/\Yx e=Yx sc/\ follows_route Y2B YhO e(Ysd(strlit "process_message"))w/\ reached(Ysd(strlit "process_message"))w Ycq en)).
Theorem Yg3z input ctxt s0 k o msg lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start root_open o ->lower<=clock o ->Ya o(strlit "msg")msg -> (exists te,YhR o msg te) \/Yg3y start o msg.
Proof.
intros D start U P Ro Time Omsg.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Yedk start o msg C Ro Omsg)as(en&Ren&Men&Gen&Path).
destruct(Yedl _ _ _ _ _ start en process_callers C Ren)as(site&w&m&I&Rw&Mw&Me&Gw&Pw).
unfold Ya in Me,Men;rewrite Men in Me;injection Me as<-.
assert(Data:Yx o=Yx w)by exact(eq_trans Gen Gw).
destruct I as[<-|[<-|[]]];[right;exists en,w;split;[exact Path|split;[exact Data|left;auto]]|].
destruct(YeX _ _ _ _ start w ordinary_route_checked C Rw)as(e&Re&Route).
destruct(Yedl _ _ _ _ _ start e route_callers C Re)as(c&sc&m&I&Rc&Mc&Msg&Gc&Pc).
pose proof(YcTH _ _ _ _(strlit "msg")e w ordinary_route_checked(proj1 msg_routes_keep_pointer)(YN _ _ C _ _ Re)Route)as L.
unfold Ya in Mw,Msg;rewrite Mw,Msg in L;injection L as ->.
destruct I as[<-|[<-|[]]].
- left;apply(Yg3x input ctxt s0 k sc e w o _ lower D U P Rc);[|exact Mc|exact Re|exact Msg|exact Gc|exact Route|exact(f_equal fst Data)].
pose proof(YcIE _ _ _ _ _ _ _(reached_root _ _)Route)as Steps.
pose proof(Yas _ _ _ _ Pc);pose proof(Yas _ _ _ _ Steps);pose proof(Yas _ _ _ _ Pw);pose proof(Yas _ _ _ _ Path);lia.
- right;exists en,w;split;[exact Path|split;[exact Data|right;exists sc,e;auto 8]].
Qed.
End QbQu.
Module QbQv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QbP1 QaH Qof QgE QJ QG QN QT QfF QbX QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qgk QbQu QzZ.
Definition Yg40 {F}(start:state 64 F)lower:=forall o msg,reached QG.entry_call start root_open o ->lower<=clock o ->Ya o(strlit "msg")msg ->Yg3y start o msg ->(exists te,YhR o msg te) \/Yg05 o msg.
End QbQv.
Module QbQw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QBz QbW QaH QgE QJ Qaf QG QN QT QfF QbX QU QzZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaEv Q8P QkY.
Theorem Yg41 {F}(start prep:state 64 F):code start=Yi ->reached QG.entry_call start preparation prep ->exists o ls rt child t msg,reached QG.entry_call start root_open o/\ QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]Yf3 ls rt/\ evaluate(Yf3,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) /\ prep=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\Ya o(strlit "msg")msg.
Proof.
intros C P.
destruct preparation_origins as(_&Mid&Upper);destruct checked_child_restore_parents as(_&_&_&_&_&_&_&_&First).
destruct(YkM _ _ _ _ _ First C P eq_refl)as(v&Pv&Ev).
unfold QbW.after_open_site in Ev;inversion Ev;subst.
destruct(YkM _ _ _ _ _ Mid C Pv eq_refl)as(w&Pw&Ew).
unfold YQY in Ew;inversion Ew;subst.
match goal with Run:evaluate(Skip,_)=(None,_)|-_=>rewrite evaluate_eqn in Run;injection Run as<- end.
destruct(YkM _ _ _ _ _ Upper C Pw eq_refl)as(o&Ro&Edge).
pose proof(YN _ _ C _ _ Ro)as Co.
unfold root_open in Edge;inversion Edge;subst;match goal with Ent:QJ.entry_call o _ _ ?b ?ls ?rt|- _=>destruct(YedH o b ls rt Co Ent)as(Eb&msg&Msg)end.
- exfalso;assert(Mk:YbNk YQY=true)by(vm_compute;reflexivity).
rewrite Eb in Mk;vm_compute in Mk;discriminate Mk.
- subst;match goal with Sh:shape_of ?v=One|- _=>destruct(YfI v Sh)as(child& ->)end.
match goal with E:evaluate(Yf3,set_locals ?ls(dec_clock o))=(Some(panSem.Return(ValWord child)),?z),Ent:QJ.entry_call o _ _ _ ?ls ?rt|- _=>exists o,ls,rt,child,z,msg end.
split;[exact Ro|split;[assumption|split;[assumption|auto]]].
Qed.
End QbQw.
Module QbQx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QbP1 QaH Qai Qof QZ QJ QG Qaj QN QT QfF QbX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbQs Qgk QaG QbQu QzZ QbQv QbQw.
Theorem Yg42 input ctxt s0 k prep(depth:state 64 HostMemory.HostMemory)lower ev msg te count:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Yg40 start(lower+1) ->reached QG.entry_call start preparation prep ->lower<=clock prep ->Yx depth=Yx prep ->YF depth ev ->Yl depth ev 112=Word msg ->Yl depth msg 8=Word te ->Yl depth te 152=Word count ->count<>n2w 0 ->Yg05 depth msg.
Proof.
intros D start U P Cases At Time Same Active Message Env Count Pos.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Yg41 start prep C At)as(o&ls&rt&child&t&m&Ro&Enter&Run& -> &Named).
change(lower<=clock t)in Time;rename Time into T.
change(Yx depth=Yx t)in Same.
destruct(Y3K input ctxt s0 k o ls rt t child lower D U P Ro Enter Run T)as(_&_&Ev&_).
assert(G:globals depth=globals t)by exact(f_equal snd Same).
unfold YF in Active;rewrite G,Ev in Active;injection Active as<-.
pose proof(YY6 _ _ _ Run)as Step.
change(clock t<clock o-1)in Step.
assert(To:lower+1<=clock o)by lia.
assert(Choice:(exists env,YhR o m env) \/Yg05 o m).
{ destruct(Yg3z input ctxt s0 k o m(lower+1)D U P Ro To Named)as[Empty|Ordinary];[now left|exact(Cases o m Ro To Named Ordinary)]. }
destruct Choice as[(env&Empty)|Recipient].
- destruct(Yd2H input ctxt s0 k o ls rt t child lower D U P Ro Enter Run T m env Named Empty)as(Link&_&_&E&Z).
assert(M:memory depth=memory t)by exact(f_equal fst Same).
unfold Yl in Message,Env,Count;rewrite M in Message,Env,Count.
unfold Yl in Link,E,Z;rewrite Link in Message;injection Message as<-.
rewrite E in Env;injection Env as<-;rewrite Z in Count;injection Count as<-;contradiction.
- destruct(Yg3w input ctxt s0 k o ls rt t child depth lower m D U P Ro Enter Run T Same Named Recipient)as(Link&Words).
rewrite Link in Message;injection Message as<-;exact Words.
Qed.
End QbQx.
Module QPu.
Import Base.
Import words.
Import panSem.
Import QZ Qek QaR.
Definition YOX {F}(s:state 64 F)(bs tx msg fence first:word 64):Prop:=exists from(regions:word 64->N->Prop),Yl s msg 16=Word from/\Ycg 20 regions from/\ Y7 s bs tx msg fence first regions.
Import Qby Qzh Qaa.
Open Scope N_scope.
Lemma Yg43 {F}(s t:state 64 F)bs tx msg fence first h top:YOX s bs tx msg fence first ->table_heap_frame s t h top ->w2n msg+176<=w2n h ->YOX t bs tx msg fence first.
Proof.
intros(sender&regions&Cell&Query&Group)Frame Limit.
pose proof Group as(h0&os&fs&ws&H0&A&_).
pose proof(eq_trans(eq_sym H0)(table_heap_before _ _ _ _ Frame))as Eq;injection Eq as<-.
exists sender,regions;split.
- unfold Yl;rewrite(table_older_words _ _ _ _ Frame);[exact Cell|rewrite Yq by(pose proof(w2n_lt h0);lia);lia].
- split;[exact Query|exact(YHm s t bs tx msg fence first h0 top regions Group H0(table_heap_after _ _ _ _ Frame) (table_heap_aligned _ _ _ _ Frame) (table_heap_span _ _ _ _ Frame) (table_block_pointer _ _ _ _ Frame) (table_transaction_pointer _ _ _ _ Frame)(table_memory_domain _ _ _ _ Frame)(table_byte_order _ _ _ _ Frame)(table_older_words _ _ _ _ Frame))].
Qed.
End QPu.
Module QIT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QvB Qcx Qas Qan Qae QG QJ Qa5 QU QT.
Open Scope N_scope.
Import Qev QTr QKG QJS Qmv Qb3d QZ.
Definition Yg44 {F}(e:state 64 F)(bs:word 64):=exists tx key,Ya e(strlit "tx")tx/\Yl e tx 152=panSem.Word key/\ (key=n2w 0 \/w2n YG<=w2n key/\w2n key+20<=w2n bs).
Lemma Yg45 {F}(e site:state 64 F)msg bs:Yek0 site msg(Yemp e) ->Yg44 e bs ->Yek0 site msg(fun key=>key=n2w 0 \/sourceBase<=w2n key/\w2n key+20<=w2n bs).
Proof.
intros(key&Target&Dest&Safe&FromTx)(tx&actual&Named&Cell&Range).
specialize(FromTx tx Named);rewrite Cell in FromTx;injection FromTx as<-.
exists actual;split;[exact Target|split;[exact Dest|]];destruct Range as[Zero|Range];[now left|].
destruct Safe as[Zero|Low];[now left|right;lia].
Qed.
Import QxM QhN Qdw QaD Qof QZ QPu.
Definition YQi {F}(start site:state 64 F)bo arr pl rows n bs c protected:=exists tx log buf directory floor fence e,reached QG.entry_call start YeH e/\reached YeH e YcT site/\Yn e fence/\ FLOOKUP(globals site)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals site)Ybm=Some(ValWord buf) /\ w2n buf+64<=w2n tx/\w2n arr+128<=floor/\ Ya6 site bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YgU site bs pl rows n bo arr tx log buf c directory floor(w2n fence) /\ Yfo4 site bs pl rows n bo arr tx log buf c directory floor fence/\ (forall msg first,YPl site msg fence first ->YaV site bs tx msg fence first(YOr(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)protected arr) /\Yej7 site bs tx fence/\storage_before site tx fence) /\ exists msg first,Ya site(strlit "m")msg/\YPl site msg fence first/\(exists gas,Yl site msg 40=Word gas/\w2n gas<=16777216) /\YOX site bs tx msg fence first/\(Yl site msg 24=Word(n2w 0) ->YhR site msg fence) /\Yek0 site msg(fun key=>key=n2w 0 \/sourceBase<=w2n key/\w2n key+20<=w2n bs).
Lemma Yg46 {F}(start site:state 64 F)bo arr pl rows n bs c protected msg:YQi start site bo arr pl rows n bs c protected ->Ya site(strlit "m")msg ->exists gas,Yl site msg 40=Word gas/\w2n gas<=16777216.
Proof.
intros(tx&log&buf&dir&floor&fence&e&_&_&_&_&_&_&_&_&_&_&_&m&first&Named&_&Cap&_)Ptr.
unfold Ya in Named,Ptr;rewrite Ptr in Named;injection Named as<-;exact Cap.
Qed.
End QIT.
Module QbQy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QbP1 QaH Qai Qof QZ QJ Qaf QG Qaj QQ QN QT QfF QbX Qae Qad QU Q9x QbB QqE Qaa QaX Qa5 Qkf Qvl Qg6 Qd7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QY QbB Qzr Qxu QIT Qmv.
Local Lemma Yg47(key:word 64):sourceBase<=w2n key ->key<>n2w 0.
Proof. intros Low ->;vm_compute in Low;intuition congruence. Qed.
Theorem Yg48 {F}(start sc e w o:state 64 F)msg lower bo arr pl rows n bs c protected:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YcT sc ->lower<=clock sc ->Ya sc(strlit "m")msg ->YQi start sc bo arr pl rows n bs c protected ->reached YcT sc YhO e ->Yx e=Yx sc ->follows_route Y2B YhO e(Ysd(strlit "process_message"))w ->Yx o=Yx w -> (exists te,YhR o msg te) \/Yg05 o msg.
Proof.
intros M B U P Rc Time Mc Cat Entry G0 Route Out.
destruct Cat as(tx&log&buf&dir&floor&fence&anchor&_&_&_&_&_&_&_&_&_&_&Install&mv&first&Named&Warm&_&_&Empty&key&Target& (Dest&_) &Safe).
unfold Ya in Named,Mc;rewrite Mc in Named;injection Named as<-.
destruct(Install msg first Warm)as((top&old&fresh&warm&H&A&Cap&Bs&Tx&Fence&Msg&Top&_) &_).
assert(Reg:Yqk sc msg).
{ apply(Ybed start sc msg M);[|exact Rc|exact Mc].
intros en R Before;eapply(YNg start lower M B U P);[right;reflexivity|exact R|lia]. }
destruct(Y38 sc e msg(f_equal snd G0)Reg)as(hp&fp&sp&Ptr&Ord&Ext).
assert(Me:memory e=memory sc)by exact(f_equal fst G0).
assert(Ge:globals e=globals sc)by exact(f_equal snd G0).
pose proof(proj1 Ptr)as He;unfold Yn in H;rewrite Ge,H in He;injection He as<-.
assert(C:code e=Yi)by exact(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Rc Entry)).
change(follows_route(YpR++[seq_first;conditional_no])YhO e(Ysd(strlit "process_message"))w)in Route.
destruct(YHH _ _ _ _ _ _ Route)as(r&mid&Pre&Tail).
destruct(YV7 e mid r C Pre)as(_& ->).
pose proof(YedU _ _ _ Tail)as ->.
destruct(YN5 e mid Yd9 top fp sp C Ptr Ord Pre)as(New&_&Grow&Keep).
assert(Mo:memory o=memory mid)by exact(f_equal fst Out).
assert(Go:globals o=globals mid)by exact(f_equal snd Out).
destruct Safe as[Zero|(Low&High)].
- left;rewrite Zero in Target;destruct(Empty Target)as(Sized&Gap&Link&Z).
exists fence;split;[exact Sized|split;[exact Gap|]];split;unfold Yl;rewrite Mo,Keep,Me; [exact Link|rewrite Yq by(pose proof(w2n_lt top);lia);lia|exact Z|rewrite Yq by(pose proof(w2n_lt top);lia);lia].
- assert(Ne:key<>n2w 0)by exact(Yg47 key Low).
right;exists key,(Yac top(n2w 96));split;[unfold Yn;rewrite Go;exact(proj1 New)|].
split;[lia|split;[exact Low|split;[lia|]]];unfold Yl;rewrite Mo,Keep,Me;[exact(Dest Ne)|].
rewrite Yq by(pose proof(w2n_lt top);lia);lia.
Qed.
End QbQy.
Module Qr2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QbP1 QaH Qai Qof QZ QJ QG Qaj QQ QN QT QfF QbX Qae QU QaX Qa5 Qd7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaI Qxu QIT Qmv.
Import QbQy QbQv.
Definition Yg49 {F}(start:state 64 F)lower:=forall sc,reached QG.entry_call start YcT sc ->lower<=clock sc ->exists bo arr pl rows n bs c protected,YQi start sc bo arr pl rows n bs c protected.
Definition Yg4A {F}(start:state 64 F)lower:=forall w msg,reached QG.entry_call start YfG w ->lower<=clock w ->Ya w(strlit "msg")msg -> (exists te,YhR w msg te) \/Yg05 w msg.
Lemma Yg4B {F}(s t:state 64 F)msg:Yx t=Yx s ->Yg05 s msg ->Yg05 t msg.
Proof.
intros D(key&hp&H&Msg&Low&High&Slot).
exists key,hp;split;[unfold Yn;rewrite(f_equal snd D:globals t=globals s);exact H|].
split;[exact Msg|split;[exact Low|split;[exact High|unfold Yl;rewrite(f_equal fst D:memory t=memory s);exact Slot]]].
Qed.
Theorem Yg4C {F}(start:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yg49 start lower ->Yg4A start lower ->Yg40 start lower.
Proof.
intros M B U P Catalog Create o msg Ro Time Name(en&w&Path&Same& [Creation|Call]).
pose proof(Yas _ _ _ _ Path)as ToOpen.
- destruct Creation as(Rw&Mw&Pw);pose proof(Yas _ _ _ _ Pw).
destruct(Create w msg Rw ltac:(lia)Mw)as[(te&Empty)|Words].
+left;exists te;unfold YhR,Yl;rewrite(f_equal fst Same:memory o=memory w);exact Empty.
+right;exact(Yg4B w o msg Same Words).
- destruct Call as(sc&e&Rc&Mc&Entry&Me&G&Route&Pw).
pose proof(Yas _ _ _ _ Path);pose proof(Yas _ _ _ _ Pw);pose proof(YPO _ _ _ _ _ Route);pose proof(Yas _ _ _ _ Entry).
assert(T:lower<=clock sc)by lia.
destruct(Catalog sc Rc T)as(bo&arr&pl&rows&n&bs&c&prot&Cat).
exact(Yg48 start sc e w o msg lower bo arr pl rows n bs c prot M B U P Rc T Mc Cat Entry G Route Same).
Qed.
End Qr2.
Module Qdj.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import finite_map.
Import QbP1 QaG Qap QbNF QbJO QyN QJ Q0u QcK QbFD QT QbFE Qdg QZ QPj QF4.
Open Scope N_scope.
Local Opaque evaluate.
Import Q4J Q17 QbP1 Q0u QaH.
Definition depth_authorizations {F}(en:state 64 F):=forall ev msg te count,YF en ev ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->Yl en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->Yl en msg 8=panSem.Word te ->Yl en te 152=panSem.Word count ->count<>n2w 0 ->forall entry,reached Ya4 en YcL entry ->Yg05 en msg/\Yfum entry.
End Qdj.
Module QbQz.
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
Import Qaa QsK Qc0 QKJ Qta Qap Qrv QJ Qaf QN QT Qk2 QzW SiteTracker QcI Qs9 Qs1.
Open Scope N_scope.
  Fixpoint ev_stores_avoid_handles_buf(se:senv)(p:prog 64):bool:=match p with|Seq a b|If _ a b=>ev_stores_avoid_handles_buf se a&&ev_stores_avoid_handles_buf se b|While _ b=>ev_stores_avoid_handles_buf se b|Dec key sh _ b|DecCall key sh _ _ b=>ev_stores_avoid_handles_buf((key,sh)::se)b|Call(Some(_,Some(_,(key,b))))_ _=>ev_stores_avoid_handles_buf(srem key se)b|Store dst value=>match Ykr dst with|None=>true|Some offset=>match vsize se value with|Some count=>(w2n offset+8*count<=?8) || ((48<=?w2n offset) && (w2n offset+8*count<=?168)) || ((184<=?w2n offset) && (w2n offset+8*count<=?232)) || ((240<=?w2n offset) && (w2n offset+8*count<=?280)) |None=>false end end|_=>true end.
Local Lemma Yg4D {F} p(s:state 64 F)q u se:ev_stores_avoid_handles_buf se p=true ->sok se s ->lchild p s q u ->exists se',ev_stores_avoid_handles_buf se' q=true/\sok se' u.
Proof.
intros Check Shape Step;destruct Step;cbn[ev_stores_avoid_handles_buf]in Check.
- exists((x,sh)::se);split;[exact Check|exact(YGS _ _ _ _ _ Shape(eq_sym H0))].
- exists se;apply andb_true_iff in Check;tauto.
- exists se;apply andb_true_iff in Check as[_ Right];split;[exact Right|].
exact(sok_SP se s u Shape(YHo(p,s)None u H(or_introl eq_refl))).
- exists se;apply andb_true_iff in Check as[Left Right];split;[destruct(negb _);assumption|exact Shape].
- exists se;exact(conj Check Shape).
- exists se;split;[exact Check|].
exact(sok_SP se(dec_clock s)u Shape(YHo(p,dec_clock s)r u H2 ltac:(destruct H3 as[->| ->];[left|right;right];reflexivity))).
- exists(srem key se);split;[exact Check|].
apply(Ydhl se s _ key Shape);intros x Apart.
rewrite Yhx by(intro Eq;apply Apart;exact(eq_sym Eq));reflexivity.
- exists((key,sh)::se);split;[exact Check|].
exact(YGS se(set_locals(locals s)u)key sh val Shape H1).
Qed.
Local Lemma Yg4E {F} root(start s:state 64 F)se p:ev_stores_avoid_handles_buf se root=true ->sok se start ->lreach root start p s ->exists se',ev_stores_avoid_handles_buf se' p=true/\sok se' s.
Proof.
intros Check Shape At.
induction At as[|a u b t Path[se' [Ok Exact]]Edge];[exists se;auto|].
exact(Yg4D a u b t se' Ok Exact Edge).
Qed.
Theorem Yg4F {F} root(start s:state 64 F)se dst value offset v:ev_stores_avoid_handles_buf se root=true ->sok se start ->lreach root start(Store dst value)s ->Ykr dst=Some offset ->eval s value=Some v ->w2n offset+8*LENGTH(flatten v)<=8 \/ (48<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=168) \/ (184<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=232) \/ (240<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=280).
Proof.
intros Check Shape At Offset Value.
destruct(Yg4E root start s se _ Check Shape At)as(se' &Test&Exact).
cbn[ev_stores_avoid_handles_buf]in Test;rewrite Offset in Test.
destruct(vsize se' value)as[count|]eqn:Size;[|discriminate Test].
rewrite(Ydhe se' s value v count Exact Value Size).
rewrite !orb_true_iff, !andb_true_iff, !N.leb_le in Test;tauto.
Qed.
Local Example precompile_handle_table_buf:forallb(fun item=>negb(Y30(fst item)) ||ev_stores_avoid_handles_buf(fst(snd item))(fst(snd(snd item))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
Local Strategy opaque[Y30].
Local Lemma Yg4G {F}(s:state 64 F)f args body ls rt:code s=Yi ->Y30 f=true ->QJ.entry_call s f args body ls rt ->ev_stores_avoid_handles_buf(params f)body=true.
Proof.
intros Code Reach(vs&Args&Lookup&Tick).
unfold lookup_code in Lookup;rewrite Code in Lookup.
destruct(FLOOKUP Yi f)as[[ps[p result_shape]]|]eqn:D;[|discriminate Lookup].
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
pose proof(proj1(forallb_forall _ _)precompile_handle_table_buf _(Qs9.guest_table_in _ _ D))as Checked.
cbn[fst snd]in Checked;rewrite Reach in Checked.
unfold params;rewrite D;exact Checked.
Qed.
Import QFE Q9l.
Theorem Yg4H {F}
(caller u:state 64 F)f args body ls rt e value offset dst v ev off:code caller=Yi ->Yqy f=true ->QJ.entry_call caller f args body ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->reached body(set_locals ls(dec_clock caller))(Store e value)u ->YH ev ->(off=24 \/off=32 \/off=40) ->Ykr e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->misses_words(ev+n2w off)%w dst(flatten v).
Proof.
intros Code Name Entry Active Visit Record Outside Offset Address Value.
pose proof(YEF caller f args body ls rt ev Code Name Entry Active _ _ Visit)as At.
rewrite(Yd9U u e offset ev dst Offset At Address).
assert(Safe:w2n offset+8*LENGTH(flatten v)<=8 \/ (48<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=168) \/ (184<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=232) \/ (240<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=280)).
{
destruct(YOu body(set_locals ls(dec_clock caller))_ _ Visit)as[Within|(p&s&g&actual&b&als&art&Site&Here&Call&Within)].
- exact(Yg4F body(set_locals ls(dec_clock caller))u(params f)e value offset v(Yg4G caller f args body ls rt Code(YeR5 f Name)Entry) (entry_sok caller f args body ls rt Code Entry)Within Offset Value).
- assert(Cs:code s=Yi).
{ exact(YN body(set_locals ls(dec_clock caller))Code p s Site). }
pose proof(YeR6 caller f args body ls rt Code Name Entry p s g actual Site Here)as Reach.
exact(Yg4F b(set_locals als(dec_clock s))u(params g)e value offset v(Yg4G s g actual b als art Cs Reach Call) (entry_sok s g actual b als art Cs Call)Within Offset Value). }
pose proof(proj1(proj2 Record))as Bound.
change scratchEnd with 2965299200 in Bound.
rewrite LENGTH_length in Safe.
apply YdI9;rewrite !Yq by(change(dimword 64)with 18446744073709551616;lia).
- change(dimword 64)with 18446744073709551616;lia.
- lia.
Qed.
End QbQz.
Module QmV.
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
Import QKJ Qta Qap Qrv QJ QN QT Qk2 SiteTracker QcI Qs9 QzX QbI Qaq.
Open Scope N_scope.
Import Qays QFE.
  Import QQi QbQz.
  Definition Yg4I(ev a:word 64) :=YeRV ev a \/(exists off, (off=24 \/off=32 \/off=40) /\ a=(ev+n2w off)%w).
Theorem Yg4J {F}
(caller u:state 64 F)f args body ls rt e value offset dst v ev a:code caller=Yi ->Yqy f=true ->QJ.entry_call caller f args body ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->reached body(set_locals ls(dec_clock caller))(Store e value)u ->YH ev ->Yg4I ev a ->Ykr e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->misses_words a dst(flatten v).
Proof.
intros C Family Entry Active Reach Fr[Old|(i&Off& ->)]Offset Address Value.
- exact(YeRW caller u f args body ls rt e value offset dst v ev a C Family Entry Active Reach Fr Old Offset Address Value).
- exact(Yg4H caller u f args body ls rt e value offset dst v ev i C Family Entry Active Reach Fr Off Offset Address Value).
Qed.
Theorem Yg4K {F}
summary(caller:state 64 F)f args body ls rt ev a:code caller=Yi ->Yqy f=true ->QJ.entry_call caller f args body ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yg4I ev a ->let en:=set_locals ls(dec_clock caller)in(forall b entry dst value s ptr v,act summary body en b entry(Store dst value)s ->Ykr dst=None ->eval s dst=Some(ValWord ptr) ->eval s value=Some v ->w2n ptr+8*LENGTH(flatten v)<=scratchStart) -> (forall b entry dst value s ptr,act summary body en b entry(StoreByte dst value)s ->eval s dst=Some(ValWord ptr) ->w2n ptr+1<=scratchStart) -> (forall b entry site s g actual pc ls0 sh0,act summary body en b entry site s ->YJ site g actual ->summary g=true ->QJ.entry_call s g actual pc ls0 sh0 ->YpO a s pc ls0) ->YpO a caller body ls.
Proof.
intros Code Name Entry Active Record Above Outside en Raw Bytes Called r t Run Flow.
refine(YeR3 summary body en a Code(checked_callee _ _ _ _ _ _ Code Entry) (YeR7 caller f args body ls rt Code Name Entry)_ Called r t Run _).
- intros b entry p s At.
destruct p;try exact Logic.I.
+intros dst v Address Value.
destruct(Ykr e)as[offset|]eqn:Place.
*exact(Yg4J caller s f args body ls rt e e0 offset dst v ev a Code Name Entry Active(Yk1 _ _ _ _ _ _ _ At)Record Outside Place Address Value).
*apply Y1M.
pose proof(Raw b entry e e0 s dst v At Place Address Value);lia.
+intros dst Address Same;apply(f_equal w2n)in Same.
unfold byte_align in Same;rewrite w2n_align in Same.
change(w2n a=w2n dst/8*8)in Same.
pose proof(Bytes b entry e e0 s dst At Address);lia.
- destruct r as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
Import QzX QG0 QBx Qayt Qr8 QdF Qf2 Qea Qap QbI QcI Qq3 SiteEm QJ QN QT.
Import QLB.
Local Example buffer_read_quiet:YeU(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example scratch_narrow:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Theorem Yg4L {F}(s:state 64 F)f args body ls rt ev a rs:code s=Yi ->YAz f=true ->QJ.entry_call s f args body ls rt ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yg4I ev a ->wreq1 f args=Some rs -> (forall e n addr,In(e,n)rs ->eval s e=Some(ValWord addr) ->w2n addr+n<=scratchStart) ->YpO a s body ls.
Proof.
intros Code Standard Entry Active Record Above Outside Need Fits.
destruct Outside as[Old|(off&Handle& ->)].
{ exact(YeRY s f args body ls rt ev a rs Code Standard Entry Active Record Above Old Need Fits). }
set(a:= (ev+n2w off)%w)in*.
unfold YAz in Standard;repeat rewrite orb_true_iff in Standard.
destruct Standard as[[Heap|Scalar]|Mem].
- intros r t Run _;exact(YeRJ s t f args body ls rt r Code Heap Entry Run a).
- apply(YHM s f args body ls rt a Code Entry).
exact(YeRT s f args body ls rt scratchStart rs(YsY _ _ Scalar)Code Entry Need Fits(N.le_refl _)ltac:(pose proof scratch_narrow;lia)a Above).
- apply YsY in Mem;cbn[map In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[]]]]].
+apply(YHM s _ args body ls rt a Code Entry).
exact(Ydip s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+apply(YHM s _ args body ls rt a Code Entry).
exact(Ydiq s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+intros r t Run Flow.
destruct(YcD s t(strlit "buffer_read")args body ls rt r Code buffer_read_quiet Entry Run Flow)as(ret& ->).
exact(proj2(Ydis s t args body ls rt ret scratchStart rs Code Entry Need Fits scratch_narrow Run)a Above).
+intros r t Run Flow.
refine(YeRK s t args body ls rt r ev Code Active Entry Run Flow a _ _).
all:intro Eq;apply(f_equal w2n)in Eq;unfold a in Eq;rewrite !YxH in Eq by(destruct Record as(_&Room&_);unfold scratchEnd in Room;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QmV.
Module QbR0.
Import QQi.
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
Import Qf9 QzE QZE QBx Qk2 QEO QMt Qta Qv3 QFE QLB QLY QzX Qap QG QJ Qaq Qaf QN QT.
Open Scope N_scope.
Local Opaque evaluate.
Import QbBs QmV.
Local Example batch1_call_check_bf:forallb(fun r=>YVp isW1(Qf9.bodyof r)(rootS r)YAz)closed=true.
Proof. vm_compute;reflexivity. Qed.
Local Example batch4_call_check_bf:YVp isW3(Qf9.bodyof b2R)b2S YAz=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma Yg4M r:In r closed ->Yqy r=true.
Proof.
cbn[closed map In];intro Seen.
repeat destruct Seen as[<-|Seen];try contradiction;vm_compute;reflexivity.
Qed.
Local Example scratch_word_bf:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[b2S rootS].
Theorem Yg4N input ctxt initial k site caller r args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed ->YJ site r args ->QJ.entry_call caller r args(Qf9.bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yg4I ev a ->YpO a caller(Qf9.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(Yg4M r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YXf input ctxt initial k site caller r args(Qf9.bodyof r)ls rt Decls Visit Name Here Entry)as(Map&_&_&_&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(Yg4K isW1 caller r args _ ls rt ev a Code Name Entry Active Record Above Outside _ _ _).
- exact(Ydi1 isW1 wreq1 spT _[]scratchStart(Qf9.bodyof r)en[] [] (proj1 Map)scratch_word_bf(N.le_refl _)Heap(Ydxc r Batch) (okG0 r scratchStart en)(okH0 _ _)(sok0 _)(Ydxb r Batch)).
- exact(Ydxd r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yk1 isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YWD isW1(Qf9.bodyof r)en(rootS r)YAz b be p s f actual(proj1 Map) (proj1(forallb_forall _ _)batch1_call_check_bf r Batch)At Called Summary)as Standard.
pose proof(YEF caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(Ydxe r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap b be p s f actual At Called Summary)as(rs&Need&Fits).
exact(Yg4L s f actual bd als art ev a rs Cs Standard Enter Current Record Above Outside Need Fits).
Qed.
Theorem Yg4O input ctxt initial k site caller args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->YJ site b2R args ->QJ.entry_call caller b2R args(Qf9.bodyof b2R)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yg4I ev a ->YpO a caller(Qf9.bodyof b2R)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside.
assert(Name:Yqy b2R=true)by(vm_compute;reflexivity).
set(en:=set_locals ls(dec_clock caller)).
destruct(YXf input ctxt initial k site caller b2R args(Qf9.bodyof b2R)ls rt Decls Visit Name Here Entry)as(Map&Room&_&_&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(Yg4K isW3 caller b2R args _ ls rt ev a Code Name Entry Active Record Above Outside _ _ _).
- exact(actI_store isW3 wreq3 b2sp inB statT b2isp scratchStart(Qf9.bodyof b2R)en[] [] (proj1 Map)scratch_word_bf(N.le_refl _)Heap(proj1 b2_ok) (b4_HG scratchStart en(proj1 Map)Room)(okH4 _ _)(sok4 _)YfEt).
- exact(YfEu scratchStart en(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yk1 isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YWD isW3(Qf9.bodyof b2R)en b2S YAz b be p s f actual(proj1 Map)batch4_call_check_bf At Called Summary)as Standard.
pose proof(YEF caller b2R args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YfEv scratchStart en(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room b be p s f actual At Called Summary)as(rs&Need&Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(Yg4L s f actual bd als art ev a rs Cs Standard Enter Current Record Above Outside Need Fits).
Qed.
End QbR0.
Module QbR1.
Import QQi.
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
Import QDd Qf9 QBx Qk2 QMt Qta Qv3 QFE QLB QLY QzX Qap QbBt QzW Qca Qav QY QdF QG QJ Qaq Qaf QN QT QaQ Qrv Qq3 SiteEm.
Open Scope N_scope.
Local Opaque evaluate.
Import QbBu QmV QbR0.
Local Definition Yg4P f:=memb f(strlit "divmnu"::dvC).
Local Definition Yg4Q(p:prog 64):bool:=match p with StoreByte _ _=>true|_=>false end.
Local Example division_without_bytes_bf:forallb(YaD Yg4Q Yg4P)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Definition Yg4R f:=YAz f||bool_decide(f=strlit "divmnu") ||bool_decide(f=strlit "keccak256").
Local Example signature_helpers_checked_bf:forallb(fun r=>YVp isW1(Qf9.bodyof r)(rootS r)Yg4R)closed2=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma Yg4S r:In r closed2 ->Yqy r=true.
Proof. cbn[closed2 map In];intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_bf:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[rootS].
Local Opaque Yi.
Theorem Yg4T input ctxt initial k site caller r args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed2 ->YJ site r args ->QJ.entry_call caller r args(Qf9.bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yg4I ev a ->YpO a caller(Qf9.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(Yg4S r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YXf input ctxt initial k site caller r args(Qf9.bodyof r)ls rt Decls Visit Name Here Entry)as(Map&Room&_&_&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(Yg4K isW1 caller r args _ ls rt ev a Code Name Entry Active Record Above Outside _ _ _).
- exact(Ydi1 isW1 wreq1 spT _ statT scratchStart(Qf9.bodyof r)en[] [] (proj1 Map)scratch_word_bf(N.le_refl _)Heap(c2_chk r Batch) (c2_HG r scratchStart en Batch(proj1 Map)Room)(okH2 _ _)(sok2 _)(Ydy0 r Batch)).
- exact(Ydy2 r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yk1 isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YWD isW1(Qf9.bodyof r)en(rootS r)Yg4R b be p s f actual(proj1 Map) (proj1(forallb_forall _ _)signature_helpers_checked_bf r Batch)At Called Summary)as Checked.
unfold Yg4R in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Div]|Hash].
+pose proof(YEF caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(Ydy3 r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room b be p s f actual At Called Summary)as(rs&Need&Fits).
exact(Yg4L s f actual bd als art ev a rs Cs Standard Enter Current Record Above Outside Need Fits).
+apply bool_decide_spec in Div;subst f.
apply(YHM s _ actual bd als art a Cs Enter).
split.
*intros de dv u dst v AtWrite Address Value.
destruct(Ykr de)as[offset|]eqn:Place.
-- assert(Descendant:reached(Qf9.bodyof r)en(Store de dv)u).
{ eapply reached_trans;[|exact AtWrite].
eapply reached_child;[exact AtSite|exact(call_child p s _ actual bd als art Called Enter)]. }
exact(Yg4J caller u r args _ ls rt de dv offset dst v ev a Code Name Entry Active Descendant Record Outside Place Address Value).
-- apply Y1M.
pose proof(YdyN r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room Map b be p s actual bd als art de dv u dst v At Called Enter AtWrite Place Address Value)as Bound.
exact(N.le_trans _ _ _ Bound Above).
*intros de dv u dst AtWrite _.
assert(Safe:excludes_site Yg4Q Yg4P bd=true).
{ exact(YeI _ _ division_without_bytes_bf _ _ _ _ _ _ Cs Enter eq_refl). }
pose proof(YaR _ _ division_without_bytes_bf bd(set_locals als(dec_clock s))_ _ Cs Safe AtWrite)as Impossible.
discriminate Impossible.
+apply bool_decide_spec in Hash;subst f;intros o t Run Flow.
destruct(YcD s t(strlit "keccak256")actual bd als art o Cs ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
assert(Own:holds(Yjx a(memory s a))(memory s))by reflexivity.
assert(Fits:forall addr,cells(Yjx a(memory s a))addr ->scratchStart<=w2n addr).
{ intros addr Eq;change(addr=a)in Eq;subst;exact Above. }
exact(YfF4 input ctxt initial k site caller r args ls rt Decls Visit Batch Here Entry b be p s actual bd als art ret t At Called Enter Run(Yjx a(memory s a))Fits Own).
Qed.
End QbR1.
Module QbR2.
Import QQi.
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
Import QzE Qf9 QBx Qk2 QMt Qta Qv3 ShaEffect RmdEffect QdF QFE QKJ QLB QLY QzX Qap QG QJ Qaq Qaf QN QT Qq3 SiteEm.
Open Scope N_scope.
Local Opaque evaluate.
Import QbBr QmV QbR0 QbR1.
Local Definition Yg4U:=map strlit["divmnu";"keccak256"].
Local Example known_helpers_checked_bf:forallb(fun f=>YAz f||memb f Yg4U)g1W=true.
Proof. vm_compute;reflexivity. Qed.
Local Example batch3_omits_bf:forallb(fun r=>forallb(fun f=>YeRZ isW3(Qf9.bodyof r)(rootS3 r)f(fun _=>false))Yg4U)closed3=true.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[rootS3].
Local Opaque Yi.
Local Lemma Yg4V f:isW3 f=true ->YAz f=true \/f=strlit "sha256" \/f=strlit "ripemd160" \/In f Yg4U.
Proof.
unfold isW3;rewrite orb_true_iff;intros[Ordinary|Hash].
- unfold isW1 in Ordinary;apply YsY in Ordinary.
pose proof(proj1(forallb_forall _ _)known_helpers_checked_bf f Ordinary)as Check.
apply orb_true_iff in Check as[Known|Other];[left;exact Known|].
right;right;right;apply YsY;exact Other.
- apply YsY in Hash;cbn[hashW map In]in Hash.
destruct Hash as[<-|[<-|[]]];auto.
Qed.
Local Lemma Yg4W r:In r closed3 ->Yqy r=true.
Proof. cbn[closed3 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_bf:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Theorem Yg4X input ctxt initial k site caller r args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed3 ->YJ site r args ->QJ.entry_call caller r args(Qf9.bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yg4I ev a ->YpO a caller(Qf9.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(Yg4W r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YXf input ctxt initial k site caller r args(Qf9.bodyof r)ls rt Decls Visit Name Here Entry)as(Map&Room&Sha&Rmd&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(Yg4K isW3 caller r args _ ls rt ev a Code Name Entry Active Record Above Outside _ _ _).
- intros b be de dv s dst v At Raw Address Value.
exact(Ydi1 isW3 wreq3 spT3 _ statT scratchStart(Qf9.bodyof r)en[] [] (proj1 Map)scratch_word_bf(N.le_refl _)Heap(c3_chk r Batch) (c3_HG r scratchStart en Batch(proj1 Map)Room)(okH3 _ _)(sok3 _) (YeQb r Batch)b be de dv s dst v At Raw Address Value).
- exact(YeQd r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yk1 isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ _(proj1 Map)_ _ AtSite)as Cs.
destruct(Yg4V f Summary)as[Standard|[Hash|[Ripe|Omitted]]].
+pose proof(YEF caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YeQe r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room b be p s f actual At Called Summary)as(rs&Need&Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(Yg4L s f actual bd als art ev a rs Cs Standard Enter Current Record Above Outside Need Fits).
+subst f;intros o t Run Flow.
destruct(YcD s t(strlit "sha256")actual bd als art o Cs ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
exact(proj2(YeS6 r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room Map Sha b be p s actual bd als art ret t At Called Enter Run)a Above).
+subst f;intros o t Run Flow.
destruct(YcD s t(strlit "ripemd160")actual bd als art o Cs ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
exact(YeS7 r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room Rmd b be p s actual bd als art ret t At Called Enter Run a Above).
+exfalso.
pose proof(proj1(forallb_forall _ _)batch3_omits_bf r Batch)as Check.
exact(Bool.diff_false_true(YeRb isW3(Qf9.bodyof r)en(rootS3 r)f(fun _=>false)b be p s actual(proj1 Map) (proj1(forallb_forall _ _)Check f Omitted)At Called)).
Qed.
End QbR2.
Module QbR3.
Import QQi.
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
Import Q8x Qf9 QzE Qk2 QIq QbBy Qta QFE QKJ QLB QLY Qr8 QzX Qap QG QJ Qaq Qaf QN QT QY Qq3 SiteEm.
Open Scope N_scope.
Local Opaque evaluate.
Import QbBz QmV QbR0 QbR1 QbR2.
Local Definition Yg4Y f:=YAz f||bool_decide(f=strlit "bn254_init") ||bool_decide(f=strlit "fq12_inv").
Local Example pairing_helpers_checked_bf:forallb(fun r=>YVp isWB(Qf9.bodyof r)nSB Yg4Y)closed5=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma Yg4Z r:In r closed5 ->Yqy r=true.
Proof. cbn[closed5 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_bf:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[nSB].
Local Opaque Yi.
Local Lemma Yg4a {F}(s:state 64 F)f args body ls rt rewrite_arg:QJ.entry_call s f args body ls rt -> (forall e v,eval s e=Some v ->eval s(rewrite_arg e)=Some v) ->QJ.entry_call s f(map rewrite_arg args)body ls rt.
Proof.
intros(vs&Args&Lookup&Tick)Same.
exists vs;split;[|exact(conj Lookup Tick)].
clear Lookup Tick;revert vs Args;induction args as[|e args IH];intros vs Args;[exact Args|].
cbn[extra.OPT_MMAP map]in*.
destruct(eval s e)as[v|]eqn:Read;[|discriminate Args].
destruct(extra.OPT_MMAP(eval s)args)as[rest|]eqn:Reads;[|discriminate Args].
injection Args as<-;rewrite(Same _ _ Read),(IH _ eq_refl);reflexivity.
Qed.
Definition Yg4b {F}(s:state 64 F)args body ls rt a:Prop:=code s=Yi ->QJ.entry_call s(strlit "fq12_inv")args body ls rt -> (exists dst src addr,args=[dst;src] /\eval s dst=Some(ValWord addr) /\ w2n addr+384<=scratchStart) ->YpO a s body ls.
Theorem Yg4c input ctxt initial k site caller r args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed5 ->YJ site r args ->QJ.entry_call caller r args(Qf9.bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yg4I ev a ->let en:=set_locals ls(dec_clock caller)in(forall p s actual body als art,reached(Qf9.bodyof r)en p s ->YJ p(strlit "fq12_inv")actual ->Yg4b s actual body als art a) ->YpO a caller(Qf9.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside en Inverse.
pose proof(Yg4Z r Batch)as Name.
assert(Mark:YO3 site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];exact Name. }
destruct(YfFi input ctxt initial k site caller r args ls rt Decls Visit Batch Here Entry)as(Map&Heap&Statics).
assert(Code:code caller=Yi)by exact(proj1 Map).
assert(Room:forall p s,reached(Qf9.bodyof r)en p s ->okG scratchStart statB s)by(intros p s At;exact(proj2(Statics p s At))).
refine(Yg4K isWB caller r args _ ls rt ev a Code Name Entry Active Record Above Outside _ _ _).
- exact(actA_store isWB wreqB nalts(fun g=>memb g nSB)statB scratchStart(Qf9.bodyof r)en[] [] (proj1 Map)scratch_word_bf(N.le_refl _)Heap(YfEw r Batch)Room(okH5 _ _)(sok5 _)(YfEx)).
- exact(YfEy r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yk1 isWB _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YWD isWB(Qf9.bodyof r)en nSB Yg4Y b be p s f actual(proj1 Map) (proj1(forallb_forall _ _)pairing_helpers_checked_bf r Batch)At Called Summary)as Checked.
unfold Yg4Y in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Init]|Invert].
+pose proof(YEF caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YfEz r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room b be p s f actual At Called Summary)as(ie&rs&_&Need&Fits&Same).
assert(Ordinary:forall name,In name(map strlit["bn254_init";"fq12_inv";"sha256";"ripemd160"]) ->bool_decide(f=name)=false).
{ intros name Member;apply Bool.not_true_iff_false;intro SameName.
apply bool_decide_spec in SameName;subst f;cbn[map In]in Member.
destruct Member as[<-|[<-|[<-|[<-|[]]]]];discriminate Standard. }
unfold wreqB,wreq3 in Need.
rewrite(Ordinary(strlit "bn254_init")ltac:(cbn[map In];auto)), (Ordinary(strlit "fq12_inv")ltac:(cbn[map In];auto)), (Ordinary(strlit "sha256")ltac:(cbn[map In];auto)), (Ordinary(strlit "ripemd160")ltac:(cbn[map In];auto))in Need.
exact(Yg4L s f _ bd als art ev a rs Cs Standard(Yg4a s _ _ _ _ _ _ Enter Same)Current Record Above Outside Need Fits).
+apply bool_decide_spec in Init;subst f.
assert(ReachedInit:reached site caller p s).
{ eapply reached_trans;[|exact AtSite].
eapply reached_child;[apply reached_root|exact(call_child site caller r args _ ls rt Here Entry)]. }
intros flow out Run _.
exact(f_equal(fun m=>m a)(YfFj input ctxt initial k site caller p s actual bd als art flow out Decls Visit Mark ReachedInit Called Cs Enter Run)).
+apply bool_decide_spec in Invert;subst f.
destruct(YfEz r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room b be p s(strlit "fq12_inv")actual At Called Summary)as(ie&rs&_&Need&Fits&Same).
destruct actual as[|dst[|src[|extra more]]];try discriminate Need.
change(Some[(csub ie dst,384)]=Some rs)in Need;injection Need as<-.
refine(Inverse p s[dst;src]bd als art AtSite Called Cs Enter _).
assert(Declaration:FLOOKUP Yi(strlit "fq12_inv")=Some([(strlit "d",One);(strlit "a",One)],(Yh guestFn_fq12_inv,One))).
{ vm_compute;reflexivity. }
destruct(YdG s(strlit "fq12_inv")[dst;src]bd als art _ _ _ 0%nat(strlit "d")dst Cs Enter Declaration eq_refl eq_refl)as(addr&_&Address&_).
exists dst,src,addr;split;[reflexivity|split;[exact Address|]].
exact(Fits(csub ie dst)384 addr(or_introl eq_refl)(Same _ _ Address)).
Qed.
End QbR3.
Module QbR4.
Import QQi.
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
Import QFt QJ0 Qf9 Qk2 QIS LinRel QFE QKJ QLB QLY Qr8 QzX Qap QG0 QdF Qf2 QvF QMt QAe QEr QJ Qaq Qaf QN QT QG Qq3 SiteEm Qta QU Qv3.
Open Scope N_scope.
Local Opaque evaluate.
Import QBR QmV QbR0 QbR1 QbR2 QbR3.
Local Definition Yg4d f:=YeRG f||memb f(map strlit["charge_gas";"buffer_read";"memcpy";"memzero";"bn_divmnu"]).
Local Example modular_helpers_checked_bf:YVp isWR(Qf9.bodyof mR)rS Yg4d=true.
Proof. vm_compute;reflexivity. Qed.
Local Example modular_portable_bf:Yqy mR=true.
Proof. vm_compute;reflexivity. Qed.
Local Example scratch_word_bf:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Example memcpy_decl_bf:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example memzero_decl_bf:FLOOKUP Yi(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(Yh guestFn_memzero,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_decl_bf:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One); (strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_quiet_bf:YeU(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example division_decl_bf:FLOOKUP Yi(strlit "bn_divmnu")=Some(map(fun key=>(strlit key,One))["q";"r";"u";"m";"v";"n";"un";"vn"], (Yh guestFn_bn_divmnu,One)).
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[rS].
Local Opaque Yi.
Local Lemma Yg4e {A B}(f:A->option B)xs ys i x y:extra.OPT_MMAP f xs=Some ys ->nth_error xs i=Some x ->f x=Some y ->nth_error ys i=Some y.
Proof.
revert ys i;induction xs as[|a rest IH];intros ys i M Index E;[destruct i;discriminate Index|].
cbn[extra.OPT_MMAP]in M;destruct(f a)as[b|]eqn:Read;[|discriminate M].
destruct(extra.OPT_MMAP f rest)as[List|]eqn:Map;[|discriminate M].
injection M as<-;destruct i as[|j];cbn[nth_error]in Index|-*.
- injection Index as<-;rewrite Read in E;exact E.
- exact(IH List j eq_refl Index E).
Qed.
Local Lemma Yg4f {F}(s:state 64 F)args vs i j dx ex dst len:extra.OPT_MMAP(eval s)args=Some vs ->nth_error args i=Some dx ->nth_error args j=Some ex ->eval s dx=Some(ValWord dst) ->eval s ex=Some(ValWord len) ->YWa scratchStart(i,(0%Z,[(j,1%Z)]))vs ->w2n dst+w2n len<=scratchStart.
Proof.
intros Map D L EvalD EvalL Room.
pose proof(Yg4e _ _ _ _ _ _ Map D EvalD)as AtD.
pose proof(Yg4e _ _ _ _ _ _ Map L EvalL)as AtL.
destruct(Room dst AtD)as(pv&PV&Fit).
unfold pval in PV;cbn[fst snd]in PV;rewrite(YeQu vs j 1%Z[]len AtL),YeQt in PV.
cbn[option_map]in PV;injection PV as<-.
apply N2Z.inj_le;rewrite N2Z.inj_add.
change((Z.of_N(w2n dst)+(0+(1*Z.of_N(w2n len)+0))<=Z.of_N scratchStart)%Z)in Fit.
rewrite Z.mul_1_l,!Z.add_0_r,Z.add_0_l in Fit;exact Fit.
Qed.
Local Lemma Yg4g {A B}(f:A->option B)xs ys:extra.OPT_MMAP f xs=Some ys ->length xs=length ys.
Proof.
revert ys;induction xs as[|x xs IH];intros ys E;cbn[extra.OPT_MMAP]in E.
- injection E as<-;reflexivity.
- destruct(f x)as[v|];[|discriminate E].
destruct(extra.OPT_MMAP f xs)as[vals|];[|discriminate E].
injection E as<-;cbn[length];rewrite(IH vals eq_refl);reflexivity.
Qed.
Local Lemma Yg4h {F}(s:state 64 F)f params(vs:list(panSem.v 64))body ls rt rt0:code s=Yi ->lookup_code(code s)f vs=Some(body,(ls,rt)) -> (exists program,FLOOKUP Yi f=Some(params,(program,rt0))) ->length vs=length params.
Proof.
intros Code Lookup(program&Decl);unfold lookup_code in Lookup;rewrite Code,Decl in Lookup.
destruct(_&&_)%bool eqn:Valid in Lookup;[|discriminate Lookup].
apply andb_true_iff in Valid as(_&Shape);apply bool_decide_spec in Shape.
symmetry;exact(YSd _ _ Shape).
Qed.
Local Lemma Yg4i {F}(s:state 64 F)f args body ls rt params rt0:code s=Yi ->QJ.entry_call s f args body ls rt -> (exists program,FLOOKUP Yi f=Some(params,(program,rt0))) ->length args=length params.
Proof.
intros Code(vs&Args&Lookup&Tick)Decl.
rewrite(Yg4g _ _ _ Args).
exact(Yg4h s f params vs body ls rt rt0 Code Lookup Decl).
Qed.
Local Lemma Yg4j {F}(s:state 64 F)args vs body ls rt a:code s=Yi ->QJ.entry_call s(strlit "memcpy")args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->YWa scratchStart(0%nat,(0%Z,[(2%nat,1%Z)]))vs ->scratchStart<=w2n a ->YpO a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(Yg4i s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memcpy_decl_bf))as Arity.
destruct args as[|dst[|src[|size[|extra remaining]]]];cbn[length]in Arity;try lia.
destruct(YdG s(strlit "memcpy")[dst;src;size]body ls rt _ _ _ 0%nat(strlit "dst")dst Code Enter memcpy_decl_bf eq_refl eq_refl)as(base& -> &EvalD&Base).
destruct(YdG s(strlit "memcpy")[dst;src;size]_ ls rt _ _ _ 2%nat(strlit "n")size Code Enter memcpy_decl_bf eq_refl eq_refl)as(len&_&EvalL&Count).
pose proof(Yg4f s _ vs 0%nat 2%nat dst size base len Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(YHM s _ _ _ ls rt a Code Enter).
assert(Length:Ya(set_locals ls(dec_clock s))(strlit "n")(n2w(w2n len)))by(rewrite n2w_w2n;exact Count).
exact(YbfE(set_locals ls(dec_clock s))base(w2n len)a Base Length ltac:(pose proof scratch_word_bf;lia)ltac:(lia)).
Qed.
Local Lemma Yg4k {F}(s:state 64 F)args vs body ls rt a:code s=Yi ->QJ.entry_call s(strlit "memzero")args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->YWa scratchStart(0%nat,(0%Z,[(1%nat,1%Z)]))vs ->scratchStart<=w2n a ->YpO a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(Yg4i s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memzero_decl_bf))as Count.
destruct args as[|dst[|size[|extra remaining]]];cbn[length]in Count;try lia.
destruct(YdG s(strlit "memzero")[dst;size]body ls rt _ _ _ 0%nat(strlit "dst")dst Code Enter memzero_decl_bf eq_refl eq_refl)as(base& -> &EvalD&Base).
destruct(YdG s(strlit "memzero")[dst;size]_ ls rt _ _ _ 1%nat(strlit "n")size Code Enter memzero_decl_bf eq_refl eq_refl)as(len&_&EvalL&Length).
pose proof(Yg4f s _ vs 0%nat 1%nat dst size base len Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(YHM s _ _ _ ls rt a Code Enter).
refine(YcOs(set_locals ls(dec_clock s))base(w2n len)a Base _ _ _).
- rewrite n2w_w2n;exact Length.
- pose proof scratch_word_bf;lia.
- lia.
Qed.
Local Lemma Yg4l {F}(s:state 64 F)args vs body ls rt a:code s=Yi ->QJ.entry_call s(strlit "buffer_read")args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->YWa scratchStart(4%nat,(0%Z,[(3%nat,1%Z)]))vs ->scratchStart<=w2n a ->YpO a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(Yg4i s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ buffer_decl_bf))as Count.
destruct args as[|buf[|len[|start[|size[|out[|extra remaining]]]]]];cbn[length]in Count;try lia.
destruct(YdG s(strlit "buffer_read")[buf;len;start;size;out]body ls rt _ _ _ 4%nat(strlit "out")out Code Enter buffer_decl_bf eq_refl eq_refl)as(dst& -> &EvalD&Dst).
destruct(YdG s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt _ _ _ 3%nat(strlit "size")size Code Enter buffer_decl_bf eq_refl eq_refl)as(n&_&EvalL&Size).
destruct(YdG s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt _ _ _ 1%nat(strlit "buf_len")len Code Enter buffer_decl_bf eq_refl eq_refl)as(total&_&_&Length).
destruct(YdG s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt _ _ _ 2%nat(strlit "start")start Code Enter buffer_decl_bf eq_refl eq_refl)as(off&_&_&Offset).
pose proof(Yg4f s _ vs 4%nat 3%nat out size dst n Map eq_refl eq_refl EvalD EvalL Room)as Fits.
intros r t Run Flow.
destruct(YcD s t(strlit "buffer_read")_ _ ls rt r Code buffer_quiet_bf Enter Run Flow)as(ret& ->).
pose proof scratch_word_bf as Narrow.
destruct(YbVt(set_locals ls(dec_clock s))t dst n total off ret Code Dst Size Length Offset ltac:(lia)ltac:(lia)Run)as(_&Outside).
change(memory s a)with(memory(set_locals ls(dec_clock s))a).
apply Outside;right;lia.
Qed.
Definition Yg4m(vs:list(panSem.v 64))(H:N):Prop:=exists q r u m v n un vn,vs=[q;r;u;ValWord m;v;ValWord n;un;vn] /\ w2n n<=w2n m/\1<=w2n n/\w2n m<=4096/\ (forall p,q=ValWord p ->w2n p+8*w2n m<=H) /\ (forall p,r=ValWord p ->w2n p+8*w2n n<=H) /\ (forall p,un=ValWord p ->w2n p+8*w2n m+8<=H) /\ (forall p,vn=ValWord p ->w2n p+8*w2n n<=H).
Definition Yg4n {F}(a:word 64):Prop:=forall(s:state 64 F)args vs body ls rt,code s=Yi ->QJ.entry_call s(strlit "bn_divmnu")args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->Yg4m vs scratchStart ->YpO a s body ls.
Theorem Yg4o input ctxt initial k site caller args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->YJ site mR args ->QJ.entry_call caller mR args(Qf9.bodyof mR)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yg4I ev a -> @Yg4n HostMemory.HostMemory a ->YpO a caller(Qf9.bodyof mR)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside Division.
set(en:=set_locals ls(dec_clock caller)).
destruct(YXf input ctxt initial k site caller mR args _ ls rt Decls Visit modular_portable_bf Here Entry)as(Map&Statics&_&_&Alloc).
assert(Code:code caller=Yi)by exact(proj1 Map).
assert(Hd:scratchStart<dimword 64)by(pose proof scratch_word_bf;lia).
refine(Yg4K isWR caller mR args _ ls rt ev a Code modular_portable_bf Entry Active Record Above Outside _ _ _).
- exact(actR_store isWR ralts(fun g=>memb g rS)statT retsR prelR prrR rrelR scratchStart(Qf9.bodyof mR)en[] [] ([],[])Code Hd(N.le_refl _)Alloc(proj1 b7_ok) (b7_HG scratchStart en Code Statics)(okH7 _ _)(okR_nil _ _)(sok7 _)(YeQq)retsR_sound rrelR_sound).
- exact(YeQr scratchStart en Code Hd(N.le_refl _)Alloc Statics).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yk1 isWR _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ en Code _ _ AtSite)as Cs.
pose proof(YWD isWR(Qf9.bodyof mR)en rS Yg4d b be p s f actual Code modular_helpers_checked_bf At Called Summary)as Checked.
pose proof Enter as(vs&Operands&Lookup&Tick).
destruct(YeQs scratchStart en Code Hd(N.le_refl _)Alloc Statics b be p s f actual vs At Called Operands)as(Relative&Relations).
unfold Yg4d in Checked;apply orb_true_iff in Checked as[Heap|Other].
+intros r out Run _;exact(YeRJ s out f actual bd als art r Cs Heap Enter Run a).
+apply YsY in Other;cbn[map In]in Other;destruct Other as[<-|[<-|[<-|[<-|[<-|[]]]]]].
*pose proof(YEF caller mR args _ ls rt ev Code modular_portable_bf Entry Active _ _ AtSite)as Current.
exact(Yg4L s(strlit "charge_gas")actual bd als art ev a[]Cs eq_refl Enter Current Record Above Outside eq_refl ltac:(intros e n addr Empty;contradiction)).
*exact(Yg4l s actual vs bd als art a Cs Enter Operands(Relative _(or_introl eq_refl))Above).
*exact(Yg4j s actual vs bd als art a Cs Enter Operands(Relative _(or_introl eq_refl))Above).
*exact(Yg4k s actual vs bd als art a Cs Enter Operands(Relative _(or_introl eq_refl))Above).
*apply(Division s actual vs bd als art Cs Enter Operands).
pose proof(Yg4h s _ _ vs bd als art _ Cs Lookup(ex_intro _ _ division_decl_bf))as Arity.
destruct vs as[|q[|r[|u[|m[|v[|n[|un[|vn[|extra remaining]]]]]]]]];cbn[length map]in Arity;try lia.
destruct(YeQv scratchStart en Code Hd(N.le_refl _)Alloc Statics b be p s actual q r u m v n un vn At Called Operands)as(mw&nw& -> & -> &Order&Pos&Limit&Q&R&Un&Vn).
exists q,r,u,mw,v,nw,un,vn;auto 8.
Qed.
End QbR4.
Module QnN.
Import QQi.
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
Import Q8K Qf5 Qf9 QDd QzE QZE Q8x QbBr QbBs QbBu QbBz QbC5 QBR Qta Qcu Qag Qap QG QJ Qaq Qaf QN QT QY Qk2 Qca QaQ QaV Qq3 SiteEm.
Open Scope N_scope.
Local Opaque evaluate.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4.
Local Definition Yg4p:=closed++closed2++closed3++[b2R]++closed5++[strlit "pre_modexp"].
Local Example portable_cases_checked_bf:forallb(fun f=>memb f Yg4p)YeP1=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma Yg4q f:Yqy f=true ->In f closed \/In f closed2 \/In f closed3 \/f=b2R \/In f closed5 \/f=strlit "pre_modexp".
Proof.
unfold Yqy;rewrite existsb_exists;intros(g&In&Eq).
apply bool_decide_spec in Eq;subst g.
pose proof(YsY _ _(proj1(forallb_forall _ _)portable_cases_checked_bf f In))as Cases.
unfold Yg4p in Cases;repeat rewrite in_app_iff in Cases.
cbn[List.In]in Cases;intuition congruence.
Qed.
Local Example dispatch_keeps_ev_bf:YnL(strlit "run_precompile")=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma Yg4r input ctxt initial k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->code(set_clock k initial)=Yi.
Proof. intro D;change(code initial=Yi);exact(evaluate_decls_functions _ _ _ D). Qed.
Local Opaque Yi.
Theorem Yg4s input ctxt initial k site caller args ls rt ev a r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->YJ site(strlit "run_precompile")args ->QJ.entry_call caller(strlit "run_precompile")args Yia ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yg4I ev a ->let en:=set_locals ls(dec_clock caller)in @Yg4n HostMemory.HostMemory a ->evaluate(Yia,en)=(r,t) ->Yah r ->memory t a=memory caller a.
Proof.
intros Decls Visit Here Entry Active Record Above Outside en Modexp Run Flow.
pose proof(Yg4r input ctxt initial k Decls)as C0.
pose proof(YN _ _ C0 _ _ Visit)as Code.
assert(Dispatch:reached QG.entry_call(set_clock k initial)Yia en).
{ exact(reached_child _ _ _ _ _ _ Visit(call_child site caller _ args _ ls rt Here Entry)). }
pose proof(YCw _ _(proj1 active_writer_table)_ _ _ _ _ _ Code Entry dispatch_keeps_ev_bf)as Preserve.
pose proof(YfEs en t r(Yjx a(memory caller a))Code)as Frame.
refine(Frame _ Run Flow _);[|reflexivity].
intros p s f actual bd als art _ At Called Name Enter addr Eq.
change(addr=a)in Eq;subst addr.
assert(Actual:reached QG.entry_call(set_clock k initial)p s).
{ exact(reached_trans _ _ _ _ _ _ Dispatch At). }
assert(Current:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(Yaf _ _(proj1 active_writer_table)Yia en p s Code Preserve At));exact Active. }
pose proof(YN Yia en Code p s At)as Cs.
pose proof(Qca.entry_body s f actual bd als art Cs Enter)as ->.
destruct(Yg4q f Name)as[B1|[B2|[B3|[B4|[B5|Exp]]]]].
- exact(Yg4N input ctxt initial k p s f actual als art ev a Decls Actual B1 Called Enter Current Record Above Outside).
- exact(Yg4T input ctxt initial k p s f actual als art ev a Decls Actual B2 Called Enter Current Record Above Outside).
- exact(Yg4X input ctxt initial k p s f actual als art ev a Decls Actual B3 Called Enter Current Record Above Outside).
- subst f;exact(Yg4O input ctxt initial k p s actual als art ev a Decls Actual Called Enter Current Record Above Outside).
- refine(Yg4c input ctxt initial k p s f actual als art ev a Decls Actual B5 Called Enter Current Record Above Outside _).
intros q u inverse_args inv ils irt Route CallInverse Cu InverseEntry Target.
assert(InverseSite:reached QG.entry_call(set_clock k initial)q u).
{ eapply reached_trans;[|exact Route].
exact(reached_child _ _ _ _ _ _ Actual(call_child p s f actual _ als art Called Enter)). }
exact(YfGb input ctxt initial k q u inverse_args inv ils irt a Decls InverseSite CallInverse Above Cu InverseEntry Target).
- subst f;exact(Yg4o input ctxt initial k p s actual als art ev a Decls Actual Called Enter Current Record Above Outside Modexp).
Qed.
  End QnN.
Module QbR5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qak Qdx QbK Qaj QdI QZZ QG QJ Qaf QN QT QY Qbo Qf5 QVF QlX Qap Qag Qcu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition dispatch_cell_callee f:=YbTD f||bool_decide(f=strlit "run_precompile").
Example dispatch_cell_checked:Yfm(YmY YbTD)dispatch_cell_callee Yly=true.
Proof. vm_compute;reflexivity. Qed.
Import QQi QmV QnN.
Theorem Yg4t input ctxt initial k mid ev a r last:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)Yly mid ->FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yg4I ev a ->evaluate(Yly,mid)=(r,last) ->YaX r ->memory last a=memory mid a.
Proof.
intros D Site Active Record Floor Outside Run Flow.
assert(C0:code(set_clock k initial)=Yi)by(change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial D)).
pose proof(YN _ _ C0 _ _ Site)as C.
set(P:=fun s:state 64 HostMemory.HostMemory=>FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\memory s a=memory mid a).
assert(Same:forall s t,Yx t=Yx s ->P s ->P t).
{ intros s t E;unfold P;rewrite(f_equal snd E:globals t=globals s),(f_equal fst E:memory t=memory s);auto. }
assert(Keep:Yez Yly mid P Yly).
{ refine(YAr _ _ P Same _ _ _ _ _ dispatch_cell_checked).
- intros p Q s rr t At H E _;apply(Same s t);[|exact H].
exact(YgH _ YbTF p Q s t rr(YN _ _ C _ _ At)E).
- intros p f args Yes Here s b ls rt rr t At H Enter Body Good.
assert(Cs:=YN _ _ C _ _ At).
apply orb_true_iff in Yes as[Read|Mut].
+destruct Enter as(vs&_&L&_);rewrite Cs in L;apply(Same s t);[|exact H].
exact(YbTF _ Read _ _ _ _ L(set_locals ls(dec_clock s))t rr Cs Body).
+apply bool_decide_spec in Mut;subst f.
assert(Fn:FLOOKUP Yi(strlit "run_precompile")=Some([(strlit "idx",One)],(Yia,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Lookup&Tick).
pose proof(Yal _ _ _ _ _ _ _ _ _ Cs Fn Lookup)as ->.
assert(Enter:QJ.entry_call s(strlit "run_precompile")args Yia ls rt)by(exists vs;auto).
split.
*pose proof(YCw _ _(proj1 active_writer_table)_ _ _ _ _ _ Cs Enter(eq_refl:YnL(strlit "run_precompile")=true))as B.
rewrite(Yao _ _(proj1 active_writer_table) (_,set_locals ls(dec_clock s))Cs B rr t Body);exact(proj1 H).
*rewrite(Yg4s input ctxt initial k p s args ls rt ev a rr t D(reached_trans _ _ _ _ _ _ Site At)Here Enter(proj1 H)Record Floor Outside(Y5R a Floor)Body Good).
exact(proj2 H). }
exact(proj2(Keep mid r last(reached_root _ _)(conj Active eq_refl)Run Flow)).
Qed.
End QbR5.
Module Qn2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qdx QdI QG QJ Qaf QN QT QY QaV QVF Qap.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qam QiX QZ Q8R.
Local Opaque guestAst.
Import QQi QmV QbR5.
Theorem Yg4u input ctxt initial k en ev msg a r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)prologue en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yg4I ev a ->Yl en ev 112=panSem.Word msg ->YiP en msg ->evaluate(prologue,en)=(r,t) ->Yah r ->memory t a=memory en a.
Proof.
intros D Site Active Record Floor Outside Ptr Quiet Run Flow.
assert(C0:code(set_clock k initial)=Yi)by(change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial D)).
pose proof(YN _ _ C0 _ _ Site)as C.
assert(Good:r<>Some Error)by(intros ->;exact Flow).
destruct(Yd8k en t ev msg r C Active Ptr Quiet Good Run)as[(_&Same)|(mid&last&Prefix&Msg&Same&Dispatch&End)].
{ rewrite(f_equal fst Same:memory t=memory en);reflexivity. }
destruct(YazM en t ev msg r Active Ptr Run Good)as(Domain&_).
pose proof(Y0w en ev msg Active Domain Ptr)as Read.
set(decl:=Dec(strlit "msg")One(Ybc(strlit "ev")112)(Seq Ywq Yly):prog 64).
assert(Body:reached prologue en decl en).
{ change(reached(Seq panLang.Skip decl)en decl en);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue en(Seq Ywq Yly)(YFh en msg)).
{ eapply reached_child;[exact Body|apply dec_run;[exact Read|reflexivity]]. }
assert(Actual:reached QG.entry_call(set_clock k initial)Yly mid).
{ eapply reached_trans;[exact Site|];eapply reached_child;[exact Both|exact(seq_right_run _ _ _ _ Prefix)]. }
rewrite(f_equal fst End:memory t=memory last).
assert(Ev:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev))by(now rewrite(f_equal snd Same:globals mid=globals en)).
rewrite(Yg4t input ctxt initial k mid ev a r last D Actual Ev Record Floor Outside Dispatch).
- now rewrite(f_equal fst Same:memory mid=memory en).
- destruct r;exact Flow||contradiction.
Qed.
End Qn2.
Module Qus.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import QMC QY0 Qcm QeG Qam FrameIterationWork QbS QaF Qa3 Qbc QTq QmM QT.
Open Scope N_scope.
Definition Yg4v x:=negb(x=?86) &&negb(x=?87) &&negb(existsb(N.eqb x)YfTF) &&negb(x=?81).
Definition Yg4w:=List.filter Yg4v YfTU.
Example funded_residual_bytes_checked:Yg4w= [32;49;55;57;59;60;62;63;71;82;83;84;85;93;94;160;161;162;163;164;240;241;242;243;244;245;250;253;255].
Proof. unfold Yg4w;rewrite remaining_bank_bytes_checked;vm_compute;reflexivity. Qed.
Definition Yg4x {F}(s:state 64 F):=exists pc(b:word 8),eval s(Ybc(strlit "ev")0)=Some pc/\ eval(Ybp(YaZ s)pc)Yar=Some(ValWord(w2w b)) /\ List.In(w2n b)Yg4w.
Local Lemma Yg4y(test bank:N->bool)x:x<256 ->bank x=false ->test x=true ->List.In x(List.filter test(List.map N.of_nat(List.filter(fun i=>negb(bank(N.of_nat i)))YBU))).
Proof.
intros Range Bad Keep;apply filter_In;split;[|exact Keep].
apply in_map_iff;exists(N.to_nat x);split;[apply N2Nat.id|].
apply filter_In;split;[apply List.in_seq;lia|now rewrite N2Nat.id,Bad].
Qed.
Lemma Yg4z {F}(s t:state 64 F)j:after_mload_cases s t j ->YbS s t j \/Yg4x s.
Proof.
intros([Clean|([Clean|(pc&b&Pc&Fetch&Bad&J&Ji)] &NoAr)] & [Clean0|NoLoad]);try(now left).
right;exists pc,b;split;[exact Pc|split;[exact Fetch|]].
refine(Yg4y Yg4v YrB(w2n b)_ Bad _).
- exact(w2n_lt b).
- assert(A:existsb(N.eqb(w2n b))YfTF=false).
{ destruct(existsb _ _)eqn:E;[|reflexivity];exfalso;apply NoAr.
apply existsb_exists in E as(v&Iv&Eq);apply N.eqb_eq in Eq;subst v;exists pc,b;auto. }
assert(L:w2n b<>81).
{ intro E;apply NoLoad;exists pc;split;[exact Pc|].
change(eval(Ybp(YaZ s)pc)Yar=Some(ValWord(n2w(w2n b))))in Fetch.
now rewrite E in Fetch. }
apply N.eqb_neq in J,Ji,L;unfold Yg4v;now rewrite J,Ji,A,L.
Qed.
End Qus.
Module Qoh.
Import QZ.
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
Import QkR Qaw QaH Qa3 FrameIterationWork.
Import QaP Qbp Qj5 QNY Qkj QSx Qcc Qrm Qcj Qzg Qij QaO QRZ Qdx.
Import Qng QaK Qaa QaG SiteTracker QbF QY Qx4.
Import Qwz QVF QQi Qag Qcu QiB QZ QT Qap Qam Qai Qna Qaf QJ Qab Qck QG Qil QiK QQ Qah QmD QjF.
Import Base.
Import SourceSemantics.
Import QT Qah QQ QbF Qai Qaf QJ QY QG QZ Qap QaG QjF QcK.
Import Parameters.
Import extra.
Import Q17 Q0u QcK QyN QHK Qa7 Qaw.
Import QbES QbBM QbBJ QBR Qq3 QbBL Qai Qck Qab QbF.
Import Qil SiteTracker.
Import QiK Qaa QjF QaG QQ QaK Qdx QG QJ Qaf QT QY QVF Qap Qag Qcu Qam QZ Q8R QmV QbR5 QQi.
Import list.
Import Qf9 QZE Q8x QbBr QbBs QbBu QbBz QBR Qcu Qag Qap QG QJ Qaf QT QY Qk2 QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qaa Qna Qng Qn2 QnN QjF QiK.
Import QRZ.
Open Scope N_scope.
  Theorem Yg50 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) -> (forall s t ev,reached QG.entry_call start preparation s ->YF s ev ->lower<=clock t ->evaluate(preparation,s)=(None,t) ->YfA5 s t ev) -> (forall s t ev,reached QG.entry_call start Ycj s ->YF s ev ->lower+1<=clock t ->evaluate(Qck.start_call,s)=(None,t) ->YfA5 s t ev) ->forall head,reached QG.entry_call start driver head ->lower+1<=clock head ->Y4h head.
Proof.
intros D start U P Prep Begin head At Time ev rec E Cur.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YcN7 _ _(proj1 M)At)as(x&y&Cl&Cy&Xt&Call&End).
destruct(YbeP start x(proj1 M)Xt)as(post&z&T&Ready&Store&Eq&w&Snap).
destruct(YbeQ start post(proj1 M)Ready)as(open&s&op&fin&out&_&_&_&_&_&_&_&_&After&Run).
assert(Site:reached QG.entry_call start preparation s)by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(Ydfh input ctxt s0 k lower s D U P Site ltac:(lia))as(child&r&Fr&Lo&Gap& (Ev&R&Empty&Stack) &Bank).
pose proof(YMm s post(YN _ _(proj1 M)_ _ Site)Run)as Keys.
destruct(Ybr _ _ _ _ Store)as(_&G).
assert(KeysX:forall key,key=strlit "ev" \/key=strlit "cur_cont" ->FLOOKUP(globals x)key=FLOOKUP(globals s)key).
{ intros key K;rewrite G,(f_equal snd Eq:globals z=globals post);auto. }
assert(Head:forall key,key=strlit "ev" \/key=strlit "cur_cont" ->FLOOKUP(globals head)key=FLOOKUP(globals x)key).
{ intros key[->| ->];rewrite(f_equal snd End:globals head=globals y).
- exact(Yao _ _(proj1 active_writer_table)(Qck.start_call,x)(YN _ _(proj1 M)_ _ Xt)eq_refl _ _ Call).
- exact(Yao _ _(proj2 active_writer_table)(Qck.start_call,x)(YN _ _(proj1 M)_ _ Xt)eq_refl _ _ Call). }
unfold YF in E,Ev;rewrite Head,KeysX,Ev in E by auto;injection E as<-.
rewrite Head,KeysX,R in Cur by auto;injection Cur as<-.
assert(Cz:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord r))by(rewrite(f_equal snd Eq:globals z=globals post),Keys by auto;exact R).
destruct(YbT _ _ _ _ _ _(YdQ z _ r 24 Cz) (Snap:eval z(Var Local(strlit "snapshot"))=_)Store)as(_&_&Keep).
assert(Fields:YfA5 s head child).
{ intros a A;rewrite(f_equal fst End:memory head=memory y).
rewrite(Begin x y child Xt ltac:(unfold YF;rewrite KeysX by auto;exact Ev)ltac:(lia)Call a A).
rewrite Keep;[rewrite(f_equal fst Eq:memory z=memory post);exact(Prep s post child Site Ev ltac:(lia)Run a A)|].
pose proof(proj2(YeuK child r a Fr Gap A))as Above.
intro Bad;subst a;rewrite Yq in Above by(pose proof(w2n_lt child);lia);lia. }
destruct(Ydyc start head(proj1 M)At)as(r0&R0&fp&top&Fp&Top&Order).
rewrite Head,KeysX,R in R0 by auto;injection R0 as<-.
pose proof(reached_trans _ _ _ _ _ _ At(Yck head _(prefix_entry head)))as Loop.
destruct(Yme start _ Yce(lower+1)M(Yaa _ _ _ D)U P eq_refl Loop Time)as(h&f&sp& (_&Fp' &_) &_&_&Floor&_);change(FLOOKUP(globals head)(strlit "frame_mem_ptr")=Some(ValWord f))in Fp'.
rewrite Fp in Fp';injection Fp' as<-.
split.
- apply(YfA2 s head child Stack Fields);exists fp,top;intuition lia.
- destruct Bank as(b&cap&top0&B&C&_&_&Side).
exists b,cap,top;assert(W:forall i,List.In i[8;16;232] ->Yl head child i=Yl s child i)by(intros i I;apply Fields;exists i;auto).
rewrite(W 8 ltac:(cbn;auto)),(W 232 ltac:(cbn;auto));intuition lia.
Qed.
    End Qoh.
Module QtE.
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
Import Q17 QbQe Qj5 Qgr QG QmN QQ QT QN QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst baselineSubmission YYf.
Import Relations.Relation_Operators.
Import QTM Qbp Qa3 FrameIterationWork QaG Qbv Qiu QeG Qa2 Q3U QaP Qx0 QaH.
Definition Yg51 {F}(x y:state 64 F):=Yam Yap x=true/\ evaluate(YR,dec_clock x)=(None,y).
Definition Yg52 {F}(start target:state 64 F):=exists head before after,reached QG.entry_call start driver head/\Qbp.driver_prefix head before/\ Yg51 before after/\Yam Yap after=true/\ 31<=YfMZ before/\YfMZ after<31/\ clos_refl_trans _ Yg51 after target.
Definition Yg53 {F} root(start:state 64 F)credit:=forall s t b price n,let e:=opcode_returned b price in reached root start Yce s ->mapped s ->Ym1 s ->clock s<>0 ->evaluate(YR,dec_clock s)=(None,t) ->Ym1 t ->Ytx(dec_clock s)t e ->Yayv e ->Yfx s n ->2^64<=n<=credit ->Yg34 s t -> (exists ev,YF s ev/\w2n(load_table(memory s)ev 64)=18446744073709551615) ->Yg36 s b ->Yg52 start s ->exists m,Yfx t m/\m<n.
End QtE.
Module QbR6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbJU QaR Qaxq QhA Qdt QcX QJ Qaq QG Qig QaD Qbm Qa0 QaT QaL.
Open Scope N_scope.
Definition Yg54 {F}(start:state 64 F):=forall en site s xs b ls rt,reached QG.entry_call start YaN en ->reached YaN en site s ->YJ site(strlit "htab_set")xs ->QJ.entry_call s(strlit "htab_set")xs b ls rt ->let call:=set_locals ls(dec_clock s)in exists bs tx msg fence first owns,Y7 call bs tx msg fence first owns/\ (forall ev tab key,YF7 call warm_addresses ev tab key ->Yan call msg 152 tab).
Theorem Yg55 {F}(start:state 64 F):Yg54 start ->YfAZ start.
Proof.
intros Rows en site s xs b ls rt Root Visit H E field h tab key At;right.
destruct(Rows en site s xs b ls rt Root Visit H E)as(bs&tx&msg&fence&first&owns&Tables&Address).
set(call:=set_locals ls(dec_clock s))in*.
pose proof Tables as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&B&T&_).
assert(Slot:YeK8 call bs tx msg tab).
{ destruct field.
- destruct At as(G&Dom&Slot&_);rewrite B in G;injection G as<-.
exists bs,(block_rows++[YaL]),YaL;split;[auto|split;[apply List.in_or_app;right;now left|exact(conj Dom Slot)]].
- destruct At as(G&Dom&Slot&_);rewrite T in G;injection G as<-.
exists tx,tx_rows,(Build_record_table 8 20 24 32);split;[right;left;auto|split;[cbn;tauto|exact(conj Dom Slot)]].
- destruct At as(G&Dom&Slot&_);rewrite T in G;injection G as<-.
exists tx,tx_rows,(Build_record_table 40 52 56 8);split;[right;left;auto|split;[cbn;tauto|exact(conj Dom Slot)]].
- exists msg,message_access_rows,(Build_record_table 152 20 24 4);split;[right;right;auto|split;[now left|exact(Address h tab key At)]]. }
destruct(YfjQ call bs tx msg fence first owns tab Tables Slot)as(top&r&Ptr&Fit&Id&Ready&_).
exists top,r;auto.
Qed.
End QbR6.
Module QbR7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgk Q0u Qap QG QQ QT QJ Qab QHK QyN Qai QaH Qaj Qac QcK Q17.
Open Scope N_scope.
Import Qa9v Qbq QS8 QzZ QBz Qgk Qar Qap.
Example opening_arena_check:arena_check(YrI YbRP(strlit "frame_new"))Yf3=true.
Proof. vm_compute;reflexivity. Qed.
Theorem preparation_depth_arenas {F}(start prep en:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start preparation prep ->lower<=clock prep ->Yx en=Yx prep ->YZ en.
Proof.
intros M B U P Site Time Same.
destruct(Yd7y start prep(proj1 M)Site)as(op&z&msg&ret&Open&_&_&_&Run&End&Clock).
pose proof(YY6 op z ret Run)as Tick.
pose proof(Y8d start op(lower+1)M B U P Open ltac:(lia))as Initial.
pose proof(YwS _(YaD5 YbRP(strlit "frame_new")YbRQ)Yf3 opening_arena_check op z _(path_mapped _ _ _ _ M Open)Initial Run Logic.I)as Finish.
destruct Finish as(hp&fp&sp&Pointers&Place);exists hp,fp,sp;split;[|exact Place].
unfold YaH;rewrite(f_equal snd Same:globals en=globals prep).
change(YaH(Yj prep)hp fp sp);rewrite End;exact Pointers.
Qed.
End QbR7.
Module Qmr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgk Q0u Qap QG QQ QT QJ Qab QHK QyN Qai QaH Qaj Qac QcK Q17.
Open Scope N_scope.
Import Qa9v Qbq QS8 QzZ QBz Qgk Qar Qap.
Example opening_arena_check:arena_check(YrI YbRP(strlit "frame_new"))Yf3=true.
Proof. vm_compute;reflexivity. Qed.
Theorem preparation_depth_arenas {F}(start prep en:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start preparation prep ->lower<=clock prep ->Yx en=Yx prep ->YZ en.
Proof.
intros M B U P Site Time Same.
destruct(Yd7y start prep(proj1 M)Site)as(op&z&msg&ret&Open&_&_&_&Run&End&Clock).
pose proof(YY6 op z ret Run)as Tick.
pose proof(Y8d start op(lower+1)M B U P Open ltac:(lia))as Initial.
pose proof(YwS _(YaD5 YbRP(strlit "frame_new")YbRQ)Yf3 opening_arena_check op z _(path_mapped _ _ _ _ M Open)Initial Run Logic.I)as Finish.
destruct Finish as(hp&fp&sp&Pointers&Place);exists hp,fp,sp;split;[|exact Place].
unfold YaH;rewrite(f_equal snd Same:globals en=globals prep).
change(YaH(Yj prep)hp fp sp);rewrite End;exact Pointers.
Qed.
End Qmr.
Module Q4O.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaq Qaf Qce QmR Qwg QwL ProtectedGlobal Qsb QkU QaA Qbt Qav.
Import QbI Qlc QiZ.
Import panSem.
Import Qad QN QkU Qbt QQ QT QJ QaA.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe Qa7 QgM.
Import Parameters.
Import ProtectedGlobal.
Import QaM Qar Qwt Qav Qmo QG Qlc Qaq Qce Qwg QmR QiZ QuI QCF Quj Qbt QwL QAR Qf7.
Import Qaf FrameIterationWork Qa3.
Import QCl Qai QCy QDk.
Import SourceSemantics.
Import QT QN QkO QaA QbX QtK QmZ Qap Qa7.
Import MessageFields QkU.
Import alignment.
Import QIY QQ Qar Qad.
Import extra.
Import finite_map alist.
Import QJ Qaf Qav QG2 QHj QG Qbd QaH QYM Qbe QT QaA Qap QN QQ Qa7 Qum QbM.
Import Qcc QaeS QaF QiZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Definition Yg56(p:prog 64):bool:=match p with|panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "mem_init" \/f=strlit "frame_mem_release") |_=>false end.
  Definition Yg57:=outside_names(map strlit["finish_child";"run_frames";"process_message";"process_message_call";"process_create_message";"process_unchecked_system_transaction"]++QYM.YDi).
Example fp_family_table:forallb(YaD Yg56 Yg57)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example fp_dispatch_root:excludes_site Yg56 Yg57 Yz=true.
Proof. vm_compute;reflexivity. Qed.
  Definition alloc_site(p:prog 64):bool:=match p with|panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "frame_mem_alloc") |_=>false end.
Example alloc_site_checks:forallb(YaD alloc_site Ynx)(functions guestAst)=true/\ forallb(YaD alloc_site Ykd)(functions guestAst)=true/\ excludes_site alloc_site Ykd YgO=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yg58 {F}(s u:state 64 F)p lower:mapped s ->base_addr s=n2w sourceBase ->YC QG.entry_call s lower ->YB QG.entry_call s lower ->alloc_site p=true ->reached QG.entry_call s p u ->lower<=clock u ->YZ u.
Proof.
destruct alloc_site_checks as(A&B&C).
apply(Yld alloc_site s u p lower A B).
- reflexivity.
- reflexivity.
- exact C.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;destruct tail;reflexivity.
Qed.
Definition Yg59(floor:N)(gs:fmap mlstring(panSem.v 64)):=exists fp,FLOOKUP gs(strlit "frame_mem_ptr")=Some(ValWord fp) /\floor<=w2n fp.
Lemma Yg5A floor g h:FLOOKUP h(strlit "frame_mem_ptr")=FLOOKUP g(strlit "frame_mem_ptr") ->Yg59 floor g ->Yg59 floor h.
Proof. intros E(fp&Fp&L);exists fp;rewrite E;auto. Qed.
Lemma Yg5B floor g h:(forall k,List.In k YKZ ->FLOOKUP h k=FLOOKUP g k) ->Yg59 floor g ->Yg59 floor h.
Proof. intros Eq;apply Yg5A,Eq;right;left;reflexivity. Qed.
Section FrameFloor.
Context {F:Type}(root:prog 64)(en:state 64 F).
Hypothesis Code:code en=Yi.
Hypothesis RootExcl:excludes_site Yg56 Yg57 root=true.
Hypothesis RootSafe:YrL root.
Variable floor lower:N.
Hypothesis Arenas:forall p s args,reached root en p s ->YJ p(strlit "frame_mem_alloc")args ->lower<=clock s ->YZ s.
Lemma Yg5C(s:state 64 F)p f args:reached root en p s ->YJ p f args ->f=strlit "mem_init" \/f=strlit "frame_mem_release" ->False.
Proof.
intros At Here Bad;pose proof(YaR Yg56 Yg57 fp_family_table root en p s Code RootExcl At)as Good.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_];cbn[Yg56]in Good;rewrite(proj2(bool_decide_spec _)Bad)in Good;discriminate Good.
Qed.
Lemma Yg5D p s q u:reached root en p s ->YbLx p s q u ->Y1y(Yg59 floor)lower q u.
Proof.
intros Site(f&args&ls&sh&In&Here&Enter& ->)r t Run Ok Low Ord.
pose proof(YN _ _ Code _ _ Site)as Cs;pose proof Enter as(vs&Args&Look&Tick);rewrite Cs in Look.
pose proof Look as Raw;unfold lookup_code in Raw;destruct(FLOOKUP Yi f)as[[ps[b rt]]|]eqn:D;[|discriminate].
destruct(_&&_)%bool in Raw;[injection Raw as<- _ _|discriminate].
pose proof checked_writer_exits as Ex;apply forallb_forall with(x:=f)in Ex;[|exact In].
unfold YbLy in Ex;rewrite D in Ex;pose proof(Yb2r _ false Ex _ _ _ Run)as Exit.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock t<=clock s-1)in Tk.
destruct r as[[| | | |v|tag x|evt]|];try contradiction;try discriminate Exit.
2:{ apply(Yg5A floor(globals s));[|exact Ord].
pose proof writer_exceptions_checked as All;apply forallb_forall with(x:=f)in All;[|exact In].
unfold Yaze in All;rewrite D in All;rewrite forallb_forall in All.
assert(A:List.In(strlit "frame_mem_ptr")YKZ)by(right;left;reflexivity).
exact(Yazc 8 _ _(All _ A)(set_locals ls(dec_clock s))t tag x Cs Run). }
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]].
- exfalso;exact(Yg5C s p _ args Site Here(or_introl eq_refl)).
- apply(Yg5A floor(globals s));[|exact Ord].
refine(Yuj _ 6 _ _ vs _ ls sh Look(set_locals ls(dec_clock s))t _ Cs Run);vm_compute;reflexivity.
- apply(Yg5A floor(globals s));[|exact Ord].
refine(Yuj _ 6 _ _ vs _ ls sh Look(set_locals ls(dec_clock s))t _ Cs Run);vm_compute;reflexivity.
- destruct(Yed _ _ _ _ _ _ _ _ YAx Look)as(n&_&N& ->).
destruct(YzG n(set_locals ls(dec_clock s))t v Cs N Run)as(old&low&S&Fp&Above&Room&_&_&G).
apply(Yg5A floor(globals s));[|exact Ord].
rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|reflexivity].
- destruct(Yed _ _ _ _ _ _ _ _ QaA.release_lookup Look)as(w& -> &W& ->).
destruct(YaCq _ _ _ s t w v Look Run)as(G&_).
apply(Yg5A floor(globals s));[|exact Ord].
rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|reflexivity].
- assert(Dl:FLOOKUP Yi(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(Yh guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Dl Look)as(n&_&Arg& ->).
destruct(Arenas p s args Site Here ltac:(lia))as(hp&fp&sp& (Hp&Fp&Sp) & (O1&O2&O3&O4&O5&_)).
destruct(YdH5(set_locals ls(dec_clock s))t fp sp n v Cs Fp Sp O4 O5 Arg Run)as(_&_&G&Le&_).
destruct Ord as(fp0&F0&L0);change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp0))in F0;rewrite Fp in F0;injection F0 as<-.
exists(Yac fp n);rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[split;[reflexivity|lia]|exfalso;exact(Ne eq_refl)].
- exfalso;exact(Yg5C s p _ args Site Here(or_intror eq_refl)).
Qed.
Lemma Yg5E x:reached root en(fst x)(snd x) ->YrL(fst x) ->Y1y(Yg59 floor)lower(fst x)(snd x).
Proof.
induction x as[[p s]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros Site Safe.
refine(YbLn YKZ(Yg59 floor)_ lower p s(YN _ _ Code _ _ Site)Safe _).
- intros g h Eq;apply Yg5B;intros k In;apply Eq;exact In.
- intros q u Edge;destruct(YbM0 p s q u Edge(YN _ _ Code _ _ Site)Safe)as[Child|Writer].
+exact(IH(q,u)(YPw _ _ _ _ Edge)(reached_child _ _ _ _ _ _ Site Edge)Child).
+exact(Yg5D _ _ _ _ Site Writer).
Qed.
Theorem Yg5F r t:evaluate(root,en)=(r,t) ->Yb2c r ->lower<=clock t ->Yg59 floor(globals en) ->Yg59 floor(globals t).
Proof. intros Run Ok Low Init;exact(Yg5E(root,en)(reached_root _ _)RootSafe r t Run Ok Low Init). Qed.
End FrameFloor.
Example dispatch_directly_safe:YrL Yz.
Proof. intros k In;vm_compute;reflexivity. Qed.
  Theorem Yg5G {F}(en t:state 64 F)floor lower r:code en=Yi -> (forall p s args,reached Yz en p s ->YJ p(strlit "frame_mem_alloc")args ->lower<=clock s ->YZ s) ->evaluate(Yz,en)=(r,t) ->Yb2c r ->lower<=clock t ->Yg59 floor(globals en) ->Yg59 floor(globals t).
Proof.
intros C Ar;exact(Yg5F Yz en C fp_dispatch_root dispatch_directly_safe floor lower Ar r t).
Qed.
End Q4O.
Module QbR8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qa7 QEx Qhh Qvj QwK Qkz Qa2 Qbu QPT Qgp Qj5 Qbp QaP Qa3.
Import SourceSemantics.
Import panSem.
Import Qbu Qap Qa2 Qab.
Import lemmas.
Import SourceSemantics Parameters.
Import QT QdH.
Import asm.
Import QoT Qa7 QmZ.
Import QkO Qf0.
Import alignment.
Import QtL QF7 Quj Qcs.
Import QPW QAJ.
Import Qa2 Qpy Qa7.
Import ProtectedGlobal Qat Qa9.
Import QMs QaM QKr QCO.
Import QT Qgk QaH QJ QaP Qab.
Import Qap FrameIterationWork.
Import Qkz Qa3 QeG QcE Qbp Qhh.
Import finite_map alist.
Import extra.
Import QT QJ QPP QQh Qow Quj QbX Qap QCu.
Import list.
Import Qcs QtL Qkz QVW QF7.
Import Qa3 FrameIterationWork.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmN Qsx Qhj QbY Qem QSF.
Import Qa3 FrameIterationWork Qww QAw QaP Qf0.
Import Qa2.
Import Qj5 Qbu Qgp QbF.
Import ProtectedGlobal.
Import Qlc QiZ QT QJ.
Import alist.
Import panProps.
Import QgM.
Import ProtectedGlobal.
Import QaM Qwt Qlc QCF Quj QAR Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj QaH Qbe QT Qap Qa7 Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ.
Open Scope N_scope.
Local Opaque evaluate.
Lemma Yg5H {F}(start s:state 64 F):Yb4 start s ->Yb4 start(dec_clock s).
Proof.
intros(ev&rec&tail&root&stack&Live&Nest&Spill&L&Banks&Buf&Ch).
destruct(YZa start s(dec_clock s)root stack ev rec tail Nest Spill L ltac:(change(clock s-1<=clock s);lia)ltac:(intros;reflexivity))as(Sp&La).
exists ev,rec,tail,root,stack;split;[exact Live|split;[exact Nest|split;[exact Sp|split;[exact La|split;[exact Banks|split;[exact Buf|exact Ch]]]]]].
Qed.
    End QbR8.
Module QbR9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaQ Qap Qaa QaG QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qaa Qay Qao Qcm Qa7 QEx Qhh Qvj Qb1 QwK Qkz Qa2 Qbu QPT Qgp Qj5 Qbp QG QaP Qar Qa3.
Import SourceSemantics.
Import QKN QDP.
Import panSem.
Import Qbu Qar Qap Qaa Qa2 Qab.
Import lemmas.
Import SourceSemantics Parameters.
Import QT QQ QdH.
Import asm.
Import QoT Qao Qay Qa7 QmZ.
Import Qaa Qar QkO Qf0.
Import alignment.
Import QtL QF7 Quj Qcs.
Import QPW Qcm QAJ QoL.
Import Qa2 Qpy Qa7.
Import ProtectedGlobal Qat Qa9.
Import QMs QaM QKr QCO.
Import QG QT QQ Qgk QaG QaH QJ Qao Qay QaP Qab.
Import Qap Qaa FrameIterationWork.
Import QJA Qar QDP Qkz Qa3 QeG QMC QuZ QFC QbD QZj QcE QY0 Qbp QmM QKN Qhh.
Import finite_map alist.
Import extra.
Import QT QJ QPP QG QQh Qow Quj QbX Qap QCu.
Import list.
Import QQ Qcs QtL Qkz QVW QF7.
Import Qa3 FrameIterationWork.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmN QG Qar Qsx Qhj QbY Qem QSF.
Import Qa3 FrameIterationWork Qww QAw QaP Qf0.
Import Qa2.
Import Qj5 QMC Qbu Qgp QFC QbF QZj.
Import ProtectedGlobal.
Import Qlc QiZ QQ QT QJ Qao.
Import alist.
Import panProps.
Import QgM.
Import ProtectedGlobal.
Import QaM Qwt Qlc QCF Quj QAR Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj QG QaH Qbe QT Qaa Qap QQ Qao Qay Qa7 Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ Qar Qmw QJA QmM QuZ QMC QbD QFC QY0 Qee.
Import Base.
Import QG QQ QT.
Import QaG Q8y FrameIterationWork QeG Qcm Qgp Qb1 QaH Qao Qay Qap Qar.
Import QR7.
Import QuZ QMC QFC QY0 QGp QDh QZj QmM.
Open Scope N_scope.
Local Opaque evaluate.
  Lemma Yg5I {F}(start s t:state 64 F):Yb4 start s ->evaluate(YR,s)=(None,t) -> (forall ev rec,YaE s ev rec ->YH ev ->w2n rec+104<=w2n ev ->YdX s t ev rec) -> (forall ev,YF t ev ->Yad t ev) -> (forall fp fp',FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->Yb4 start t.
Proof.
intros(ev&rec&tail&root&stack&Live&Nest&Spill&Launch&Banks&Buf&fp&Fp&Chk)Run Obs BufT Mono.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(Obs ev rec Live Fr Gap)as(Next&Keep).
destruct(YZa start s t root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Run)Keep)as(Sp&La).
assert(Old:parked_banks(memory t)tail=true).
{ rewrite(YfEb s t root stack ev rec tail Nest);[exact Banks|].
intros a A;apply Keep;split;[now right|];intro Eq;rewrite Eq,Yq in A by(pose proof(w2n_lt ev);lia);lia. }
pose proof(BufT ev(proj1(proj1 Next)))as Bt;pose proof Bt as(fp' &Fp' &_).
exists ev,rec,tail,root,stack;split;[exact Next|split;[exact Nest|split;[exact Sp|split;[exact La|split;[exact Old|split;[exact Bt|]]]]]].
exists fp';split;[exact Fp'|exact(Yfzj s t root stack ev rec tail fp fp' Nest Keep(Mono fp fp' Fp Fp')Chk)].
Qed.
Lemma Yg5J {F}(s t:state 64 F)j:YbS s t j ->Ysv s t j.
Proof. intro C;unfold Ysv,YfUD,YfUC,QY0.after_mload_cases,YfTH;repeat split;left;exact C. Qed.
  Theorem Yg5K input ctxt s0 k x y j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YR(dec_clock x) ->mapped(dec_clock x) ->Yb4 start(dec_clock x) ->YZ(dec_clock x) ->evaluate(YR,dec_clock x)=(None,y) ->source_work YA YR(dec_clock x)=Some j -> (forall ev,YF y ev ->Yad y ev) -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->YfEW(dec_clock x)y j -> (Ysv(dec_clock x)y j ->Yb4 start y) ->Yb4 start y.
Proof.
intros D start Iter M Bh Arena Run W P1 P2 Un Res.
set(s:=dec_clock x)in*.
assert(T:(forall ev rec,YaE s ev rec ->YH ev ->w2n rec+104<=w2n ev ->YdX s y ev rec) ->Yb4 start y)by(intros O;exact(Yg5I start s y Bh Run O P1 P2)).
destruct(classic(YfKD s y j))as[AJ|NJ].
2:{ apply T;intros ev rec L Fr Gap;destruct(YfKE s y ev rec j M Fr Gap L Run W Un)as[A|B];[contradiction|exact B]. }
destruct(classic(YbS s y j))as[Cl|NC];[exact(Res(Yg5J s y j Cl))|].
destruct(classic(YfTG s))as[Af|NAf].
{ apply T;intros ev rec L Fr Gap;destruct(YfTI input ctxt s0 k s y ev rec j D Iter M Fr Gap L Run W Af)as[C|B];[contradiction|exact B]. }
assert(A1:YfTH s y j)by(right;exact(conj AJ NAf)).
destruct(classic(YfTK s))as[PM|NPM].
{ apply T;intros ev rec L Fr Gap;exact(YfTL s y ev rec j M Fr Gap L Run W NC Arena PM). }
assert(NMF:~YfTJ s).
{ intro MF;apply NPM;apply(YfU3 s);[|exact MF].
exact(Ydcw(dec_clock s)s eq_refl(proj2(Yfzo start s Bh))). }
destruct(classic(YfUB s))as[PB|NPB].
{ apply T;intros ev rec L Fr Gap;exact(YfUA false s y ev rec j M Fr Gap L Run W NC Arena PB). }
destruct(classic(YfU5 true s))as[PW|NPW].
{ apply T;intros ev rec L Fr Gap;exact(YfUA true s y ev rec j M Fr Gap L Run W NC Arena PW). }
destruct(classic(Yg2m s))as[SF|NSF].
{ apply T;intros ev rec L Fr Gap;exact(Yg2n s y ev rec j M Fr Gap L Run W NC Arena SF). }
apply Res;split;[split;[split;[split;[exact A1|right;exact NMF]|right;exact NPB]|right;exact NPW]|right;exact NSF].
Qed.
    End QbR9.
Module BBPc.
Import QZ.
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
Import Qg4 QkR Qb7 QbP Qaw QdP QaH Qa3 FrameIterationWork.
Import Qwd Qfy QaP Qbp QMW Qj5 QNY Qkj QSx QuV Qct Qcc Qar Qrm Qrr Qcj Qzg Qij Qib Qes Qbr QS8 QbW QaO QRZ Qao Qay Qsh QfP Qym Qaj Qd8 QaA QNl QAP Qdx Qbo Qbf Qdb Q3g QaI QbK Qgz QbP0 QU.
Import Qng Qhw Qnk QaK Qaa QaV QbQ QaG SiteTracker QbF QY QOd Qx4 Qc8.
Import Qwz QVF QQi Qf5 Qag Qcu QcI Qca Qk1 QiB Qak Q3h QyB QdX QUA QZ QT Qea Qap Qam QlX Qai QdI Qna Qdm Qaf QJ Qab Qck QvI QN QG Qip Q0H QiH Q90 QbN9 Q1e Q6p Qb0 QsQ Qdg Qch Qil QiK Qln QcX Q1W Qig QQ Qah Qac Qaq QuR Qj9 QiX QmD QjF QcS.
Import Base.
Import SourceSemantics.
Import QTX QT QDz QU Qan Qah Q6h Q9Z QmG QaE QQ QbF Qba Qf2 Qac Qai QdF Q2T Qaf Qaq QJ QbK QY QN Qc5 QG Qaz Qbz Qak Q1B Qnz QbN5 QZ Qap Qbr QaG QdI QyB QjF QcO QcK QcS Qy5 Qc7 Qaj.
Import Parameters.
Import extra.
Import QT1 Q44 Qbk Qdm QcX QuR Q17 Q3W Q0u QSm QR4 QcK QcI QyN Qv7 QHK QPj Qa7 Qaw.
Import Qls Qdj Q0H QnX QdF QbES QbBM QbBJ QBR Qea QiH QzX Qf2 Qq3 Qeh Qav Qip QbBL Qai Qcy Qck QvI QcS Qb0 Qab QbF.
Import Qil SiteTracker.
Import Q6Y Q3h Q0S QAP QiK Qaa QjF QaG QQ Qk1 QdX QbQ Qc0 QaK QaU Qao Qdx QbK Qaj QdI QZZ QG QJ Qaf QN QT Qaq QY QaV Qbo Qf5 QVF QlX Qap Qag Qcu Qam QiX QZ Q8R QmV QbR5 QQi.
Import list.
Import Q8K Qf5 Qf9 QDd QzE QZE Q8x QbBr QbBs QbBu QbBz QbC5 QBR QzX Qta Qk2 Qca Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 QlX Qna Qng Qn2 QnN QjF Qls Qip QiK QRZ Qk0 Q6Y QdU Qg4 QnQ.
Import Qgk QtA Qck Qkd QLp QaB QaA.
Import Qt4 QkJ QaC QNa QNh QsM QdJ QdE QMZ QAA Qw4 QaJ QmL QIo Qs6 QVB QJA Q3B Q3I QZe.
Import Q2A QbF Qfy QbEj QVn QGp.
Import QT QN QU Qcf Qa4 QbI Qbc Qez QlJ QaQ Qap QaG Qmn QaH FrameIterationWork QJ Qab.
Import QnO QaD Qdw Qby QQ Qag ProtectedGlobal QcI Qae Qad QY.
Import Qdu Qh6 Qam Qfh Qmy Qnw QnV QdT QZ Qaa Qka Qfx Qgu Qak QbK Qaq Qbk Qba QaV Qac Qir QfR Qfa Qnh QgH QbQ QaF Qpu Qay Qao Qbo Qaj Qm7 Qob Qes QlK QFX QL0 Qr0 QDb QvL QAs QBa QaK QdX Qcu Qsh Qct QEJ Qch Qbr QuV QMM Qcm QbS Qa7 QRt QEx Qwd Qhh Qvj Qb1 QwK Qa2 Qbu QfP Qea QOe QPT Qgp Qj5 QeY Qcj Qbp QG Qaf Qaw QaP Qah Qb7 Qar QMT QST QuB Q5p QDP Qkz QMW Qa3 Qb0 QkN QuR QWR Qcc QbJ QeG Qxo Q87 QxL QBl Qgm QWw QcO Qge Qiu Qb6 Qcy QxN QbEa QjK Qo2 QKN Qih QyA Q4q QlE QbP QbEb QbEc QbEd QUJ QbEe QbEh QMC QuZ Qx8 QmM Q2q QRJ QbD QqR QaI QbQZ QmE Qus Q3U QY0 QAa Qoh QtE QbQo Q4J Qdp QbR6 QcX Qai Qlz QZj QFC.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qt8 QsO QDK Qwd Qcy Qfy QBl Qls Qdm Q3W QbQe QbQf Qb0 QbQg QtG Qj5 QkN QbQd QfC Qgr Qgt QmN Qgy Qot QdG Qb8 Qb6 QbR7 Qdj Qmr Qr2.
Import Q17 Qgk Q1e Q2A Q0u QcK QcX QG QQ QT QN QJ Qaa Qaw Qah QU QZ QY Qab QdI QsQ Qig QPj QHK Qzx QyN Qyy Q1q QbFA QO4 QFM QOW Qaq QUu Qnq Qlz QY0 QuR QGp Qai Qdg QcI Qaf Qv7 QR4 QSm Qag Qcu QZj QFC.
Import QaG Qaj Q8y QmE Qf4 Qam FrameIterationWork QbS QeG QaF Qcm QmM Qgp Qb1 QaH Qao Qay Qap Qea Qar Qbc.
Import Ql8 QDh Qdp.
Import Relations.
Import Qtc QTM Qbp QDh Qai Qcy QaI Qcj QqR Qa3 FrameIterationWork QU QaG Qaa Qbv Qiu QeG Qa2 QY Qac Q3U QZ QaP Qb7 QbP Ql8 Qx0 QzO QaH.
Import QtE QKN QDP Qb0 Qfy QDK QCG QuB QbJ.
Import panSem.
Import QRh Qbv QuB QCG Qbu Qar Qrr QcS Qes QuV Qap Qaa QZ Qa2 QaK Qab QOe Qct.
Import lemmas.
Import QT QN QU QjN Qvf QQ QOc QKW QaZ QaY QkL Qva QdH.
Import asm.
Import QQg Qp8 Qew QB6 Ql6 Qmk QoA Qbq QoT Qbn Qpk Qk7 Qbx Qao Qay Qa8 Qa1 Qax QeL Qam QaK QaO Qa7 QmZ Que.
Import Qjf QZ Qaa QkU Qar Qiw QkO QaN Qf0.
Import alignment.
Import QtL Qcu QF7 QjO Quj QcI Qwl Qcs.
Import QPW QTa Qes Qj6 QeU QaG Qdu.
Import QL9 QYZ QFX Q9r QYp QsM Qgl Qiu FrameIterationWork Qcm.
Import QzB Qdz Qfx QcL Qgu Qfa Qbo QaC Qbg QrX QGV QSh QUR QCd QAJ QvD Q9U Qtb QUj QbI Qmt Q7x QbAP QSt QbAN QV7 QSY QDD QUf QbAO QCR QCo QvE QdU QW8 QoL QVK QbAU Qka Q6o.
Import QL2 Qs6 Qai Qao Qay QT QN Qrf Qhi Qam QaY QU QQ QZ Qjf Qc9 Qap Qa2 QBt QGE Qpy Qly QaO QaK Qa7 QaZ QaN QpT QsU Qm9 Qa1 QaA QeL QC7 Qlk Qtj QcA Qdb QGQ QmC Qbr Qa5 Qbb Qax Qer QcZ QfX Qlt Qak Qt9 Qvh QHM QIx Qaf Qac QY Qar Qbv Qco Qjj Qah Qaa Qg5 QjY QbQ Qos QG QbP QJ QHb Qqz Quk QJY QI6 QHc Qae Qch.
Import Qa4 Qc8 Qqk Qlr Qct Qbh Qbk QBp QHG QI3 QdJ QjU Qb2 Qj1 QIZ Qag ProtectedGlobal Qat Qa9 QgR QcU.
Import QLn QdE QF1 QL4 Qhw QMx Qd8 Qoa QMr QmL QBw Qab Qaj QMs QjM Qft QGo Qq8 QlI QaM Qbl QjX QKr Qcf Qqq QJp Qaq QbK QCO QGG QLg QIP QRd Qi9 Q4R.
Import QSK QDP QbD QcE QY0 Qbp QmM QkN QKN Qhh.
Import finite_map alist.
Import QN QT QJ Qaf QU QAh QaN QbH Qtb Qex QPR Qci QPP QG QuI QBE QQh Qow Qaq Quj QlD QbX QQc QaC QZ QeM Qap QxP Qak QCu Qhw Qaj QbP QQ QIs QSl QbQ Qcs QtL Qc8 QbI QcI Qwl QGD Qgf Qkz QVW QjO QF7.
Import QdP Qbs QY Qa3 FrameIterationWork Qvm.
Import QpC Qac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmN QG Qar Q2Q Qog Ql9 Qh2 Qsx Qq4 Qhj QbY QHB QBe Q3V QrR QrI Qem Qeo QrD Qhn Qh3 Q5g QO3 QPr Qni Qfk Q6j QjE Q5f Q6e QSF QVi Qak Qbx QVD Q7i QYa Qm3.
Import Qa3 FrameIterationWork Qww QAw QZ Qa8 QaP Qf0.
Import QB9 Qiu Qa2 QgE QgB Qx0 QRX QbJ QbT Qn0 Qro Qlw QHa QpC Q54 Qb0 Qgp QZj Qmw.
Import Qaq Qaf Qce QmR Qwg QaF0 Ql1 Qdg QwL ProtectedGlobal Qsb QcS QnH QBW Qk0 Qav.
Import QbI QY QaI QZz Qlc QiZ Qeh Q8n Qad Qax QN QU Qet Qrw Qa1 QkU Qbt Qc6 Qbq QQ QfG QT Qfs QaC QoM Qf6 Qms Qqu Qk6 QJ QqM Qjb Qrh QoO Qnm Qns QcV Qao Qbn QjB QaA Qer QeM Qiv QqD.
Import alist.
Import panProps.
Import QmU Qsc QqL QgX QcQ QqX Qud Qt6 QfV QaY Qms Qdo Qdd Qoe Qaj Qjl.
Import QgM Qto Qtk Qrx Qrp Qur QuA Qvn QuC QuL Qt7 QuG Qmh Qu8.
Import Qtv ProtectedGlobal Qo6 QgS Qa4.
Import QuD Qtf Ql0 Qp0 Qsw Qui QsV QaM Qpo QsH Qv4 Qtr QvY Qws Qwt QwA Qvp Qsr Qbs Qan QmQ QcB Qmo QqN QcW Qah Qaw QbH QnP Qn5 Qlc Qaq Qci Qce QhB Qwg QmR QuI QCF Quj Qk8 Qbt QwL Qag QwG QAR QBW QnH QaI Qf7 Qa3 QCl QBG QbG QCy QDk QDy QkO QbX QeM QfQ Qxr QtK QaN Qc8 Qma QmZ Qy8 QeL Qlg QCI QfR QvM.
Import MessageFields QkU.
Import QRG Qny QIY QAd.
Import Qad QZT Qaf Qav QbW QG2 QaW QHj QG Qd5 Qb8 Qbd QPJ Qdg QaH QYM Qdk Qbe QvV QT Qax QU Qaa QaA Qap QaC QN QQ QdS Qam QaK QaO Qao Qay Qhm Qa1 QaL QZ Qa7 Qon Qfh Qyt Qyv Qum Qc9 Qg0 Qbc Qd1 QkZ QbM Qqa QaeS Q1X QiZ QaF Qqe QcL QcO Qab QbS QrF QaZ.
Import FrameIterationWork QpC.
Import QJ QY QbC Qbg QAF Qai QaU Qar Qmw Q4O Qcc Qcj QkJ QJA QkN QVL QVr QOs QMI QAx QlP QWY QRJ QbD Qku QHV QHv QTM Qee Qbv Qco QR7 QFI Qvr Qx8 Qmx QvE QOf Qw4 QbR8 QuZ QMC QFC QY0 QGp QDh QZj QmM.
Import QbR9 Qt4 QlE.
Open Scope N_scope.
Local Opaque evaluate.
  Theorem Yg5L {F} root(start s t:state 64 F):panSem.code s=Yi ->reached root start YR s ->evaluate(YR,s)=(None,t) -> (exists mid fin,reached root start Ybo mid/\evaluate(Yex,YaZ s)=(None,mid) /\ Ya mid(strlit "done")(n2w 1) /\Yj mid=Yj s/\evaluate(Ybo,mid)=(None,fin) /\t=YcX s fin(strlit "done")) \/ (exists pc u,let call:=Ybp(YaZ s)pc in eval s(Ybc(strlit "ev")0)=Some pc/\reached root start Yz call/\ evaluate(Yz,call)=(None,u) /\t=Yku s u pc).
Proof.
intros C At E;destruct(YbN2 _ _ _ _ _ _ _ _ At E)as(x&fin& [= <-] &Sq&B& ->).
destruct(Ya5 _ _ _ _ B)as(mid&Left&Right).
assert(Visit:reached root start Yex(YaZ s))by(eapply reached_child;[exact Sq|apply seq_left_run]).
destruct(YbN3 _ _ _ _ Visit Left)as[(D&Data)|(pc&u&Pc&Path&Call& ->)].
- left;exists mid,fin;split;[eapply reached_child;[exact Sq|eapply seq_right_run;exact Left]|auto 8].
- right;destruct(Yaz YA Yz(Ybp(YaZ s)pc))as(n&N).
assert(D:Ya u(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(Yahy(Ybp(YaZ s)pc)u n C Call N);unfold Ybp,YaZ;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Right with evaluate(_,?st)=_=>set(last:=st)in*end.
assert(Dl:Ya last(strlit "done")(n2w 0)).
{ unfold last,YcX,Ya;cbn[set_locals set_var locals res_var];repeat match goal with|-context[match ?x with Some _=>_|None=>_ end]=>destruct x end;rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D. }
destruct(Yaz YA Ybo last)as(j&J);destruct(Yahx _ _ _ Dl Right J)as(-> &_).
exists pc,u;split;[exact Pc|auto].
Qed.
Theorem Yg5M input ctxt s0 k lower head x y j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j -> (forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) ->~Ysv(dec_clock x)y j -> ~(Ydcv a op \/95<=w2n op<=127 \/144<=w2n op<=159) ->YIh a ->YIh u) -> (Ysv(dec_clock x)y j ->Yb4 start y) ->Yb4 start y.
Proof.
intros D start U P At Past On Run Cut Bx W OtherB ShortRes.
pose proof(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)as C1.
pose proof(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)as C2.
assert(M:mapped start)by(split;[exact C1|exact C2]).
pose proof(QY.reached_trans _ _ _ _ _ _ At(Yck head x Past))as Visit.
destruct(Qb7.Yfo x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
destruct(classic(Ysv(dec_clock x)y j))as[AS|NAS];[exact(ShortRes AS)|].
assert(NC:~YbS(dec_clock x)y j)by(intro C;exact(NAS(Yg5J _ _ _ C))).
destruct(Yg5L _ start(dec_clock x)y(proj1 Mi)Inside Run)as[Fin|(pc&u&Pc&Site&Body&Ey)].
{ exfalso;apply NC;destruct Fin as(mid&fin&Reach&Sel&Done&Fm&FinRun& ->).
destruct(Yaz YA Ybo mid)as(j' &J').
apply(YCC(dec_clock x)_ j(12+j')(proj1 Mi)Run W).
exists mid,fin,j';split;[exact Sel|split;[exact Done|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
pose proof(Yme start x Yce lower M(Yaa _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
assert(P1:forall ev,YF y ev ->Yad y ev).
{ assert(Live:YIh(dec_clock x))by exact(proj2(Yfzo start x Bx)).
assert(Cu0:lower<=clock u)by(subst y;exact Cut).
assert(By:YIh y).
{ subst y;set(a:=Ybp(YaZ(dec_clock x))pc)in*.
pose proof(Ydcw(dec_clock x)a eq_refl Live)as La.
destruct(YVI a u Body)as(op&Fetch);apply(Ydcw u);[reflexivity|].
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(classic(Ydcv a op))as[C|Bad];[exact(Ydcx a u op C Fetch Ma La Body)|].
destruct(classic(95<=w2n op<=127 \/144<=w2n op<=159))as[Rg|OtherByte];[|exact(OtherB pc u op Pc Site Body eq_refl Fetch NAS ltac:(tauto)La)].
destruct La as(ev&rec&Fr&Gap&Stack);exists ev,rec;split;[exact Fr|split;[exact Gap|]].
apply(Ydct a u ev rec(w2w op)Fetch Ma Fr Gap Stack);[|exact Body].
intros z r Call Flow;destruct Rg as[Pu|Sw].
- destruct Arena as(hp&fp&sp& (Hp&_) &_&Hi&_).
exact(Ydd5(w2n op)(Ya2 a(w2w op))z ev rec hp r Pu eq_refl Ma Fr Hp Hi(YQq a _ ev rec eq_refl Stack)Call Flow).
- exact(Ydd2(w2n op)(Ya2 a(w2w op))z ev rec r Sw eq_refl Ma Fr(YQq a _ ev rec eq_refl Stack)Call Flow). }
intros ev Ev;destruct By as(ev' &rec' &_&_& (Sy&Bf)).
unfold YF in Ev;pose proof(proj1 Sy)as Ev';unfold YF in Ev';rewrite Ev in Ev';injection Ev' as<-;exact Bf. }
assert(P2:forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp').
{ intros fp fp' Fs Ft.
assert(Cu:lower<=clock u)by(subst y;exact Cut).
assert(Init:Yg59(w2n fp)(globals(Ybp(YaZ(dec_clock x))pc)))by(exists fp;split;[exact Fs|lia]).
assert(Ar:forall p s args,reached Yz(Ybp(YaZ(dec_clock x))pc)p s ->YJ p(strlit "frame_mem_alloc")args ->lower<=clock s ->YZ s).
{ intros p s args Sub Here Low.
assert(Al:alloc_site p=true)by(destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(Yg58 start s p lower M(Yaa _ _ _ D)U P Al(QY.reached_trans _ _ _ _ _ _ Site Sub)Low). }
destruct(Yg5G _ u(w2n fp)lower None(YN _ _(proj1 M)_ _ Site)Ar Body Logic.I Cu Init)as(fp'' &F2&L2).
subst y;change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Ft;rewrite F2 in Ft;injection Ft as<-;exact L2.
}
exact(Yfzn start(dec_clock x)y j Mi(Yg5H start x Bx)Arena Run W P1 P2(fun Un=>Yg5K input ctxt s0 k x y j D Inside Mi(Yg5H start x Bx)Arena Run W P1 P2 Un(fun AS=>False_rect _(NAS AS)))).
Qed.
  Definition Yg5N {F}(start:state 64 F)lower:= (forall head x y j pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) ->~Ysv(dec_clock x)y j -> ~(Ydcv a op \/95<=w2n op<=127 \/144<=w2n op<=159) ->YIh a ->YIh u) /\ (forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->Ysv(dec_clock x)y j ->Yb4 start y).
Theorem Yg5O input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yg5N start lower ->Yfzq start lower.
Proof.
intros D start U P(OtherB&Short)head x y j At Past On Run Next Cut Bx W.
exact(Yg5M input ctxt s0 k lower head x y j D U P At Past On Run Cut Bx W(fun pc u op=>OtherB head x y j pc u op At Past On Run Next Cut Bx W)(Short head x y j At Past On Run Next Cut Bx W)).
Qed.
End BBPc.
Module Qoy.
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
Import Qaw QaH Qa3 FrameIterationWork.
Import QaP Qbp Qj5 Qcc Qcj Qao Qay Qdx.
Import Qng SiteTracker QbF QY Qx4.
Import Qwz QVF QQi QiB QT Qap Qam Qai Qna QJ Qab QG Qil QiK QQ Qah Qac QmD QjF.
Import Base.
Import SourceSemantics.
Import QT Qah QQ QbF Qac Qai QJ QY QG Qap QjF QcK.
Import Parameters.
Import extra.
Import Q17 Q0u QcK QyN QHK Qa7 Qaw.
Import QbES QbBM QbBJ QBR Qq3 QbBL Qai Qab QbF.
Import Qil SiteTracker.
Import QiK QjF QQ Qao Qdx QG QJ QT QY QVF Qap Qam Q8R QmV QbR5 QQi.
Import list.
Import QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import Qgk.
Import QkJ Qw4 QJA.
Import QbF QVn QGp.
Import QT QaQ Qap QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal QY.
Import Qam Qfx Qac Qfa QaF Qay Qao QDb QbS Qa7 QEx Qvj QwK Qa2 Qbu QPT Qgp Qj5 Qcj Qbp QG Qaw QaP Qah Qkz Qa3 Qcc QeG QMC QuZ QmM QAa Q4J Qai QFC.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qj5 Qgr QmN.
Import Q17 Qgk Q0u QcK QG QQ QT QJ Qaw Qah QY Qab QHK QyN QGp Qai QFC.
Import Q8y Qam FrameIterationWork QbS QeG QaF QmM Qgp QaH Qao Qay Qap.
Import QDh.
Import Relations.
Import Qbp QDh Qai Qcj Qa3 FrameIterationWork QeG Qa2 QY Qac QaP QaH.
Import panSem.
Import Qbu Qap Qa2 Qab.
Import lemmas.
Import QT QQ QdH.
Import asm.
Import QoT Qao Qay Qam Qa7 QmZ.
Import QkO Qf0.
Import alignment.
Import QtL QF7 Quj Qcs.
Import QPW.
Import FrameIterationWork.
Import Qfx Qfa QAJ QoL.
Import Qai Qao Qay QT Qam QQ Qap Qa2 Qpy Qa7 Qac QY Qah QG QJ.
Import ProtectedGlobal Qat Qa9.
Import Qab QMs QaM QKr QCO.
Import QcE Qbp QmM.
Import finite_map alist.
Import QT QJ QPP QG QQh Qow Quj QbX Qap QCu QQ Qcs QtL Qkz QVW QF7.
Import QY Qa3 FrameIterationWork.
Import Qac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmN QG Qsx Qhj QbY Qem QSF.
Import Qa3 FrameIterationWork Qww QAw QaP Qf0.
Import Qa2 Qgp.
Import ProtectedGlobal.
Import QY Qlc QiZ QQ QT QJ Qao.
Import alist.
Import panProps.
Import QgM.
Import ProtectedGlobal.
Import QaM Qwt Qah Qaw Qlc QCF Quj QAR Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj QG QaH QT Qap QQ Qao Qay Qum QbM QiZ Qab QbS.
Import FrameIterationWork.
Import QJ QY Qai Qcc Qcj QkJ QJA Qee QR7 QuZ QMC QFC QGp QDh.
Import Qam Qby QaF QmM Qw4 QV0 Qvj Qgp Qbu QBh Qbe Qa7 QDb.
Import BBPc QDb Qw4 QmM.
Open Scope N_scope.
Local Opaque evaluate.
  Lemma Yg5P(op:word 8):YrB(w2n op)=true -> ~(Yyl YcN 3(w2w op)=true \/95<=w2n op<=127 \/144<=w2n op<=159) ->w2n op=231 \/w2n op=232.
Proof.
intros C Not;unfold YrB in C;apply orb_true_iff in C as[Ext|Old].
- apply orb_true_iff in Ext as[A|A];apply N.eqb_eq in A;[left|right];exact A.
- exfalso;apply Not;unfold YdCE in Old;apply orb_true_iff in Old as[Swap|Placed].
+apply andb_true_iff in Swap as(Lo&Up);apply N.leb_le in Lo,Up;right;right;lia.
+unfold YdBU in Placed;apply orb_true_iff in Placed as[Imm|Static].
*apply andb_true_iff in Imm as(A&B);apply N.leb_le in A,B;right;left;lia.
*left;exact Static.
Qed.
  Lemma Yg5Q {F}(s y:state 64 F)j pc(op:word 8):eval s(Ybc(strlit "ev")0)=Some pc ->eval(Ybp(YaZ s)pc)Yar=Some(ValWord(w2w op)) ->~Ysv s y j -> ~(Ydcv(Ybp(YaZ s)pc)op \/95<=w2n op<=127 \/144<=w2n op<=159) -> (w2n op=231 \/w2n op=232) \/(w2n op=86 \/w2n op=87) \/YfTG s \/YfTJ s \/YfUB s \/YfU5 true s \/Yg2m s.
Proof.
intros Pc Fetch NAS NB.
destruct(classic(YfTG s))as[A|NA];[right;right;left;exact A|].
destruct(classic(YfTJ s))as[Mf|NMf];[right;right;right;left;exact Mf|].
destruct(classic(YfUB s))as[Pb|NPb];[right;right;right;right;left;exact Pb|].
destruct(classic(YfU5 true s))as[Pw|NPw];[right;right;right;right;right;left;exact Pw|].
destruct(classic(Yg2m s))as[Sf|NSf];[right;right;right;right;right;right;exact Sf|].
assert(NAJ:~YfKD s y j).
{ intro AJ;apply NAS;split;[split;[split;[split;[right;exact(conj AJ NA)|right;exact NMf]|right;exact NPb]|right;exact NPw]|right;exact NSf]. }
destruct(YrB(w2n op))eqn:E.
- left;apply(Yg5P op E);intros[S|R];apply NB;[left;left;exact S|right;exact R].
- right;left;destruct(N.eq_dec(w2n op)86)as[->|N86];[left;reflexivity|].
destruct(N.eq_dec(w2n op)87)as[->|N87];[right;reflexivity|].
exfalso;apply NAJ;right;exists pc,op;auto.
Qed.
Import QVn QFC Qcc Qcj.
  Definition Yg5R {F}(start:state 64 F)lower(C:state 64 F->word 8->Prop):=forall head x y j pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) ->~Ysv(dec_clock x)y j ->C(dec_clock x)op ->YIh a ->YIh u.
Definition Yg5S {F}(start:state 64 F)lower:=Yg5R start lower(fun _ op=>w2n op=231 \/w2n op=232) /\Yg5R start lower(fun _ op=>w2n op=86 \/w2n op=87) /\ Yg5R start lower(fun s _=>YfTG s) /\Yg5R start lower(fun s _=>YfUB s) /\ Yg5R start lower(fun s _=>YfU5 true s) /\Yg5R start lower(fun s _=>Yg2m s) /\ (forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->Ysv(dec_clock x)y j ->Yb4 start y).
  Theorem Yg5T input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yg5S start lower ->Yg5N start lower.
Proof.
intros D start U P(Ext&Jmp&Ari&Byt&Wid&Sho&Short);split;[|exact Short].
intros head x y j pc u op a At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS NB La.
destruct(Yg5Q(dec_clock x)y j pc op Pc Fetch NAS NB)as[E|[Jm|[Ar|[Mf|[Pb|[Pw|Sf]]]]]].
- exact(Ext head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS E La).
- exact(Jmp head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Jm La).
- exact(Ari head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Ar La).
- assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct Mf as(pc' &Pc' &F81);rewrite Pc in Pc';injection Pc' as<-.
pose proof(QY.reached_trans _ _ _ _ _ _ At(Yck head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
pose proof(Yme start x Yce lower M(Yaa _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
exact(YfU2 a u(path_mapped _ _ _ _ M Site)Arena F81 Body La).
- exact(Byt head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Pb La).
- exact(Wid head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Pw La).
- exact(Sho head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Sf La).
Qed.
  End Qoy.
Module QbRA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qa4 Qbc QaQ Qap Qaa QZ QaG QeG QaH QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qam QZ Qaa Qfx Qak QbK Qaq Qac Qfa Qnh QbQ QaF Qbo Qaj Qm7 Qob QlK Qa7 QdT QmZ QkO Qes Qbe.
Import asm.
Import lemmas.
Import Qada Qadc Qdx Qadd Q4o Qbf Qct Qa7 QEx Qvj QwK Qkz Qa2 Qbu QPT Qgp Qj5 Qbp QaP Qa3.
Import SourceSemantics.
Import QR7 Qx8 Qadd Qct QEx Qa2 Qvj QwK QBh Qbu Qnh Qkh.
Local Opaque Yi guestAst evaluate dispatcher.
Open Scope N_scope.
Import QT QN Qa4 Qbc QaQ Qap QaG QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal.
Import Qam QdT QZ Qaa Qfx Qak QbK Qaq Qac Qfa Qnh QbQ QaF Qbo Qaj Qm7 Qob Qes QlK QbD Qct Qfp Qs6 QdU QIo QJA Qx8.
  Lemma Yg5U {F} stmt(s:state 64 F)ev rec:mapped s ->YH ev ->forall site f args,YcN f=true ->YJ site f args ->YcR stmt s(fun x=>YjK x ev rec)site f args.
Proof.
intros M Fr;set(P:=fun x:state 64 F=>YjK x ev rec).
intros site f args Check Here x body ls rt o z Visit((Ex&Cur&Empty&Sx) &Gx)Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
assert(Keys:forall key,List.In key Yd96 ->FLOOKUP(globals z)key=FLOOKUP(globals x)key).
{ intros key I;pose proof((proj1(forallb_forall _ _))effect_handler_keys key I)as A.
pose proof((proj1(forallb_forall _ _))A f(YCc f Check))as K.
exact(YbM key 7 f K vs body ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
assert(Global:YF z ev/\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\empty_word z).
{ split;[unfold YF;rewrite Keys by(left;reflexivity);exact Ex|split;[rewrite Keys by(right;left;reflexivity);exact Cur|destruct Empty as(w&Val);exists w;rewrite Keys by(right;right;left;reflexivity);exact Val]]. }
assert(Finish:Yhs z ev ->Yad z ev ->P z)by(intros St Buf;split;[unfold Ya9;tauto|exact Buf]).
unfold YcN in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+apply Finish;[exact(Yd9Q x z f args body ls rt ev o Slot Mx Ex Sx Enter Body)|exact(YdcJ x z f args body ls rt ev o Slot Mx Ex Enter Body Gx)].
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(_vs&_&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
apply Finish;[exact(Yd9P(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Body Good)|exact(YdcK(set_locals ls(dec_clock x))z ev o Mx Fr Ex Body Good(Yem x _ ev eq_refl Gx))].
+apply bool_decide_spec in Push;subst f;destruct(YFr x args body ls rt(proj1 Mx)Enter)as(-> &Width).
apply Finish;[exact(Yd9O(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Width Body Good)|].
exact(YdcL(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Width Body Good(Yem x _ ev eq_refl Gx)).
Qed.
  Theorem Yg5V {F} conditional(s t:state 64 F)ev rec r:mapped s ->YH ev ->YjK s ev rec ->evaluate(jump_body conditional,s)=(r,t) ->YaX r ->YjK t ev rec.
Proof.
intros M Fr Live Run Flow.
set(P:=fun x:state 64 F=>YjK x ev rec).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y Eq _ _;exact(Yt5 x y ev rec Eq)).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Pres:Yez(jump_body conditional)s P(jump_body conditional)).
{ refine(YdCJ(jump_body conditional)s P T _ _ _ _ M(jump_body conditional)(jump_checked_dest conditional)).
- intros q H;apply orb_true_iff in H as[Chosen|Old].
+intros x res y At L E Good;pose proof(jump_mark_shape q Chosen)as ->.
pose proof L as((Ev&Cur&Empty&St) &Buf).
assert(A:eval x(YfP(strlit "ev")0)=Some(ValWord(ev+n2w 0)%w))by exact(YdQ x _ ev 0 Ev).
assert(Width:forall v0,eval x(RField 0(Var Local(strlit "dest")))=Some v0 ->exists w,v0=ValWord w)by exact(YdCH jump_dest_write jump_dest_helpers jump_helpers_exclude_dest(jump_body conditional)FEMPTY(jump_scoped_dest conditional)s x _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Chosen).
destruct(YMV _ _ x y res(ev+n2w 0)%w 8 A ltac:(rewrite Off by lia;change(dimword 64)with 18446744073709551616;lia)ltac:(intros v0 Read;destruct(Width v0 Read)as(w& ->);cbn;lia)E)as(Gl&Keep).
assert(Fields:forall i,8<=i<=232 ->Yl y ev i=Yl x ev i)by(intros i Hi;apply Keep;right;rewrite !Off by lia;lia).
split.
*split;[unfold YF in*;rewrite Gl;exact Ev|split;[rewrite Gl;exact Cur|split;[unfold empty_word in*;rewrite Gl;exact Empty|]]].
destruct St as(base&sp&cap&fp&top&B8&B16&B232&Rest);exists base,sp,cap,fp,top.
rewrite(Fields 8)by lia;rewrite(Fields 16)by lia;rewrite(Fields 232)by lia;rewrite Gl;tauto.
*apply(YjP x y ev);[rewrite Gl;reflexivity|intros i I;apply Fields;unfold Yn8 in I;lia|exact Buf].
+intros x res y At L E Good;exact(Ytd q x y ev rec 2 res Old(path_mapped _ _ _ _ M At)Fr L E Good).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+intros x body ls rt r0 z At L Enter E Fl;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs&A0&Look&_);rewrite(proj1 Mx)in Look;pose proof(Yb3 5 f Read vs body ls rt Look(set_locals ls(dec_clock x))z r0(proj1 Mx)E)as Eq.
exact(Yt5 x z ev rec Eq L).
+exact(Yqm(jump_body conditional)s P T YcN(Yg5U(jump_body conditional)s ev rec M Fr)M 2 site f args Write Here). }
exact(Pres s r t(reached_root _ _)Live Run Flow).
Qed.
  Theorem Yg5W {F} conditional(s t:state 64 F):mapped s ->eval s Yar=Some(ValWord(n2w(YHN conditional))) ->evaluate(Yz,s)=(None,t) ->YIh s ->YIh t.
Proof.
intros M Fetch Call(ev&rec&Fr&Gap&L);exists ev,rec;split;[exact Fr|split;[exact Gap|]].
apply(Ydct s t ev rec(n2w(YHN conditional))Fetch M Fr Gap L);[|exact Call].
set(en:=Ya2 s(n2w(YHN conditional)));intros z r Run Good.
destruct(Ye24 conditional)as(Route&Look).
apply(YAT en z _ _ _(fun x=>YjK x ev rec)r Route Look eq_refl M(fun x y=>Yt5 x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(Yg5V conditional(set_locals FEMPTY(dec_clock en))y ev rec o M Fr L Body);destruct o as[[| | | |v|tag ex|evt]|];exact Flow||contradiction.
Qed.
End QbRA.
Module BBJump.
Import QZ.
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
Import Qg4 QkR Qb7 QbP Qaw QdP QaH Qa3 FrameIterationWork.
Import Qwd Qfy QaP Qbp QMW Qj5 QNY Qkj QSx QuV Qct Qcc Qar Qrm Qrr Qcj Qzg Qij Qib Qes Qbr QS8 QbW QaO QRZ Qao Qay Qsh QfP Qym Qaj Qd8 QaA QNl QAP Qdx Qbo Qbf Qdb Q3g QaI QbK Qgz QbP0 QU.
Import Qng Qhw Qnk QaK Qaa QaV QbQ QaG SiteTracker QbF QY QOd Qx4 Qc8.
Import Qwz QVF QQi Qf5 Qag Qcu QcI Qca Qk1 QiB Qak Q3h QyB QdX QUA QZ QT Qea Qap Qam QlX Qai QdI Qna Qdm Qaf QJ Qab Qck QvI QN QG Qip Q0H QiH Q90 QbN9 Q1e Q6p Qb0 QsQ Qdg Qch Qil QiK Qln QcX Q1W Qig QQ Qah Qac Qaq QuR Qj9 QiX QmD QjF QcS.
Import Base.
Import SourceSemantics.
Import QTX QT QDz QU Qan Qah Q6h Q9Z QmG QaE QQ QbF Qba Qf2 Qac Qai QdF Q2T Qaf Qaq QJ QbK QY QN Qc5 QG Qaz Qbz Qak Q1B Qnz QbN5 QZ Qap Qbr QaG QdI QyB QjF QcO QcK QcS Qy5 Qc7 Qaj.
Import Parameters.
Import extra.
Import QT1 Q44 Qbk Qdm QcX QuR Q17 Q3W Q0u QSm QR4 QcK QcI QyN Qv7 QHK QPj Qa7 Qaw.
Import Qls Qdj Q0H QnX QdF QbES QbBM QbBJ QBR Qea QiH QzX Qf2 Qq3 Qeh Qav Qip QbBL Qai Qcy Qck QvI QcS Qb0 Qab QbF.
Import Qil SiteTracker.
Import Q6Y Q3h Q0S QAP QiK Qaa QjF QaG QQ Qk1 QdX QbQ Qc0 QaK QaU Qao Qdx QbK Qaj QdI QZZ QG QJ Qaf QN QT Qaq QY QaV Qbo Qf5 QVF QlX Qap Qag Qcu Qam QiX QZ Q8R QmV QbR5 QQi.
Import list.
Import Q8K Qf5 Qf9 QDd QzE QZE Q8x QbBr QbBs QbBu QbBz QbC5 QBR QzX Qta Qk2 Qca Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 QlX Qna Qng Qn2 QnN QjF Qls Qip QiK QRZ Qk0 Q6Y QdU Qg4 QnQ.
Import Qgk QtA Qck Qkd QLp QaB QaA.
Import Qt4 QkJ QaC QNa QNh QsM QdJ QdE QMZ QAA Qw4 QaJ QmL QIo Qs6 QVB QJA Q3B Q3I QZe.
Import Q2A QbF Qfy QbEj QVn QGp.
Import QT QN QU Qcf Qa4 QbI Qbc Qez QlJ QaQ Qap QaG Qmn QaH FrameIterationWork QJ Qab.
Import QnO QaD Qdw Qby QQ Qag ProtectedGlobal QcI Qae Qad QY.
Import Qdu Qh6 Qam Qfh Qmy Qnw QnV QdT QZ Qaa Qka Qfx Qgu Qak QbK Qaq Qbk Qba QaV Qac Qir QfR Qfa Qnh QgH QbQ QaF Qpu Qay Qao Qbo Qaj Qm7 Qob Qes QlK QFX QL0 Qr0 QDb QvL QAs QBa QaK QdX Qcu Qsh Qct QEJ Qch Qbr QuV QMM Qcm QbS Qa7 QRt QEx Qwd Qhh Qvj Qb1 QwK Qa2 Qbu QfP Qea QOe QPT Qgp Qj5 QeY Qcj Qbp QG Qaf Qaw QaP Qah Qb7 Qar QMT QST QuB Q5p QDP Qkz QMW Qa3 Qb0 QkN QuR QWR Qcc QbJ QeG Qxo Q87 QxL QBl Qgm QWw QcO Qge Qiu Qb6 Qcy QxN QbEa QjK Qo2 QKN Qih QyA Q4q QlE QbP QbEb QbEc QbEd QUJ QbEe QbEh QMC QuZ Qx8 QmM Q2q QRJ QbD QqR QaI QbQZ QmE Qus Q3U QY0 QAa Qoh QtE QbQo Q4J Qdp QbR6 QcX Qai Qlz QZj QFC.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qt8 QsO QDK Qwd Qcy Qfy QBl Qls Qdm Q3W QbQe QbQf Qb0 QbQg QtG Qj5 QkN QbQd QfC Qgr Qgt QmN Qgy Qot QdG Qb8 Qb6 QbR7 Qdj Qmr Qr2.
Import Q17 Qgk Q1e Q2A Q0u QcK QcX QG QQ QT QN QJ Qaa Qaw Qah QU QZ QY Qab QdI QsQ Qig QPj QHK Qzx QyN Qyy Q1q QbFA QO4 QFM QOW Qaq QUu Qnq Qlz QY0 QuR QGp Qai Qdg QcI Qaf Qv7 QR4 QSm Qag Qcu QZj QFC.
Import QaG Qaj Q8y QmE Qf4 Qam FrameIterationWork QbS QeG QaF Qcm QmM Qgp Qb1 QaH Qao Qay Qap Qea Qar Qbc.
Import Ql8 QDh Qdp.
Import Relations.
Import Qtc QTM Qbp QDh Qai Qcy QaI Qcj QqR Qa3 FrameIterationWork QU QaG Qaa Qbv Qiu QeG Qa2 QY Qac Q3U QZ QaP Qb7 QbP Ql8 Qx0 QzO QaH.
Import QtE QKN QDP Qb0 Qfy QDK QCG QuB QbJ.
Import panSem.
Import QRh Qbv QuB QCG Qbu Qar Qrr QcS Qes QuV Qap Qaa QZ Qa2 QaK Qab QOe Qct.
Import lemmas.
Import QT QN QU QjN Qvf QQ QOc QKW QaZ QaY QkL Qva QdH.
Import asm.
Import QQg Qp8 Qew QB6 Ql6 Qmk QoA Qbq QoT Qbn Qpk Qk7 Qbx Qao Qay Qa8 Qa1 Qax QeL Qam QaK QaO Qa7 QmZ Que.
Import Qjf QZ Qaa QkU Qar Qiw QkO QaN Qf0.
Import alignment.
Import QtL Qcu QF7 QjO Quj QcI Qwl Qcs.
Import QPW QTa Qes Qj6 QeU QaG Qdu.
Import QL9 QYZ QFX Q9r QYp QsM Qgl Qiu FrameIterationWork Qcm.
Import QzB Qdz Qfx QcL Qgu Qfa Qbo QaC Qbg QrX QGV QSh QUR QCd QAJ QvD Q9U Qtb QUj QbI Qmt Q7x QbAP QSt QbAN QV7 QSY QDD QUf QbAO QCR QCo QvE QdU QW8 QoL QVK QbAU Qka Q6o.
Import QL2 Qs6 Qai Qao Qay QT QN Qrf Qhi Qam QaY QU QQ QZ Qjf Qc9 Qap Qa2 QBt QGE Qpy Qly QaO QaK Qa7 QaZ QaN QpT QsU Qm9 Qa1 QaA QeL QC7 Qlk Qtj QcA Qdb QGQ QmC Qbr Qa5 Qbb Qax Qer QcZ QfX Qlt Qak Qt9 Qvh QHM QIx Qaf Qac QY Qar Qbv Qco Qjj Qah Qaa Qg5 QjY QbQ Qos QG QbP QJ QHb Qqz Quk QJY QI6 QHc Qae Qch.
Import Qa4 Qc8 Qqk Qlr Qct Qbh Qbk QBp QHG QI3 QdJ QjU Qb2 Qj1 QIZ Qag ProtectedGlobal Qat Qa9 QgR QcU.
Import QLn QdE QF1 QL4 Qhw QMx Qd8 Qoa QMr QmL QBw Qab Qaj QMs QjM Qft QGo Qq8 QlI QaM Qbl QjX QKr Qcf Qqq QJp Qaq QbK QCO QGG QLg QIP QRd Qi9 Q4R.
Import QSK QDP QbD QcE QY0 Qbp QmM QkN QKN Qhh.
Import finite_map alist.
Import QN QT QJ Qaf QU QAh QaN QbH Qtb Qex QPR Qci QPP QG QuI QBE QQh Qow Qaq Quj QlD QbX QQc QaC QZ QeM Qap QxP Qak QCu Qhw Qaj QbP QQ QIs QSl QbQ Qcs QtL Qc8 QbI QcI Qwl QGD Qgf Qkz QVW QjO QF7.
Import QdP Qbs QY Qa3 FrameIterationWork Qvm.
Import QpC Qac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmN QG Qar Q2Q Qog Ql9 Qh2 Qsx Qq4 Qhj QbY QHB QBe Q3V QrR QrI Qem Qeo QrD Qhn Qh3 Q5g QO3 QPr Qni Qfk Q6j QjE Q5f Q6e QSF QVi Qak Qbx QVD Q7i QYa Qm3.
Import Qa3 FrameIterationWork Qww QAw QZ Qa8 QaP Qf0.
Import QB9 Qiu Qa2 QgE QgB Qx0 QRX QbJ QbT Qn0 Qro Qlw QHa QpC Q54 Qb0 Qgp QZj Qmw.
Import Qaq Qaf Qce QmR Qwg QaF0 Ql1 Qdg QwL ProtectedGlobal Qsb QcS QnH QBW Qk0 Qav.
Import QbI QY QaI QZz Qlc QiZ Qeh Q8n Qad Qax QN QU Qet Qrw Qa1 QkU Qbt Qc6 Qbq QQ QfG QT Qfs QaC QoM Qf6 Qms Qqu Qk6 QJ QqM Qjb Qrh QoO Qnm Qns QcV Qao Qbn QjB QaA Qer QeM Qiv QqD.
Import alist.
Import panProps.
Import QmU Qsc QqL QgX QcQ QqX Qud Qt6 QfV Qms Qdo Qdd Qoe Qaj Qjl.
Import QgM Qto Qtk Qrx Qrp Qur QuA Qvn QuC QuL Qt7 QuG Qmh Qu8.
Import Qtv ProtectedGlobal Qo6 QgS Qa4.
Import QuD Qtf Ql0 Qp0 Qsw Qui QsV QaM Qpo QsH Qv4 Qtr QvY Qws Qwt QwA Qvp Qsr Qbs Qan QmQ QcB Qmo QqN QcW Qah Qaw QbH QnP Qn5 Qlc Qaq Qci Qce QhB Qwg QmR QuI QCF Quj Qk8 Qbt QwL Qag QwG QAR QBW QnH QaI Qf7 Qa3 QCl QBG QbG QCy QDk QDy QkO QbX QeM Qxr QtK QaN Qc8 Qma QmZ Qy8 QeL Qlg QCI QfR QvM.
Import MessageFields QkU.
Import QRG Qny QIY QAd.
Import QZT Qaf Qav QbW QG2 QaW QHj QG Qd5 Qb8 Qbd QPJ Qdg QaH QYM Qdk QvV QT Qax QU Qaa QaA Qap QaC QN QQ QdS QaK QaO Qao Qay Qhm Qa1 QaL QZ Qon Qfh Qyt Qyv Qum Qc9 Qg0 Qbc Qd1 QkZ QbM Qqa QaeS Q1X QiZ Qqe QcL QcO Qab QbS QrF QaZ.
Import FrameIterationWork QpC.
Import QJ QY QbC Qbg QAF Qai QaU Qar Qmw Q4O Qcc Qcj QkJ QJA QkN QVL QVr QOs QMI QAx QlP QWY QRJ QbD Qku QHV QHv QTM Qee Qbv Qco QR7 Qvr Qmx QvE QOf QbR8 QuZ QMC QFC QY0 QGp QDh QZj.
Import QbR9 Qt4 QlE Qct Q9V Q9W Qad Qae Qgu QQ7 Qx8 Q97 QVB Qam QZL Qvx Qb4h Qb4i Qf4 QaR Qb4 Qey Qzh Qby QtD QaF QmM QFI Qw4 QbDR QV0 QdM Qvj Qhh Qgp QfB Qs7 Qbu QBh QeY Qb1 Qmi Qr0 QNU QNX QNm QPF QvF Qex Qbe QPk Qa7 QpL QaY QfQ Q1t Q20 Q28 QadE QUv QDb.
Import BBPc QDv QDb Qw4 QmM.
Import QVn QFC Qcc Qcj.
Import Qoy QbRA Qx8.
Open Scope N_scope.
Local Opaque evaluate.
  Definition Yg5X {F}(start:state 64 F)lower:=Yg5R start lower(fun _ op=>w2n op=231 \/w2n op=232) /\ Yg5R start lower(fun s _=>YfTG s) /\Yg5R start lower(fun s _=>YfUB s) /\ Yg5R start lower(fun s _=>YfU5 true s) /\Yg5R start lower(fun s _=>Yg2m s) /\ (forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->Ysv(dec_clock x)y j ->Yb4 start y).
Theorem residuals5_of_6 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yg5X start lower ->Yg5S start lower.
Proof.
intros D start U P(Ext&Ari&Byt&Wid&Sho&Short).
split;[exact Ext|split;[|exact(conj Ari(conj Byt(conj Wid(conj Sho Short))))]].
intros head x y j pc u op a At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Jm La.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
unfold w2w in Fetch;destruct Jm as[E|E];rewrite E in Fetch.
- exact(Yg5W false a u(path_mapped _ _ _ _ M Site)Fetch Body La).
- exact(Yg5W true a u(path_mapped _ _ _ _ M Site)Fetch Body La).
Qed.
  End BBJump.
Module QbRB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QZ QeG QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QZ Qfx Qgu Qfa QaF Qbo Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qct Qa7 QEx Qvj QwK Qkz Qa2 Qbu QPT Qgp Qj5 Qbp QaP Qa3.
Import SourceSemantics.
Import QR7 QFI Qx8 Qmx Qa7 QmZ QkO Qbe.
Import asm.
Import lemmas.
Import Qmx Qajy QJA QIo Qs6 Qct Qab Qaj QQ QT QN Qap QZ Qbo Qfx Qgu Qfa QJ QarO Qa3C Qbc QaF QbX.
Import extra.
Import QQ Qaj Qct.
Import Qajy Qs6 QIo QJA QbB3 QFI Qx8 QarO.
  Lemma Yg5Y {F}(s t:state 64 F)ev rec left_arg right_arg i j sp r:mapped s ->YH ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->Yl s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->YjK s ev rec ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->YaX r ->YjK t ev rec.
Proof.
intros M Fr Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as<- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;injection E as<- <-;[contradiction|].
apply(YQq u(set_locals(locals s)u)ev rec eq_refl).
exact(Ydcz en u ev rec i j sp v M Fr eq_refl eq_refl Height FitsI FitsJ(YQq s en ev rec eq_refl Live)Body).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YBJ(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
  Theorem Yg5Z {F} exchange(s t:state 64 F):mapped s ->eval s Yar=Some(ValWord(n2w(YNP exchange))) ->evaluate(Yz,s)=(None,t) ->YIh s ->YIh t.
Proof.
intros M Fetch Call(ev&rec&Fr&Gap&L);exists ev,rec;split;[exact Fr|split;[exact Gap|]].
apply(Ydct s t ev rec(n2w(YNP exchange))Fetch M Fr Gap L);[|exact Call].
set(en:=Ya2 s(n2w(YNP exchange)));intros z r Run Good.
destruct(Ye2B exchange)as(Route&Look).
apply(YAT en z _ _ _(fun x=>YjK x ev rec)r Route Look eq_refl M(fun x y=>Yt5 x y ev rec));[|exact Run|exact Good].
intros y o Body Flow.
assert(Pos:forall(x u:state 64 F)a b i j sp r0,mapped x ->YH ev ->eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->Yl x ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->YjK x ev rec ->evaluate(Ye12 a b,x)=(r0,u) ->YaX r0 ->YjK u ev rec)by(intros x u a b i j sp r0 Mx Fx A B H Li Lj Lx E Fl;exact(Yg5Y x u ev rec a b i j sp r0 Mx Fx A B H Li Lj Lx E Fl)).
assert(Ck:forall stmt(x u:state 64 F)fuel r0,Yeo(effect_function YcN fuel)stmt=true ->mapped x ->YH ev ->YjK x ev rec ->evaluate(stmt,x)=(r0,u) ->YaX r0 ->YjK u ev rec)by(intros stmt x u fuel r0 C Mx Fx Lx E Fw;exact(Ytd stmt x u ev rec fuel r0 C Mx Fx Lx E Fw)).
assert(St:forall x:state 64 F,YjK x ev rec ->Ya9 x ev rec)by(intros x Bx;exact(proj1 Bx)).
assert(Dt:forall x u:state 64 F,Yx u=Yx x ->memaddrs u=memaddrs x ->YjK x ev rec ->YjK u ev rec)by(intros x u E _;exact(Yt5 x u ev rec E)).
assert(Le:YjK(set_locals FEMPTY(dec_clock en))ev rec)by exact(YQq s _ ev rec eq_refl L).
destruct exchange.
- exact(Yf9p ev rec(fun x=>YjK x ev rec)St Dt Ck Pos(set_locals FEMPTY(dec_clock en))y o M Fr Le Body Flow).
- exact(Yf9o ev rec(fun x=>YjK x ev rec)St Dt Ck Pos(set_locals FEMPTY(dec_clock en))y o M Fr Le Body Flow).
Qed.
End QbRB.
Module BBSwap.
Import QZ.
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
Import Qg4 QkR Qb7 QbP Qaw QdP QaH Qa3 FrameIterationWork.
Import Qwd Qfy QaP Qbp QMW Qj5 QNY Qkj QSx QuV Qct Qcc Qar Qrm Qrr Qcj Qzg Qij Qib Qes Qbr QS8 QbW QaO QRZ Qao Qay Qsh QfP Qym Qaj Qd8 QaA QNl QAP Qdx Qbo Qbf Qdb Q3g QaI QbK Qgz QbP0 QU.
Import Qng Qhw Qnk QaK Qaa QaV QbQ QaG SiteTracker QbF QY QOd Qx4 Qc8.
Import Qwz QVF QQi Qf5 Qag Qcu QcI Qca Qk1 QiB Qak Q3h QyB QdX QUA QZ QT Qea Qap Qam QlX Qai QdI Qna Qdm Qaf QJ Qab Qck QvI QN QG Qip Q0H QiH Q90 QbN9 Q1e Q6p Qb0 QsQ Qdg Qch Qil QiK Qln QcX Q1W Qig QQ Qah Qac Qaq QuR Qj9 QiX QmD QjF QcS.
Import Base.
Import SourceSemantics.
Import QTX QT QDz QU Qan Qah Q6h Q9Z QmG QaE QQ QbF Qba Qf2 Qac Qai QdF Q2T Qaf Qaq QJ QbK QY QN Qc5 QG Qaz Qbz Qak Q1B Qnz QbN5 QZ Qap Qbr QaG QdI QyB QjF QcO QcK QcS Qy5 Qc7 Qaj.
Import Parameters.
Import extra.
Import QT1 Q44 Qbk Qdm QcX QuR Q17 Q3W Q0u QSm QR4 QcK QcI QyN Qv7 QHK QPj Qa7 Qaw.
Import Qls Qdj Q0H QnX QdF QbES QbBM QbBJ QBR Qea QiH QzX Qf2 Qq3 Qeh Qav Qip QbBL Qai Qcy Qck QvI QcS Qb0 Qab QbF.
Import Qil SiteTracker.
Import Q6Y Q3h Q0S QAP QiK Qaa QjF QaG QQ Qk1 QdX QbQ Qc0 QaK QaU Qao Qdx QbK Qaj QdI QZZ QG QJ Qaf QN QT Qaq QY QaV Qbo Qf5 QVF QlX Qap Qag Qcu Qam QiX QZ Q8R QmV QbR5 QQi.
Import list.
Import Q8K Qf5 Qf9 QDd QzE QZE Q8x QbBr QbBs QbBu QbBz QbC5 QBR QzX Qta Qk2 Qca Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 QlX Qna Qng Qn2 QnN QjF Qls Qip QiK QRZ Qk0 Q6Y QdU Qg4 QnQ.
Import Qgk QtA Qck Qkd QLp QaB QaA.
Import Qt4 QkJ QaC QNa QNh QsM QdJ QdE QMZ QAA Qw4 QaJ QmL QIo Qs6 QVB QJA Q3B Q3I QZe.
Import Q2A QbF Qfy QbEj QVn QGp.
Import QT QN QU Qcf Qa4 QbI Qbc Qez QlJ QaQ Qap QaG Qmn QaH FrameIterationWork QJ Qab.
Import QnO QaD Qdw Qby QQ Qag ProtectedGlobal QcI Qae Qad QY.
Import Qdu Qh6 Qam Qfh Qmy Qnw QnV QdT QZ Qaa Qka Qfx Qgu Qak QbK Qaq Qbk Qba QaV Qac Qir QfR Qfa Qnh QgH QbQ QaF Qpu Qay Qao Qbo Qaj Qm7 Qob Qes QlK QFX QL0 Qr0 QDb QvL QAs QBa QaK QdX Qcu Qsh Qct QEJ Qch Qbr QuV QMM Qcm QbS Qa7 QRt QEx Qwd Qhh Qvj Qb1 QwK Qa2 Qbu QfP Qea QOe QPT Qgp Qj5 QeY Qcj Qbp QG Qaf Qaw QaP Qah Qb7 Qar QMT QST QuB Q5p QDP Qkz QMW Qa3 Qb0 QkN QuR QWR Qcc QbJ QeG Qxo Q87 QxL QBl Qgm QWw QcO Qge Qiu Qb6 Qcy QxN QbEa QjK Qo2 QKN Qih QyA Q4q QlE QbP QbEb QbEc QbEd QUJ QbEe QbEh QMC QuZ Qx8 QmM Q2q QRJ QbD QqR QaI QbQZ QmE Qus Q3U QY0 QAa Qoh QtE QbQo Q4J Qdp QbR6 QcX Qai Qlz QZj QFC.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qt8 QsO QDK Qwd Qcy Qfy QBl Qls Qdm Q3W QbQe QbQf Qb0 QbQg QtG Qj5 QkN QbQd QfC Qgr Qgt QmN Qgy Qot QdG Qb8 Qb6 QbR7 Qdj Qmr Qr2.
Import Q17 Qgk Q1e Q2A Q0u QcK QcX QG QQ QT QN QJ Qaa Qaw Qah QU QZ QY Qab QdI QsQ Qig QPj QHK Qzx QyN Qyy Q1q QbFA QO4 QFM QOW Qaq QUu Qnq Qlz QY0 QuR QGp Qai Qdg QcI Qaf Qv7 QR4 QSm Qag Qcu QZj QFC.
Import QaG Qaj Q8y QmE Qf4 Qam FrameIterationWork QbS QeG QaF Qcm QmM Qgp Qb1 QaH Qao Qay Qap Qea Qar Qbc.
Import Ql8 QDh Qdp.
Import Relations.
Import Qtc QTM Qbp QDh Qai Qcy QaI Qcj QqR Qa3 FrameIterationWork QU QaG Qaa Qbv Qiu QeG Qa2 QY Qac Q3U QZ QaP Qb7 QbP Ql8 Qx0 QzO QaH.
Import QtE QKN QDP Qb0 Qfy QDK QCG QuB QbJ.
Import panSem.
Import QRh Qbv QuB QCG Qbu Qar Qrr QcS Qes QuV Qap Qaa QZ Qa2 QaK Qab QOe Qct.
Import lemmas.
Import QT QN QU QjN Qvf QQ QOc QKW QaZ QaY QkL Qva QdH.
Import asm.
Import QQg Qp8 Qew QB6 Ql6 Qmk QoA Qbq QoT Qbn Qpk Qk7 Qbx Qao Qay Qa8 Qa1 Qax QeL Qam QaK QaO Qa7 QmZ Que.
Import Qjf QZ Qaa QkU Qar Qiw QkO QaN Qf0.
Import alignment.
Import QtL Qcu QF7 QjO Quj QcI Qwl Qcs.
Import QPW QTa Qes Qj6 QeU QaG Qdu.
Import QL9 QYZ QFX Q9r QYp QsM Qgl Qiu FrameIterationWork Qcm.
Import QzB Qdz Qfx QcL Qgu Qfa Qbo QaC Qbg QrX QGV QSh QUR QCd QAJ QvD Q9U Qtb QUj QbI Qmt Q7x QbAP QSt QbAN QV7 QSY QDD QUf QbAO QCR QCo QvE QdU QW8 QoL QVK QbAU Qka Q6o.
Import QL2 Qs6 Qai Qao Qay QT QN Qrf Qhi Qam QaY QU QQ QZ Qjf Qc9 Qap Qa2 QBt QGE Qpy Qly QaO QaK Qa7 QaZ QaN QpT QsU Qm9 Qa1 QaA QeL QC7 Qlk Qtj QcA Qdb QGQ QmC Qbr Qa5 Qbb Qax Qer QcZ QfX Qlt Qak Qt9 Qvh QHM QIx Qaf Qac QY Qar Qbv Qco Qjj Qah Qaa Qg5 QjY QbQ Qos QG QbP QJ QHb Qqz Quk QJY QI6 QHc Qae Qch.
Import Qa4 Qc8 Qqk Qlr Qct Qbh Qbk QBp QHG QI3 QdJ QjU Qb2 Qj1 QIZ Qag ProtectedGlobal Qat Qa9 QgR QcU.
Import QLn QdE QF1 QL4 Qhw QMx Qd8 Qoa QMr QmL QBw Qab Qaj QMs QjM Qft QGo Qq8 QlI QaM Qbl QjX QKr Qcf Qqq QJp Qaq QbK QCO QGG QLg QIP QRd Qi9 Q4R.
Import QSK QDP QbD QcE QY0 Qbp QmM QkN QKN Qhh.
Import finite_map alist.
Import QN QT QJ Qaf QU QAh QaN QbH Qtb Qex QPR Qci QPP QG QuI QBE QQh Qow Qaq Quj QlD QbX QQc QaC QZ QeM Qap QxP Qak QCu Qhw Qaj QbP QQ QIs QSl QbQ Qcs QtL Qc8 QbI QcI Qwl QGD Qgf Qkz QVW QjO QF7.
Import QdP Qbs QY Qa3 FrameIterationWork Qvm.
Import QpC Qac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmN QG Qar Q2Q Qog Ql9 Qh2 Qsx Qq4 Qhj QbY QHB QBe Q3V QrR QrI Qem Qeo QrD Qhn Qh3 Q5g QO3 QPr Qni Qfk Q6j QjE Q5f Q6e QSF QVi Qak Qbx QVD Q7i QYa Qm3.
Import Qa3 FrameIterationWork Qww QAw QZ Qa8 QaP Qf0.
Import QB9 Qiu Qa2 QgE QgB Qx0 QRX QbJ QbT Qn0 Qro Qlw QHa QpC Q54 Qb0 Qgp QZj Qmw.
Import Qaq Qaf Qce QmR Qwg QaF0 Ql1 Qdg QwL ProtectedGlobal Qsb QcS QnH QBW Qk0 Qav.
Import QbI QY QaI QZz Qlc QiZ Qeh Q8n Qad Qax QN QU Qet Qrw Qa1 QkU Qbt Qc6 Qbq QQ QfG QT Qfs QaC QoM Qf6 Qms Qqu Qk6 QJ QqM Qjb Qrh QoO Qnm Qns QcV Qao Qbn QjB QaA Qer QeM Qiv QqD.
Import alist.
Import panProps.
Import QmU Qsc QqL QgX QcQ QqX Qud Qt6 QfV Qms Qdo Qdd Qoe Qaj Qjl.
Import QgM Qto Qtk Qrx Qrp Qur QuA Qvn QuC QuL Qt7 QuG Qmh Qu8.
Import Qtv ProtectedGlobal Qo6 QgS Qa4.
Import QuD Qtf Ql0 Qp0 Qsw Qui QsV QaM Qpo QsH Qv4 Qtr QvY Qws Qwt QwA Qvp Qsr Qbs Qan QmQ QcB Qmo QqN QcW Qah Qaw QbH QnP Qn5 Qlc Qaq Qci Qce QhB Qwg QmR QuI QCF Quj Qk8 Qbt QwL Qag QwG QAR QBW QnH QaI Qf7 Qa3 QCl QBG QbG QCy QDk QDy QkO QbX QeM Qxr QtK QaN Qc8 Qma QmZ Qy8 QeL Qlg QCI QfR QvM.
Import MessageFields QkU.
Import QRG Qny QIY QAd.
Import QZT Qaf Qav QbW QG2 QaW QHj QG Qd5 Qb8 Qbd QPJ Qdg QaH QYM Qdk QvV QT Qax QU Qaa QaA Qap QaC QN QQ QdS QaK QaO Qao Qay Qhm Qa1 QaL QZ Qon Qfh Qyt Qyv Qum Qc9 Qg0 Qbc Qd1 QkZ QbM Qqa QaeS Q1X QiZ Qqe QcL QcO Qab QbS QrF QaZ.
Import FrameIterationWork QpC.
Import QJ QY QbC Qbg QAF Qai QaU Qar Qmw Q4O Qcc Qcj QkJ QJA QkN QVL QVr QOs QMI QAx QlP QWY QRJ QbD Qku QHV QHv QTM Qee Qbv Qco QR7 Qvr Qmx QvE QOf QbR8 QuZ QMC QFC QY0 QGp QDh QZj.
Import QbR9 Qt4 QlE Qct Q9V Q9W Qad Qae Qgu QQ7 Qx8 Q97 QVB Qam QZL Qvx Qb4h Qb4i Qf4 QaR Qb4 Qey Qzh Qby QtD QaF QmM QFI Qw4 QbDR QV0 QdM Qvj Qhh Qgp QfB Qs7 Qbu QBh QeY Qb1 Qmi Qr0 QNU QNX QNm QPF QvF Qex Qbe QPk Qa7 QpL QaY QfQ Q1t Q20 Q28 QadE QUv QDb.
Import BBPc QDv QDb Qw4 QmM.
Import QVn QFC Qcc Qcj.
Import Qoy QbRA Qx8.
Import BBJump QbRB QFI.
Open Scope N_scope.
Local Opaque evaluate.
  Definition Yg5a {F}(start:state 64 F)lower:=Yg5R start lower(fun s _=>YfTG s) /\Yg5R start lower(fun s _=>YfUB s) /\ Yg5R start lower(fun s _=>YfU5 true s) /\Yg5R start lower(fun s _=>Yg2m s) /\ (forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->Ysv(dec_clock x)y j ->Yb4 start y).
Theorem residuals6_of_7 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yg5a start lower ->Yg5X start lower.
Proof.
intros D start U P Rest;split;[|exact Rest].
intros head x y j pc u op a At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Ex La.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
unfold w2w in Fetch;destruct Ex as[E|E];rewrite E in Fetch.
- exact(Yg5Z false a u(path_mapped _ _ _ _ M Site)Fetch Body La).
- exact(Yg5Z true a u(path_mapped _ _ _ _ M Site)Fetch Body La).
Qed.
  End BBSwap.
Module QbRC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap QaG QeG QaH QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qfx Qgu QbK QaV Qac Qfa QbQ QaF Qaj Qct Qa7 QEx Qvj QwK Qkz Qa2 Qbu QPT Qgp Qj5 Qbp QG QaP Qah Qa3.
Import SourceSemantics.
Import QR7 Qx8 QMI Qgz Qvx QDZ QOs QbDd Qa7 Qct QAz Qah QbDI Qa2.
Import FrameIterationWork QfQ.
Import QwK Qvj Qgp QPT Qdx Qfx Qgu.
Import QO8 SiteTracker Qaj.
Import QbK QmZ QkO Qbe.
Import asm.
Import lemmas.
Import Qadc Qdx Qct QwK Qvj Qgp QbDO Qah Qx8 QOs QMI Qa2 QVr QMC.
Import QbRA Qs6 QdU QIo QJA QbDI.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma Yg5b {F}(s t:state 64 F)ev rec:YH ev ->globals t=globals s ->(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->YjK s ev rec ->YjK t ev rec.
Proof.
intros Fr G Keep((V&Cur&Empty&Stack) &Buf).
pose proof(YH8 s t ev Fr Keep)as Fields.
split.
- unfold Ya9,YF,empty_word in*;rewrite G;split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Fields by lia;now rewrite G.
- apply(YjP s t ev);[rewrite G;reflexivity|intros i I;apply Fields;unfold Yn8 in I;lia|exact Buf].
Qed.
Lemma Yg5c {F} root(start:state 64 F)ev rec fuel p:mapped start ->YH ev ->Yeo(effect_function YcN fuel)p=true ->Yez root start(fun x=>YjK x ev rec)p.
Proof. intros M Fr Ch x r y At L E Fl;exact(Ytd p x y ev rec fuel r Ch(path_mapped _ _ _ _ M At)Fr L E Fl). Qed.
Lemma Yg5d input ctxt s0 k ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YH ev ->Yez QG.entry_call start(fun x=>YjK x ev rec)(Yh guestFn_op_tload).
Proof.
intros D start Fr;set(P:=fun x=>YjK x ev rec).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
apply YbNG;[exact(fun s t=>Yt5 s t ev rec)| |].
- apply(Yg5U _ start ev rec M Fr);[vm_compute;reflexivity|split;reflexivity].
- apply YbND.
+apply(Yg5c _ start ev rec 2 _ M Fr);vm_compute;reflexivity.
+refine(YfLz input ctxt s0 k P D(fun x y=>Yt5 x y ev rec)_ _).
*intros x y(G&H);exact(Yg5b x y ev rec Fr G H).
*intros x Mx site f args Sel Here;apply existsb_exists in Sel as(key&Member&Id);apply bool_decide_spec in Id;subst key.
apply(Yg5U _ x ev rec Mx Fr site f args);[destruct Member as[<-|[<-|[<-|[]]]];vm_compute;reflexivity|exact Here].
Qed.
Lemma Yg5e input ctxt s0 k ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YH ev ->Yez QG.entry_call start(fun x=>YjK x ev rec)(Yh guestFn_op_calldataload).
Proof.
intros D start Fr;set(P:=fun x=>YjK x ev rec).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
apply YbNG;[exact(fun s t=>Yt5 s t ev rec)| |].
- apply(Yg5U _ start ev rec M Fr);[vm_compute;reflexivity|split;reflexivity].
- apply YbND.
+apply(Yg5c _ start ev rec 2 _ M Fr);vm_compute;reflexivity.
+refine(YfL0 input ctxt s0 k P D(fun x y=>Yt5 x y ev rec) (fun x y G H=>Yg5b x y ev rec Fr G H)_).
intros u z r Mu Seen Push Good;refine(Ytd YdCP u z ev rec 2 r _ Mu Fr Seen Push _);[vm_compute;reflexivity|].
destruct r;exact Good||contradiction.
Qed.
Theorem Yg5f input ctxt s0 k s t ev rec(op:word 64)f body:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(exists cost,Ygr op dispatcher=Some(cost,Some(Ykv f))) ->FLOOKUP Yi f=Some([],(body,One)) ->Yez QG.entry_call start(fun x=>YjK x ev rec)body ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YjK s ev rec ->evaluate(Yz,s)=(None,t) ->YjK t ev rec.
Proof.
intros D start(cost&R)Fn Keep Root Fetch M Fr Gap Live Call.
set(en:=Ya2 s op).
pose proof(Yjn _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
apply(Ydct s t ev rec op Fetch M Fr Gap Live);[|exact Call].
intros z r Run Good;fold en in Run.
pose proof(YH3 _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yx4 _ _ Fn)as Lookup.
destruct(Yl2 _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en f[]body FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfLA en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start body(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YAT en z _ _ _(fun x=>YjK x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>Yt5 x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep _ o y Inside(YQq s _ ev rec eq_refl Live)Body);destruct o;exact Flow||contradiction.
Qed.
Theorem Yg5g input ctxt s0 k s z ev rec op r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start dispatcher s ->Y1V op=true ->Ya s(strlit "op")op ->YH ev ->YjK s ev rec ->evaluate(dispatcher,s)=(r,z) ->Yah r ->YjK z ev rec.
Proof.
intros D start At Check Arg Fr Live Run Good.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(P:=fun x:state 64 HostMemory.HostMemory=>YjK x ev rec).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y Eq _ _;exact(Yt5 x y ev rec Eq)).
refine(Yd94 dispatcher s P T YfKt _ Ms 5 op s z r Check Arg(reached_root _ _)Live Run Good).
intros site f args Ch Here;apply orb_true_iff in Ch as[Eff|Ws].
- exact(Yg5U dispatcher s ev rec Ms Fr site f args Eff Here).
- exact(YfKs input ctxt s0 k dispatcher s P D At(fun x y G H=>Yg5b x y ev rec Fr G H)site f args Ws Here).
Qed.
  Theorem Yg5h input ctxt s0 k s t(b:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(w2w b)) ->In(w2n b)YfTF ->mapped s ->evaluate(Yz,s)=(None,t) ->YIh s ->YIh t.
Proof.
intros D start Root Fetch Member M Call(ev&rec&Fr&Gap&L);exists ev,rec;split;[exact Fr|split;[exact Gap|]].
destruct Member as[B|[B|Arith]].
- change(eval s Yar=Some(ValWord(n2w(w2n b))))in Fetch;rewrite<-B in Fetch.
destruct tload_nullary_route as(R&Fn).
exact(Yg5f input ctxt s0 k s t ev rec _ _ _ D R Fn(Yg5d input ctxt s0 k ev rec D Fr)Root Fetch M Fr Gap L Call).
- change(eval s Yar=Some(ValWord(n2w(w2n b))))in Fetch;rewrite<-B in Fetch.
destruct calldata_nullary_route as(R&Fn).
exact(Yg5f input ctxt s0 k s t ev rec _ _ _ D R Fn(Yg5e input ctxt s0 k ev rec D Fr)Root Fetch M Fr Gap L Call).
- assert(C:Y1V(w2w b)=true)by(exact(proj1(forallb_forall _ _)arithmetic_bank_bytes(w2n b)Arith)).
pose proof(Yjn _ start s t _(proj1 M)Root Fetch Call)as Reach.
apply(Ydct s t ev rec(w2w b)Fetch M Fr Gap L);[|exact Call].
intros z r Run Good;exact(Yg5g input ctxt s0 k _ z ev rec(w2w b)r D Reach C eq_refl Fr(YQq s _ ev rec eq_refl L)Run Good).
Qed.
End QbRC.
Module QoE.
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
Import QaH Qa3 FrameIterationWork.
Import QaP Qbp Qj5 Qao Qay Qdx.
Import Qng SiteTracker QbF Qx4.
Import Qwz QVF QQi QiB QT Qap Qai Qna QJ Qab QG Qil QiK QQ Qah Qac QmD QjF.
Import Base.
Import SourceSemantics.
Import QT Qah QQ QbF Qac Qai QJ QG Qap QjF QcK.
Import Parameters.
Import extra.
Import Q17 Q0u QcK QyN QHK Qa7.
Import QbES QbBM QbBJ QBR Qq3 QbBL Qai Qab QbF.
Import Qil SiteTracker.
Import QiK QjF QQ Qao Qdx QG QJ QT QVF Qap Q8R QmV QbR5 QQi.
Import list.
Import QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import Qgk.
Import QbF QGp.
Import QT QaQ Qap QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal.
Import Qac Qay Qao Qa7 QEx Qvj QwK Qa2 Qbu QPT Qgp Qj5 Qbp QG QaP Qah Qkz Qa3 QeG QAa Q4J Qai.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qj5 Qgr QmN.
Import Q17 Qgk Q0u QcK QG QQ QT QJ Qah Qab QHK QyN QGp Qai.
Import Q8y FrameIterationWork QeG Qgp QaH Qao Qay Qap.
Import QDh.
Import Relations.
Import Qbp QDh Qai Qa3 FrameIterationWork QeG Qa2 Qac QaP QaH.
Import panSem.
Import Qbu Qap Qa2 Qab.
Import lemmas.
Import QT QQ QdH.
Import asm.
Import QoT Qao Qay Qa7 QmZ.
Import QkO Qf0.
Import alignment.
Import QtL QF7 Quj Qcs.
Import QPW.
Import FrameIterationWork.
Import QAJ QoL.
Import Qai Qao Qay QT QQ Qap Qa2 Qpy Qa7 Qac Qah QG QJ.
Import ProtectedGlobal Qat Qa9.
Import Qab QMs QaM QKr QCO.
Import QcE Qbp.
Import finite_map alist.
Import QT QJ QPP QG QQh Qow Quj QbX Qap QCu QQ Qcs QtL Qkz QVW QF7.
Import Qa3 FrameIterationWork.
Import Qac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmN QG Qsx Qhj QbY Qem QSF.
Import Qa3 FrameIterationWork Qww QAw QaP Qf0.
Import Qa2 Qgp.
Import ProtectedGlobal.
Import Qlc QiZ QQ QT QJ Qao.
Import alist.
Import panProps.
Import QgM.
Import ProtectedGlobal.
Import QaM Qwt Qah Qlc QCF Quj QAR Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj QG QaH QT Qap QQ Qao Qay Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ Qai Qee QR7 QGp QDh.
Import Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import Qoy.
Import BBJump.
Import BBSwap QbRC.
Open Scope N_scope.
Local Opaque evaluate.
  Definition Yg5i {F}(start:state 64 F)lower:=Yg5R start lower(fun s _=>YfUB s) /\ Yg5R start lower(fun s _=>YfU5 true s) /\Yg5R start lower(fun s _=>Yg2m s) /\ (forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->Ysv(dec_clock x)y j ->Yb4 start y).
Theorem residuals7_of_8 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yg5i start lower ->Yg5a start lower.
Proof.
intros D start U P Rest;split;[|exact Rest].
intros head x y j pc u op a At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Ar La.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct Ar as(pc' &b&Pc' &Fb&Member);rewrite Pc in Pc';injection Pc' as<-.
exact(Yg5h input ctxt s0 k a u b D Site Fb Member(path_mapped _ _ _ _ M Site)Body La).
Qed.
  End QoE.
Module QbRD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap Qaa QZ QaG QeG QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QZ Qaa Qak Qaq QaV QbQ QaF.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qct Qdx Qat QQR Qa2 Qb4j Qmx Qg0.
Import Qgp Qvj FrameIterationWork Qbp.
Import Q8y Qb4r Qf4 QbRA Qs6 QdU QIo QJA.
  Lemma Yg5j {F}(s:state 64 F)ev rec site f args cost p ls rt r z:Ytk f=Some cost ->mapped s ->YH ev ->YJ site f args ->YjK s ev rec ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yah r ->YjK z ev rec.
Proof.
intros Price M Fr Here L Entry Run Good;pose proof Entry as(vs&Args&Look&_).
unfold Ytk in Price.
destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f.
exact(Yg5U site s ev rec M Fr site(strlit "stack_pop")args ltac:(vm_compute;reflexivity)Here s p ls rt r z(reached_root _ _)L Entry Run Good).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
set(en:=set_locals ls(dec_clock s))in*.
pose proof L as((Ev&_) &_).
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst;rewrite(proj1 M)in Look;exfalso;exact(Yn9 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Look en z ex(proj1 M)Run). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
assert(Fit:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
destruct(Yxy en z ev v(proj1 M)Ev ltac:(lia)Run)as(G&Words).
assert(Keep:forall i,i<=232 ->Yl z ev i=Yl s ev i)by(intros;unfold Yl;apply Words;left;rewrite Yq by lia;lia).
destruct L as((V&Cur&Empty&St) &Buf);split.
+unfold Ya9,YF,empty_word in*;rewrite G;split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct St as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Keep by lia;now rewrite G.
+apply(YjP s z ev);[rewrite G;reflexivity|intros i I;apply Keep;unfold Yn8 in I;lia|exact Buf].
Qed.
  Theorem Yg5k {F}(s t:state 64 F)(b:word 8):mapped s ->Ys1 s b ->eval s Yar=Some(ValWord(w2w b)) ->evaluate(Yz,s)=(None,t) ->YIh s ->YIh t.
Proof.
intros M(ev' &Act&Short)Fetch Run(ev&rec&Fr&Gap&L);exists ev,rec;split;[exact Fr|split;[exact Gap|]].
pose proof L as((V&_) &_);unfold YF in Act,V;rewrite V in Act;injection Act as<-.
apply(Ydct s t ev rec(w2w b)Fetch M Fr Gap L);[|exact Run].
intros z r Step Flow.
assert(Calls:forall site(x:state 64 F)f args cost,Ytk f=Some cost ->mapped x ->YH ev ->YJ site f args ->forall p ls rt r0 y,YjK x ev rec ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r0,y) ->Yah r0 ->YjK y ev rec)by(intros site x f args cost Price Mx Fx Here p ls rt r0 y Lx Entry Call Good;exact(Yg5j x ev rec site f args cost p ls rt r0 y Price Mx Fx Here Lx Entry Call Good)).
exact(YerP ev rec(fun x=>YjK x ev rec)(fun x H=>proj1 H)(fun x y E=>Yt5 x y ev rec E)Calls(Ya2 s(w2w b))z(w2w b)r Short eq_refl M Fr(YQq s _ ev rec eq_refl L)Step Flow).
Qed.
End QbRD.
Module QoH.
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
Import QaH Qa3 FrameIterationWork.
Import QaP Qbp Qj5 Qao Qay Qdx.
Import Qng SiteTracker QbF Qx4.
Import Qwz QVF QQi QiB QT Qap Qai Qna QJ Qab QG Qil QiK QQ Qah Qac QmD QjF.
Import Base.
Import SourceSemantics.
Import QT Qah QQ QbF Qac Qai QJ QG Qap QjF QcK.
Import Parameters.
Import extra.
Import Q17 Q0u QcK QyN QHK Qa7.
Import QbES QbBM QbBJ QBR Qq3 QbBL Qai Qab QbF.
Import Qil SiteTracker.
Import QiK QjF QQ Qao Qdx QG QJ QT QVF Qap Q8R QmV QbR5 QQi.
Import list.
Import QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import Qgk.
Import QbF QGp.
Import QT QaQ Qap QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal.
Import Qac Qay Qao Qa7 QEx Qvj QwK Qa2 Qbu QPT Qgp Qj5 Qbp QG QaP Qah Qkz Qa3 QeG QAa Q4J Qai.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qj5 Qgr QmN.
Import Q17 Qgk Q0u QcK QG QQ QT QJ Qah Qab QHK QyN QGp Qai.
Import Q8y Qf4 FrameIterationWork QeG Qgp QaH Qao Qay Qap.
Import QDh.
Import Relations.
Import Qbp QDh Qai Qa3 FrameIterationWork QeG Qa2 Qac QaP QaH.
Import panSem.
Import Qbu Qap Qa2 Qab.
Import lemmas.
Import QT QQ QdH.
Import asm.
Import QoT Qao Qay Qa7 QmZ.
Import QkO Qf0.
Import alignment.
Import QtL QF7 Quj Qcs.
Import QPW.
Import FrameIterationWork.
Import QAJ QoL.
Import Qai Qao Qay QT QQ Qap Qa2 Qpy Qa7 Qac Qah QG QJ.
Import ProtectedGlobal Qat Qa9.
Import Qab QMs QaM QKr QCO.
Import QcE Qbp.
Import finite_map alist.
Import QT QJ QPP QG QQh Qow Quj QbX Qap QCu QQ Qcs QtL Qkz QVW QF7.
Import Qa3 FrameIterationWork.
Import Qac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmN QG Qsx Qhj QbY Qem QSF.
Import Qa3 FrameIterationWork Qww QAw QaP Qf0.
Import Qa2 Qgp.
Import ProtectedGlobal.
Import Qlc QiZ QQ QT QJ Qao.
Import alist.
Import panProps.
Import QgM.
Import ProtectedGlobal.
Import QaM Qwt Qah Qlc QCF Quj QAR Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj QG QaH QT Qap QQ Qao Qay Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ Qai Qee QR7 QGp QDh.
Import Qf4 Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import Qoy.
Import BBJump.
Import BBSwap.
Import QoE QbRD QDh Qf4.
Open Scope N_scope.
Local Opaque evaluate.
  Definition Yg5l {F}(start:state 64 F)lower:=Yg5R start lower(fun s _=>YfUB s) /\Yg5R start lower(fun s _=>YfU5 true s) /\ (forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->Ysv(dec_clock x)y j ->Yb4 start y).
Theorem Yg5m input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yg5l start lower ->Yg5i start lower.
Proof.
intros D start U P(Byt&Wid&Short);split;[exact Byt|split;[exact Wid|split;[|exact Short]]].
intros head x y j pc u op a At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Sf La.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct Sf as(pc' &b&Pc' &Fb& (ev' &Act&Cell));rewrite Pc in Pc';injection Pc' as<-.
assert(Sa:Ys1 a b)by(exists ev';exact(conj Act Cell)).
exact(Yg5k a u b(path_mapped _ _ _ _ M Site)Sa Fb Body La).
Qed.
  End QoH.
Module QbRE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QaG QeG QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QaF.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa7 QEx Qvj Qb1 QwK Qkz Qa2 Qbu QPT Qgp Qj5 Qbp QaP Qar Qa3.
Import SourceSemantics.
Import QbD Qku QTM Qee Qbv Qco.
Import QGp QHV QJA.
  Theorem Yg5n {F} wide(s t:state 64 F)ev rec:eval s Yar=Some(ValWord(n2w(YfN5 wide))) ->mapped s ->YZ s ->YaE s ev rec ->Yad s ev/\YMF(memory s)ev=true ->evaluate(Yz,s)=(None,t) ->YIh s ->YIh t.
Proof.
intros Fetch M Arena L(Buf&Check)Call(ev' &rec' &Fr&Gap& (St' &_)).
pose proof L as((V&Cur&_) &_);destruct St' as(V' &Cur' &_).
unfold YF in V,V';rewrite V in V';injection V' as<-;rewrite Cur in Cur';injection Cur' as<-.
apply andb_true_iff in Check as(Al&Low).
assert(Aligned:YdU s ev)by(exists(load_table(memory s)ev 32);split;[apply Ybx|now apply N.eqb_eq]).
assert(Safe:YfMc wide s(load_table(memory s)ev 32)(load_table(memory s)ev 64))by(left;now apply N.ltb_lt).
destruct(YfU8 wide s ev rec Fr(proj1 L)Buf Aligned Safe)as(cur&gas&Len&Gas&Cap&Align&Roof).
destruct(YfN9 wide s t ev rec cur gas Fetch M Fr Gap L Buf Arena Len Gas Cap Align Roof Call)as((Lt&_) &Bt).
exists ev,rec;split;[exact Fr|split;[exact Gap|split;[exact(proj1 Lt)|exact Bt]]].
Qed.
End QbRE.
Module QoI.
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
Import Qaw QaH Qa3 FrameIterationWork.
Import QaP Qbp Qj5 Qcc Qcj Qao Qay Qdx.
Import Qng SiteTracker QbF QY Qx4.
Import Qwz QVF QQi QiB QT Qap Qai Qna QJ Qab QG Qil QiK QQ Qah Qac QmD QjF.
Import Base.
Import SourceSemantics.
Import QT Qah QQ QbF Qac Qai QJ QY QG Qap QjF QcK.
Import Parameters.
Import extra.
Import Q17 Q0u QcK QyN QHK Qa7 Qaw.
Import QbES QbBM QbBJ QBR Qq3 QbBL Qai Qab QbF.
Import Qil SiteTracker.
Import QiK QjF QQ Qao Qdx QG QJ QT QY QVF Qap Q8R QmV QbR5 QQi.
Import list.
Import QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import Qgk.
Import QbF QGp.
Import QT QaQ Qap QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal QY.
Import Qac Qay Qao Qa7 QEx Qvj Qb1 QwK Qa2 Qbu QPT Qgp Qj5 Qcj Qbp QG Qaw QaP Qah Qkz Qa3 Qcc QeG QAa Q4J Qai.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qj5 Qgr QmN.
Import Q17 Qgk Q0u QcK QG QQ QT QJ Qaw Qah QY Qab QHK QyN QGp Qai.
Import Q8y FrameIterationWork QeG Qgp Qb1 QaH Qao Qay Qap.
Import QDh.
Import Relations.
Import Qbp QDh Qai Qcj Qa3 FrameIterationWork QeG Qa2 QY Qac QaP QaH.
Import panSem.
Import Qbu Qap Qa2 Qab.
Import lemmas.
Import QT QQ QdH.
Import asm.
Import QoT Qao Qay Qa7 QmZ.
Import QkO Qf0.
Import alignment.
Import QtL QF7 Quj Qcs.
Import QPW.
Import FrameIterationWork.
Import QAJ QoL.
Import Qai Qao Qay QT QQ Qap Qa2 Qpy Qa7 Qac QY Qah QG QJ.
Import ProtectedGlobal Qat Qa9.
Import Qab QMs QaM QKr QCO.
Import QcE Qbp.
Import finite_map alist.
Import QT QJ QPP QG QQh Qow Quj QbX Qap QCu QQ Qcs QtL Qkz QVW QF7.
Import QY Qa3 FrameIterationWork.
Import Qac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmN QG Qsx Qhj QbY Qem QSF.
Import Qa3 FrameIterationWork Qww QAw QaP Qf0.
Import Qa2 Qgp.
Import ProtectedGlobal.
Import QY Qlc QiZ QQ QT QJ Qao.
Import alist.
Import panProps.
Import QgM.
Import ProtectedGlobal.
Import QaM Qwt Qah Qaw Qlc QCF Quj QAR Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj QG QaH QT Qap QQ Qao Qay Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ QY Qai Qcc Qcj Qee QR7 QGp QDh.
Import Qby QV0 Qvj Qgp Qbu QBh Qb1 Qbe Qa7.
Import BBPc.
Import Qcc Qcj.
Import Qoy.
Import BBJump.
Import BBSwap.
Import QDh.
Import QoH QbRE QGp.
Open Scope N_scope.
Local Opaque evaluate.
  Definition Yg5o {F}(start:state 64 F)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->Ysv(dec_clock x)y j ->Yb4 start y.
Lemma Yg5p input ctxt s0 k lower wide:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yg5R start lower(fun s _=>YfU5 wide s).
Proof.
intros D start U P head x y j pc u op a At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Pw La.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct Pw as((pc' &Pc' &Fs) &Fields);rewrite Pc in Pc';injection Pc' as<-.
pose proof(QY.reached_trans _ _ _ _ _ _ At(Yck head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
pose proof(Yme start x Yce lower M(Yaa _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
destruct Bx as(ev&rec&tail&root&stack&L&_).
exact(Yg5n wide a u ev rec Fs(path_mapped _ _ _ _ M Site)Arena(YeG x a ev rec eq_refl L)(Fields ev(proj1(proj1 L)))Body La).
Qed.
Theorem Yg5q input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yg5o start lower ->Yg5l start lower.
Proof.
intros D start U P Short;split;[exact(Yg5p input ctxt s0 k lower false D U P)|split;[exact(Yg5p input ctxt s0 k lower true D U P)|exact Short]].
Qed.
  End QoI.
Module Qoc.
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
Import Qb7 Qaw QaH Qa3 FrameIterationWork.
Import QaP Qbp Qj5 Qcc Qar Qcj Qao Qay Qdx.
Import Qng SiteTracker QbF QY Qx4.
Import Qwz QVF QQi QiB QT Qap Qam Qai Qna Qaf QJ Qab QG Qil QiK QQ Qah Qac Qaq QmD QjF.
Import Base.
Import SourceSemantics.
Import QT Qah QQ QbF Qac Qai Qaf Qaq QJ QY QG Qap QjF QcK.
Import Parameters.
Import extra.
Import Q17 Q0u QcK QyN QHK Qa7 Qaw.
Import QbES QbBM QbBJ QBR Qq3 QbBL Qai Qab QbF.
Import Qil SiteTracker.
Import QiK QjF QQ Qao Qdx QG QJ Qaf QT Qaq QY QVF Qap Qam Q8R QmV QbR5 QQi.
Import list.
Import QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import Qgk.
Import QkJ.
Import QbF.
Import QT QaQ Qap QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal QY.
Import Qam Qaq Qac QaF Qay Qao Qcm QbS Qa7 QEx Qvj QwK Qa2 Qbu QPT Qgp Qj5 Qcj Qbp QG Qaf Qaw QaP Qah Qb7 Qar Qkz Qa3 Qcc QeG QlE QAa Q4J Qai.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qj5 Qgr QmN.
Import Q17 Qgk Q0u QcK QG QQ QT QJ Qaw Qah QY Qab QHK QyN Qaq Qai Qaf.
Import Q8y Qam FrameIterationWork QbS QeG QaF Qcm Qgp QaH Qao Qay Qap Qar.
Import QDh.
Import Relations.
Import Qbp QDh Qai Qcj Qa3 FrameIterationWork QeG Qa2 QY Qac QaP Qb7 QaH.
Import panSem.
Import Qbu Qar Qap Qa2 Qab.
Import lemmas.
Import QT QQ QdH.
Import asm.
Import QoT Qao Qay Qam Qa7 QmZ.
Import Qar QkO Qf0.
Import alignment.
Import QtL QF7 Quj Qcs.
Import QPW.
Import FrameIterationWork Qcm.
Import QAJ QoL.
Import Qai Qao Qay QT Qam QQ Qap Qa2 Qpy Qa7 Qaf Qac QY Qar Qah QG QJ.
Import ProtectedGlobal Qat Qa9.
Import Qab QMs QaM QKr Qaq QCO.
Import QcE Qbp.
Import finite_map alist.
Import QT QJ Qaf QPP QG QQh Qow Qaq Quj QbX Qap QCu QQ Qcs QtL Qkz QVW QF7.
Import QY Qa3 FrameIterationWork.
Import Qac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmN QG Qar Qsx Qhj QbY Qem QSF.
Import Qa3 FrameIterationWork Qww QAw QaP Qf0.
Import Qa2 Qgp.
Import Qaq Qaf ProtectedGlobal.
Import QY Qlc QiZ QQ QT QJ Qao.
Import alist.
Import panProps.
Import QgM.
Import ProtectedGlobal.
Import QaM Qwt Qah Qaw Qlc Qaq QCF Quj QAR Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import Qaf QG2 QHj QG QaH QT Qap QQ Qao Qay Qum QbM QiZ Qab QbS.
Import FrameIterationWork.
Import QJ QY Qai Qar Q4O Qcc Qcj QkJ Qee QR7 QDh.
Import QlE Qam Qby QaF QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import Qcc Qcj.
Import BBJump.
Import BBSwap.
Import QDh.
Import QoI BBPc.
Open Scope N_scope.
Local Opaque evaluate.
  Definition Yg5r {F}(start:state 64 F)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->YbS(dec_clock x)y j ->Yb4 start y.
Definition Yg5s {F}(start:state 64 F)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in Ysv(dec_clock x)y j ->~YbS(dec_clock x)y j ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->YZ(dec_clock x) ->Yb4 start y.
Definition Yg5t {F}(start:state 64 F)lower:=Yg5r start lower/\Yg5s start lower.
Theorem Yg5u input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yg5t start lower ->Yg5o start lower.
Proof.
intros D start U P(Clean&Disp)head x y j At Past On Run Next Cut Bx W AS.
pose proof(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)as C1.
pose proof(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)as C2.
assert(M:mapped start)by(split;[exact C1|exact C2]).
pose proof(QY.reached_trans _ _ _ _ _ _ At(Yck head x Past))as Visit.
destruct(Qb7.Yfo x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
destruct(classic(YbS(dec_clock x)y j))as[Cln|NC];[exact(Clean head x y j At Past On Run Next Cut Bx W Cln)|].
destruct(Yg5L _ start(dec_clock x)y(proj1 Mi)Inside Run)as[Fin|(pc&u&Pc&Site&Body&Ey)].
{ exfalso;apply NC;destruct Fin as(mid&fin&Reach&Sel&Done&Fm&FinRun& ->).
destruct(Yaz YA Ybo mid)as(j' &J').
apply(YCC(dec_clock x)_ j(12+j')(proj1 Mi)Run W).
exists mid,fin,j';split;[exact Sel|split;[exact Done|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
pose proof(Yme start x Yce lower M(Yaa _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
assert(P2:forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp').
{ intros fp fp' Fs Ft.
assert(Cu:lower<=clock u)by(subst y;exact Cut).
assert(Init:Yg59(w2n fp)(globals(Ybp(YaZ(dec_clock x))pc)))by(exists fp;split;[exact Fs|lia]).
assert(Ar:forall p s args,reached Yz(Ybp(YaZ(dec_clock x))pc)p s ->YJ p(strlit "frame_mem_alloc")args ->lower<=clock s ->YZ s).
{ intros p s args Sub Here Low.
assert(Al:alloc_site p=true)by(destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(Yg58 start s p lower M(Yaa _ _ _ D)U P Al(QY.reached_trans _ _ _ _ _ _ Site Sub)Low). }
destruct(Yg5G _ u(w2n fp)lower None(YN _ _(proj1 M)_ _ Site)Ar Body Logic.I Cu Init)as(fp'' &F2&L2).
subst y;change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Ft;rewrite F2 in Ft;injection Ft as<-;exact L2.
}
destruct(YVI(Ybp(YaZ(dec_clock x))pc)u Body)as(op&Fetch).
exact(Disp head x y j At Past On Run Next Cut Bx W pc u op AS NC Pc Site Body Ey Fetch P2 Arena).
Qed.
  End Qoc.
Module QbRF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap Qaa QeG QaH QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QQ ProtectedGlobal QY.
Import QdT Qaa Qfx Qak QbK Qaq Qac Qfa QaF Qbo Qaj Qbe Qa7.
Import SourceSemantics.
Import QaZ Qfx.
Import QEx Qkz Qbu QPT Qj5 Qbp QG QaP Qa3 QR7 Qvr Qgz Qvx QDZ QbK QOs.
Import ProtectedGlobal.
Import FrameIterationWork QeG.
Import QJU QO8 Qdx Qkh Qfp QwK Qx8 QHv QBV QN QT QU Qaa Qap QQ QbD Qar Qa7 QmM Qgp Qhh Qvj Qb1 QdU Qbe Qa2 Qarr QJ Qac.
Import words alignment.
Import lemmas.
Import asm.
Import extra.
Import QrV.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qgr QmN.
Import QG QT QN Qgk QaH QJ QY Qa3 QaP Qab Qak QU.
Import QaF Qfx Qap Qaa Qac FrameIterationWork Qaj Qbc Qfa.
Import Qbp QaX Qcs Qef.
Import Q1E QQ QbCq QbCu Qi9 QbD QbCt Qar QrV QbK Qaq QbCW QBV QbCl QdU.
Import QbD0 QIo Qs6 ProtectedGlobal.
Import QfW QbCw QbD1 Qqb QAb Q3J QHv Qhq.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma Yg5v {F}(start e y:state 64 F)(rev:bool)(ev rec:word 64)(P:state 64 F->Prop)o:panSem.code start=Yi ->reached QG.entry_call start(output_body rev)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall x z,Yx z=Yx x ->P x ->P z) -> (forall site f args,YcN f=true ->YJ site f args ->YcR(output_body rev)e P site f args) -> (forall u z amount rv,mapped u ->P u ->YaE u ev rec ->Yad u ev ->YZ u ->Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Ydm,u)=(Some(panSem.Return rv),z) ->P z) -> (forall x z,YfNd x z ev ->P x ->P z) ->P e ->YaE e ev rec ->Yad e ev ->YZ e ->evaluate(output_body rev,e)=(o,y) ->YaX o ->P y/\Ykx e y ev rec.
Proof.
intros Cs Root M Fr Gap Same HS HE HK Pe Se Be Ae Run Flow.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x/\Ykx e x ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z D _ _(Px&Bx);exact(conj(Same x z D Px)(YFs e x z ev rec D Bx))).
assert(ObsOut:forall a,YPS ev rec a ->forall i,List.In i YT7 ->Ymy(w2n ev+i)8 a).
{ intros a([(off&L& ->)|Hi] &_)i I;unfold Ymy;cbn in I.
- left;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);repeat destruct I as[<-|I];try contradiction;lia.
- right;repeat destruct I as[<-|I];try contradiction;lia. }
assert(KQ:forall x z,YfNd x z ev ->Q x ->Q z).
{ intros x z K(Px& (Bk&Bf&Ba)).
split;[exact(HK x z K Px)|split;[split;[exact(YfNi x z ev rec Fr Gap K(proj1 Bk))|]|split;[exact(YfNj x z ev Fr K Bf)|exact(YfNk x z ev K Ba)]]].
intros a A;rewrite(proj2 K a(ObsOut a A));exact(proj2 Bk a A). }
refine((YCA(output_body rev)e Q T _(Yqm _ _ Q T YfNo _ M 5)M YfJC _(output_body rev)(out_bnd_checked rev)e o y(reached_root _ _) (conj Pe(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba))Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold YfNo in B;repeat rewrite orb_true_iff in B;destruct B as[[[Pop|Chg]|Trap]|Grow].
+apply bool_decide_spec in Pop;subst f.
pose proof(YfNp x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(Yli(output_body rev)e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YjP x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)YHu Look)as ->.
exact(Y8q(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Chg;subst f.
pose proof(YfNp x z _ args p ls rt r(or_intror eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(Yli(output_body rev)e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YjP x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YIR x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)YPi Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YRb _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Ylq _(YkU 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydm u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(Ys4 start u Cs Hit)as(amount&Arg&Small).
destruct(YqL u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[exact Sz|]|exact(conj Bz Az)]].
intros a A;rewrite(Hz a).
-- exact(proj2 Bk a A).
-- destruct A as([(off&L& ->)|Hi] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Ylq _(YkU 4)Ydm ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
- intros q Mark x r z At(Px& (Bk&Bf&Ba))Body Fl.
destruct q;try discriminate Mark.
destruct(YfJF _ Mark)as(i&Off& ->).
destruct(YfJO e x z rev ev i _ r M Fr(proj1(proj1(proj1 Bk)))Off At Body)as(G&W).
apply(KQ x z);[|exact(conj Px(conj Bk(conj Bf Ba)))].
split;[exact G|intros a A;apply W].
assert(Ii:List.In i YT7)by(cbn;destruct Off as[->|[->| ->]];tauto).
rewrite Yq by(change(dimword 64)with 18446744073709551616;destruct Off as[->|[->| ->]];lia);exact(A i Ii).
Qed.
Import QIo Qs6 QdU QHv.
  Lemma Yg5w {F}(start e y:state 64 F)(rev:bool)ev rec o:panSem.code start=Yi ->reached QG.entry_call start(output_body rev)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YaE e ev rec ->Yad e ev ->YZ e ->evaluate(output_body rev,e)=(o,y) ->YaX o ->Ykx e y ev rec.
Proof.
intros Cs Root M Fr Gap Se Be Ae Run Flow.
refine(proj2(Yg5v start e y rev ev rec(fun _=>True)o Cs Root M Fr Gap _ _ _ _ Logic.I Se Be Ae Run Flow));repeat intro;exact Logic.I.
Qed.
  Theorem Yg5x input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(rev:bool)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w(YN4 rev))) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yad s ev ->YZ s ->evaluate(Yz,s)=(None,t) ->YdX s t ev rec/\Yad t ev.
Proof.
intros D start Root Fetch M Fr Gap Sx Buf Arena Call;split;[exact(YfO0 input ctxt s0 k s t rev ev rec D Root Fetch M Fr Gap Sx Buf Arena Call)|].
set(en:=Ya2 s(n2w(YN4 rev))).
pose proof(Yjn _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
refine(proj2(Ydct s t ev rec _ Fetch M Fr Gap(conj(proj1 Sx)Buf)_ Call)).
intros z r Run Good;change(evaluate(dispatcher,en)=(r,z))in Run;destruct(output_nullary rev)as(cost&R);pose proof(output_code rev)as Fn.
pose proof(YH3 _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yx4 _ _ Fn)as Lookup.
destruct(Yl2 _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(YfJG rev)[](output_body rev)FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfLA en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start(output_body rev)(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YAT en z _ _ _(fun x=>YjK x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>Yt5 x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;assert(Fo:YaX o)by(destruct o;exact Flow||contradiction).
destruct(Yg5w start(set_locals FEMPTY(dec_clock en))y rev ev rec o Cs Inside M Fr Gap Sx Buf Arena Body Fo)as((Ly&_) &By&_).
exact(conj(proj1 Ly)By).
Qed.
End QbRF.
Module Qnp.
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
Import QaH Qa3 FrameIterationWork.
Import QaP Qbp Qj5 Qar Qao Qay Qdx.
Import Qng SiteTracker QbF Qx4.
Import Qwz QVF QQi QiB QT Qap Qam Qai Qna QJ Qab QG Qil QiK QQ Qah Qac QmD QjF.
Import Base.
Import SourceSemantics.
Import QT Qah QQ QbF Qac Qai QJ QG Qap QjF QcK.
Import Parameters.
Import extra.
Import Q17 Q0u QcK QyN QHK Qa7.
Import QbES QbBM QbBJ QBR Qq3 QbBL Qai Qab QbF.
Import Qil SiteTracker.
Import QiK QjF QQ Qao Qdx QG QJ QT QVF Qap Qam Q8R QmV QbR5 QQi.
Import list.
Import QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import Qgk.
Import QkJ.
Import QbF.
Import QT QaQ Qap QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal.
Import Qam Qac QaF Qay Qao Qcm QbS Qa7 QEx Qvj Qb1 QwK Qa2 Qbu QPT Qgp Qj5 Qbp QG QaP Qah Qar Qkz Qa3 QeG QmM QbD QAa Q4J Qai.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qj5 Qgr QmN.
Import Q17 Qgk Q0u QcK QG QQ QT QJ Qah Qab QHK QyN Qai.
Import Q8y Qam FrameIterationWork QbS QeG QaF Qcm QmM Qgp Qb1 QaH Qao Qay Qap Qar.
Import QDh.
Import Relations.
Import Qbp QDh Qai Qa3 FrameIterationWork QeG Qa2 Qac QaP QaH.
Import panSem.
Import Qbu Qar Qap Qa2 Qab.
Import lemmas.
Import QT QQ QdH.
Import asm.
Import QoT Qao Qay Qam Qa7 QmZ.
Import Qar QkO Qf0.
Import alignment.
Import QtL QF7 Quj Qcs.
Import QPW.
Import FrameIterationWork Qcm.
Import QAJ QoL.
Import Qai Qao Qay QT Qam QQ Qap Qa2 Qpy Qa7 Qac Qar Qah QG QJ.
Import ProtectedGlobal Qat Qa9.
Import Qab QMs QaM QKr QCO.
Import QbD QcE Qbp QmM.
Import finite_map alist.
Import QT QJ QPP QG QQh Qow Quj QbX Qap QCu QQ Qcs QtL Qkz QVW QF7.
Import Qa3 FrameIterationWork.
Import Qac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmN QG Qar Qsx Qhj QbY Qem QSF.
Import Qa3 FrameIterationWork Qww QAw QaP Qf0.
Import Qa2 Qgp.
Import ProtectedGlobal.
Import Qlc QiZ QQ QT QJ Qao.
Import alist.
Import panProps.
Import QgM.
Import ProtectedGlobal.
Import QaM Qwt Qah Qlc QCF Quj QAR Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj QG QaH QT Qap QQ Qao Qay Qum QbM QiZ Qab QbS.
Import FrameIterationWork.
Import QJ Qai Qar QkJ QbD Qee QR7 QbR8 QDh.
Import QbR9 Qam Qby QaF QmM QV0 Qvj Qgp Qbu QBh Qb1 Qbe Qa7.
Import BBPc QmM.
Import BBJump.
Import BBSwap.
Import QDh.
Import BBPc.
Import Qoc QbRF QfW.
Open Scope N_scope.
Local Opaque evaluate.
  Lemma Yg5y {F}(start x y u:state 64 F)pc:Yb4 start x ->evaluate(YR,dec_clock x)=(None,y) ->y=Yku(dec_clock x)u pc -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') -> (forall ev rec,YaE(Ybp(YaZ(dec_clock x))pc)ev rec ->Yad(Ybp(YaZ(dec_clock x))pc)ev ->YH ev ->w2n rec+104<=w2n ev ->YdX(Ybp(YaZ(dec_clock x))pc)u ev rec/\Yad u ev) ->Yb4 start y.
Proof.
intros Bx Run Ey P2 Loc.
pose proof Bx as(ev0&rec0&tail&root&stack&L0&_&_&_&_&Buf0&_).
pose proof L0 as((V0&Cur0&_) &_& (e&c&E&C&Fe&Low&G&_)).
pose proof(eq_trans(eq_sym E)V0)as Q;injection Q as ->.
pose proof(eq_trans(eq_sym C)Cur0)as Q;injection Q as ->.
destruct(Loc ev0 rec0 L0 Buf0 Fe G)as(Bk&Bu).
apply(Yg5I start(dec_clock x)y(Yg5H start x Bx)Run).
- intros ev rec L Fr Gap;pose proof L as((V&Cu&_) &_).
pose proof(eq_trans(eq_sym V)V0)as Q;injection Q as ->.
pose proof(eq_trans(eq_sym Cu)Cur0)as Q;injection Q as ->.
subst y;exact Bk.
- intros ev Act;subst y;pose proof Bk as(((Vu&_) &_) &_).
pose proof(eq_trans(eq_sym Act)Vu)as Q;injection Q as ->;exact Bu.
- exact P2.
Qed.
  Definition Yg5z {F}(start:state 64 F)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in Ysv(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->YZ(dec_clock x) ->Yb4 start y.
Definition Yg60 {F}(start:state 64 F)lower:=Yg5r start lower/\Yg5z start lower.
Theorem Yg61 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yg60 start lower ->Yg5t start lower.
Proof.
intros D start U P(Clean&Disp);split;[exact Clean|].
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC Pc Site Body Ey Fetch P2 Arena.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
assert(Out:forall rev,w2n op=YN4 rev ->Yb4 start y).
{ intros rev E;unfold w2w in Fetch;rewrite E in Fetch.
apply(Yg5y start x y u pc Bx Run Ey P2).
intros ev rec L Buf Fr Gap.
exact(Yg5x input ctxt s0 k a u rev ev rec D Site Fetch(path_mapped _ _ _ _ M Site)Fr Gap L Buf Arena Body). }
destruct(N.eq_dec(w2n op)243)as[E|N1];[exact(Out false E)|].
destruct(N.eq_dec(w2n op)253)as[E|N2];[exact(Out true E)|].
exact(Disp head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Pc Site Body Ey Fetch P2 Arena).
Qed.
  End Qnp.
Module QbRG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap Qaa QZ QeG QaH QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QQ ProtectedGlobal QY.
Import QZ Qaa Qfx Qak QbK Qaq QaV Qac Qfa QaF Qbo Qaj Qbe Qa7.
Import SourceSemantics.
Import QaZ Qfx.
Import QEx Qkz Qbu QPT Qj5 Qbp QG QaP Qa3 QR7 Qvr Qgz Qvx QDZ QbK QOs.
Import ProtectedGlobal.
Import FrameIterationWork QeG.
Import QJU QO8 Qdx Qkh Qfp QwK Qx8 QHv QBV QN QT QU Qaa QZ Qap QQ QbD Qbv Qar Qa7 QmM Qgp Qvj Qb1 QdU Qbe Qa2 Qarr QJ Qac.
Import words alignment.
Import lemmas.
Import asm.
Import extra.
Import QrV.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qgr QmN.
Import Qgk QaH Qa3 QaP.
Import QaF Qfx FrameIterationWork Qbc Qfa.
Import Qbp Qcs Qef.
Import Q1E QbCq QbCu Qi9 QbCt QfW QrV QaV QbK QbCW QbCl Qap QbD Qgz QbD0 QBV QIo Qs6 QdU Qqf QbD6 Qjy QaZ Qvx QJU QDZ Qarr Qbv Qee.
Import Qe0 SiteTracker.
Import Qmc Qr7 QbDl QTR QAb Q3J QHv Qqb QBh Qbu.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Import QQ QY QaX Qaq QaT QG QZ QU Qaa Qac Qak Qaj QhI Qar QbY Qab Qat QfS Qa9 Qbe Qhq.
Import list.
Import alist.
Import QbDp QXc Ql5.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma Yg62 {F}(start e y:state 64 F)(body:prog 64)(mark:prog 64->bool)(ev rec:word 64)(P:state 64 F->Prop)o:Yjk mark(effect_function YZR 5)body=true ->panSem.code start=Yi ->reached QG.entry_call start body e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall x z,Yx z=Yx x ->P x ->P z) -> (forall site f args,YcN f=true ->YJ site f args ->YcR body e P site f args) -> (forall u z amount rv,mapped u ->P u ->YaE u ev rec ->Yad u ev ->YZ u ->Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Ydm,u)=(Some(panSem.Return rv),z) ->P z) -> (forall q,mark q=true ->forall x r z,reached body e q x ->Ykx e x ev rec ->evaluate(q,x)=(r,z) ->YaX r ->globals z=globals x/\Yeh x z(w2n(load_table(memory x)ev 24))(w2n(load_table(memory x)ev 32))) -> (forall x z,globals z=globals x ->Yeh x z(w2n(load_table(memory x)ev 24))(w2n(load_table(memory x)ev 32)) ->Yad x ev ->YaE x ev rec ->YaE z ev rec ->P x ->P z) ->P e ->YaE e ev rec ->Yad e ev ->YZ e ->evaluate(body,e)=(o,y) ->YaX o ->P y/\Ykx e y ev rec.
Proof.
intros Check Cs Root M Fr Gap Same HS HE HM HB Pe Se Be Ae Run Flow.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x/\Ykx e x ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z D _ _(Px&Bx);exact(conj(Same x z D Px)(YFs e x z ev rec D Bx))).
refine((YCA body e Q T _(Yqm _ _ Q T YZR _ M 5)M mark _ body Check e o y(reached_root _ _) (conj Pe(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba))Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold YZR in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Pop|Chg]|Pca]|Trap]|Grow].
+apply bool_decide_spec in Pop;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(Yli body e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YjP x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)YHu Look)as ->.
exact(Y8q(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Chg;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_introl eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(Yli body e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YjP x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YIR x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Pca;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_intror eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "pc_add")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(Yli body e e ev rec site(strlit "pc_add")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YjP x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YIR x z(strlit "pc_add")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)YPi Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YRb _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Ylq _(YkU 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydm u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(Ys4 start u Cs Hit)as(amount&Arg&Small).
destruct(YqL u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[exact Sz|]|exact(conj Bz Az)]].
intros a A;rewrite(Hz a).
-- exact(proj2 Bk a A).
-- destruct A as([(off&L& ->)|Hi] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Ylq _(YkU 4)Ydm ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
- intros q Mark x r z At(Px&Bx)Body Fl.
destruct(HM q Mark x r z At Bx Body Fl)as(G&W).
pose proof Bx as(Bk&Bf&Ba).
destruct(buffer_below_rec x ev rec Bf(proj1 Bk))as(Lo&Hi).
assert(Bz:Ykx e z ev rec)by(apply(Y96 e x z ev rec Fr Gap G);[intros a A;apply W;right;lia|exact Bx]).
split;[exact(HB x z G W Bf(proj1 Bk)(proj1(proj1 Bz))Px)|exact Bz].
Qed.
Import QIo Qs6 QdU QHv.
Lemma Yg63 {F}(start e y:state 64 F)ev rec cur gas o:panSem.code start=Yi ->reached QG.entry_call start YPX e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YaE e ev rec ->Yad e ev ->YZ e ->Yl e ev 32=Word cur ->Yl e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(YPX,e)=(o,y) ->YaX o ->Ykx e y ev rec.
Proof.
intros Cs Root M Fr Gap Se Buf Arena Lc Gc Gc2 Alc Rfc Run Flow.
refine(proj2(Yg62 start e y YPX YfO3 ev rec(fun _=>True)o rdc_copy_checked Cs Root M Fr Gap _ _ _ _ _ Logic.I Se Buf Arena Run Flow)).
all:try(repeat intro;exact Logic.I).
intros q Mark x r z At Bx Body Fl;exact(YfOF e ev cur gas M Fr(proj1(proj1 Se))Lc Gc Gc2 Alc Rfc q Mark x r z At(proj1(proj2 Bx))Body Fl).
Qed.
  Theorem Yg64 input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec cur gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 62)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yad s ev ->YZ s ->Yl s ev 32=Word cur ->Yl s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(Yz,s)=(None,t) ->YdX s t ev rec/\Yad t ev.
Proof.
intros D start Root Fetch M Fr Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call.
split;[exact(YfON input ctxt s0 k s t ev rec cur gas D Root Fetch M Fr Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)|].
set(en:=Ya2 s(n2w 62)).
pose proof(Yjn _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
refine(proj2(Ydct s t ev rec _ Fetch M Fr Gap(conj(proj1 Sx)Buf)_ Call)).
intros z r Run Good;change(evaluate(dispatcher,en)=(r,z))in Run;destruct rdc_nullary as(cost&R);pose proof rdc_lookup as Fn.
pose proof(YH3 _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yx4 _ _ Fn)as Lookup.
destruct(Yl2 _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(strlit "op_returndatacopy")[]YPX FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfLA en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start YPX(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YAT en z _ _ _(fun x=>YjK x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>Yt5 x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;assert(Fo:YaX o)by(destruct o;exact Flow||contradiction).
destruct(Yg63 start(set_locals FEMPTY(dec_clock en))y ev rec cur gas o Cs Inside M Fr Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Body Fo)as((Ly&_) &By&_).
exact(conj(proj1 Ly)By).
Qed.
  Lemma Yg65 {F}(start e y:state 64 F)(body:prog 64)(mark:prog 64->bool)(w:mlstring)(ev rec:word 64)(P:state 64 F->Prop)o:Yjk mark(effect_function(YfOS w)5)body=true ->panSem.code start=Yi ->reached QG.entry_call start body e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall x z,Yx z=Yx x ->P x ->P z) -> (forall site f args,YcN f=true ->YJ site f args ->YcR body e P site f args) -> (forall u z amount rv,mapped u ->P u ->YaE u ev rec ->Yad u ev ->YZ u ->Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Ydm,u)=(Some(panSem.Return rv),z) ->P z) -> (forall q,mark q=true ->forall x r z,reached body e q x ->Ykx e x ev rec ->evaluate(q,x)=(r,z) ->YaX r ->globals z=globals x/\Yeh x z(w2n(load_table(memory x)ev 24))(w2n(load_table(memory x)ev 32))) -> (forall site args x p ls rt r z,reached body e site x ->YJ site w args ->Ykx e x ev rec ->QJ.entry_call x w args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->globals z=globals x/\Yeh x z(w2n(load_table(memory x)ev 24))(w2n(load_table(memory x)ev 32))) -> (forall x z,globals z=globals x ->Yeh x z(w2n(load_table(memory x)ev 24))(w2n(load_table(memory x)ev 32)) ->Yad x ev ->YaE x ev rec ->YaE z ev rec ->P x ->P z) ->P e ->YaE e ev rec ->Yad e ev ->YZ e ->evaluate(body,e)=(o,y) ->YaX o ->P y/\Ykx e y ev rec.
Proof.
intros Check Cs Root M Fr Gap Same HS HE HM HW HB Pe Se Be Ae Run Flow.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x/\Ykx e x ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z D _ _(Px&Bx);exact(conj(Same x z D Px)(YFs e x z ev rec D Bx))).
refine((YCA body e Q T _(Yqm _ _ Q T(YfOS w)_ M 5)M mark _ body Check e o y(reached_root _ _) (conj Pe(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba))Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold YfOS,YZR in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Pop|Chg]|Pca]|Trap]|Grow]|Wr].
+apply bool_decide_spec in Pop;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(Yli body e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YjP x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)YHu Look)as ->.
exact(Y8q(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Chg;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_introl eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(Yli body e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YjP x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YIR x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Pca;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_intror eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "pc_add")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(Yli body e e ev rec site(strlit "pc_add")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YjP x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YIR x z(strlit "pc_add")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)YPi Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YRb _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Ylq _(YkU 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydm u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(Ys4 start u Cs Hit)as(amount&Arg&Small).
destruct(YqL u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[exact Sz|]|exact(conj Bz Az)]].
intros a A;rewrite(Hz a).
-- exact(proj2 Bk a A).
-- destruct A as([(off&L& ->)|Hi] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Ylq _(YkU 4)Ydm ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
+apply bool_decide_spec in Wr;subst f.
destruct(HW site args x p ls rt r z At Here(conj Bk(conj Bf Ba))Enter Body Fl)as(G&W).
destruct(buffer_below_rec x ev rec Bf(proj1 Bk))as(Lo&Hi).
assert(Bz:Ykx e z ev rec)by(apply(Y96 e x z ev rec Fr Gap G);[intros a A;apply W;right;lia|exact(conj Bk(conj Bf Ba))]).
split;[exact(HB x z G W Bf(proj1 Bk)(proj1(proj1 Bz))Px)|exact Bz].
- intros q Mark x r z At(Px&Bx)Body Fl.
destruct(HM q Mark x r z At Bx Body Fl)as(G&W).
pose proof Bx as(Bk&Bf&Ba).
destruct(buffer_below_rec x ev rec Bf(proj1 Bk))as(Lo&Hi).
assert(Bz:Ykx e z ev rec)by(apply(Y96 e x z ev rec Fr Gap G);[intros a A;apply W;right;lia|exact Bx]).
split;[exact(HB x z G W Bf(proj1 Bk)(proj1(proj1 Bz))Px)|exact Bz].
Qed.
Lemma Yg66 {F}(start e y:state 64 F)ev rec cur gas bs o:panSem.code start=Yi ->reached QG.entry_call start YJq e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yad e ev ->YZ e ->Yl e ev 32=Word cur ->Yl e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->FLOOKUP(locals e)(strlit "base")=Some(ValWord bs) ->YaE e ev rec ->evaluate(YJq,e)=(o,y) ->YaX o ->Ykx e y ev rec.
Proof.
intros Cs Root M Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Base Se Run Flow.
refine(proj2(Yg65 start e y YJq(fun _=>false)(strlit "buffer_read")ev rec(fun _=>True)o reader_checked Cs Root M Fr Gap _ _ _ _ _ _ Logic.I Se Buf Arena Run Flow)).
all:try(repeat intro;exact Logic.I).
- intros q Mark;discriminate Mark.
- intros site args x p ls rt r z At Here Bx Enter Body Fl;exact(YfOR e ev cur gas bs M Fr(proj1(proj1 Se))Lc Gc Gc2 Alc Rfc Base site args x p ls rt r z At Here(proj1(proj2 Bx))Enter Body Fl).
Qed.
  Theorem Yg67 input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(data:bool)ev rec cur gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(copy_code data)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yad s ev ->YZ s ->Yl s ev 32=Word cur ->Yl s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(Yz,s)=(None,t) ->YdX s t ev rec/\Yad t ev.
Proof.
intros D start Root Fetch M Fr Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call.
split;[exact(YfOf input ctxt s0 k s t data ev rec cur gas D Root Fetch M Fr Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)|].
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
refine(proj2(Ydct s t ev rec _ Fetch M Fr Gap(conj(proj1 Sx)Buf)_ Call)).
intros z r Step Flow.
apply(YfOb s t data _ z r M Fetch Call(fun x y E=>Yt5 x y ev rec(f_equal(@Yx _)E)));[|exact Step|exact Flow].
intros e o y Same Hit Base Body Good.
copy_entry_facts s e ev Same Buf Arena.
assert(Fl:YaX o)by(destruct o;exact Good||contradiction).
destruct(Yg66 start e y ev rec cur gas(n2w 3)o Cs(reached_trans _ _ _ _ _ _ Root Hit)(path_mapped _ _ _ _ M Hit)Fr Gap Be Ae ltac:(rewrite Gs;exact Lc)ltac:(rewrite Gs;exact Gc)Gc2 Alc Rfc Base(YeG s e ev rec MG Sx)Body Fl)as((Ly&_) &By&_).
exact(conj(proj1 Ly)By).
Qed.
End QbRG.
Module QbRH.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qgr QmN.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import QG QT QN QQ QZ Qgk QaH QJ QY Qa3 QaP Qab Qak QU.
Import QaF Qfx Qap Qaa Qac FrameIterationWork Qaj Qbc Qfa.
Import Parameters.
Import Qbp Qaq QaX Qcs Qef.
Import SourceSemantics.
Import Q1E QQ QbCl QbCq QAb QbCu Qi9 QbD QbCt Qar Qbv QfW.
Import HostMemory.
Import QrV QbK Qaq Qgz QbD0 QBV QIo Qs6 QdU.
Import lemmas.
Import Qqf QbD6 Qjy Qee.
Import Qe0 SiteTracker.
Import QbDD QbDC Qf2 Ql5 QbEn QbDE QbEo QbEp QrZ Qbc QaQ QaH Qby Qfa QaF Qbo.
Import QaZ Qfx.
Import QEx Qkz QPT Qj5 Qbp QaP Qa3 QR7 Qvr Qgz Qvx QDZ QbK QOs.
Import FrameIterationWork QeG.
Import QJU QO8 Qdx Qkh Qfp QwK Qx8 Qa7 QmM Qgp Qvj Qb1 Qa2 Qarr QrV QbCW QBV QbCl QdU QbD0 QIo Qs6 Qap QbD Qbv Qco Qr7 QbDl QTR QAb Q3J QHv Qqb QBh Qbu.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Import QQ QY QaX Qae Qaq QaT QG QZ QU Qaa Qac Qak Qaj QhI Qar QbY Qab Qat QfS Qa9 Qbe Qhq QbDp QXc.
Import list.
Import alist.
Import extra.
Import Qnf.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma Yg68 {F}(start e y:state 64 F)(ev rec hp0 cur gas:word 64)(P:state 64 F->Prop)o:panSem.code start=Yi ->reached QG.entry_call start Yxo e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec -> (forall x z,Yx z=Yx x ->P x ->P z) -> (forall site f args,YcN f=true ->YJ site f args ->YcR Yxo e P site f args) -> (forall u z amount rv,mapped u ->P u ->YaE u ev rec ->Yad u ev ->YZ u ->Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Ydm,u)=(Some(panSem.Return rv),z) ->P z) -> (forall x z,globals z=globals x ->(forall a,(w2n a+8<=w2n hp0 \/w2n rec<=w2n a) ->memory z a=memory x a) ->YaE x ev rec ->YaE z ev rec ->P x ->P z) ->Yl e ev 32=Word cur ->Yl e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->Yn e hp0 ->w2n hp0<=scratchStart ->P e ->YaE e ev rec ->Yad e ev ->YZ e ->evaluate(Yxo,e)=(o,y) ->YaX o ->P y/\Ykx e y ev rec.
Proof.
intros Cs Root M Fr Gap Rlo Same HS HE HT L G G2 Al Lim He High Pe Se Be Ae Run Flow.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x/\Ykx e x ev rec/\Yn x hp0).
assert(T2:forall x z,Yx z=Yx x ->Q x ->Q z).
{ intros x z D(Px&Bx&Hx);split;[exact(Same x z D Px)|split;[exact(YFs e x z ev rec D Bx)|unfold Yn in*;rewrite(f_equal snd D:globals z=globals x);exact Hx]]. }
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z D _ _;exact(T2 x z D)).
refine((fun q=>conj(proj1 q)(proj1(proj2 q)))(YCA Yxo e Q T _(Yqm _ _ Q T YfUJ _ M 5)M YfK2 _ Yxo mcopy_rule_checked e o y(reached_root _ _) (conj Pe(conj(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae))He))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba) &Hx)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold YfUJ,YZR in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Pop|Chg]|Pca]|Trap]|Grow]|Cost].
+apply bool_decide_spec in Pop;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(Yli Yxo e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YjP x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)YHu Look)as ->.
exact(Y8q(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(cbn;auto);auto.
*unfold Yn in*;rewrite K by(cbn;tauto);exact Hx.
+apply bool_decide_spec in Chg;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_introl eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(Yli Yxo e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YjP x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YIR x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(cbn;auto);auto.
*unfold Yn in*;rewrite K by(cbn;tauto);exact Hx.
+apply bool_decide_spec in Pca;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_intror eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "pc_add")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(Yli Yxo e e ev rec site(strlit "pc_add")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YjP x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YIR x z(strlit "pc_add")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(cbn;auto);auto.
*unfold Yn in*;rewrite K by(cbn;tauto);exact Hx.
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)YPi Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YRb _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Ylq _(YkU 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydm u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(Ys4 start u Cs Hit)as(amount&Arg&Small).
destruct(YqL u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[split;[exact Sz|]|exact(conj Bz Az)]|]].
-- intros a A;rewrite(Hz a);[exact(proj2 Bk a A)|..].
++destruct A as([(off&L0& ->)|Hi] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
++intro E;destruct A as([(off&L0& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
++intro E;destruct A as([(off&L0& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- unfold Yn in*;rewrite Kz by(vm_compute;tauto);exact Hx.
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Ylq _(YkU 4)Ydm ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YTU(set_locals ls(dec_clock x))z ev(load_table(memory x)ev 32)rv(proj1 Mx)Vx(Ybx _ _ _)Body)as(Mf&Gf).
apply(T2 x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact(conj Px(conj(conj Bk(conj Bf Ba))Hx))].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjH(p,set_locals ls(dec_clock x))(proj1 Mx)(YsZ x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
- intros q Check x r z At(Px&Bx&Hx)Body Fl;apply YfK3 in Check;subst q.
pose proof(path_mapped _ _ _ _ M At)as Mx;pose proof(proj1 Mx)as Cx.
pose proof(YfUI x z r Cx Body Fl)as ->.
destruct(YfUH x z hp0 Cx Hx Body)as(Hz&Ko).
assert(Gz:globals z=globals x).
{ apply fmap_eq_flookup;intro key;destruct(decide(key=strlit "heap_ptr"))as[->|Nk];[|exact(Ko key Nk)].
unfold Yn in Hz,Hx;rewrite Hz,Hx;reflexivity. }
pose proof Bx as(Bk&Bf&Ba).
pose proof(proj1(proj2(proj1 Bk)))as(bb&cc&tp&_&_&Tp&Tr&_).
assert(Keep:forall a,(w2n a+8<=w2n hp0 \/w2n rec<=w2n a) ->memory z a=memory x a).
{ intros a Prot.
refine(temporary_record_cell x ev rec hp0 tp Mx Fr Gap Tp _ z None a Body Fl(conj(proj1(proj1 Bk))Bf)Prot).
intros q args x' AtQ Mark Here' Stack Spx a' Prot'.
destruct mcopy_scope as(Outside&Closed&RootS).
pose proof(YMt _ _ _ _ _ _ Outside Closed RootS(proj1 M)(reached_trans _ _ _ _ _ _ At AtQ)Mark)as Lex.
exact(mcopy_record_word e x' q args ev rec _ cur _ gas _ hp0 a' tp M Fr(proj1(proj1 Se))(Ybx _ _ _)(Ybx _ _ _)L(Ybx _ _ _)G G2 Al Lim He High Lex Here'(proj2 Stack)(proj2(proj2(proj2(proj1 Stack))))Spx Tr Rlo Prot'). }
assert(Bz:Ykx e z ev rec)by(apply(Y96 e x z ev rec Fr Gap Gz);[intros a A;apply Keep;right;exact A|exact Bx]).
split;[exact(HT x z Gz Keep(proj1 Bk)(proj1(proj1 Bz))Px)|split;[exact Bz|exact Hz]].
Qed.
Import QIo Qs6 QdU QHv.
Lemma Yg69 {F}(start e y:state 64 F)ev rec cur gas o:panSem.code start=Yi ->reached QG.entry_call start Yxo e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->YaE e ev rec ->Yad e ev ->YZ e ->Yl e ev 32=Word cur ->Yl e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(Yxo,e)=(o,y) ->YaX o ->Ykx e y ev rec.
Proof.
intros Cs Root M Fr Gap Rlo Se Buf Arena Lc Gc Gc2 Alc Rfc Run Flow.
pose proof Arena as(hp0&fp0&sp0& (Ptr&_&_) & (_&High&_)).
refine(proj2(Yg68 start e y ev rec hp0 cur gas(fun _=>True)o Cs Root M Fr Gap Rlo _ _ _ _ Lc Gc Gc2 Alc Rfc Ptr High Logic.I Se Buf Arena Run Flow)).
all:repeat intro;exact Logic.I.
Qed.
  Theorem Yg6A input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec cur gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 94)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->YaE s ev rec ->Yad s ev ->YZ s ->Yl s ev 32=Word cur ->Yl s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(Yz,s)=(None,t) ->YdX s t ev rec/\Yad t ev.
Proof.
intros D start Root Fetch M Fr Gap Rlo Sx Buf Arena Lc Gc Gc2 Alc Rfc Call.
split;[exact(YfUV input ctxt s0 k s t ev rec cur gas D Root Fetch M Fr Gap Rlo Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)|].
set(en:=Ya2 s(n2w 94)).
pose proof(Yjn _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
refine(proj2(Ydct s t ev rec _ Fetch M Fr Gap(conj(proj1 Sx)Buf)_ Call)).
intros z r Run Good;change(evaluate(dispatcher,en)=(r,z))in Run;destruct mcopy_nullary as(cost&R);pose proof mcopy_lookup as Fn.
pose proof(YH3 _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yx4 _ _ Fn)as Lookup.
destruct(Yl2 _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(strlit "op_mcopy")[]Yxo FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfLA en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start Yxo(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YAT en z _ _ _(fun x=>YjK x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>Yt5 x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;assert(Fo:YaX o)by(destruct o;exact Flow||contradiction).
destruct(Yg69 start(set_locals FEMPTY(dec_clock en))y ev rec cur gas o Cs Inside M Fr Gap Rlo Sx Buf Arena Lc Gc Gc2 Alc Rfc Body Fo)as((Ly&_) &By&_).
exact(conj(proj1 Ly)By).
Qed.
End QbRH.
Module QbRI.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qgr QmN.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import QG QT QN QQ Qgk QaH QJ QY Qa3 QaP Qab Qak QU.
Import QaF Qfx Qap Qaa Qac FrameIterationWork Qaj Qbc Qfa.
Import Parameters.
Import Qbp Qaq QaX Qcs Qef.
Import SourceSemantics.
Import Q1E QQ QbCl QbCq QAb QbCu Qi9 QbD QbCt Qar QfW.
Import HostMemory.
Import QrV QbK Qaq Qgz QbD0 QBV QIo Qs6 QdU.
Import lemmas.
Import Qqf QbD6 Qjy Qvx QJU QDZ Qarr Qee.
Import Qe0 SiteTracker.
Import QbDC Qa3 Qae Qbo QT QU QaZ QgI Qf0 QaM QQ Qr7 Qbe.
Import ProtectedGlobal Qa4 Qaa.
Import QN Qak QaQ Qad.
Import alignment.
Import Qe0.
Import Qjy.
Import Qi9 Ql5 QbEo QbEp Qbc QaQ QaH Qby Qfa QaF Qbo.
Import QaZ Qfx.
Import QEx Qkz QPT Qj5 Qbp QaP Qa3 QR7 Qvr Qgz Qvx QDZ QbK QOs Qhi.
Import FrameIterationWork QeG.
Import QJU QO8 Qdx Qkh Qfp QwK Qx8 Qa7 QmM Qgp Qvj Qb1 Qa2 Qarr QrV QbCW QBV QbCl QdU QbD0 QIo Qs6 Qa4 Qap QbD Qhq Qr7 QbDl QAb Q3J QHv Qqb QBh Qbu.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Import QQ QY QaX Qae Qad Qaq QaT QG QU Qaa Qac Qak Qaj QhI Qan Qar QbY Qab Qat QfS Qa9 Qbe QbDp QXc.
Import list.
Import alist.
Import extra.
Import Qan QCw QYS Qnd.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma Yg6B {F}(start e y:state 64 F)(ev rec hp0 st pad:word 64)(P:state 64 F->Prop)o:panSem.code start=Yi ->reached QG.entry_call start YsX e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec -> (forall x z,Yx z=Yx x ->P x ->P z) -> (forall site f args,YcN f=true ->YJ site f args ->YcR YsX e P site f args) -> (forall u z amount rv,mapped u ->P u ->YaE u ev rec ->Yad u ev ->YZ u ->Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Ydm,u)=(Some(panSem.Return rv),z) ->P z) -> (forall x z,w2n hp0+32<=w2n Yy ->globals z=globals x ->(forall a,kkept hp0 a ->memory z a=memory x a) ->YaE x ev rec ->YaE z ev rec ->P x ->P z) ->Yn e hp0 ->w2n YG<=w2n hp0 ->w2n hp0<=w2n Yy ->FLOOKUP(globals e)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals e)(strlit "keccak_pad")=Some(ValWord pad) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n pad ->w2n pad+136<=w2n YG ->P e ->YaE e ev rec ->Yad e ev ->YZ e ->evaluate(YsX,e)=(o,y) ->YaX o ->P y/\Ykx e y ev rec.
Proof.
intros Cs Root M Fr Gap Rlo Same HS HE HT He Hf Hlim Ste Pde As Ap Sp Pf Pe Se Be Ae Run Flow.
pose proof Fr as(Pf0&Roof&_);change(scratchStart<=w2n ev)in Pf0;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x/\Ykx e x ev rec/\Yn x hp0/\ FLOOKUP(globals x)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals x)(strlit "keccak_pad")=Some(ValWord pad)).
assert(T2:forall x z,Yx z=Yx x ->Q x ->Q z).
{ intros x z D(Px&Bx&Hx&Sx&Dx);pose proof(f_equal snd D:globals z=globals x)as G.
split;[exact(Same x z D Px)|split;[exact(YFs e x z ev rec D Bx)|]].
unfold Yn in*;rewrite G;exact(conj Hx(conj Sx Dx)). }
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z D _ _;exact(T2 x z D)).
refine((fun q=>conj(proj1 q)(proj1(proj2 q)))(YCA YsX e Q T _(Yqm _ _ Q T YfNo _ M 5)M YfOi _ YsX YfP6 e o y(reached_root _ _) (conj Pe(conj(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae))(conj He(conj Ste Pde))))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba) &Hx&Sx&Dx)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold YfNo in B;repeat rewrite orb_true_iff in B;destruct B as[[[Pop|Chg]|Trap]|Grow].
+apply bool_decide_spec in Pop;subst f.
pose proof(YfP7 x z _ args p ls rt r(or_introl eq_refl)(proj1 Mx)Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(Yli YsX e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YjP x z ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)YHu Look)as ->.
exact(Y8q(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Spp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(unfold kkeys;cbn;tauto);auto.
*unfold Yn in*;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hx(conj Sx Dx)).
+apply bool_decide_spec in Chg;subst f.
pose proof(YfP7 x z _ args p ls rt r(or_intror(or_introl eq_refl))(proj1 Mx)Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(Yli YsX e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YjP x z ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
exact(YIR x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Spp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(unfold kkeys;cbn;tauto);auto.
*unfold Yn in*;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hx(conj Sx Dx)).
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)YPi Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YRb _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Ylq _(YkU 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof(YfP8 x z args Ydm ls rt r(proj1 Mx)Enter Body)as Ks.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydm u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(Ys4 start u Cs Hit)as(amount&Arg&Small).
destruct(YqL u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[split;[exact Sz|]|exact(conj Bz Az)]|]].
-- intros a A;rewrite(Hz a);[exact(proj2 Bk a A)|..].
++destruct A as([(off&L0& ->)|Hi] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
++intro E;destruct A as([(off&L0& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
++intro E;destruct A as([(off&L0& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- unfold Yn in*;rewrite Kz by(vm_compute;tauto);rewrite !Ks by(cbn;tauto);exact(conj Hx(conj Sx Dx)).
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Ylq _(YkU 4)Ydm ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
- intros q Check x r z At(Px&Bx&Hx&Sx&Dx)Body Fl;apply YfOj in Check;subst q.
pose proof(path_mapped _ _ _ _ M At)as Mx;pose proof(proj1 Mx)as Cx.
assert(HLv:w2n Yy=2952790016)by reflexivity.
change scratchStart with 2952790016 in Rlo.
assert(RB:forall y',w2n hp0+32<=w2n Yy ->globals y'=globals x ->(forall a,kkept hp0 a ->memory y' a=memory x a) ->Q y').
{ intros y' L32 Gy Ky.
assert(Bz:Ykx e y' ev rec)by(apply(Y96 e x y' ev rec Fr Gap Gy);[intros a A;apply Ky;right;lia|exact Bx]).
split;[exact(HT x y' L32 Gy Ky(proj1(proj1 Bx))(proj1(proj1 Bz))Px)|split;[exact Bz|]].
unfold Yn in*;rewrite Gy;exact(conj Hx(conj Sx Dx)). }
assert(RPush:YUp YsX e Q(strlit "stack_push")).
{ unfold YUp;intros y0 args b ls sh o0 u Qy AtP Enter Body0 Fl0.
destruct Qy as(Py& (Bk&Bf&Ba) &Hy&Sy&Dy).
pose proof(path_mapped _ _ _ _ M AtP)as My.
assert(Here:YJ(panLang.Call(Some(None,None))(strlit "stack_push")args)(strlit "stack_push")args)by exact(conj eq_refl eq_refl).
pose proof(HS _(strlit "stack_push")args eq_refl Here y0 b ls sh o0 u AtP Py Enter Body0 Fl0)as Pu.
pose proof(Yli YsX e e ev rec _(strlit "stack_push")args M Fr Gap eq_refl Here y0 b ls sh o0 u AtP Bk Enter Body0 Fl0)as Bku.
pose proof(YfPA y0 u args b ls sh o0(proj1 My)Enter Body0)as K.
assert(Kf:FLOOKUP(globals u)(strlit "frame_mem_ptr")=FLOOKUP(globals y0)(strlit "frame_mem_ptr")).
{ pose proof Enter as(vs&_&L&_);rewrite(proj1 My)in L.
assert(Kc:preserves_key(strlit "frame_mem_ptr")8(strlit "stack_push")=true)by(vm_compute;reflexivity).
exact(YbM(strlit "frame_mem_ptr")8(strlit "stack_push")Kc vs b ls sh L(set_locals ls(dec_clock y0))u o0(proj1 My)Body0). }
destruct(YFr y0 args b ls sh(proj1 My)Enter)as(-> &Width).
pose proof(proj1(proj1 Bk))as(Vy&_&_&Sty).
pose proof(YdcL(set_locals ls(dec_clock y0))u ev o0 My Fr Vy Sty Width Body0 Fl0 Bf)as Bfu.
destruct o0 as[[| | | |rv|tag ex|evt]|];try contradiction Fl0.
- split;[exact Pu|split;[split;[exact Bku|split;[exact Bfu|exact(YfP9(set_locals ls(dec_clock y0))u rv My Ba Body0)]]|]].
unfold Yn in*;rewrite !K by(cbn;tauto);exact(conj Hy(conj Sy Dy)).
- change(tag=strlit "EvmErr")in Fl0;subst tag.
destruct Sty as(base&sp&cap&fp&top&B8&S16&C232&Le& (Pos&Le1024) &_).
destruct(YSB(set_locals ls(dec_clock y0))u ev sp cap ex My Fr Vy S16 C232 Le Le1024 Body0)as(_&_&Eq).
exact(T2 y0 u Eq(conj Py(conj(conj Bk(conj Bf Ba))(conj Hy(conj Sy Dy))))). }
assert(RPc:YUp YsX e Q(strlit "pc_add")).
{ unfold YUp;intros y0 args b ls sh o0 u Qy AtP Enter Body0 Fl0.
destruct Qy as(Py& (Bk&Bf&Ba) &Hy&Sy&Dy).
pose proof(path_mapped _ _ _ _ M AtP)as My.
assert(Here:YJ(panLang.Call(Some(None,None))(strlit "pc_add")args)(strlit "pc_add")args)by exact(conj eq_refl eq_refl).
pose proof(YfP7 y0 u _ args b ls sh o0(or_intror(or_intror eq_refl))(proj1 My)Enter Body0)as K.
split;[exact(HS _(strlit "pc_add")args eq_refl Here y0 b ls sh o0 u AtP Py Enter Body0 Fl0)|split;[split;[|split]|]].
- exact(Yli YsX e e ev rec _(strlit "pc_add")args M Fr Gap eq_refl Here y0 b ls sh o0 u AtP Bk Enter Body0 Fl0).
- apply(YjP y0 u ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
exact(YIR y0 u(strlit "pc_add")args b ls sh ev o0 ltac:(vm_compute;reflexivity)My(proj1(proj1(proj1 Bk)))Enter Body0).
- destruct Ba as(hp&fp&sp& (Hp&Fp&Spp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(unfold kkeys;cbn;tauto);auto.
- unfold Yn in*;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hy(conj Sy Dy)). }
exact(YfP5 x z r Q YsX e hp0 st pad Cx Hx Hf Hlim Sx Dx As Ap Sp Pf RB T2 RPush RPc At Body Fl).
Qed.
Import QIo Qs6 QdU QHv.
Lemma Yg6C {F}(start e y:state 64 F)ev rec o:panSem.code start=Yi ->reached QG.entry_call start YsX e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->YaE e ev rec ->Yad e ev ->YZ e ->Y7Y e ->evaluate(YsX,e)=(o,y) ->YaX o ->Ykx e y ev rec.
Proof.
intros Cs Root M Fr Gap Rlo Se Buf Arena((Ste&Pde&As&Ap&Sp&Pf) &Fl)Run Flow.
pose proof Arena as(hp0&fp0&sp0& (Ptr&_&_) & (_&High&_)).
assert(Hlim:w2n hp0<=w2n Yy)by(change(w2n Yy)with scratchStart;exact High).
pose proof(Fl hp0 Ptr)as Hf.
refine(proj2(Yg6B start e y ev rec hp0 YcZ YcY(fun _=>True)o Cs Root M Fr Gap Rlo _ _ _ _ Ptr Hf Hlim Ste Pde As Ap Sp Pf Logic.I Se Buf Arena Run Flow)).
all:repeat intro;exact Logic.I.
Qed.
  Theorem Yg6D input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 32)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->YaE s ev rec ->Yad s ev ->YZ s ->Y7Y s ->evaluate(Yz,s)=(None,t) ->YdX s t ev rec/\Yad t ev.
Proof.
intros D start Root Fetch M Fr Gap Rlo Sx Buf Arena Rdy Call.
split;[exact(YfX0 input ctxt s0 k s t ev rec D Root Fetch M Fr Gap Rlo Sx Buf Arena Rdy Call)|].
set(en:=Ya2 s(n2w 32)).
pose proof(Yjn _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
refine(proj2(Ydct s t ev rec _ Fetch M Fr Gap(conj(proj1 Sx)Buf)_ Call)).
intros z r Run Good;change(evaluate(dispatcher,en)=(r,z))in Run;destruct YfWw as(cost&R);pose proof YfWv as Fn.
pose proof(YH3 _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yx4 _ _ Fn)as Lookup.
destruct(Yl2 _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(strlit "op_keccak")[]YsX FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfLA en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start YsX(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YAT en z _ _ _(fun x=>YjK x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>Yt5 x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;assert(Fo:YaX o)by(destruct o;exact Flow||contradiction).
destruct(Yg6C start(set_locals FEMPTY(dec_clock en))y ev rec o Cs Inside M Fr Gap Rlo Sx Buf Arena Rdy Body Fo)as((Ly&_) &By&_).
exact(conj(proj1 Ly)By).
Qed.
End QbRI.
Module BBCopy.
Import QZ.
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
Import Qg4 QkR Qb7 QbP Qaw QdP QaH Qa3 FrameIterationWork.
Import Qwd Qfy QaP Qbp QMW Qj5 QNY Qkj QSx QuV Qct Qcc Qar Qrm Qrr Qcj Qzg Qij Qib Qes Qbr QS8 QbW QaO QRZ Qao Qay Qsh QfP Qym Qaj Qd8 QaA QNl QAP Qdx Qbo Qbf Qdb Q3g QaI QbK Qgz QbP0 QU.
Import Qng Qhw Qnk QaK Qaa QaV QbQ QaG SiteTracker QbF QY QOd Qx4 Qc8.
Import Qwz QVF QQi Qf5 Qag Qcu QcI Qca Qk1 QiB Qak Q3h QyB QdX QUA QZ QT Qea Qap Qam QlX Qai QdI Qna Qdm Qaf QJ Qab Qck QvI QN QG Qip Q0H QiH Q90 QbN9 Q1e Q6p Qb0 QsQ Qdg Qch Qil QiK Qln QcX Q1W Qig QQ Qah Qac Qaq QuR Qj9 QiX QmD QjF QcS.
Import Base.
Import SourceSemantics.
Import QTX QT QDz QU Qan Qah Q6h Q9Z QmG QaE QQ QbF Qba Qf2 Qac Qai QdF Q2T Qaf Qaq QJ QbK QY QN Qc5 QG Qaz Qbz Qak Q1B Qnz QbN5 QZ Qap Qbr QaG QdI QyB QjF QcO QcK QcS Qy5 Qc7 Qaj.
Import Parameters.
Import extra.
Import QT1 Q44 Qbk Qdm QcX QuR Q17 Q3W Q0u QSm QR4 QcK QcI QyN Qv7 QHK QPj Qa7 Qaw.
Import Qls Qdj Q0H QnX QdF QbES QbBM QbBJ QBR Qea QiH QzX Qf2 Qq3 Qeh Qav Qip QbBL Qai Qcy Qck QvI QcS Qb0 Qab QbF.
Import Qil SiteTracker.
Import Q6Y Q3h Q0S QAP QiK Qaa QjF QaG QQ Qk1 QdX QbQ Qc0 QaK QaU Qao Qdx QbK Qaj QdI QZZ QG QJ Qaf QN QT Qaq QY QaV Qbo Qf5 QVF QlX Qap Qag Qcu Qam QiX QZ Q8R QmV QbR5 QQi.
Import list.
Import Q8K Qf5 Qf9 QDd QzE QZE Q8x QbBr QbBs QbBu QbBz QbC5 QBR QzX Qta Qk2 Qca Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 QlX Qna Qng Qn2 QnN QjF Qls Qip QiK QRZ Qk0 Q6Y QdU Qg4 QnQ.
Import Qgk QtA Qck Qkd QLp QaB QaA.
Import Qt4 QkJ QaC QNa QNh QsM QdJ QdE QMZ QAA Qw4 QaJ QmL QIo Qs6 QVB QJA Q3B Q3I QZe.
Import Q2A QbF Qfy QbEj QVn QGp.
Import QT QN QU Qcf Qa4 QbI Qbc Qez QlJ QaQ Qap QaG Qmn QaH FrameIterationWork QJ Qab.
Import QnO QaD Qdw Qby QQ Qag ProtectedGlobal QcI Qae Qad QY.
Import Qdu Qh6 Qam Qfh Qmy Qnw QnV QdT QZ Qaa Qka Qfx Qgu Qak QbK Qaq Qbk Qba QaV Qac Qir QfR Qfa Qnh QgH QbQ QaF Qpu Qay Qao Qbo Qaj Qm7 Qob Qes QlK QFX QL0 Qr0 QDb QvL QAs QBa QaK QdX Qcu Qsh Qct QEJ Qch Qbr QuV QMM Qcm QbS Qa7 QRt QEx Qwd Qhh Qvj Qb1 QwK Qa2 Qbu QfP Qea QOe QPT Qgp Qj5 QeY Qcj Qbp QG Qaf Qaw QaP Qah Qb7 Qar QMT QST QuB Q5p QDP Qkz QMW Qa3 Qb0 QkN QuR QWR Qcc QbJ QeG Qxo Q87 QxL QBl Qgm QWw QcO Qge Qiu Qb6 Qcy QxN QbEa QjK Qo2 QKN Qih QyA Q4q QlE QbP QbEb QbEc QbEd QUJ QbEe QbEh QMC QuZ Qx8 QmM Q2q QRJ QbD QqR QaI QbQZ QmE Qus Q3U QY0 QAa Qoh QtE QbQo Q4J Qdp QbR6 QcX Qai Qlz QZj QFC.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qt8 QsO QDK Qwd Qcy Qfy QBl Qls Qdm Q3W QbQe QbQf Qb0 QbQg QtG Qj5 QkN QbQd QfC Qgr Qgt QmN Qgy Qot QdG Qb8 Qb6 QbR7 Qdj Qmr Qr2.
Import Q17 Qgk Q1e Q2A Q0u QcK QcX QG QQ QT QN QJ Qaa Qaw Qah QU QZ QY Qab QdI QsQ Qig QPj QHK Qzx QyN Qyy Q1q QbFA QO4 QFM QOW Qaq QUu Qnq Qlz QY0 QuR QGp Qai Qdg QcI Qaf Qv7 QR4 QSm Qag Qcu QZj QFC.
Import QaG Qaj Q8y QmE Qf4 Qam FrameIterationWork QbS QeG QaF Qcm QmM Qgp Qb1 QaH Qao Qay Qap Qea Qar Qbc.
Import Ql8 QDh Qdp.
Import Relations.
Import Qtc QTM Qbp QDh Qai Qcy QaI Qcj QqR Qa3 FrameIterationWork QU QaG Qaa Qbv Qiu QeG Qa2 QY Qac Q3U QZ QaP Qb7 QbP Ql8 Qx0 QzO QaH.
Import QtE QKN QDP Qb0 Qfy QDK QCG QuB QbJ.
Import panSem.
Import QRh Qbv QuB QCG Qbu Qar Qrr QcS Qes QuV Qap Qaa QZ Qa2 QaK Qab QOe Qct.
Import lemmas.
Import QT QN QU QjN Qvf QQ QOc QKW QaZ QaY QkL Qva QdH.
Import asm.
Import QQg Qp8 Qew QB6 Ql6 Qmk QoA Qbq QoT Qbn Qpk Qk7 Qbx Qao Qay Qa8 Qa1 Qax QeL Qam QaK QaO Qa7 QmZ Que.
Import Qjf QZ Qaa QkU Qar Qiw QkO QaN Qf0.
Import alignment.
Import QtL Qcu QF7 QjO Quj QcI Qwl Qcs.
Import QPW QTa Qes Qj6 QeU QaG Qdu.
Import QL9 QYZ QFX Q9r QYp QsM Qgl Qiu FrameIterationWork Qcm.
Import QzB Qdz Qfx QcL Qgu Qfa Qbo QaC Qbg QrX QGV QSh QUR QCd QAJ QvD Q9U Qtb QUj QbI Qmt Q7x QbAP QSt QbAN QV7 QSY QDD QUf QbAO QCR QCo QvE QdU QW8 QoL QVK QbAU Qka Q6o.
Import QL2 Qs6 Qai Qao Qay QT QN Qrf Qhi Qam QaY QU QQ QZ Qjf Qc9 Qap Qa2 QBt QGE Qpy Qly QaO QaK Qa7 QaZ QaN QpT QsU Qm9 Qa1 QaA QeL QC7 Qlk Qtj QcA Qdb QGQ QmC Qbr Qa5 Qbb Qax Qer QcZ QfX Qlt Qak Qt9 Qvh QHM QIx Qaf Qac QY Qar Qbv Qco Qjj Qah Qaa Qg5 QjY QbQ Qos QG QbP QJ QHb Qqz Quk QJY QI6 QHc Qae Qch.
Import Qa4 Qc8 Qqk Qlr Qct Qbh Qbk QBp QHG QI3 QdJ QjU Qb2 Qj1 QIZ Qag ProtectedGlobal Qat Qa9 QgR QcU.
Import QLn QdE QF1 QL4 Qhw QMx Qd8 Qoa QMr QmL QBw Qab Qaj QMs QjM Qft QGo Qq8 QlI QaM Qbl QjX QKr Qcf Qqq QJp Qaq QbK QCO QGG QLg QIP QRd Qi9 Q4R.
Import QSK QDP QbD QcE QY0 Qbp QmM QkN QKN Qhh.
Import finite_map alist.
Import QN QT QJ Qaf QU QAh QaN QbH Qtb Qex QPR Qci QPP QG QuI QBE QQh Qow Qaq Quj QlD QbX QQc QaC QZ QeM Qap QxP Qak QCu Qhw Qaj QbP QQ QIs QSl QbQ Qcs QtL Qc8 QbI QcI Qwl QGD Qgf Qkz QVW QjO QF7.
Import QdP Qbs QY Qa3 FrameIterationWork Qvm.
Import QpC Qac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmN QG Qar Q2Q Qog Ql9 Qh2 Qsx Qq4 Qhj QbY QHB QBe Q3V QrR QrI Qem Qeo QrD Qhn Qh3 Q5g QO3 QPr Qni Qfk Q6j QjE Q5f Q6e QSF QVi Qak Qbx QVD Q7i QYa Qm3.
Import Qa3 FrameIterationWork Qww QAw QZ Qa8 QaP Qf0.
Import QB9 Qiu Qa2 QgE QgB Qx0 QRX QbJ QbT Qn0 Qro Qlw QHa QpC Q54 Qb0 Qgp QZj Qmw.
Import Qaq Qaf Qce QmR Qwg QaF0 Ql1 Qdg QwL ProtectedGlobal Qsb QcS QnH QBW Qk0 Qav.
Import QbI QY QaI QZz Qlc QiZ Qeh Q8n Qad Qax QN QU Qet Qrw Qa1 QkU Qbt Qc6 Qbq QQ QfG QT Qfs QaC QoM Qf6 Qms Qqu Qk6 QJ QqM Qjb Qrh QoO Qnm Qns QcV Qao Qbn QjB QaA Qer QeM Qiv QqD.
Import alist.
Import panProps.
Import QmU Qsc QqL QgX QcQ QqX Qud Qt6 QfV Qms Qdo Qdd Qoe Qaj Qjl.
Import QgM Qto Qtk Qrx Qrp Qur QuA Qvn QuC QuL Qt7 QuG Qmh Qu8.
Import Qtv ProtectedGlobal Qo6 QgS Qa4.
Import QuD Qtf Ql0 Qp0 Qsw Qui QsV QaM Qpo QsH Qv4 Qtr QvY Qws Qwt QwA Qvp Qsr Qbs Qan QmQ QcB Qmo QqN QcW Qah Qaw QbH QnP Qn5 Qlc Qaq Qci Qce QhB Qwg QmR QuI QCF Quj Qk8 Qbt QwL Qag QwG QAR QBW QnH QaI Qf7 Qa3 QCl QBG QbG QCy QDk QDy QkO QbX QeM Qxr QtK QaN Qc8 Qma QmZ Qy8 QeL Qlg QCI QfR QvM.
Import MessageFields QkU.
Import QRG Qny QIY QAd.
Import QZT Qaf Qav QbW QG2 QaW QHj QG Qd5 Qb8 Qbd QPJ Qdg QaH QYM Qdk QvV QT Qax QU Qaa QaA Qap QaC QN QQ QdS QaK QaO Qao Qay Qhm Qa1 QaL QZ Qon Qfh Qyt Qyv Qum Qc9 Qg0 Qbc Qd1 QkZ QbM Qqa QaeS Q1X QiZ Qqe QcL QcO Qab QbS QrF QaZ.
Import FrameIterationWork QpC.
Import QJ QY QbC Qbg QAF Qai QaU Qar Qmw Q4O Qcc Qcj QkJ QJA QkN QVL QVr QOs QMI QAx QlP QWY QRJ QbD Qku QHV QHv QTM Qee Qbv Qco QR7 Qvr Qmx QvE QOf QbR8 QuZ QMC QFC QY0 QGp QDh QZj.
Import QbR9 Qt4 QlE Qct Q9V Q9W Qad Qae Qgu QQ7 Qx8 Q97 QVB Qam QZL Qvx Qb4h Qb4i Qf4 QaR Qb4 Qey Qzh Qby QtD QaF QmM QFI Qw4 QbDR QV0 QdM Qvj Qhh Qgp QfB Qs7 Qbu QBh QeY Qb1 Qmi Qr0 QNU QNX QNm QPF QvF Qex Qbe QPk Qa7 QpL QaY QfQ Q1t Q20 Q28 QadE QUv QDb.
Import BBPc QDv QDb Qw4 QmM.
Import QVn QFC Qcc Qcj.
Import Qoy QbRA Qx8.
Import BBJump QbRB QFI.
Import BBSwap QbRC.
Import QoE QbRD QDh Qf4 QoH QbRE.
Import QoI BBPc.
Import Qoc QbRF QfW.
Import Qnp QbRG QbRH QbRI QYS Qku QGp QHV Qco QXc.
Open Scope N_scope.
Local Opaque evaluate.
  Definition YzO(mem:YFK)(ev:word 64):bool:= (w2n(load_table mem ev 32)mod 32=?0) && (w2n(load_table mem ev 64)<=?200000000).
Definition YeD {F}(s:state 64 F):=forall ev,YF s ev ->YzO(memory s)ev=true.
Lemma Ywc {F}(s:state 64 F)ev:Yad s ev ->YZ s ->YzO(memory s)ev=true ->Yl s ev 32=Word(load_table(memory s)ev 32) /\Yl s ev 64=Word(load_table(memory s)ev 64) /\ w2n(load_table(memory s)ev 64)<=200000000/\w2n(load_table(memory s)ev 32)mod 32=0/\w2n(load_table(memory s)ev 32)<=scratchEnd.
Proof.
intros Buf(hp&fp' &sp& (Hp&Fp' &Sp) & (_&_&_&FS&SE&_))C.
unfold Yad in Buf;cbv zeta in Buf;destruct Buf as(fp&Fp&Lo&Len&Fit).
unfold YzO in C;apply andb_true_iff in C as(A&G);apply N.eqb_eq in A;apply N.leb_le in G.
rewrite Fp in Fp';injection Fp' as<-.
split;[apply Ybx|split;[apply Ybx|split;[exact G|split;[exact A|lia]]]].
Qed.
  Definition Yg6E {F}(start:state 64 F)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in Ysv(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\YeD(dec_clock x)) ->~(w2n op=32/\Y7Y(dec_clock x)) ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->YZ(dec_clock x) ->Yb4 start y.
Definition Yg6F {F}(start:state 64 F)lower:=Yg5r start lower/\Yg6E start lower.
Theorem Yg6G input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yg6F start lower ->Yg60 start lower.
Proof.
intros D start U P(Clean&Disp);split;[exact Clean|].
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Pc Site Body Ey Fetch P2 Arena.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Rlo:forall ev rec,YaE a ev rec ->scratchStart<=w2n rec).
{ intros ev rec L;pose proof L as((V&Cu&_) &_& (e&c&E&C&_&Low&_)).
pose proof(eq_trans(eq_sym E)V)as Q;injection Q as ->.
pose proof(eq_trans(eq_sym C)Cu)as Q;injection Q as ->;exact Low. }
assert(Lift:(forall ev rec,YaE a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->YdX a u ev rec/\Yad u ev) ->Yb4 start y)by exact(Yg5y start x y u pc Bx Run Ey P2).
assert(Prep:forall wide,(YeD(dec_clock x)) ->eval a Yar=Some(ValWord(n2w(YfN5 wide)))->YfU5 wide(dec_clock x)).
{ intros wide Ready Fs;split;[exists pc;split;[exact Pc|exact Fs]|].
intros ev Act;pose proof Bx as(ev0&rec0&_&_&_&L0&_&_&_&_&Buf0&_).
pose proof(eq_trans(eq_sym Act)(proj1(proj1 L0)))as Q;injection Q as ->.
pose proof(Ready ev0 Act)as C;unfold YzO in C;apply andb_true_iff in C as(A&G);apply N.eqb_eq in A;apply N.leb_le in G.
split;[exact Buf0|apply Ye2n;[exists(load_table(memory(dec_clock x))ev0 32);split;[apply Ybx|exact A]|exact G]]. }
destruct AS as(((AML&Pb) &Pw) &Sh).
destruct(classic(List.In(w2n op)[55;57;62;94;82;83] /\YeD(dec_clock x)))as[(Mem&Ready)|NCp].
- unfold w2w in Fetch.
destruct Mem as[E|[E|[E|[E|[E|[E|[]]]]]]];rewrite<-E in Fetch.
+apply Lift;intros ev rec L Buf Fr Gap;destruct(Ywc a ev Buf Arena(Ready ev(proj1(proj1 L))))as(Lc&Gc&Gc2&Alc&Rfc).
exact(Yg67 input ctxt s0 k a u true ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+apply Lift;intros ev rec L Buf Fr Gap;destruct(Ywc a ev Buf Arena(Ready ev(proj1(proj1 L))))as(Lc&Gc&Gc2&Alc&Rfc).
exact(Yg67 input ctxt s0 k a u false ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+apply Lift;intros ev rec L Buf Fr Gap;destruct(Ywc a ev Buf Arena(Ready ev(proj1(proj1 L))))as(Lc&Gc&Gc2&Alc&Rfc).
exact(Yg64 input ctxt s0 k a u ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+apply Lift;intros ev rec L Buf Fr Gap;destruct(Ywc a ev Buf Arena(Ready ev(proj1(proj1 L))))as(Lc&Gc&Gc2&Alc&Rfc).
exact(Yg6A input ctxt s0 k a u ev rec _ _ D Site Fetch Ma Fr Gap(Rlo ev rec L)L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+exfalso;destruct Pw as[Cl|NPw];[exact(NC Cl)|exact(NPw(Prep true Ready Fetch))].
+exfalso;destruct Pb as[Cl|NPb];[exact(NC Cl)|exact(NPb(Prep false Ready Fetch))].
- destruct(classic(w2n op=32/\Y7Y(dec_clock x)))as[(E&Rd)|NK].
+unfold w2w in Fetch;rewrite E in Fetch.
apply Lift;intros ev rec L Buf Fr Gap.
exact(Yg6D input ctxt s0 k a u ev rec D Site Fetch Ma Fr Gap(Rlo ev rec L)L Buf Arena Rd Body).
+exact(Disp head x y j At Past On Run Next Cut Bx W pc u op(conj(conj(conj AML Pb)Pw)Sh)NC N1 N2 NCp NK Pc Site Body Ey Fetch P2 Arena).
Qed.
  End BBCopy.
Module QbRJ.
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
Import QN Qap Qb2 QoL QbD Qct.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QaJ Qb9E QjU QZ QEo QnJ Qbv QcF Qae QaD Qat Qajt.
Lemma YRL {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:YfD bs pl rows n bo arr tx log builder msg fence first s ->YMT s bs tx msg.
Proof.
intros(((_&Cache&Idx) &_) & (child&rec&a&b&_&_&_&_& (hp&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&_&_&W&Group&_) & (bound&R) &L) &_).
destruct(YWl s hp bound child msg old fresh warm a b _ W Group R L)as(-> &Ta&Tb).
inversion W as[|rw q tl rest Bind Rest];subst;inversion Rest as[|rw1 q1 tl1 rest1 BindB Last];subst.
split;[exact Cache|split;[exact Idx|split;intros h P;unfold Yn in H,P;rewrite H in P;injection P as<-]].
- exists a;exact(conj(proj2(proj1 Bind))Ta).
- exists b;exact(conj(proj2(proj1 BindB))Tb).
Qed.
Lemma Yg6H {F}(s:state 64 F)child rec bs pl rows n bo arr tx log builder msg fence first:Yak s bs pl rows n bo arr tx log builder msg fence first ->YbF s msg ->YMT s bs tx msg ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ya9 s child rec ->Yad s child ->Ybi s child msg ->YfD bs pl rows n bo arr tx log builder msg fence first s.
Proof.
intros Tables Order(Cache&Idx&Aa&Ak)Fr Low Gap St Buf Links.
pose proof Tables as(hp&old&fresh&warm&H&_&Limit&Bt&Tf&Fm&_&_&_&_&_&_&W&Group&_).
pose proof Order as(OL&OR).
split;[split;[exact(conj Tables(conj Cache Idx))|unfold ordered_message_handles;split;lia]|].
split;[|exists child,rec;exact(conj Fr(conj Gap(conj St Buf)))].
unfold message_access_rows in W;inversion W as[|rw a tail siblings Bind Rest];subst.
inversion Rest as[|rq b nil items BindB Last];subst;inversion Last;subst.
destruct Bind as((_&WordA) &Wa&_);change(Yl s msg 152=Word(Yo a))in WordA.
destruct BindB as((_&WordB) &Wb&_);change(Yl s msg 160=Word(Yo b))in WordB.
assert(InA:List.In a((old++fresh)++[a;b]))by(apply in_or_app;right;now left).
assert(InB:List.In b((old++fresh)++[a;b]))by(apply in_or_app;right;right;now left).
pose proof(proj1(proj1 Group a InA))as RA;pose proof(proj1(proj1 Group b InB))as RB.
destruct(Aa hp H)as(a' &Sa&Ta);destruct(Ak hp H)as(b' &Sb&Tb).
assert(a'=a)by(apply(Yba s hp hp a' a(proj1 Ta)RA);congruence).
assert(b'=b)by(apply(Yba s hp hp b' b(proj1 Tb)RB);congruence).
subst a' b'.
assert(A:load_table(memory s)msg 152=Yo a)by(change(theWord(Yl s msg 152)=Yo a);now rewrite WordA).
assert(B:load_table(memory s)msg 160=Yo b)by(change(theWord(Yl s msg 160)=Yo b);now rewrite WordB).
rewrite A,B in OR.
assert(Floor:w2n hp<=w2n child)by(change(w2n hp<=scratchStart)in Limit;destruct Fr as(L&_);lia).
exists child,rec,a,b;split;[exact Fr|split;[exact Low|split;[exact Gap|split;[exact St|split;[exact Tables|split;[|exact Links]]]]]].
exists hp;split;[rewrite(proj1 Links);symmetry;exact A|split;[rewrite(proj2 Links);symmetry;exact B|]].
exact(conj Wa(conj Wb(conj Ta(conj Tb(conj(proj2 Group a b InA InB ltac:(intro E;rewrite E in OR;lia)) (conj(YdB9 s hp a child RA Floor)(YdB9 s hp b child RB Floor))))))).
Qed.
End QbRJ.
Module QbRK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaH QJ QY Qa3 FrameIterationWork Qao Qay QaP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qac FrameIterationWork.
Import Parameters.
Import SourceSemantics.
Import Q6B Qah Qcj Qbp Qbc QQ.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qa3.
Import QcE BBPc Qoy QoI Qf4 QDh QbRB QbRA QbRC QVn QbRD QMC Qaw Qai Qcc.
  Theorem Yg6I input ctxt s0 k lower head x y j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j -> (Ysv(dec_clock x)y j ->Yb4 start y) ->Yb4 start y.
Proof.
intros D start U P At Past On Run Next Cut Bx W Short.
apply(Yg5M input ctxt s0 k lower head x y j D U P At Past On Run Cut Bx W);[|exact Short].
intros pc u op a Pc Site Body Ey Fetch NAS NB La.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(Yg5Q(dec_clock x)y j pc op Pc Fetch NAS NB)as[E|[Jm|[Ar|[Mf|[Pb|[Pw|Sf]]]]]].
- unfold w2w in Fetch;destruct E as[Eq|Eq];rewrite Eq in Fetch.
+exact(Yg5Z false a u Ma Fetch Body La).
+exact(Yg5Z true a u Ma Fetch Body La).
- unfold w2w in Fetch;destruct Jm as[Eq|Eq];rewrite Eq in Fetch.
+exact(Yg5W false a u Ma Fetch Body La).
+exact(Yg5W true a u Ma Fetch Body La).
- destruct Ar as(pc' &b&Pc' &Fb&Member);rewrite Pc in Pc';injection Pc' as<-.
exact(Yg5h input ctxt s0 k a u b D Site Fb Member Ma Body La).
- destruct Mf as(pc' &Pc' &F81);rewrite Pc in Pc';injection Pc' as<-.
pose proof(QY.reached_trans _ _ _ _ _ _ At(Yck head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
pose proof(Yme start x Yce lower M(Yaa guestAst _ s0 D)U P eq_refl Visit ltac:(lia))as Arena.
exact(YfU2 a u Ma Arena F81 Body La).
- exact(Yg5p input ctxt s0 k lower false D U P head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Pb La).
- exact(Yg5p input ctxt s0 k lower true D U P head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Pw La).
- destruct Sf as(pc' &b&Pc' &Fb& (ev' &Act&Cell));rewrite Pc in Pc';injection Pc' as<-.
assert(Sa:Ys1 a b)by(exists ev';exact(conj Act Cell)).
exact(Yg5k a u b Ma Sa Fb Body La).
Qed.
Lemma Yg6J {F}(s t:state 64 F)j:Ysv s t j ->YfX9 s t j.
Proof.
intros(((([Clean|([Clean|(pc&b&Pc&Fetch&Bad&N86&N87)] &No)] &_) &_) &_) &_);try(now left).
right;exists pc,b;split;[exact Pc|split;[exact Fetch|]].
assert(Nin:~List.In(w2n b)YfTF).
{ intro I;apply No;exists pc,b;auto. }
unfold YfTF,YfX7 in*;cbn[List.In]in Nin|-*;intuition congruence.
Qed.
End QbRK.
Module QbRL.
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
Local Opaque Yi evaluate.
Import Qvo Qat Qae Qmj QzU Qb50 Qyg QPU QaJ.
  Lemma Yg6K(prior all:list table_instance):exists selected,forall r,List.In r selected<->List.In r all/\YgF prior(Yo r).
Proof.
induction all as[|a rest(xs&Spec)].
- exists[];cbn;tauto.
- destruct(classic(YgF prior(Yo a)))as[A|A].
+exists(a::xs);intro r;cbn;rewrite Spec;split;[intros[<-|H];tauto|tauto].
+exists xs;intro r;rewrite Spec;cbn;split;[tauto|intros([<-|H] &J);tauto].
Qed.
Definition packet_live {F}(x s:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:=exists prior,YsC s bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior/\ YUH lo prior/\ forall hp r,Yn s hp ->Ybl s hp r ->YgF prior(Yo r) ->Yau(YcF x parent)r.
Lemma YN6 {F}(x s:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:packet_live x s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->exists L,YbN s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L/\ forall r,List.In r L ->Yau(YcF x parent)r.
Proof.
intros(prior& (rn&all&N&Cap&Dir&T&Rt&O&Ext&Cv) &Floor&Apart).
destruct(Yg6K prior all)as(L&Spec).
exists L;split.
- exists prior;split;[|exact Floor].
exists rn;refine(conj N(conj Cap(conj Dir(conj T(conj Rt(conj O(conj _ _))))))).
+intros hp old fresh warm Lay;destruct(Ext hp old fresh warm Lay)as(Gr&Ne).
split.
*refine(YxY s hp _ _ _ _ Gr);intros r J;apply in_app_or in J;apply in_or_app.
destruct J as[J|J];[left;exact(proj1(proj1(Spec r)J))|now right].
*intros r q J;exact(Ne r q(proj1(proj1(Spec r)J))).
+intros p R;destruct(Cv p R)as(q&J&Eq);exists q;split;[apply Spec;now rewrite Eq|exact Eq].
- intros r J;apply Spec in J as(J&Reg).
destruct Rt as(hp&old&fresh&warm&Lay).
pose proof(proj1(Ext hp old fresh warm Lay))as Gr.
exact(Apart hp r(proj1 Lay)(proj1(proj1 Gr r(in_or_app _ _ _(or_introl J))))Reg).
Qed.
End QbRL.
Module QbRM.
Import QbOn.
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
Local Opaque Yi evaluate.
Import Qat Qae Qmj QzU Qb50 Qyg QaJ QbRL Qau.
Definition Yg6L {F}(s:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:=exists prior hp r b len c k,YsC s bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior/\ YUH lo prior/\Yn s hp/\Ybl s hp r/\ YgF prior(Yo r) /\Yfz8 s log address(Yo r) /\ YcF s parent b len/\ YV r c k/\w2n b<w2n c+k/\w2n c<w2n b+len.
Lemma Yg6M {F}(s:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:Yks s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->packet_live s s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo \/Yg6L s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros(prior&Live&Floor).
destruct(classic(Yg6L s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo))as[Bad|Safe];[now right|left].
destruct(YfzB s bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior Live)as(xs&Trim&Spec).
exists xs;split;[exact Trim|split].
{ intros p Hp;exact(Floor p(proj1(proj1(Spec p)Hp))). }
intros hp r Hp Ready Reg b len c k Packet Row.
unfold YU;destruct(N.lt_ge_cases(w2n b)(w2n c+k));[|right;lia].
destruct(N.lt_ge_cases(w2n c)(w2n b+len));[|left;lia].
apply Spec in Reg as(Reg0&Ref).
exfalso;apply Safe;exists prior,hp,r,b,len,c,k.
refine(conj Live(conj Floor(conj Hp(conj Ready(conj Reg0(conj Ref(conj Packet(conj Row _))))))));split;lia.
Qed.
End QbRM.
Module QbRN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qat Qae QT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QaE Qb55 QzU QaR Qb9S Qyg QbRL Qmj Qb51 QUD Qdz QQ QaD QN Qab.
Local Opaque evaluate Yi.
Lemma packet_journal {F}(x:state 64 F)parent bs pl rows n bo arr tx log address builder msg fence first lo b len:packet_live x x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->YcF x parent b len ->YGC x tx log b len.
Proof.
intros(prior&Rm&Fl&Clear)Old.
intros count i top q Name Lt Slot P R No d m S.
destruct Rm as(rn&inners&N&_& (_&outer&_&_&_&Id& (_& (_&SlotO) &_) &_) &Hist&_).
rewrite Name in N;injection N as<-.
destruct(Hist i Lt)as(t&key&val&Sl&_&_&Known);rewrite Slot in Sl;injection Sl as<-.
destruct Known as[(off&Io&_&Word)|[Eq|RegQ]].
- exfalso;apply No;exists off;split;[cbn in Io|-*;tauto|exact Word].
- exfalso;apply No;exists 32;split;[cbn;auto|congruence].
- exact(Clear top q P R RegQ b len d m Old S).
Qed.
Lemma Yg6N {F}(x ep en:state 64 F)parent bs pl rows n bo arr tx log address builder msg fence first lo:mapped x ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->YS bs pl rows n bo arr tx log builder fence first log YP ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->evaluate(epilogue_call,x)=(None,ep) ->Yj en=Yj ep ->YLa x en log -> (forall b len,YcF en parent b len ->YcF x parent b len/\ exists owns,Y7 x bs tx msg fence first owns/\owns b len) ->packet_live x x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->packet_live en en parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo.
Proof.
intros M Tx Ord Low Regs Before After Run Frame Pass Back(prior&Rm&Fl&Clear).
exists prior;split.
- apply(YLw ep en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame).
destruct(Y9Y x ep(proj1 M)Run)as[Fr|(e&w&sw&Fe&_&_&W&_&Fw)].
+exact(YLw x ep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Rm).
+apply(YLw w ep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fw).
destruct(YLw x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fe Rm)as(rn&L&N&Cap&D&T&R&O&E&Cv).
assert(Me:mapped e)by(split;[rewrite<-(proj1 M);exact(f_equal(@code 64 F)Fe)|rewrite<-(proj2 M);exact(f_equal(@memaddrs 64 F)Fe)]).
exact(Yes5 e w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L Me Tx Ord Low Cap N D T Regs Before After R O E Cv W).
- split;[exact Fl|].
intros hp r Hp Ready Reg b len c k Alloc Seg.
destruct(Back b len Alloc)as(Old&owns&Rt&O).
pose proof Rt as(h&os&fs&ws&Ph&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds b len O)as(Lo&Size&Fit).
assert(Sep:YGC x tx log b len).
{ apply(packet_journal x parent bs pl rows n bo arr tx log address builder msg fence first lo b len);[|exact Old].
exists prior;auto. }
pose proof(Yf2b x bs pl rows n bo arr tx log address builder msg fence first prior owns b len(YgF prior)Rm Rt O Sep(fun _ T=>T) (fun top q P R Q d m S=>Clear top q P R Q b len d m Old S))as G.
assert(FitAll:forall u,Yn x u ->w2n b+len<=w2n u).
{ intros u Hu;unfold Yn in Ph,Hu;rewrite Ph in Hu;injection Hu as<-;exact Fit. }
exact(Yf2d en log b len _ hp r(proj1(Pass b len _ Lo Size FitAll G))Hp Ready Reg c k Seg).
Qed.
End QbRN.
Module QbRO.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QeS QT QU QZ QP2 QtL QbMa Qye QcS QQ Qbr Qaq SiteTracker Q4r Qap QN Qc9 Qe0 Qjy QzB Qac QsI.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation body_finish:=(Yh guestFn_finish_child).
Lemma Yg6O {F}(en caller:state 64 F)popped off size:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord popped) ->Yl en popped 72=panSem.Word off ->Yl en popped 80=panSem.Word size ->lreach body_finish en YtP caller ->Ya caller(strlit "out_start")off/\Ya caller(strlit "out_size")size.
Proof.
intros Current Off Size At;cbn[Yh guestFn_finish_child body]in At.
Ltac next_output_binding At v Read:=let Path:=fresh "Path" in destruct(lreach_dec _ _ _ _ _ _ _ At)as[(Path&_)|(v&Read&Path)]; [discriminate Path|clear At;rename Path into At].
next_output_binding At rec ReadRec.
change(FLOOKUP(globals en)(strlit "cur_cont")=Some rec)in ReadRec;rewrite Current in ReadRec;injection ReadRec as<-.
do 7(let v:=fresh "field" in let H:=fresh "read" in next_output_binding At v H;clear H).
next_output_binding At offset ReadOffset.
lazymatch type of ReadOffset with eval ?st _=Some _=>assert(R:Ya st(strlit "rec")popped)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);pose proof(YGJ st popped 72 off offset R Off ReadOffset)as ->;clear R end.
next_output_binding At count ReadSize.
lazymatch type of ReadSize with eval ?st _=Some _=>assert(R:Ya st(strlit "rec")popped)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);pose proof(YGJ st popped 80 size count R Size ReadSize)as ->;clear R end.
lazymatch type of At with lreach ?tail ?st _ _=>split;unfold Ya; [rewrite(YjI(strlit "out_start")tail st _ _ eq_refl At) |rewrite(YjI(strlit "out_size")tail st _ _ eq_refl At)];cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity end.
Qed.
Theorem Yg6P {F}(en caller:state 64 F)popped off size parent rec:mapped caller ->YH parent ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord popped) ->Yl en popped 72=panSem.Word off ->Yl en popped 80=panSem.Word size ->lreach body_finish en YtP caller -> (size=n2w 0 \/(Y4j parent rec caller/\YeK(w2n rec)(globals caller) /\ forall len,Yl caller parent 32=panSem.Word len ->w2n off+w2n size<=w2n len)) ->output_window caller rec.
Proof.
intros M Parent Current Off Size At Fit.
destruct(Yg6O en caller popped off size Current Off Size At)as(O&Z).
exists size;split;[exact Z|];destruct Fit as[Zero|(Comp&Order&Req)];[now left|right].
destruct Comp as((mem&len&cap&fp&Mem&Len&Cap&Fp&Upper&Used&_) &_&Ev&_).
destruct Order as(fp' &sp&Fp' &_&Ceiling&Floor);rewrite Fp in Fp';injection Fp' as<-.
specialize(Req len Len);exists mem,off;split;[|split;[exact O|]].
- exact(Yfl caller parent 24 mem Ev(Ycr caller parent 24 M Parent ltac:(lia)eq_refl)Mem).
- pose proof(w2n_lt fp)as Word;rewrite wadd by lia;lia.
Qed.
Theorem Yg6Q {F}(en caller:state 64 F)q f args popped off size rec:mapped en ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord popped) ->Yl en popped 72=panSem.Word off ->Yl en popped 80=panSem.Word size -> (forall s,lreach body_finish en YtP s ->size=n2w 0 \/exists parent,YH parent/\Y4j parent rec s/\YeK(w2n rec)(globals s) /\ forall len,Yl s parent 32=panSem.Word len ->w2n off+w2n size<=w2n len) ->lreach body_finish en q caller ->YJ q f args ->bulk_f f=true ->YfVQ caller f args rec.
Proof.
intros M Current Off Size Windows At Here Bulk;destruct(YfVR f Bulk)as[->| ->].
{ exfalso;pose proof(Ygi _ _ _ _ _ _ At Here)as I;vm_compute in I;exact I. }
destruct(YfsV _ _ _ _ At Here)as(s&Scope&Copy).
apply(YfsO s caller q _ args rec(Ydb _ _ _ _(proj1 M)Scope));try assumption.
destruct(Windows s Scope)as[Zero|(parent&Record&Rest)].
- destruct(Yg6O en s popped off size Current Off Size Scope)as(_&Z).
exists size;split;[exact Z|now left].
- exact(Yg6P en s popped off size parent rec(path_mapped _ _ _ _ M(Y8 _ _ _ _ Scope))Record Current Off Size Scope(or_intror Rest)).
Qed.
End QbRO.
Module QXe.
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
Import QP2 QR9 QtL QzB Que QaG Qaa Qap Qbr QZ SiteTracker QbRO QJ QQ QT QN Qaq Qac Qbv Qco Qc9 QvD QAJ Qag ProtectedGlobal Qcu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yg6R {F}(en u:state 64 F)q args rec parent:mapped en ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->memory en rec=panSem.Word parent ->YH parent ->let base:=load_table(memory en)parent 24 in let off:=load_table(memory en)rec 72 in let size:=load_table(memory en)rec 80 in(0<w2n size ->scratchStart<=w2n base/\ w2n base+w2n off<dimword 64) -> (forall ds arm s len,lreach(Yh guestFn_finish_child)en YeJ ds ->memory ds=memory en ->YF ds parent -> (arm=YjW \/arm=YlG) ->evaluate(arm,ds)=(None,s) ->lreach(Yh guestFn_finish_child)en YtP s ->eval s(YlN 128)=Some(ValWord len) ->0<w2n len ->0<w2n size ->Yl s parent 24=Yl ds parent 24) ->lreach(Yh guestFn_finish_child)en q u ->YJ q(strlit "memcpy")args ->Yeu2 u args.
Proof.
intros M Cur Parent Fr base off size Fits Keep Site Here d src n Av.
destruct(YfsT en u q args Site Here)as(ds&arm&s&Dispatch&Mem&Active&Which&Run&Scope&Copy).
assert(Word:Yl en rec 0=panSem.Word parent)by(unfold Yl;rewrite(proj1 WORD_ADD_0);exact Parent).
pose proof(Active rec parent Cur Word)as Ev.
destruct(Yg6O en s rec off size Cur(Ybx _ _ _) (Ybx _ _ _)Scope)as(Off&Size).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Scope))as Ms.
destruct(YfsN s u q args size(proj1 Ms)Size Copy Here d src n Av)as(len&Len&Min&Pos&Dst).
assert(Sz:0<w2n size)by lia;assert(Ln:0<w2n len)by lia.
pose proof(Keep ds arm s len Dispatch Mem Ev Which Run Scope Len Ln Sz)as Same.
assert(Es:YF s parent).
{ assert(K:keeps_key(strlit "ev")YnL arm=true)by(destruct Which as[->| ->];vm_compute;reflexivity).
unfold YF;rewrite(Yao _ _(proj1 active_writer_table)(arm,ds) (Ydb _ _ _ _(proj1 M)Dispatch)K None s Run);exact Ev. }
assert(Cell:Yl s parent 24=panSem.Word base).
{ rewrite Same;unfold Yl;rewrite Mem;apply(Ybx en parent 24). }
pose proof(Yfl s parent 24 base Es(Ycr s parent 24 Ms Fr ltac:(lia)eq_refl)Cell)as Base.
rewrite(Dst base off Base Off);destruct(Fits Sz)as(Low&Fit).
rewrite<-(n2w_w2n off)at 1;rewrite(Yq base(w2n off)Fit);lia.
Qed.
Import QaQ QKP QbD.
Lemma Yg6S {F}(en:state 64 F)parent rec:holds(suspended_output parent rec)(memory en) ->Yad en parent ->0<w2n(load_table(memory en)rec 80) ->scratchStart<=w2n(load_table(memory en)parent 24) /\ w2n(load_table(memory en)parent 24)+w2n(load_table(memory en)rec 72)<dimword 64.
Proof.
intros(_&_&Requested)(fp&Fp&Low&Len&Limit)Pos;split;[exact Low|].
destruct Requested as[Z|Fit];[rewrite Z in Pos;change(0<0)in Pos;lia|pose proof(w2n_lt fp);lia].
Qed.
End QXe.
Module QbRP.
Import QhD.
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
Import QP2 SiteTracker QFr QtL QZ QN QT QU.
Open Scope N_scope.
Import QUo.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qc8 QPW Qab QjI.
Lemma Yg6T {F}(e ds:state 64 F)rec parent previous kind msg:FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yju e rec parent previous kind msg ->kind<>n2w 2 ->lreach(Yh guestFn_finish_child)e YeJ ds ->Yj ds=Yj(YfY e parent previous).
Proof.
intros Cur(Par&Prev&Tag&_)Other R.
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
s1 P R Create. s1 P R SetEv. s1 P R SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(_& ->)|[Rl|(wz&_&_&Rr)]]; [|exfalso;refine(Yfsh _ _ _ _ _ Rl);vm_compute;reflexivity|exfalso;refine(Yfsh _ _ _ _ _ Rr);vm_compute;reflexivity].
change(FLOOKUP(globals e)(strlit "cur_cont")=Some v)in Ev;rewrite Cur in Ev;injection Ev as<-.
lazymatch type of Ev2 with eval ?sn _=Some ?a=>assert(T:a=ValWord kind)by(apply(YGJ sn rec 16 kind a);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Tag|exact Ev2])end.
assert(P0:Yl e rec 0=panSem.Word parent)by(unfold Yl;rewrite(proj1 WORD_ADD_0);exact Par).
lazymatch type of Ev1 with eval ?sn _=Some ?a=>assert(Tp:a=ValWord parent)by(apply(YGJ sn rec 0 parent a);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact P0|exact Ev1])end.
subst v1 v2.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>set(entry:=sn)in*;assert(W:Ya entry(strlit "kind")kind/\Ya entry(strlit "parent")parent/\Ya entry(strlit "rec")rec)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity);destruct W as(K&Pp&Re);assert(NK:~Ya entry(strlit "kind")(n2w 2))by(unfold Ya in K|-*;rewrite K;intro Eq;apply Other;now injection Eq);pose proof(YdDa entry mid NK Create)as Eq;subst mid end.
rewrite evaluate_eqn in SetEv;cbn[evaluate_body eval]in SetEv;rewrite Pp in SetEv;destruct(is_valid_value _ _ _ _)in SetEv;[injection SetEv as<-|discriminate].
rewrite evaluate_eqn in SetRec;cbn[evaluate_body]in SetRec.
lazymatch type of SetRec with context[eval ?st ?expr]=>destruct(eval st expr)as[val|]eqn:Read in SetRec end;[|discriminate].
pose proof(YGJ _ rec 8 previous val Re Prev Read)as ->.
destruct(is_valid_value _ _ _ _)in SetRec;[injection SetRec as<-|discriminate].
reflexivity.
Qed.
End QbRP.
Module QbRQ.
Import QhD.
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
Import QP2 SiteTracker QFr QtL QjO QZ QN QT Qtb QU.
Open Scope N_scope.
Import QUo.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yg6U {F}(e ds:state 64 F)rec kind:FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 16=panSem.Word kind ->lreach(Yh guestFn_finish_child)e YeJ ds ->FLOOKUP(locals ds)(strlit "kind")=Some(ValWord kind).
Proof.
intros Cur Tag R.
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
s1 P R Create. s1 P R SetEv. s1 P R SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(_& ->)|[Rl|(wz&_&_&Rr)]]; [|exfalso;refine(Yfsh _ _ _ _ _ Rl);vm_compute;reflexivity|exfalso;refine(Yfsh _ _ _ _ _ Rr);vm_compute;reflexivity].
destruct(Y3n _ _ _ _ SetRec)as(_&Lrec);destruct(Y3n _ _ _ _ SetEv)as(_&Lev).
rewrite Lrec,Lev,(Yl4(strlit "kind")YcH eq_refl _ _ None Create Logic.I).
change(FLOOKUP(globals e)(strlit "cur_cont")=Some v)in Ev;rewrite Cur in Ev;injection Ev as<-.
lazymatch type of Ev2 with eval ?sn _=Some ?a=>assert(T:a=ValWord kind)by(apply(YGJ sn rec 16 kind a);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Tag|exact Ev2])end.
cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact(f_equal(@Some _)T).
Qed.
Lemma Yg6V {F}(e:state 64 F)rec kind:FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 16=panSem.Word kind ->kind<>n2w 2 -> ~(exists ds w,lreach(Yh guestFn_finish_child)e YeJ ds/\ eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true).
Proof.
intros Cur Tag Other(ds&w&R&Test&B).
cbn[eval]in Test;rewrite(Yg6U e ds rec kind Cur Tag R)in Test.
assert(Z:asm.word_cmp asm.Equal kind(n2w 2)=false)by(cbn[asm.word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity).
change(Some(ValWord(if asm.word_cmp asm.Equal kind(n2w 2)then n2w 1 else n2w 0))=Some(ValWord w))in Test.
rewrite Z in Test;injection Test as<-;discriminate B.
Qed.
End QbRQ.
