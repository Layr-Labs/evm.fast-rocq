From Candidate Require Import ProofBatch0076 ProofBatch0087 ProofBatch0073 ProofBatch0070 ProofBatch0069 ProofBatch0056 ProofBatch0053 ProofBatch0047 ProofBatch0034 ProofBatch0001 ProofBatch0039 ProofBatch0000 ProofBatch0007 ProofBatch0012 ProofBatch0013 ProofBatch0011 ProofBatch0051 ProofBatch0054 ProofBatch0068 ProofBatch0040 ProofBatch0044 ProofBatch0002 ProofBatch0006 ProofBatch0003 ProofBatch0024 ProofBatch0046 ProofBatch0028 ProofBatch0075 ProofBatch0059 ProofBatch0021 ProofBatch0018 ProofBatch0067 ProofBatch0055 ProofBatch0029 ProofBatch0074 ProofBatch0037 ProofBatch0060 ProofBatch0052 ProofBatch0022 ProofBatch0026 ProofBatch0049 ProofBatch0023 ProofBatch0035 ProofBatch0065 ProofBatch0072 ProofBatch0020 ProofBatch0041 ProofBatch0117 ProofBatch0078 ProofBatch0091 ProofBatch0057 ProofBatch0010 ProofBatch0036 ProofBatch0025 ProofBatch0004 ProofBatch0014 ProofBatch0009 ProofBatch0005 ProofBatch0061 ProofBatch0038 ProofBatch0050 ProofBatch0043 ProofBatch0032 ProofBatch0095 ProofBatch0077 ProofBatch0064 ProofBatch0063 ProofBatch0084 ProofBatch0045 ProofBatch0008 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0042 ProofBatch0081 ProofBatch0106 ProofBatch0058 ProofBatch0066 ProofBatch0090 ProofBatch0082 ProofBatch0089 ProofBatch0080 ProofBatch0062 ProofBatch0083 ProofBatch0017 ProofBatch0019 ProofBatch0092 ProofBatch0088 ProofBatch0071 ProofBatch0079 ProofBatch0086 ProofBatch0085 ProofBatch0116 ProofBatch0101 ProofBatch0093.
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
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.list.src Require list rich_list.
From Stdlib Require List Relations ZArith.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.
Module QcFa.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QdB QN QJ QY QaT Qau Qas Qab QaP.
Import panLang.
Import QT.
Import QaM Qoy ProtectedGlobal Qak QEm.
Import Qkp QHm Qiz.
Import extra.
Import SiteTracker QbL.
Import Qa5 Qag Qez Qa7 Qc4 Qoy QqP Qxa QHm QlD QaE Qiz.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Lemma Yhl1 {F}(en site:state 64 F)bo arr pl rows n bs cells c log:code en=Yi ->Ylu bo arr pl rows n bs cells en ->cells c ->reached Yaf en YcQ site ->FLOOKUP(globals site)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n bo/\w2n bo+88<=w2n arr.
Proof.
intros C(_&All)Cc R Js.
destruct(All c Cc)as(_& (idx&hp&key&j&owner&tab&_&_&Log&_&_&_&End&Gap&_) &_).
rewrite(proj2(Yai _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ C(eq_refl:keeps_key(strlit "journal")Ydx Yaf=true)R))in Js.
rewrite Log in Js;injection Js as<-.
exact(conj End Gap).
Qed.
  Lemma Yhl2 {F}(en mid site:state 64 F)bo arr pl rows n bs cells c log:code en=Yi ->Ylu bo arr pl rows n bs cells en ->cells c ->evaluate(Qc4.fresh_tx_call,en)=(None,mid) ->caller_path YnP YcQ site(Ydn false)mid ->FLOOKUP(globals site)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n arr+128.
Proof.
intros C Inv Cc Fresh Path Js.
assert(LocalSite:reached Yaf en YcQ site)by(eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|exact(cut_path_reaches _ _ _ _ _ Path)]).
destruct(Yhl1 en site bo arr pl rows n bs cells c log C Inv Cc LocalSite Js)as(E&G);lia.
Qed.
End QcFa.
Module QcFb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QJC QdB Qe3 Qan Qai QG QN QJ QY QaT Qau Qat Qay Qas Qab QU QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QT.
Import QaM ProtectedGlobal Qak QEm.
Local Abbreviation mark:=(Yfv "sender").
Import Q8I Q8J QHm Qiz Q0I Q7u.
Import extra.
Import Qb2o Qb2y SiteTracker QbL Qcb.
Import Qb2z.
Local Abbreviation check:= (Yh guestFn_check_transaction).
Theorem Yhl3 input ctxt s0 k out s t lower key rv bs pl rows n bo arr tx log buf cell dir floor(regions:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out check s ->evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ya s(strlit "sender")key ->w2n YG<=w2n bs ->w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx -> (forall b len,regions b len ->w2n bs<=w2n b) -> (w2n bs<=w2n(YD bs) ->regions(YD bs)64) ->query_owned regions key ->YcK bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->YcK bs pl rows n bo arr tx log buf regions t/\withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell dir floor/\ forall b len a,regions b len ->YC b len a ->w2n bs<=w2n a ->w2n(YD bs)+52<=w2n a ->memory t a=memory s a.
Proof.
intros D start U P Out Site Run Cut Sender SB Fl Low Buf Key Tx High Own Q L C.
destruct(YelF input ctxt s0 k s t lower key rv D U P(reached_trans _ _ _ _ _ _ Out Site)Run Cut Sender)as(next&last&Visit&Rest&Exit&Name&Transfer).
destruct(Transfer bs pl rows n bo arr tx log buf cell dir floor regions SB Fl Low Buf ltac:(lia)High Q L C)as(Ln&Cn&First).
destruct(ordinary_admission_suffix_words input ctxt s0 k out next last rv bs pl rows n bo arr tx log buf cell dir floor regions D Out(reached_trans _ _ _ _ _ _ Site Visit)Fl Low Buf Key Tx Own Rest Ln Cn)as(Lt&Ct&Words).
split;[change(YcK bs pl rows n bo arr tx log buf regions(Yj t));rewrite Exit;exact Lt|split].
- exact(withdrawal_scan_catalog_frame last t _ _ _ _ _ _ _ _ _ _ _ _ Exit Ct).
- intros b len a I A Lo Hi;change(memory(Yj t)a=memory s a);rewrite Exit.
exact(eq_trans(Words b len a I A Lo Hi)(First b len a I A)).
Qed.
End QcFb.
Module QcFc.
Import QbJb.
Import alignment.
Import QxA QaX.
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
Import QU QaM Qak Qdc QJ.
Local Opaque evaluate Yi.
Import QZ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 QaN QaI Qgn QfR QtJ QbL Qmz QxA QbJb Qab QaNN.
Local Opaque evaluate Yi guestAst Yh.
Local Definition Yhl4:prog 64:=Store(increment(strlit "tx")(n2w 0))(loc "t").
Local Definition Yhl5:prog 64:=If(Cmp asm.NotEqual(RField 0(loc "top"))(Const(n2w 1)))(Raise(strlit "TxErr")(Const(n2w 3)))Skip.
Theorem Yhl6 {F}(s b:state 64 F)tx tag:code s=Yi ->caller_path(Yfv "lst")YbDW b YRj s ->Ya b(strlit "tx")tx ->Ya b(strlit "t")tag ->Yl b tx 0=Word tag.
Proof.
intros C Path Tx Tag;pose proof(Y7m _ _ _ _ _ Path)as P.
change(follows_route[seq_second;seq_second;seq_second;declaration_tail;declaration_tail;declaration_tail;seq_second;seq_second;seq_second]YRj s YbDW b)in P.
do 7(let q:=fresh "q" in let u:=fresh "u" in destruct P as(q&u& [= <-] &_&P)).
change(follows_route[seq_second;seq_second](Seq Yhl4(Seq Yhl5 YbDW))u5 YbDW b)in P.
destruct P as(q&after_store& [= <-] &StoreEdge&q' &v& [= <-] &GuardEdge&_& ->).
inversion StoreEdge;subst;inversion GuardEdge;subst.
match goal with A:evaluate(Yhl4,?before)=(None,?post),B:evaluate(Yhl5,?post)=(None,b) |- _=>rename A into Put;rename B into Check end.
pose proof(YcRC _ _ _ _ _ Check)as B.
subst b.
destruct(Ybm _ _ _ _ Put)as(Loc&G).
unfold Ya in Tx,Tag;rewrite Loc in Tx,Tag.
destruct(YbQ _ after_store _(loc "t")_ tag(Ybg _ _ tx(n2w 0)Tx)Tag Put)as(_&Cell&_).
exact Cell.
Qed.
End QcFc.
Module QcFd.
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
Import QU QaM Qak QJ.
Local Opaque evaluate Yi.
Import Qaa QQ QZ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR Qar QtJ QbL Qn5 Q9A Qbo Qmz Qhz Qcx Qgb.
Import alignment.
Import QaXU QbJW QaX QbJZ QbJc Qcx.
Local Abbreviation choice:=(Seq Y9Q(Seq Yfjr Yfjs)).
Local Opaque evaluate Yi guestAst.
Local Example choice_scoped:prefix_target Y4w[strlit "t";strlit "tx"]YKE=Some choice.
Proof. reflexivity. Qed.
Local Lemma Yhl7 {F}:@Yfk7 8 F(before_mark Y4w YKE).
Proof.
cbv[YKE YbDW YRj YbDU YbDV prefix_target Yfv Y4w Yz1 Yh guestFn_decode_transaction_rlp body before_mark].
repeat first[apply ProofBatch0087.QbJZ.prefix_read;reflexivity|apply ProofBatch0087.QbJZ.prefix_store;split;vm_compute;discriminate||reflexivity|apply ProofBatch0087.QbJZ.prefix_seq;[reflexivity| |]|apply ProofBatch0087.QbJZ.prefix_if|apply ProofBatch0087.QbJZ.prefix_decl;[discriminate|]|apply ProofBatch0087.QbJZ.prefix_framed_call;[lia|first[exact(@Ycq3 F)|exact(@Ycq2 F)|exact(@YbBu F)|exact(@Ycq4 F)]]|apply ProofBatch0087.QbJZ.prefix_bind;[lia|discriminate|exact(@Ycq5 F)|]].
Qed.
Theorem Yhl8 {F}(en b:state 64 F)tx hp fp sp:mapped en ->Ya en(strlit "tx")tx ->aligned 3 tx ->YaI en hp fp sp ->YbA hp fp sp ->w2n tx+400<=w2n hp ->caller_path Y4w choice b YKE en ->Yl b tx 0=Yl en tx 0/\FLOOKUP(locals b)(strlit "t")=FLOOKUP(locals en)(strlit "t").
Proof.
intros M T A P O Fit Route;split.
- destruct(YfM _ _ _ _ _ Route)as(z&E&Data).
destruct(Yhl7 en z tx hp fp sp M P O T A Fit E)as(_&Words).
unfold Yl;rewrite<-(f_equal fst Data:memory z=memory b),Words;[reflexivity|rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
- exact(YfkZ _ _ _ _ _ _ Route choice_scoped _(or_introl eq_refl)).
Qed.
End QcFd.
Module QcFe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT QN QJ QU.
Open Scope N_scope.
Import lemmas.
Import asm.
Import Qa6 Qbe QaM.
Import panProps.
Import Ast.
Import Qa0a QYm Qx5 QQ QbJL QZr Qdc QbJW.
Local Opaque evaluate Yi guestAst Yfjs.
Lemma Yhl9 {F}(s t:state 64 F)tx arr j count lo hi(tab:word 64):mapped s ->Ya s(strlit "tx")tx ->Ya s(strlit "arr")arr ->Ya s(strlit "k")(n2w j) ->Ya s(strlit "t")(n2w 4) ->YsE s arr count lo hi ->j<count ->hi+7<=w2n tab ->evaluate(Y9Q,s)=(None,t) ->Ya t(strlit "tx")tx/\exists key,Ya t(strlit "w")key/\lo<=w2n key/\w2n key+27<=w2n tab.
Proof.
intros M Tx A K Tag Rows J End Run.
assert(Guard:eval s recipient_guard=Some(ValWord(n2w 1))).
{ change(eval s(Cmp NotLower(loc "t")(panLang.Const(n2w 3)))=Some(ValWord(n2w 1)));cbn[eval loc];rewrite Tag;reflexivity. }
unfold Y9Q in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
change(evaluate(Yfjq true,s)=(None,t))in Run.
destruct(YbF8 _ _ _ _ Run)as(vs&pc&ls&sh&val&z&Args&L&Body& ->).
cbn[extra.OPT_MMAP eval loc]in Args;rewrite A,K in Args;injection Args as<-.
split;[apply Yat;[discriminate|exact Tx]|].
unfold lookup_code in L;rewrite(proj1 M),YadW in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Yfje en z arr count lo hi j tab val M ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)Rows J End Body)as(key& -> &Range).
exists key;exact(conj(YaT _ _ _)Range).
Qed.
End QcFe.
Module QcFf.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT QZ QaI QaO QN QJ QU.
Open Scope N_scope.
Import lemmas.
Import asm.
Import Qaa Qa6 QaN QaM.
Import panProps.
Import Ast.
Import Qa0a Qx5 QQ QZr Qdc QaD QbJW QbJZ QaXU Qn5 Qd8 QaP.
Import alignment.
Local Opaque evaluate Yi guestAst Yfjs.
Import QcFe Qdz.
Local Example returns_tx:YbQh(strlit "tx")Yfjs=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhlA {F}(s t:state 64 F):evaluate(Y9Q,s)=(None,t) ->exists tag,Ya s(strlit "t")tag.
Proof.
unfold Y9Q;rewrite evaluate_eqn;cbn[evaluate_body].
change(recipient_guard)with(Cmp NotLower(loc "t")(panLang.Const(n2w 3))).
cbn[eval loc];destruct(FLOOKUP(locals s)(strlit "t"))as[[[w]| |]|]eqn:E;try discriminate.
intros _;exists w;exact E.
Qed.
Theorem YhlB {F}(b fin:state 64 F)ret tx arr j count lo hi(tab hp fp sp:word 64):mapped b ->evaluate(Seq Y9Q(Seq Yfjr Yfjs),b)=(Some(panSem.Return ret),fin) ->Ya b(strlit "tx")tx ->Ya b(strlit "arr")arr ->Ya b(strlit "k")(n2w j) ->YsE b arr count lo hi ->j<count ->hi+7<=w2n tab ->aligned 3 tx ->YaI b hp fp sp ->YbA hp fp sp ->w2n tx+400<=w2n hp -> (exists tag,Ya b(strlit "t")tag) /\Yl fin tx 0=Yl b tx 0/\ (Ya b(strlit "t")(n2w 4) ->exists key,ret=ValWord tx/\Yl fin tx 152=panSem.Word key/\lo<=w2n key/\w2n key+27<=w2n tab).
Proof.
intros Mb Exec Tx A K Rows J End Al P O Fit.
destruct(YaE Y9Q _ b fin ret eq_refl Exec)as(c&Read&Rest).
destruct(YaE Yfjr _ c fin ret eq_refl Rest)as(after&Put&Tail).
assert(Choice:@Yfk7 8 F Y9Q).
{ unfold Y9Q;apply ProofBatch0087.QbJZ.prefix_if;unfold Yfjq,YPf;apply ProofBatch0087.QbJZ.prefix_framed_call;try lia;[apply YbBu|apply Ycq4]. }
destruct(Choice b c tx hp fp sp Mb P O Tx Al Fit Read)as(Pc&Prev).
assert(T:Ya c(strlit "tx")tx)by(unfold Ya;rewrite(QaO.Ybf(strlit "tx")Y9Q eq_refl _ _ _ Read Logic.I);exact Tx).
assert(Ta:Ya after(strlit "tx")tx)by(unfold Ya;rewrite(proj1(Ybm _ _ _ _ Put));exact T).
assert(Pa:YaI after hp fp sp)by(unfold YaI;rewrite(proj2(Ybm _ _ _ _ Put));exact Pc).
pose proof(Yfk9 after fin tx hp fp sp ret(YI _ _ _ _ Put(YI _ _ _ _ Read Mb))Ta Al Pa O Fit Tail)as Keep.
assert(F152:w2n(tx+n2w 152)%w=w2n tx+152)by(apply Yo;pose proof(w2n_lt hp);lia).
assert(F0:w2n(tx+n2w 0)%w=w2n tx)by(rewrite Yo by(pose proof(w2n_lt hp);lia);lia).
split;[exact(YhlA _ _ Read)|split].
- unfold Yl;rewrite Keep by lia.
rewrite(Ys6 c after _ _(tx+n2w 152)%w(w2n tx+8)(YI _ _ _ _ Read Mb)(Ybg c _ tx(n2w 152)T)ltac:(lia)Put)by lia.
apply Prev;lia.
- intros Tag;destruct(Yhl9 b c tx arr j count lo hi tab Mb Tx A K Tag Rows J End Read)as(_&key&W&Bounds).
destruct(YbQ c after _(loc "w")_ key(Ybg c _ tx(n2w 152)T)W Put)as(_&Cell&_).
exists key;split;[eapply(YbQi _ _ returns_tx);[exact Ta|exact Tail]|split;[|exact Bounds]].
unfold Yl;rewrite Keep by lia;exact Cell.
Qed.
End QcFf.
Module QcFg.
Import Qae QbJc QaWL QbJY QbJb Qbe Qdy.
Import alignment.
Import QxA QbH QaX.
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
Import QU QaM Qak Qa5 QJ.
Local Opaque evaluate Yi.
Import QaZ Qaa QQ QfA Qbr Qba QZ.
Import Parameters SourceSemantics.
Import Qad Qax QhN Qa2 ProtectedGlobal Qbr.
Import Q6R Q75 QWJ Qa6 Qgn QhT QfR Qar Q6g QtJ QbL Q9A QAj Qbo Qmz QbJW QbJa Qx5.
Local Example read_path:prefix_target Y4w[strlit "tx";strlit "lst"]YKE=Some(Seq Y9Q(Seq Yfjr Yfjs)).
Proof. reflexivity. Qed.
Local Example read_checks:arena_check decoder_arenas(before_mark Y4w YKE)=true/\ call_global_check heap_key(enabled YbDT)(before_mark Y4w YKE)=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Definition after_arr:=match YKE with Dec _ _ _ q=>q|_=>Skip end.
Local Definition at_recipient:=Seq Y9Q(Seq Yfjr Yfjs).
Local Example arr_path:unique_route(spine_route Y4w after_arr)Y4w after_arr at_recipient.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma slice_binding_array {F}(s t:state 64 F)arr count:code s=Yi ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord count]) ->caller_path Y4w at_recipient t YKE s ->Ya t(strlit "arr")arr.
Proof.
intros C L P;pose proof(Y7m _ _ _ _ _ P)as Path.
change(follows_route(declaration_tail::spine_route Y4w after_arr)YKE s at_recipient t)in Path.
destruct Path as(q&u& [= <-] &Edge&Tail).
assert(A:Ya u(strlit "arr")arr).
{ inversion Edge;subst;match goal with H:eval s _=Some _|-_=>cbn[eval]in H;rewrite L in H;injection H as<- end;apply YaT. }
unfold Ya;rewrite(Ym5 _ _ _ _(strlit "arr")u t arr_path eq_refl(YfB _ _ _ _ C Edge)Tail);exact A.
Qed.
Lemma slice_binding_count {F}(s t:state 64 F)arr count fields:FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord count]) ->Ya s(strlit "nfields")fields ->caller_path Y4w at_recipient t YKE s ->count=fields.
Proof.
intros L N P;pose proof(Y7m _ _ _ _ _ P)as Path.
destruct Path as(q&u& [= <-] &Edge&q' &v& [= <-] &Check&Tail).
assert(Names:forall name,name<>strlit "arr" ->FLOOKUP(locals u)name=FLOOKUP(locals s)name).
{ inversion Edge;subst;intros name Ne;cbn[set_var set_locals locals]. rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
inversion Check;subst;match goal with H:evaluate(If _ _ _,_)=(None,_)|-_=>rename H into Test end.
rewrite evaluate_eqn in Test;cbn[evaluate_body eval]in Test.
rewrite(Names(strlit "lst")ltac:(discriminate)),(Names(strlit "nfields")ltac:(discriminate)),L,N in Test.
destruct(classical_dec(count=fields))as[Eq|Ne];[exact Eq|].
change((if negb(bool_decide((if negb(bool_decide(count=fields))then n2w 1 else n2w 0)= (n2w 0:word 64)))then evaluate(Raise(strlit "TxErr")(Const(n2w 4)),u)else evaluate(Skip,u))=(None,v))in Test.
destruct(bool_decide(count=fields))eqn:C in Test;[apply bool_decide_spec in C;contradiction|].
change(evaluate(Raise(strlit "TxErr")(Const(n2w 4)),u)=(None,v))in Test;rewrite evaluate_eqn in Test;cbn[evaluate_body eval]in Test;repeat match type of Test with context[match ?x with _=>_ end]=>destruct x in Test end;discriminate.
Qed.
Local Lemma materialized_args {F}(en:state 64 F)name body pc params sh(p rem:word 64):FLOOKUP Yi name=Some([(strlit "p",One);(strlit "len",One)],(body,Comb[One;One])) ->lookup_code Yi name[ValWord p;ValWord rem]=Some(pc,(params,sh)) ->Ya(set_locals params en)(strlit "p")p/\Ya(set_locals params en)(strlit "len")rem.
Proof. intros Fn;unfold lookup_code;rewrite Fn;destruct(_&&_)%bool;[intros[= <- <- <-];split;reflexivity|discriminate]. Qed.
Local Lemma materialized_slices {F}(en mid:state 64 F)args params sh h f sp p rem out:mapped en ->YaI en h f sp ->YbA h f sp ->w2n p+w2n rem<=w2n h ->args=[ValWord p;ValWord rem] ->lookup_code Yi YbBT args=Some(Yh guestFn_rlp_list_to_slices,(params,sh)) ->evaluate(Yh guestFn_rlp_list_to_slices,set_locals params(dec_clock en))=(Some(panSem.Return out),mid) ->exists count,out=panSem.RStruct[ValWord h;ValWord count] /\YsE mid h(w2n count)(w2n p)(w2n p+w2n rem).
Proof.
intros M P O Bound ->Look Run.
assert(Fn:FLOOKUP Yi YbBT=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
destruct(materialized_args(dec_clock en)_ _ _ _ _ p rem Fn Look)as(Par&Length).
exact(YcmF(set_locals params(dec_clock en))mid h f sp p rem out M P O Par Length Bound Run).
Qed.
Local Example tx_outer_slots:prefix_target(Yfv "tx")[strlit "p";strlit "len"]Yz1=Some YbDV.
Proof. reflexivity. Qed.
Local Example tx_before_heap:call_global_check heap_key(enabled YbDT)(before_mark(Yfv "tx")Yz1)=true.
Proof. vm_compute;reflexivity. Qed.
Import QcFc QcFd QcFf.
Theorem YhlC {F}(s t:state 64 F)ret:mapped s ->YZ s ->evaluate(Yz1,s)=(Some(panSem.Return ret),t) ->exists b pre tx arr count j,reached Yz1 s YbDW b/\reached Yz1 s Y9Q pre/\Ya pre(strlit "tx")tx/\ FLOOKUP(locals pre)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord count]) /\ Ya pre(strlit "arr")arr/\Ya pre(strlit "k")(n2w j) /\3<=j<=5/\j<w2n count/\(forall p len base,Ya s(strlit "p")p ->Ya s(strlit "len")len ->Yn s base ->0<w2n len ->w2n p+w2n len<dimword 64 ->base=tx/\w2n tx+400<=w2n arr/\YfkU b(w2n p)(w2n p+w2n len)) /\(forall p rem,eval b(RField 1(Var Local(strlit "top")))=Some(ValWord p) ->eval b(RField 2(Var Local(strlit "top")))=Some(ValWord rem) ->w2n p+w2n rem<=w2n arr ->YsE pre arr(w2n count)(w2n p)(w2n p+w2n rem)) /\forall lo hi(tab:word 64),YsE pre arr(w2n count)lo hi ->hi+7<=w2n tab ->exists key,ret=ValWord tx/\Yl t tx 152=panSem.Word key/\(key=n2w 0 \/lo<=w2n key/\w2n key+27<=w2n tab) /\ (Yl t tx 0=Word(n2w 4) ->lo<=w2n key/\w2n key+27<=w2n tab).
Proof.
intros M Arenas E;destruct decoder_prefix_checks as(First&Second&_&Heap2&_);destruct read_checks as(Third&Heap3).
destruct(Yhc _ _ _ _ tx_alloc_path _ _ _ _ _(reached_root _ s)E)as(a&z&Path1&R1&_&Bind1).
destruct(Ysl _ _ _ _ _ Path1 _ _ Bind1)as(end1&End1&Mem1);rewrite E in End1;injection End1 as<-.
destruct(YbD6 _ _ _ _ _ _(@YbDS F)Path1 First M Arenas)as(tx&fp&sp&P&O).
assert(Ma:mapped a)by(split;[rewrite(YlT _ _ _ _ R1);apply M|rewrite(YbJ _ _ _ _ R1);apply M]).
destruct(Yzh _ _ _ _ _ _ _ _ _ _ R1 Bind1)as(vs&pc&ls&rt&v&allocated&z1&Args&L&_&Alloc&R2&Tail).
cbn[OPT_MMAP eval]in Args;injection Args as<-;rewrite(proj1 Ma)in L.
destruct(YAC _ _ _ _(dec_clock a)allocated tx fp sp v(proj1 Ma)P O L Alloc)as(-> &Room&P1&O1&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st)in*end.
assert(M1:mapped first)by exact(YI _(set_locals ls(dec_clock a))_ _ Alloc Ma).
assert(T1:Ya first(strlit "tx")tx)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yhc _ _ _ _ slices_decoder_path _ _ _ _ _ R2 Tail)as(b&z2&Path2&Rb&Slots&Bind2).
assert(Mb:mapped b)by(split;[rewrite(YlT _ _ _ _ Rb);apply M|rewrite(YbJ _ _ _ _ Rb);apply M]).
destruct(YbD6 _ _ _ _ _ _(@YbDS F)Path2 Second M1(ex_intro _ _(ex_intro _ _(ex_intro _ _(conj P1 O1)))))as(h&f&sp' &Pb&Ob).
pose proof(YbDX _ _ _ _ _ Path2(proj1 M1)Heap2)as H1.
assert(Hh:h=Yab tx(n2w 400)).
{ pose proof(proj1 Pb)as H;change(FLOOKUP(globals b)heap_key=Some(ValWord h))in H;rewrite H1 in H;change(FLOOKUP(globals allocated)(strlit "heap_ptr")=Some(ValWord h))in H;rewrite(proj1 P1)in H;injection H;auto. }
assert(Tb:Ya b(strlit "tx")tx)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact T1).
destruct(Yzh _ _ _ _ _ _ _ _ _ _ Rb Bind2)as(args&fn&params&sh&out&mid&z3&SliceArgs&Look&_&Slices&R3&Body).
assert(Fn:FLOOKUP Yi YbBT=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
destruct(YbBj(set_locals params(dec_clock b))mid h f sp' out Mb Pb Ob Slices)as(n& -> &_&SliceRoom&P2&O2& (_&_&BelowSlice) &_).
lazymatch type of Body with evaluate(_,?st)=_=>set(second:=st)in*end.
assert(M2:mapped second)by exact(YI _(set_locals params(dec_clock b))_ _ Slices Mb).
destruct(Yhc _ _ _ _ read_path _ _ _ _ _ R3 Body)as(pre&last&Path3&R&Slots3&End).
destruct(YbD6 _ _ _ _ _ _(@YbDS F)Path3 Third M2(ex_intro _ _(ex_intro _ _(ex_intro _ _(conj P2 O2)))))as(hp&ff&ss&P3&O3).
pose proof(YbDX _ _ _ _ _ Path3(proj1 M2)Heap3)as H2.
assert(Hp:hp=Yab h(n2w(w2n n*16)))by(pose proof(proj1 P3)as H;change(FLOOKUP(globals pre)heap_key=Some(ValWord hp))in H;rewrite H2 in H;change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord hp))in H;rewrite(proj1 P2)in H;injection H;auto).
assert(Tp:Ya pre(strlit "tx")tx)by(unfold Ya;rewrite(Slots3 _(or_introl eq_refl));unfold second;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb).
assert(Mp:mapped pre)by(split;[rewrite(YlT _ _ _ _ R);apply M|rewrite(YbJ _ _ _ _ R);apply M]).
assert(Before:w2n tx+400<=w2n hp)by(change(w2n(n2w 400:word 64))with 400 in Room;subst h hp;lia).
destruct(Ysl _ _ _ _ _ Path2 _ _ Bind2)as(e2&E2&MG2);rewrite Tail in E2;injection E2 as<-.
destruct(Ysl _ _ _ _ _ Path3 _ _ End)as(e3&E3&MG3);rewrite Body in E3;injection E3 as<-.
  destruct(Ybc _ _ _ _ _ _ _ _ Bind1)as(vs' &pc' &ls' &rt' &v' &mid' &z' &A' &L' &Call' &Tail' & ->).
cbn[OPT_MMAP eval]in A';injection A' as<-;rewrite(proj1 Ma),L in L';injection L' as<- <- <-;rewrite Alloc in Call';injection Call' as<- <-;fold first in Tail';rewrite Tail in Tail';injection Tail' as<-.
destruct(Ybc _ _ _ _ _ _ _ _ Bind2)as(args' &fn' &params' &sh' &out' &mid' &z' &A' &L' &Call' &End' & ->).
lazymatch type of Look with lookup_code _ _ ?args=_=>assert(Eq:args'=args)by congruence end;subst args'.
assert(FnEq:fn'=Yh guestFn_rlp_list_to_slices)by congruence;assert(ParamEq:params'=params)by congruence;subst fn' params';rewrite Slices in Call';injection Call' as<- <-;fold second in End';rewrite Body in End';injection End' as<-.
destruct YfkS as(_b&Fields& ->).
destruct(Fields F first b Logic.I Path2)as(nf&Name&NF).
assert(NF2:Ya second(strlit "nfields")nf)by(unfold second,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Name).
assert(Lst:FLOOKUP(locals second)(strlit "lst")=Some(panSem.RStruct[ValWord h;ValWord n]))by(unfold second;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(slice_binding_count second pre h n nf Lst NF2 Path3)as CountEq.
destruct YfkR as(_b&Index& ->).
destruct(Index F second pre Logic.I Path3)as(i&Ki&IB).
assert(J:w2n i<w2n n)by(rewrite CountEq;change(9<=w2n nf<=14)in NF;change(3<=w2n i<=5)in IB;lia).
exists b,pre,tx,h,n,(w2n i);split;[exact Rb|];split;[eapply reached_child;[exact R|apply seq_left_run]|split;[exact Tp|split]].
- rewrite(Slots3 _(or_intror(or_introl eq_refl)));unfold second;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- assert(A:Ya pre(strlit "arr")h).
{ apply(slice_binding_array second pre h n(proj1 M2));[unfold second;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Path3]. }
split;[exact A|split;[rewrite n2w_w2n;exact Ki|split;[exact IB|split;[exact J|split;[|split]]]]].
+intros src bytes base PS LS Base Pos Bound.
pose proof(YfkZ _ _ _ _ _ _ Path1 tx_outer_slots)as Inputs.
assert(PF:Ya first(strlit "p")src)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(Inputs(strlit "p")(or_introl eq_refl));exact PS).
assert(LF:Ya first(strlit "len")bytes)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(Inputs(strlit "len")(or_intror(or_introl eq_refl)));exact LS).
pose proof(YbDX _ _ _ _ _ Path1(proj1 M)tx_before_heap)as Heap.
pose proof(proj1 P)as Cur;change(FLOOKUP(globals a)heap_key=Some(ValWord tx))in Cur;rewrite Heap in Cur;unfold heap_key in Cur;rewrite Base in Cur;injection Cur as Eq.
split;[congruence|split;[rewrite Hh;exact Room|exact(Yfkd F first b src bytes M1 PF LF Pos Bound Path2)]].
+intros p rem V1 V2 Range;cbn[extra.OPT_MMAP]in SliceArgs;rewrite V1,V2 in SliceArgs;injection SliceArgs as Arg.
pose proof Look as Known;rewrite(proj1 Mb)in Known.
destruct(materialized_slices b mid args params sh h f sp' p rem _ Mb Pb Ob Range ltac:(congruence)Known Slices)as(num&Num&Rows);injection Num as<-.
apply(Yfk6 second pre tx h(w2n n) (Yab h(n2w(w2n n*16)))f sp' _ _ M2 P2 O2);[unfold second,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb|rewrite Hh;exact Room|exact SliceRoom|exact Rows|exact Path3].
+intros lo hi tab Rows Limit.
assert(Al:aligned 3 tx)by exact(proj1(proj2(proj2(proj2(proj2(proj2 O)))))).
destruct(YfkB pre last ret tx h(w2n i) (w2n n)lo hi tab hp ff ss Mp End Tp A ltac:(rewrite n2w_w2n;exact Ki)Rows J Limit Al P3 O3 Before)as(key&Ret&W&Bounds).
pose proof(f_equal fst(eq_trans Mem1(eq_trans MG2 MG3)):memory t=memory last)as EndMem.
exists key;split;[exact Ret|split;[unfold Yl;now rewrite EndMem|split;[exact Bounds|]]].
intros Is4.
destruct(YhlB pre last ret tx h(w2n i) (w2n n)lo hi tab hp ff ss Mp End Tp A ltac:(rewrite n2w_w2n;exact Ki)Rows J Limit Al P3 O3 Before)as((tag&NameTag) &Field&Fixed).
assert(Tsecond:Ya second(strlit "tx")tx)by(unfold second,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb).
destruct(Yhl8 second pre tx _ _ _ M2 Tsecond Al P2 O2 ltac:(now rewrite<-Hp)Path3)as(Header&Local).
assert(TagB:Ya b(strlit "t")tag).
{ unfold Ya in NameTag|-*;rewrite Local in NameTag;unfold second in NameTag;cbn[set_var set_locals locals]in NameTag;now rewrite FLOOKUP_UPDATE in NameTag. }
pose proof(Yhl6 first b tx tag(proj1 M1)Path2 Tb TagB)as Published.
assert(Eq:tag=n2w 4).
{ unfold Yl in Is4;rewrite EndMem in Is4.
change(Yl last tx 0=Word(n2w 4))in Is4;rewrite Field,Header in Is4.
change(memory mid(tx+n2w 0)%w=Word(n2w 4))in Is4.
rewrite BelowSlice in Is4 by(rewrite Yo by(pose proof(w2n_lt hp);lia);rewrite Hh;change(w2n(n2w 400:word 64))with 400 in Room;lia).
change(Yl b tx 0=Word(n2w 4))in Is4;rewrite Published in Is4;now injection Is4. }
subst tag;destruct(Fixed NameTag)as(key' &_&W' &Lower&Upper);rewrite W in W';injection W' as<-;auto.
Qed.
Theorem YhlD {F}(s t:state 64 F)ret src bytes base:mapped s ->YZ s ->Ya s(strlit "p")src ->Ya s(strlit "len")bytes ->Yn s base ->0<w2n bytes ->w2n src+w2n bytes<=w2n base ->evaluate(Yz1,s)=(Some(panSem.Return ret),t) ->exists key,ret=ValWord base/\Yl t base 152=panSem.Word key/\ (key=n2w 0 \/w2n src<=w2n key/\w2n key+27<=w2n src+w2n bytes+7) /\ (Yl t base 0=Word(n2w 4) ->w2n src<=w2n key).
Proof.
intros M A P L H Pos Fit Run;destruct(YhlC s t ret M A Run)as(b&pre&tx&arr&n&j&_&_&_&_&_&_&_&_&Origin&Cells&Read).
destruct(Origin src bytes base P L H Pos ltac:(pose proof(w2n_lt base);lia))as(-> &Room&flag&data&sz&tail&Top&Lower&End).
assert(V1:eval b(RField 1(Var Local(strlit "top")))=Some(ValWord data))by(cbn[eval];rewrite Top;reflexivity).
assert(V2:eval b(RField 2(Var Local(strlit "top")))=Some(ValWord sz))by(cbn[eval];rewrite Top;reflexivity).
set(limit:=w2n src+w2n bytes+7).
assert(Small:limit<dimword 64)by(unfold limit;pose proof(w2n_lt arr);lia).
assert(Cast:w2n(n2w limit:word 64)=limit)by(rewrite w2n_n2w,N.mod_small;auto).
destruct(Read _ _(n2w limit)(Cells data sz V1 V2 ltac:(lia))ltac:(rewrite End,Cast;reflexivity||lia))as(key&Ret&W&Bounds&Typed).
exists key;split;[exact Ret|split;[exact W|split;[|intro Tag;destruct(Typed Tag);lia]]];destruct Bounds as[Z|(D&E)];[left;exact Z|right;rewrite Cast in E;split;[lia|exact E]].
Qed.
End QcFg.
Module QcFh.
Import Qae QbJb.
Import alignment.
Import QaX.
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
Import QhS Qa1 QU QaM Qak QJ.
Local Opaque evaluate Yi.
Import QQ QZ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR Qar QaA QtJ QbL Q9A Qmz QcFg.
Local Lemma YhlE {F}(en:state 64 F)name body pc params sh(p len:word 64):FLOOKUP Yi name=Some([(strlit "p",One);(strlit "len",One)],(body,One)) ->lookup_code Yi name[ValWord p;ValWord len]=Some(pc,(params,sh)) ->Ya(set_locals params en)(strlit "p")p/\Ya(set_locals params en)(strlit "len")len.
Proof. intros Fn;unfold lookup_code;rewrite Fn;destruct(_&&_)%bool;[intros[= <- <- <-];split;reflexivity|discriminate]. Qed.
Lemma YhlF {F}(s t:state 64 F)len rv:Ya s(strlit "len")len ->evaluate(Yz1,s)=(Some(panSem.Return rv),t) ->0<w2n len.
Proof.
intros Len Run;destruct(N.eq_dec(w2n len)0)as[Zero|Pos];[|lia].
assert(Eq:len=n2w 0)by(rewrite<-(n2w_w2n len),Zero;reflexivity);subst len.
lazymatch eval hnf in Yz1 with Seq ?p ?q=>destruct(YdA p q s t rv(QhS.YOc(fun _=>false)(fun _=>False)ltac:(intros;discriminate)p eq_refl)Run)as(u&Guard&_)end.
rewrite evaluate_eqn in Guard;cbn[evaluate_body eval]in Guard;rewrite Len in Guard.
change(evaluate(Raise(strlit "TxErr")(Const(n2w 1)),s)=(None,u))in Guard;rewrite evaluate_eqn in Guard;cbn[evaluate_body eval]in Guard;repeat match type of Guard with context[match ?x with _=>_ end]=>destruct x in Guard end;discriminate.
Qed.
Theorem YhlG {F}(s t:state 64 F)rv p len base:mapped s ->YZ s ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Yn s base ->w2n p+w2n len<=w2n base ->evaluate(Ym9,s)=(Some(panSem.Return rv),t) ->exists key,rv=ValWord base/\Yl t base 152=panSem.Word key/\ (key=n2w 0 \/w2n p<=w2n key/\w2n key+27<=w2n p+w2n len+7) /\ (Yl t base 0=Word(n2w 4) ->w2n p<=w2n key).
Proof.
intros M Aren P Len H Fit Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(tx0&u&_&R& ->).
destruct(returned_decl _ _ _ _ _ _ _ R)as(rc&z&_&T& ->).
lazymatch type of T with evaluate(_,?st)=_=>set(caller:=st)in*end.
rewrite evaluate_eqn in T;cbn[evaluate_body]in T;rewrite fix_clock_evaluate in T.
rewrite(evaluate_eqn(panLang.Call _ _ _))in T;cbn[evaluate_body]in T.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate T].
assert(C:code caller=Yi)by apply M.
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate T].
destruct(clock caller=?0);[discriminate T|];rewrite fix_clock_evaluate in T.
assert(Fn:FLOOKUP Yi(strlit "decode_transaction_rlp")=Some([(strlit "p",One);(strlit "len",One)],(Yz1,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn L)as ->.
destruct(evaluate(Yz1,set_locals ls(dec_clock caller)))as[[res|]child]eqn:Call;[destruct res|];try discriminate T.
- destruct(negb _)in T;[discriminate T|];destruct(is_valid_value _ _ _ _)in T;[|discriminate T].
rewrite evaluate_eqn in T;cbn[evaluate_body eval set_kvar set_var set_locals locals]in T;rewrite FLOOKUP_UPDATE in T;destruct(decide(strlit "tx"=strlit "tx"));[|congruence].
destruct(_<=? _)in T;[injection T as<- <-|discriminate T].
assert(Vs:vs=[ValWord p;ValWord len]).
{ cbn[extra.OPT_MMAP eval caller set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE,P,Len in Args;injection Args;auto. }
subst vs;rewrite C in L.
destruct(YhlE(dec_clock caller)_ _ _ _ _ p len Fn L)as(Pin&Lin).
destruct(Aren)as(hp&fp&sp&Ptr&Ord).
assert(Ain:YZ(set_locals ls(dec_clock caller)))by(exists hp,fp,sp;exact(conj Ptr Ord)).
exact(YhlD(set_locals ls(dec_clock caller))child _ p len base M Ain Pin Lin H(YhlF _ _ _ _ Lin Call)Fit Call).
- destruct(bool_decide _)in T;[destruct(FLOOKUP _ _)in T|];try discriminate T;destruct(_&&_)%bool in T;[|discriminate T].
rewrite(evaluate_eqn(Raise _ _))in T;cbn[evaluate_body]in T;destruct(FLOOKUP _ _)in T;[|discriminate T];destruct(eval _ _)in T;[|discriminate T];destruct(_&&_)%bool in T;discriminate T.
Qed.
Theorem YhlH {F}(s t:state 64 F)rv p len base:mapped s ->YZ s ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Yn s base ->w2n p+w2n len<=w2n base ->evaluate(Ym9,s)=(Some(panSem.Return rv),t) ->exists key,rv=ValWord base/\Yl t base 152=panSem.Word key/\ (key=n2w 0 \/w2n p<=w2n key/\w2n key+27<=w2n p+w2n len+7).
Proof.
intros M Aren P Len H Fit Run;destruct(YhlG s t rv p len base M Aren P Len H Fit Run)as(key&V&W&B&_);exists key;auto.
Qed.
End QcFh.
Module QcFi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QU QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbY QaX.
Import extra.
Import QaV8 QaTl QgX QhE Qdc.
Import asm.
Import lemmas.
Definition YhlI:exp 64:=Op Add[loc "ptxs";scaled_index].
Definition YhlJ:exp 64:=Op Add[loc "ptxs";scaled_index;panLang.Const(n2w 8)].
Lemma YhlK {F}(s:state 64 F)arr n j pl vs:Ya s(strlit "ptxs")arr ->Ya s(strlit "i")(n2w j) ->j<n ->Ychy s arr n pl ->extra.OPT_MMAP(eval s)decode_args=Some vs ->exists p len,vs=[ValWord p;ValWord len] /\w2n p+w2n len+8<=w2n pl.
Proof.
intros Arr I J Rows Args;destruct(Rows j J)as(p&len&P&L&_&Range).
assert(Pa:eval s YhlI=Some(ValWord(arr+n2w(16*j))%w)).
{ change(eval s(indexed_address(strlit "ptxs")(strlit "i")16)=Some(ValWord(arr+n2w(16*j))%w));rewrite(YuY s _ _ arr(n2w j)16 Arr I);unfold YgU;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
assert(La:eval s YhlJ=Some(ValWord(YmO arr j))).
{ cbn[YhlJ scaled_index loc eval extra.OPT_MMAP];rewrite Arr,I;change(Some(ValWord(arr+(n2w j*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord(YmO arr j))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;unfold YmO;rewrite N.mul_comm;reflexivity. }
change(extra.OPT_MMAP(eval s)[panLang.Load One YhlI;panLang.Load One YhlJ]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One YhlI))as[a|]eqn:A;[|discriminate];destruct(eval s(panLang.Load One YhlJ))as[b|]eqn:B;[|discriminate].
pose proof(YcgC s _ _ _ _ Pa P A)as ->;pose proof(YcgC s _ _ _ _ La L B)as ->;injection Args as<-;exists p,len;auto.
Qed.
End QcFi.
Module QcFj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QQ Qac QG QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbY Qmz QaX QbH QHT.
Theorem YhlL {F}(start u:state 64 F):mapped start ->reached QG.entry_call start YLs u ->exists iter ls rv last,reached QG.entry_call start YdI iter/\reached YdI iter YLs u/\ QJ.entry_call iter(strlit "decode_transaction")decode_args Ym9 ls One/\ evaluate(Ym9,set_locals ls(dec_clock iter))=(Some(panSem.Return rv),last) /\ FLOOKUP(locals u)(strlit "tx")=Some rv/\ globals u=globals last/\memory u=memory last/\memaddrs u=memaddrs last/\ FLOOKUP(locals u)(strlit "i")=FLOOKUP(locals iter)(strlit "i").
Proof.
intros M Site;destruct(YeW _ _ _ _ start u iteration_dispatch_route(proj1 M)Site)as(iter&At&p&cont& [= <-] &Bind&q&mid& [= <-] &Sk&q2&z& [= <-] &Left&_& <-).
assert(Run:evaluate(panLang.Skip,cont)=(None,mid))by(inversion Sk;subst;assumption).
rewrite evaluate_eqn in Run;injection Run as<-.
assert(Eq:z=cont)by(inversion Left;subst;reflexivity).
subst z;pose proof(path_mapped _ _ _ _ M At)as Mi.
destruct(Yl0[seq_second;seq_first]Ycp0 _ _ _ _ _ YLs iter cont iteration_dispatch_route(proj1 Mi)Bind)as(pc&ls&rt&rv&last&Enter&Eval& ->).
destruct Enter as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(Ym9,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 Mi),Fn in L;destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
exists iter,ls,rv,last;split;[exact At|split;[|split;[exists vs;auto|split;[exact Eval|]]]].
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact Bind]|exact Sk]|exact Left]. }
repeat split;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QcFj.
Module QcFk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QZ Qae QN QT QU QQ Qac QG QJ Qar.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbY Qmz QaX.
Import extra.
Import Qan QDx QcFh QcFi QQK QcFj.
Theorem YhlM {F}(start u:state 64 F):mapped start ->reached QG.entry_call start YLs u -> (forall iter,reached QG.entry_call start YdI iter ->reached YdI iter YLs u ->YzS iter) ->exists iter p len base key,reached YdI iter YLs u/\reached QG.entry_call start YdI iter/\ extra.OPT_MMAP(eval iter)decode_args=Some[ValWord p;ValWord len] /\Yn iter base/\ Ya u(strlit "tx")base/\Yl u base 152=panSem.Word key/\ (key=n2w 0 \/w2n p<=w2n key/\w2n key+27<=w2n base/\w2n key+20<=w2n p+w2n len) /\ (Yl u base 0=Word(n2w 4) ->w2n p<=w2n key) /\w2n YG<=w2n base/\exists next fp sp,YaI u next fp sp/\YbA next fp sp/\w2n base+400<=w2n next.
Proof.
intros M R Bounds;destruct(QcFj.YhlL start u M R)as(iter&ls&rv&last&At&Path&Enter&Run&Tx&G&Mem&Dom&I).
destruct(Bounds iter At Path)as(arr&n&j&pl&base&Arr&Ord&J&Rows&Aren&Hp&Fit).
pose proof(path_mapped _ _ _ _ M At)as Mi.
destruct Enter as(vs&Args&L&Tick);destruct(YhlK iter arr n j pl vs Arr Ord J Rows Args)as(p&len& -> &End).
assert(Fn:FLOOKUP Yi(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(Ym9,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mi)in L.
destruct(QcFh.YhlE(dec_clock iter)_ _ _ _ _ p len Fn L)as(P&Len).
assert(Ain:YZ(set_locals ls(dec_clock iter)))by(destruct Aren as(h&f&sp&Gs&Regions);exists h,f,sp;exact(conj Gs Regions)).
destruct(YhlG(set_locals ls(dec_clock iter))last rv p len base Mi Ain P Len Hp ltac:(lia)Run)as(key& -> &Cell&Safe&Typed).
destruct Aren as(old&fp&sp&Ptr&OrdA);unfold Yn in Hp;rewrite(proj1 Ptr)in Hp;injection Hp as<-.
destruct(Rows j J)as(q&bytes&_&_&Low&High).
destruct(YcqC(set_locals ls(dec_clock iter))last old fp sp _(n2w 0)Mi Ptr OrdA ltac:(change(0+8<=w2n old);lia)Run)as(next&Last&OrdN&Room&_).
exists iter,p,len,old,key;split;[exact Path|];split;[exact At|split;[exact Args|split;[apply Ptr|split;[exact Tx|split;[unfold Yl in*;rewrite Mem;exact Cell|]]]]].
split;[destruct Safe as[Zero|Range];[left;exact Zero|right;split;[lia|split;lia]]|split;[unfold Yl;rewrite Mem;exact Typed|split;[lia|]]].
exists next,fp,sp;split;[unfold YaI;rewrite G;exact Last|auto].
Qed.
Theorem YhlN {F}(start u:state 64 F):mapped start ->reached QG.entry_call start YLs u -> (forall iter,reached QG.entry_call start YdI iter ->reached YdI iter YLs u ->YzS iter) ->exists iter p len base key,reached YdI iter YLs u/\reached QG.entry_call start YdI iter/\ extra.OPT_MMAP(eval iter)decode_args=Some[ValWord p;ValWord len] /\Yn iter base/\ Ya u(strlit "tx")base/\Yl u base 152=panSem.Word key/\ (key=n2w 0 \/w2n p<=w2n key/\w2n key+27<=w2n base/\w2n key+20<=w2n p+w2n len) /\ w2n YG<=w2n base/\exists next fp sp,YaI u next fp sp/\YbA next fp sp/\w2n base+400<=w2n next.
Proof.
intros M R Bounds;destruct(YhlM start u M R Bounds)as(iter&p&len&base&key&Path&At&Args&Hp&Tx&Cell&K&_&Rest).
exists iter,p,len,base,key;exact(conj Path(conj At(conj Args(conj Hp(conj Tx(conj Cell(conj K Rest))))))).
Qed.
Theorem YhlO {F}(start u:state 64 F):mapped start ->reached QG.entry_call start YLs u -> (forall iter,reached QG.entry_call start YdI iter ->reached YdI iter YLs u ->YzS iter) ->exists iter p len base key,reached YdI iter YLs u/\reached QG.entry_call start YdI iter/\ extra.OPT_MMAP(eval iter)decode_args=Some[ValWord p;ValWord len] /\Yn iter base/\ Ya u(strlit "tx")base/\Yl u base 152=panSem.Word key/\ (key=n2w 0 \/w2n p<=w2n key/\w2n key+27<=w2n base) /\ w2n YG<=w2n base/\exists next fp sp,YaI u next fp sp/\YbA next fp sp/\w2n base+400<=w2n next.
Proof.
intros M R Bounds;destruct(YhlN start u M R Bounds)as(iter&p&len&base&key&Path&At&Args&Hp&Tx&Cell&K&Rest).
exists iter,p,len,base,key;split;[exact Path|split;[exact At|split;[exact Args|split;[exact Hp|split;[exact Tx|split;[exact Cell|]]]]]].
split;[destruct K as[Zero|(Low&High&_)];auto|exact Rest].
Qed.
End QcFk.
Module QcFl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QZ QN QT QU QJ Qar.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbY QaX.
Import extra.
Import Qan.
Definition YhlP {F}(s:state 64 F)tx key:=Ya s(strlit "tx")tx/\Yl s tx 152=panSem.Word key/\ (key=n2w 0 \/w2n key+27<=w2n tx) /\w2n YG<=w2n tx/\ exists hp fp sp,YaI s hp fp sp/\YbA hp fp sp/\w2n tx+400<=w2n hp.
End QcFl.
Module QcFm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QU QG QJ Qak.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbY QaX.
Import extra.
Import Qdc.
Lemma YhlQ {F}(s en:state 64 F)tx:code s=Yi ->Ya s(strlit "tx")tx ->child_run YLs s Yaf en ->Ya en(strlit "tx")tx.
Proof.
intros C Tx Edge;unfold YLs in Edge;inversion Edge;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&A&L&_)end.
cbn[extra.OPT_MMAP loc eval]in A;rewrite Tx in A;destruct(FLOOKUP(locals s)(strlit "i"))as[i|]in A;[injection A as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "process_transaction")=Some([(strlit "tx",One);(strlit "index",One)],(Yaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <-|discriminate L].
reflexivity.
Qed.
End QcFm.
Module QcFn.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QZ Qae QN QT QU QQ Qac QG QJ Qak Qar.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbY QaX.
Import extra.
Import QaTl QhE.
Import asm.
Import lemmas.
Import QaJ QcFk QcFi QQK QUQ QcFl QcFm Qan.
Lemma YhlR {F}(s:state 64 F)p len:YzS s ->extra.OPT_MMAP(eval s)decode_args=Some[ValWord p;ValWord len] ->w2n YG<=w2n p.
Proof.
intros(arr&n&j&pl&base&Arr&I&J&Rows&_)Args.
destruct(Rows j J)as(ptr&size&P&L&Floor&Range).
assert(Pa:eval s YhlI=Some(ValWord(arr+n2w(16*j))%w)).
{ change(eval s(indexed_address(strlit "ptxs")(strlit "i")16)=Some(ValWord(arr+n2w(16*j))%w));rewrite(YuY s _ _ arr(n2w j)16 Arr I);unfold YgU;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
change(extra.OPT_MMAP(eval s)[panLang.Load One YhlI;panLang.Load One YhlJ]=Some[ValWord p;ValWord len])in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One YhlI))as[a|]eqn:A;[|discriminate].
destruct(eval s(panLang.Load One YhlJ))as[b|];[|discriminate].
rewrite(YcgC s _ _ _ _ Pa P A)in Args;injection Args as ->_;exact Floor.
Qed.
Theorem YhlS {F}(start en:state 64 F)lower(floor:N):mapped start ->reached QG.entry_call start Yaf en ->lower<=clock en -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdI iter ->YzS iter/\forall hp,Yn iter hp ->floor<=w2n hp) ->exists tx key,floor<=w2n tx/\YhlP en tx key/\aligned 3 tx/\(key=n2w 0 \/w2n YG<=w2n key).
Proof.
intros M R Cut Bounds;destruct(Ycp7 start en M R)as(u&At&Edge&G&Mem&Dom&I).
pose proof(Yay _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge))as Tu.
assert(OnPath:forall iter,reached QG.entry_call start YdI iter ->reached YdI iter YLs u ->YzS iter/\forall hp,Yn iter hp ->floor<=w2n hp).
{ intros iter Site To;apply Bounds;[pose proof(Yay _ _ _ _ To);lia|exact Site]. }
destruct(YhlO start u M At(fun iter Site To=>proj1(OnPath iter Site To)))as(iter&p&len&tx&key&To&Site&Args&Hp&Tx&Cell&K&Low&hp&fp&sp&Ptr&Ord&Fit).
destruct(OnPath iter Site To)as(Bd&Size).
pose proof(YhlR iter p len Bd Args)as Floor.
assert(Al:aligned 3 tx).
{ destruct Bd as(arr&n&j&pl&base&_&_&_&_& (h&f&sp0&P&O) &_).
unfold Yn in Hp;rewrite(proj1 P)in Hp;injection Hp as<-;exact(proj1(proj2(proj2(proj2(proj2(proj2 O)))))). }
exists tx,key;split;[exact(Size tx Hp)|];split;[|split;[exact Al|]];[|destruct K as[Zero|Range];[left;exact Zero|right;lia]].
split;[exact(YhlQ u en tx(proj1(path_mapped _ _ _ _ M At))Tx Edge)|].
split;[unfold Yl in*;rewrite Mem;exact Cell|split;[destruct K;[now left|right;lia]|split;[exact Low|]]].
exists hp,fp,sp;split;[unfold YaI;rewrite G;exact Ptr|auto].
Qed.
Theorem YhlT {F}(start en:state 64 F)lower tx:mapped start ->reached QG.entry_call start Yaf en ->lower<=clock en -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdI iter ->YzS iter) ->Ya en(strlit "tx")tx ->Yl en tx 152=panSem.Word(n2w 0) ->Yl en tx 0<>panSem.Word(n2w 4).
Proof.
intros M R Cut Input Name Zero Is4.
destruct(Ycp7 start en M R)as(u&At&Edge&G&Mem&Dom&I).
pose proof(Yay _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge))as Tu.
assert(Bounds:forall iter,reached QG.entry_call start YdI iter ->reached YdI iter YLs u ->YzS iter).
{ intros iter Site To;apply Input;[pose proof(Yay _ _ _ _ To);lia|exact Site]. }
destruct(YhlM start u M At Bounds)as(iter&p&len&base&key&To&Site&Args&Hp&Tx&Cell&_&Typed&_).
pose proof(YhlQ u en base(proj1(path_mapped _ _ _ _ M At))Tx Edge)as Bound.
unfold Ya in Name,Bound;rewrite Name in Bound;injection Bound as<-.
unfold Yl in Zero,Is4,Cell,Typed;rewrite Mem in Zero,Is4.
rewrite Zero in Cell;injection Cell as<-.
specialize(Typed Is4);pose proof(YhlR iter p len(Bounds iter Site To)Args)as Floor.
change(w2n p<=0)in Typed;change(w2n YG)with 2701132496 in Floor;lia.
Qed.
End QcFn.
Module QcFo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae QN QT QQ QG QJ Qak.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbY QaX QVe QaR QbP Qab Qai QLq Qxa Qiz QpL QSh Qcc.
Import alignment.
Import Qpj QcFn QcFl QQK Qan.
Section Guarded.
Context {F:Type}(start first:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64).
Local Abbreviation guard:=(Ygx first bo arr pl rows n bs ws).
Hypothesis M:mapped start.
Hypothesis B:base_addr start=n2w sourceBase.
Hypothesis U:YB QG.entry_call start lower.
Hypothesis P:YA QG.entry_call start lower.
Hypothesis Seed:forall init,reached QG.entry_call start(Seq Yet YfC)init ->guard init.
Hypothesis Body:forall u v rv,reached QG.entry_call start Yaf u ->evaluate(Yaf,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->guard u ->guard v.
Lemma YhlU iter:reached QG.entry_call start YdI iter ->lower<=clock iter ->guard iter.
Proof.
intros At Cut;destruct(YkS _ _ _ _ _(proj1 transaction_loop_origins)(proj1 M)At eq_refl)as(head&Loop&Edge).
inversion Edge;subst.
destruct(Ycoz start head M Loop)as(init&j&R&Hist).
apply(Yevl first bo arr pl rows n bs ws head(dec_clock head)eq_refl).
refine(YefA start lower guard(Yevl first bo arr pl rows n bs ws)_ Body init head j M R Hist _(Seed init R)).
- intros u v rv Site Run T(Mu& [Out Cat] &Word&Rows).
pose proof(evaluate_clock _ _ _ _ Run)as Time.
destruct(YeiX start u v lower bs pl rows n bo arr ws rv M B U P T Site Run(Cat ws eq_refl)Rows)as(E&End).
split;[exact(YI _ _ _ _ Run Mu)|split;[split|exact(conj(eq_trans E Word)End)]].
+exact(YeYO start u v lower rv bo arr(n2w 0)M B U P ltac:(lia)Site Run Out).
+intros c C;exact(YeAM start u v lower rv bo arr pl rows n bs c M B U P T Site Run(Cat c C)).
- change(lower<=clock head-1)in Cut;lia.
Qed.
Theorem YhlV en:reached QG.entry_call start Yaf en ->lower<=clock en -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdI iter ->YzS iter) ->exists tx key,w2n arr+128<=w2n tx/\YhlP en tx key/\aligned 3 tx/\ (key=n2w 0 \/w2n YG<=w2n key).
Proof.
intros At Cut Input;apply(YhlS start en lower _ M At Cut).
intros iter Time Site;split;[exact(Input iter Time Site)|].
destruct(YhlU iter Site Time)as(_& [Out _] &_).
destruct Out as(h&buf&block&tab&_&_&_&_& (_&_& (top&Ptr&Bound) &_) &_).
intros hp H;unfold Yn in H;rewrite Ptr in H;injection H as<-;lia.
Qed.
End Guarded.
End QcFo.
Module QcFp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QQ QG QJ Qak.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbY QaX QVe QaR Qab Qai Qxa Qiz.
Import alignment.
Import Qpj QcFo.
Section Guarded.
Context {F:Type}(start first:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64).
Local Abbreviation guard:=(Ygx first bo arr pl rows n bs ws).
Hypothesis M:mapped start.
Hypothesis B:base_addr start=n2w sourceBase.
Hypothesis U:YB QG.entry_call start lower.
Hypothesis P:YA QG.entry_call start lower.
Hypothesis Seed:forall init,reached QG.entry_call start(Seq Yet YfC)init ->guard init.
Hypothesis Body:forall u v rv,reached QG.entry_call start Yaf u ->evaluate(Yaf,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->guard u ->guard v.
End Guarded.
End QcFp.
Module QcFq.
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
Import QU QaM Qak QJ.
Local Opaque evaluate Yi.
Import QaZ Q4U Qaa QQ QZ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 QaN QaI Qgn QfR Qar QaA QtJ QbL Qmz Qhz Qcx QTL Qa5m Qgb.
Import alignment.
Import QaX Qko QbJY Qb3b QdF Qa5l.
Definition YhlW:=Call(Some(None,None))(strlit "memzero")[Var Local tx_key;Const(n2w 400)]:prog 64.
Definition YhlX off k:=Store(increment tx_key(n2w off))(Var Local k):prog 64.
Example clear_to_extent:YRj=Seq YhlW(Seq(YhlX 384(strlit "p"))(Seq(YhlX 392(strlit "len"))Yfk4)).
Proof. reflexivity. Qed.
Theorem YhlY {F}(s t:state 64 F)tx hp fp sp:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Ya s tx_key tx ->aligned 3 tx ->w2n tx+400<=w2n hp ->evaluate(YhlW,s)=(None,t) ->globals t=globals s/\locals t=locals s/\Yav0 t tx 50.
Proof.
intros M A O T Al Fit E.
destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&v&mid&Args&Look&Run&_& ->).
cbn[OPT_MMAP eval]in Args;rewrite T in Args;injection Args as<-.
destruct(Y7s s mid 400 tx pc ls sh v ltac:(vm_compute;reflexivity)eq_refl(proj1 M)Look Al ltac:(pose proof(w2n_lt hp);lia)Run)as(G&_).
split;[exact G|split;[reflexivity|]].
unfold lookup_code in Look;rewrite(proj1 M),YYE in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
refine(YavB 400(set_locals(FEMPTY|++ [(strlit "dst",ValWord tx);(strlit "n",ValWord(n2w 400))])(dec_clock s))mid tx v ltac:(vm_compute;reflexivity)eq_refl _ _ Al ltac:(pose proof(w2n_lt hp);lia)Run).
Unshelve. all:unfold Ya;change(locals(set_locals _ _))with(FEMPTY|+ (strlit "dst",ValWord tx) |+ (strlit "n",ValWord(n2w 400)));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YhlZ {F}(s b:state 64 F)tx hp fp sp ptr len:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Ya s tx_key tx ->aligned 3 tx ->w2n tx+400<=w2n hp ->Ya s(strlit "p")ptr ->Ya s(strlit "len")len ->caller_path(Yfv "lst")YbDW b YRj s ->forall off,off=208 \/off=216 ->Yl b tx off=panSem.Word(n2w 0).
Proof.
intros M A O T Al Fit Ptr Len Path off Which;rewrite clear_to_extent in Path.
destruct(path_seq _ _ _ _ _ _ Path eq_refl)as(u&Clear&Q).
destruct(path_seq _ _ _ _ _ _ Q eq_refl)as(v&PutP&Q1).
destruct(path_seq _ _ _ _ _ _ Q1 eq_refl)as(w&PutN&Tail).
destruct(YhlY s u tx hp fp sp M A O T Al Fit Clear)as(Gu&Lu&Zero).
assert(Tu:Ya u tx_key tx)by(unfold Ya;rewrite Lu;exact T).
assert(Pu:Ya u(strlit "p")ptr)by(unfold Ya;rewrite Lu;exact Ptr).
destruct(YbQ u v _(Var Local(strlit "p"))_ ptr(Ybg _ _ _(n2w 384)Tu)Pu PutP)as(_&_&Kp).
destruct(Ybm _ _ _ _ PutP)as(Lv&Gv).
assert(Tv:Ya v tx_key tx)by(unfold Ya;rewrite Lv;exact Tu).
assert(Nv:Ya v(strlit "len")len)by(unfold Ya;rewrite Lv,Lu;exact Len).
destruct(YbQ v w _(Var Local(strlit "len"))_ len(Ybg _ _ _(n2w 392)Tv)Nv PutN)as(_&_&Kn).
destruct(Ybm _ _ _ _ PutN)as(Lw&Gw).
assert(Tw:Ya w tx_key tx)by(unfold Ya;rewrite Lw;exact Tv).
assert(Aw:YaI w hp fp sp)by(unfold YaI;rewrite Gw,Gv,Gu;exact A).
assert(Mw:mapped w)by exact(YI _ _ _ _ PutN(YI _ _ _ _ PutP(YI _ _ _ _ Clear M))).
destruct(YfM _ _ _ _ _ Tail)as(z&Run&Same).
destruct(Yfk5 w z tx hp fp sp Mw Aw O Tw ltac:(intros x sh Bad;discriminate)Fit Run)as(_&Keep).
assert(Off:w2n(tx+n2w off)%w=w2n tx+off)by(apply Yo;pose proof(w2n_lt hp);lia).
unfold Yl;rewrite<-(f_equal fst Same:memory z=memory b),(Keep(tx+n2w off)%w ltac:(lia)ltac:(lia)),Kn,Kp.
- destruct Which as[->| ->];[exact(Zero 26 ltac:(lia))|exact(Zero 27 ltac:(lia))].
- intro E;apply(f_equal w2n)in E;rewrite Off,Yo in E by(pose proof(w2n_lt hp);lia);lia.
- intro E;apply(f_equal w2n)in E;rewrite Off,Yo in E by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcFq.
Module QcFr.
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
Import Qam QN QT.
Open Scope N_scope.
Import QU QaM Qak Qa5 QJ.
Local Opaque evaluate Yi.
Import QaZ Qaa QQ QfA Qaj Qba QZ.
Import Parameters SourceSemantics.
Import Qad Qax ProtectedGlobal.
Import Q6R Q75 QWJ Qa6 QaN Qgn QhT QfR Qar Q6g QtJ QbL Q9A QAj Qmz Qa0b Qx5 QaWL QaO Qb3b QZO.
Example nfields_range:pvrange(strlit "nfields")(Yfv "lst")YRj 0 18446744073709551615=Some(9,14).
Proof. vm_compute;reflexivity. Qed.
Import QcFq.
Theorem Yhla {F}(s t:state 64 F)rv hp0 fp0 sp0 src n:mapped s ->YaI s hp0 fp0 sp0 ->YbA hp0 fp0 sp0 ->Ya s(strlit "p")src ->Ya s(strlit "len")n ->w2n src+w2n n<=w2n hp0 ->evaluate(Yz1,s)=(Some(panSem.Return rv),t) ->exists(second last:state 64 F)tx h cnt fp sp,(forall off,off=208 \/off=216 ->Yl second tx off=panSem.Word(n2w 0)) /\reached Yz1 s YKE second/\ evaluate(YKE,second)=(Some(panSem.Return rv),last) /\Yx t=Yx last/\mapped second/\ Ya second(strlit "tx")tx/\w2n tx+400<=w2n h/\ FLOOKUP(locals second)(strlit "lst")=Some(panSem.RStruct[ValWord h;ValWord cnt]) /\ YsE second h(w2n cnt)(w2n src)(w2n src+w2n n) /\w2n src+w2n n<=w2n h/\ YaI second(Yab h(n2w(w2n cnt*16)))fp sp/\YbA(Yab h(n2w(w2n cnt*16)))fp sp/\ w2n h+w2n cnt*16<=w2n(Yab h(n2w(w2n cnt*16))) /\ (forall w,Ya second(strlit "nfields")w ->9<=w2n w<=14).
Proof.
intros M P0 O0 Ps Ls Room E.
assert(Arenas:YZ s)by(exists hp0,fp0,sp0;split;[exact P0|exact O0]).
assert(Nz:n<>n2w 0).
{ destruct rlp_decoder_shape as(er&ea&shb&eb&Sh);pose proof E as E0;rewrite Sh in E0.
destruct(YOa _ _ _ _ _ _ _ E0)as(G0&_);intro Z;subst n.
cbn[eval]in G0;unfold Ya in Ls;rewrite Ls in G0;cbn[ValWord asm.word_cmp]in G0.
rewrite bool_decide_eq_true_2 in G0 by reflexivity;injection G0 as G0;vm_compute in G0;discriminate G0. }
destruct decoder_prefix_checks as(First&Second&Third&Heap2&Heap3).
destruct(Yhc _ _ _ _ tx_alloc_keys _ _ _ _ _(reached_root _ s)E)as(a&z&Path1&R1&Slots1&Bind1).
destruct(Ysl _ _ _ _ _ Path1 _ _ Bind1)as(end1&End1&Mem1);rewrite E in End1;injection End1 as<-.
destruct(YbD6 _ _ _ _ _ _(@YbDS F)Path1 First M Arenas)as(tx&fp&sp&P&O).
pose proof(YbDX _ _ _ _ _ Path1(proj1 M)tx_alloc_heap)as H0.
assert(Htx:tx=hp0).
{ pose proof(proj1 P)as H;change(FLOOKUP(globals a)heap_key=Some(ValWord tx))in H;rewrite H0 in H;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord tx))in H;rewrite(proj1 P0)in H;injection H;auto. }
subst tx.
assert(Ma:mapped a)by(split;[rewrite(YlT _ _ _ _ R1);apply M|rewrite(YbJ _ _ _ _ R1);apply M]).
assert(Pa:Ya a(strlit "p")src)by(unfold Ya;rewrite(Slots1 _(or_introl eq_refl));exact Ps).
assert(La:Ya a(strlit "len")n)by(unfold Ya;rewrite(Slots1 _(or_intror(or_introl eq_refl)));exact Ls).
destruct(Yzh _ _ _ _ _ _ _ _ _ _ R1 Bind1)as(vs&pc&ls&rt&v&allocated&z1&Args&L&_&Alloc&R2&Tail).
cbn[OPT_MMAP eval]in Args;injection Args as<-;rewrite(proj1 Ma)in L.
destruct(YAC _ _ _ _(dec_clock a)allocated hp0 fp sp v(proj1 Ma)P O L Alloc)as(-> &RoomT&P1&O1&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st)in*end.
assert(M1:mapped first)by exact(YI _(set_locals ls(dec_clock a))_ _ Alloc Ma).
assert(T1:Ya first(strlit "tx")hp0)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(P1p:Ya first(strlit "p")src)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pa).
assert(L1p:Ya first(strlit "len")n)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact La).
destruct(Yhc _ _ _ _ slices_decoder_path _ _ _ _ _ R2 Tail)as(b&z2&Path2&Rb&Slots&Bind2).
assert(Zero:forall off,off=208 \/off=216 ->Yl b hp0 off=panSem.Word(n2w 0)).
{ refine(YhlZ first b hp0(Yab hp0(n2w 400))fp sp src n M1 P1 O1 T1(proj1(proj2(proj2(proj2(proj2(proj2 O))))))_ P1p L1p Path2).
exact RoomT. }
assert(Mb:mapped b)by(split;[rewrite(YlT _ _ _ _ Rb);apply M|rewrite(YbJ _ _ _ _ Rb);apply M]).
destruct(YbD6 _ _ _ _ _ _(@YbDS F)Path2 Second M1(ex_intro _ _(ex_intro _ _(ex_intro _ _(conj P1 O1)))))as(h&f&sp' &Pb&Ob).
pose proof(YbDX _ _ _ _ _ Path2(proj1 M1)Heap2)as H1.
assert(Hh:h=Yab hp0(n2w 400)).
{ pose proof(proj1 Pb)as H;change(FLOOKUP(globals b)heap_key=Some(ValWord h))in H;rewrite H1 in H;change(FLOOKUP(globals allocated)(strlit "heap_ptr")=Some(ValWord h))in H;rewrite(proj1 P1)in H;injection H;auto. }
assert(Tb:Ya b(strlit "tx")hp0)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact T1).
pose proof(YfXe(strlit "nfields")_ _ _ _ _ Path2 0 18446744073709551615 9 14 nfields_range ltac:(intros w _;pose proof(w2n_lt w);change(dimword 64)with 18446744073709551616 in*;lia))as NFb.
  destruct after_tx_alloc_shape as(mr&ma&s1a&s1b&s2a&s2b&e1&sh1&sh2&e2&sh3&e3&g1&rest1&g2&er&ea&st3a&st3b&eg&ega&Sh2&Fp&Fl&Fr&_).
pose proof Path2 as Q;rewrite Sh2 in Q.
destruct(path_seq _ _ _ _ _ _ Q eq_refl)as(u1&Mz&Q1).
destruct(path_seq _ _ _ _ _ _ Q1 eq_refl)as(u2&St1&Q2).
destruct(path_seq _ _ _ _ _ _ Q2 eq_refl)as(u3&St2&Q3).
destruct(path_dec _ _ _ _ _ _ _ _ Q3 eq_refl)as(v1&_&Q4).
destruct(path_dec _ _ _ _ _ _ _ _ Q4 eq_refl)as(v2&_&Q5).
destruct(path_dec _ _ _ _ _ _ _ _ Q5 eq_refl)as(v3&_&Q6).
destruct(path_seq _ _ _ _ _ _ Q6 eq_refl)as(y&Disp&Q7).
destruct(path_seq _ _ _ _ _ _ Q7 eq_refl)as(y2&St3&Q8).
destruct(path_seq _ _ _ _ _ _ Q8 eq_refl)as(y3&Gd&Q9).
pose proof(YUv _ _ _ _ Q9 slices_marked)as ->.
pose proof(guard_skip _ _ _ _ _ Gd)as ->.
assert(Pu1:Ya u1(strlit "p")src)by(unfold Ya;rewrite(QaO.Ybf _ _ Fp _ _ _ Mz Logic.I);exact P1p).
assert(Lu1:Ya u1(strlit "len")n)by(unfold Ya;rewrite(QaO.Ybf _ _ Fl _ _ _ Mz Logic.I);exact L1p).
destruct(Ybm _ _ _ _ St1)as(K1&_);destruct(Ybm _ _ _ _ St2)as(K2&_).
destruct(Ybm _ _ _ _ St3)as(K3&_).
assert(Mu3:mapped u3)by exact(YI _ _ _ _ St2(YI _ _ _ _ St1(YI _ _ _ _ Mz M1))).
lazymatch type of Disp with evaluate(_,?st)=_=>set(x:=st)in Disp end.
assert(Px:Ya x(strlit "p")src)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,K2,K1;exact Pu1).
assert(Lx:Ya x(strlit "len")n)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,K2,K1;exact Lu1).
destruct(YenN x y src n g1 rest1 g2 er ea Mu3 Px Lx Fr Disp)as(st&rm&tv&Ty&Fs&Cases).
assert(Tb2:FLOOKUP(locals y2)(strlit "top")=Some tv)by(rewrite K3;exact Ty).
pose proof(w2n_lt hp0)as Hfit.
assert(Ends:w2n st+w2n rm=w2n src+w2n n/\w2n src<=w2n st).
{ assert(N1:1<=w2n n)by(destruct(N.eq_dec(w2n n)0)as[Z|];[exfalso;apply Nz;rewrite<-(n2w_w2n n),Z;reflexivity|lia]).
destruct Cases as[(-> & ->)|(-> & ->)];[|split;lia].
rewrite Yo by lia.
rewrite word_sub_w2n by(apply WORD_LS;change(w2n(n2w 1:word 64))with 1;lia);change(w2n(n2w 1:word 64))with 1;split;lia. }
destruct(YaAt st rm tv Fs ltac:(lia))as(flag&ta&tm& -> &Lo&Sum).
  destruct(Yzh _ _ _ _ _ _ _ _ _ _ Rb Bind2)as(args&fn&params&sh&out&mid&z3&SliceArgs&Look&_&Slices&R3&Body).
cbn[extra.OPT_MMAP eval]in SliceArgs;rewrite Tb2 in SliceArgs;cbn in SliceArgs;injection SliceArgs as<-.
pose proof Look as Look';change YbBT with(strlit "rlp_list_to_slices")in Look';unfold lookup_code in Look';rewrite(proj1 Mb),slices_lookup in Look'.
destruct(_&&_)%bool in Look';[injection Look' as<- <- <-|discriminate Look'].
lazymatch type of Slices with evaluate(_,?st)=_=>set(c:=st)in Slices end.
assert(Pc:Ya c(strlit "p")ta)by(unfold c,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Lc:Ya c(strlit "len")tm)by(unfold c,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
subst h;change(w2n(n2w 400:word 64))with 400 in RoomT.
destruct(YcmF c mid _ f sp' ta tm out Mb Pb Ob Pc Lc ltac:(lia)Slices)as(cnt& -> &D).
destruct(YbBj c mid _ f sp' _ Mb Pb Ob Slices)as(cnt' &Eq&_&SliceRoom&P2&O2& (_&_&Old) &_).
injection Eq as<-.
lazymatch type of Body with evaluate(_,?st)=_=>set(second:=st)in*end.
assert(M2:mapped second)by exact(YI _ c _ _ Slices Mb).
destruct(Ysl _ _ _ _ _ Path2 _ _ Bind2)as(ex2&E2&MG2);rewrite Tail in E2;injection E2 as<-.
destruct(Ybc _ _ _ _ _ _ _ _ Bind1)as(vs' &pc' &ls' &rt' &v' &mid' &z' &A' &L' &Call' &Tail' & ->).
cbn[OPT_MMAP eval]in A';injection A' as<-;rewrite(proj1 Ma),L in L';injection L' as<- <- <-;rewrite Alloc in Call';injection Call' as<- <-;fold first in Tail';rewrite Tail in Tail';injection Tail' as<-.
destruct(Ybc _ _ _ _ _ _ _ _ Bind2)as(args' &fn' &params' &sh' &out' &mid' &z' &A' &L' &Call' &End' & ->).
cbn[extra.OPT_MMAP eval]in A';rewrite Tb2 in A';cbn in A';injection A' as<-.
rewrite(proj1 Mb)in L',Look;rewrite Look in L';injection L' as<- <- <-.
pose proof(eq_trans(eq_sym Call')Slices)as Same;injection Same as -> ->;fold second in End';rewrite Body in End';injection End' as<-.
exists second,z3,hp0,(Yab hp0(n2w 400)),cnt,f,sp';split.
{ intros off Qoff;change(memory mid(hp0+n2w off)%w=panSem.Word(n2w 0)).
rewrite Old;[exact(Zero off Qoff)|rewrite Yo by(pose proof(w2n_lt(Yab hp0(n2w 400)));lia);lia]. }
split;[exact R3|split;[exact Body|split;[exact(eq_trans Mem1 MG2)|split;[exact M2|]]]].
split;[unfold second,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb|].
split;[lia|split;[unfold second;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|]].
assert(W1:w2n src<=w2n ta)by lia;assert(W2:w2n ta+w2n tm<=w2n src+w2n n)by lia.
split;[exact(YenO second _ _ _ _ _ _ D W1 W2)|split;[lia|split;[exact P2|split;[exact O2|split;[exact SliceRoom|]]]]].
intros w W;apply NFb;unfold second,Ya in W;cbn[set_var set_locals locals]in W;rewrite FLOOKUP_UPDATE in W;exact W.
Qed.
End QcFr.
Module QcFs.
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
Import QU QaM Qdc QJ.
Local Opaque evaluate Yi.
Import QaB QbB QaZ QQ Qdb QhE QZ.
Import Parameters SourceSemantics.
Import QYm Qad Qax ProtectedGlobal.
Import Q6R Q75 QWJ Qa6 QaN QaI Qn5.
Lemma Yhlb p i:w2n p+w2n i*24+24<=dimword 64 -> (YgU p i 24+n2w 8)%w<>(YgU p i 24+n2w 0)%w/\(YgU p i 24+n2w 16)%w<>(YgU p i 24+n2w 0)%w.
Proof.
intros Room;pose proof(YbC6 p i 0 Room ltac:(lia))as A0;pose proof(YbC6 p i 8 Room ltac:(lia))as A8;pose proof(YbC6 p i 16 Room ltac:(lia))as A16.
split;intro Eq;[rewrite Eq in A8|rewrite Eq in A16];lia.
Qed.
  Lemma Yhlc {F} (s t:state 64 F)p i addr keys count:Ya s(strlit "recs")p ->Ya s(strlit "i")i ->Ya s(strlit "addr")addr ->Ya s(strlit "keys")keys ->eval s YXy=Some(ValWord count) ->w2n p+w2n i*24+24<=dimword 64 ->evaluate(YbB1,s)=(None,t) ->memory t(YgU p i 24+n2w 0)%w=panSem.Word addr.
Proof.
intros P I Address Keys Count Room E;destruct(YdW _ _ _ _ _ _ E)as(base&last&A&Rest& ->).
change(eval s(indexed_address(strlit "recs")(strlit "i")24)=Some base)in A;rewrite(YuY _ _ _ _ _ _ P I)in A;injection A as<-.
lazymatch type of Rest with evaluate(_,?st)=_=>set(start:=st)in*end.
destruct(Ya2 _ _ _ _ Rest)as(u&First&T);destruct(Ya2 _ _ _ _ T)as(v&Second&Remaining).
destruct(Ya2 _ _ _ _ Remaining)as(z&Third&End).
assert(R:Ya start(strlit "rec")(YgU p i 24))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Addr:Ya start(strlit "addr")addr)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Address).
pose proof(proj1(Ybm _ _ _ _ First))as Lu;pose proof(proj1(Ybm _ _ _ _ Second))as Lv.
assert(Ru:Ya u(strlit "rec")(YgU p i 24))by(unfold Ya;rewrite Lu;exact R).
assert(Rv:Ya v(strlit "rec")(YgU p i 24))by(unfold Ya;rewrite Lv;exact Ru).
assert(K:Ya u(strlit "keys")keys)by(unfold Ya;rewrite Lu;unfold start;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Keys).
assert(Ct:eval v YXy=Some(ValWord count))by(rewrite(YbB7 v s ltac:(rewrite Lv,Lu;unfold start;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity));exact Count).
destruct(YbQ _ _ _(loc "addr")_ addr(Ybg _ _ _(n2w 0)R)Addr First)as(_&W0&_).
destruct(YbQ _ _ _(loc "keys")_ keys(Ybg _ _ _(n2w 8)Ru)K Second)as(_&_&F8).
destruct(YbQ _ _ _ _ _ _(Ybg _ _ _(n2w 16)Rv)Ct Third)as(_&_&F16).
destruct(YcZ _ _ _ _ End)as(new&_& ->).
destruct(Yhlb p i Room)as(D8&D16).
change(memory z(YgU p i 24+n2w 0)%w=panSem.Word addr).
rewrite F16 by(intro Eq;apply D16;symmetry;exact Eq);rewrite F8 by(intro Eq;apply D8;symmetry;exact Eq);exact W0.
Qed.
Theorem Yhld {F} (s t:state 64 F)p i addr:mapped s ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->Ya s(strlit "addr")addr ->w2n p+w2n i*24+24<=dimword 64 ->evaluate(YbB0,s)=(None,t) ->memory t(YgU p i 24+n2w 0)%w=panSem.Word addr.
Proof.
intros M P I Address Room E.
destruct(Yhp _ _ _ _ _ _ _ E)as(args&pc&ls&sh&val&mid&last&Args&Look&Call&Body& ->).
change(OPT_MMAP(eval s)[Panop Mul[YXy;Const(n2w 32)]]=Some args)in Args;cbn[OPT_MMAP eval]in Args.
destruct(eval s YXy)as[[[count]| |]|]eqn:Count;try discriminate Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yez in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(child:=st)in*end.
assert(Size:Ya child(strlit "n")(count*n2w 32)%w)by(unfold child,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdX child mid _ _(proj1 M)Size Call)as(base&_&_&_& -> &_&_).
rewrite keys_shape in Body;destruct(YdW _ _ _ _ _ _ Body)as(v&u& [= <-] &Both& ->).
lazymatch type of Both with evaluate(_,?st)=_=>set(start:=st)in*end.
destruct(Ya2 _ _ _ _ Both)as(z&Loop&Finish).
assert(K:Ya start(strlit "keys")base)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Ns:eval start YXy=Some(ValWord count))by(rewrite(YbB7 start s ltac:(unfold start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity));exact Count).
assert(Kept:forall k,QaO.framed k copy_keys=true ->FLOOKUP(locals z)k=FLOOKUP(locals start)k)by(intros k Ok;exact(QaO.Ybf k copy_keys Ok _ _ _ Loop Logic.I)).
change(memory u(YgU p i 24+n2w 0)%w=panSem.Word addr);apply(Yhlc z u p i addr base count);try assumption.
- unfold Ya;rewrite(Kept(strlit "recs")eq_refl);unfold start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P.
- unfold Ya;rewrite(Kept(strlit "i")eq_refl);unfold start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact I.
- unfold Ya;rewrite(Kept(strlit "addr")eq_refl);unfold start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Address.
- unfold Ya;rewrite(Kept(strlit "keys")eq_refl);exact K.
- rewrite(YbB7 z start(Kept YbAy eq_refl));exact Ns.
Qed.
Import Qa0a Qx5 QaWL QbJL Qar.
Lemma Yhle {F} g eid arg tail(s t:state 64 F):evaluate(Seq(If g(Raise eid arg)panLang.Skip)tail,s)=(None,t) ->eval s g=Some(ValWord(n2w 0)) /\ evaluate(tail,s)=(None,t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|fs|nm fs]|]eqn:G;try discriminate E.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E.
- apply bool_decide_spec in Z;subst w;rewrite(evaluate_eqn panLang.Skip)in E;auto.
- rewrite(evaluate_eqn(Raise _ _))in E;cbn[evaluate_body]in E.
destruct(FLOOKUP _ _),(eval s arg);try discriminate E;destruct(_&&_)%bool;discriminate E.
Qed.
Definition Yhlf(off:N):exp 64:=if off=?0 then Op asm.Add[RField 0(Var Local(strlit "lst"));Panop Mul[Var Local(strlit "i");panLang.Const(n2w 16)]]else Op asm.Add[RField 0(Var Local(strlit "lst"));Panop Mul[Var Local(strlit "i");panLang.Const(n2w 16)];panLang.Const(n2w off)].
Definition Yhlg:list(exp 64):=[panLang.Load One(Yhlf 0);panLang.Load One(Yhlf 8)].
Example outer_shape:exists sh1 e1 a1 sh2 e2 a2 sh4 sla sh5 soa,YHa=DecCall(strlit "it")sh1(strlit "rlp_item")Yhlg(Seq(If(Cmp asm.NotEqual(RField 0(Var Local(strlit "it")))(panLang.Const(n2w 1)))(Raise e1 a1)panLang.Skip) (DecCall(strlit "ent")sh2(strlit "rlp_list_to_slices")[RField 1(Var Local(strlit "it"));RField 2(Var Local(strlit "it"))] (Seq(If(Cmp asm.NotEqual(RField 1(Var Local(strlit "ent")))(panLang.Const(n2w 2)))(Raise e2 a2)panLang.Skip) (DecCall(strlit "addr")One(strlit "tx_fixed_bytes")[RField 0(Var Local(strlit "ent"));panLang.Const(n2w 0);panLang.Const(n2w 20)] (DecCall(strlit "sl")sh4(strlit "tx_list_item")sla(DecCall(strlit "slots")sh5(strlit "rlp_list_to_slices")soa YbB0)))))).
Proof. do 10 eexists;reflexivity. Qed.
Lemma slices_lookup:FLOOKUP Yi(strlit "rlp_list_to_slices")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
  Theorem Yhlh {F}(s t:state 64 F)hp fp sp p i arr cnt lo hi:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->YsE s arr(w2n cnt)lo hi ->w2n i<w2n cnt ->hi<=w2n hp ->w2n p+w2n i*24+24<=dimword 64 ->evaluate(YHa,s)=(None,t) ->exists k,memory t(YgU p i 24+n2w 0)%w=panSem.Word k/\lo<=w2n k/\w2n k+20<=hi.
Proof.
intros M Ptr O P I Lst Desc Ic Hi Room E.
destruct outer_shape as(sh1&e1&a1&sh2&e2&a2&sh4&sla&sh5&soa&Shape);rewrite Shape in E.
pose proof(w2n_lt hp)as Hfit.
destruct(Yhp _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&u&Args&Look&Call&Body& ->).
destruct(Desc(w2n i)Ic)as(src&bytes& (Ps&Ls) &Low&_&Span);rewrite n2w_w2n in Ps,Ls.
assert(E0:eval s(Yhlf 0)=Some(ValWord(Ym7 arr i))).
{ cbn[Yhlf N.eqb eval extra.OPT_MMAP];rewrite Lst,I;unfold Ym7,YgU.
change(Some(ValWord(arr+(i*n2w 16+n2w 0))%w)=Some(ValWord(arr+i*n2w 16)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(E8:eval s(Yhlf 8)=Some(ValWord(Ym7 arr i+n2w 8)%w)).
{ cbn[Yhlf N.eqb eval extra.OPT_MMAP];rewrite Lst,I;unfold Ym7,YgU.
change(Some(ValWord(arr+(i*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord((arr+i*n2w 16)+n2w 8)%w));rewrite(proj1 WORD_ADD_0),WORD_ADD_ASSOC;reflexivity. }
unfold Yhlg in Args;cbn[extra.OPT_MMAP]in Args.
destruct(eval s(panLang.Load One(Yhlf 0)))as[va|]eqn:R in Args;[|discriminate].
destruct(eval s(panLang.Load One(Yhlf 8)))as[vb|]eqn:S in Args;[injection Args as<-|discriminate].
destruct(Yg4 _ _ _ R)as(a0& ->);destruct(Yg4 _ _ _ S)as(b0& ->).
pose proof(YmE _ _ _ _ E0 R)as W;rewrite Ps in W;injection W as<-.
pose proof(YmE _ _ _ _ E8 S)as W;rewrite Ls in W;injection W as<-.
rewrite(proj1 M)in Look.
destruct(YaAo src bytes val hi(YaAn src bytes pc ls rt(dec_clock s)z val M Look Call)Span ltac:(lia))as(tag&payload&size&total& -> &Above&_&_&_&Fit).
assert(Low0:w2n(n2w 0:word 64)+8<=w2n hp)by(change(8<=w2n hp);pose proof(proj1 O)as H;unfold sourceBase in H;lia).
destruct(YbBv(strlit "rlp_item")_ pc ls rt(set_locals ls(dec_clock s))z _(n2w 0)ltac:(vm_compute;reflexivity)Look M Call _ _ _ Ptr O Low0)as(n1&P1&O1&G1&_).
pose proof(YI _ _ _ _ Call M)as M1.
lazymatch type of Body with evaluate(_,?st)=_=>set(st1:=st)in Body end.
destruct(Yhle _ _ _ _ _ _ Body)as(_&Body1).
destruct(Yhp _ _ _ _ _ _ _ Body1)as(vs2&pc2&ls2&rt2&val2&z2&u2&Args2&Look2&Call2&Body2& ->).
assert(Ia:FLOOKUP(locals st1)(strlit "it")=Some(panSem.RStruct[ValWord tag;ValWord payload;ValWord size;ValWord total]))by(unfold st1;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[extra.OPT_MMAP eval]in Args2;rewrite Ia in Args2;cbn in Args2;injection Args2 as<-.
assert(C1:code st1=Yi)by exact(proj1 M1).
unfold lookup_code in Look2;rewrite C1,slices_lookup in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- <-|discriminate Look2].
lazymatch type of Call2 with evaluate(_,?st)=_=>set(c2:=st)in Call2 end.
assert(Pp:Ya c2(strlit "p")payload)by(unfold c2,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Pl:Ya c2(strlit "len")size)by(unfold c2,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcmF c2 z2 n1 fp sp payload size val2 M1 P1 O1 Pp Pl ltac:(lia)Call2)as(cnt2& -> &D2).
pose proof(YI _ _ _ _ Call2 M1)as M2.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(st2:=st)in Body2 end.
destruct(Yhle _ _ _ _ _ _ Body2)as(G2&Body3).
assert(Ea:FLOOKUP(locals st2)(strlit "ent")=Some(panSem.RStruct[ValWord n1;ValWord cnt2]))by(unfold st2;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Two:cnt2=n2w 2).
{ cbn[eval]in G2;rewrite Ea in G2;cbn[ValWord asm.word_cmp]in G2;destruct(decide(cnt2=n2w 2))as[Eq|Ne];[exact Eq|].
change(Some(ValWord(if negb(bool_decide(cnt2=n2w 2))then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G2.
destruct(bool_decide(cnt2=n2w 2))eqn:Z in G2;[apply bool_decide_spec in Z;contradiction|discriminate G2]. }
subst cnt2.
destruct(D2 0 ltac:(change(w2n(n2w 2:word 64))with 2;lia))as(p0&n0&Dz&L0&_&S0).
destruct(Yhp _ _ _ _ _ _ _ Body3)as(vs3&pc3&ls3&rt3&val3&z3&u3&Args3&Look3&Call3&Body4& ->).
cbn[extra.OPT_MMAP eval]in Args3;rewrite Ea in Args3;cbn in Args3;injection Args3 as<-.
assert(C2:code st2=Yi)by exact(proj1 M2).
unfold lookup_code in Look3;rewrite C2,YadW in Look3;destruct(_&&_)%bool in Look3;[injection Look3 as<- <- <-|discriminate Look3].
lazymatch type of Call3 with evaluate(_,?st)=_=>set(c3:=st)in Call3 end.
assert(Ar:Ya c3(strlit "arr")n1)by(unfold c3,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ix:Ya c3(strlit "i")(n2w 0))by(unfold c3,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Wd:Ya c3(strlit "width")(n2w 20))by(unfold c3,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Dc:descriptor c3 n1(n2w 0)p0 n0)by exact Dz.
destruct(Yfjd c3 z3 n1(n2w 0)p0 n0(n2w 20)(w2n payload+w2n size)val3 M2 Ar Ix Wd Dc S0 ltac:(lia)Call3)as(key& -> &K0&K20).
pose proof(YI _ _ _ _ Call3 M2)as M3.
lazymatch type of Body4 with evaluate(_,?st)=_=>set(st3:=st)in Body4 end.
destruct(Yhp _ _ _ _ _ _ _ Body4)as(vs4&pc4&ls4&rt4&val4&z4&u4&_&Look4&Call4&Body5& ->).
assert(M4:mapped z4).
{ rewrite(proj1 M3:code st3=Yi)in Look4;unfold lookup_code in Look4;destruct(FLOOKUP Yi _)as[[? [? ?]]|]in Look4;[|discriminate].
destruct(_&&_)%bool in Look4;[injection Look4 as<- _ _|discriminate];exact(YI _ _ _ _ Call4 M3). }
lazymatch type of Body5 with evaluate(_,?st)=_=>set(st4:=st)in Body5 end.
destruct(Yhp _ _ _ _ _ _ _ Body5)as(vs5&pc5&ls5&rt5&val5&z5&u5&_&Look5&Call5&Keys& ->).
assert(M5:mapped z5).
{ rewrite(proj1 M4:code st4=Yi)in Look5;unfold lookup_code in Look5;destruct(FLOOKUP Yi _)as[[? [? ?]]|]in Look5;[|discriminate].
destruct(_&&_)%bool in Look5;[injection Look5 as<- _ _|discriminate];exact(YI _ _ _ _ Call5 M4). }
lazymatch type of Keys with evaluate(_,?st)=_=>set(st5:=st)in Keys end.
assert(P5:Ya st5(strlit "recs")p)by(unfold st5,st4,st3,st2,st1,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P).
assert(I5:Ya st5(strlit "i")i)by(unfold st5,st4,st3,st2,st1,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact I).
assert(A5:Ya st5(strlit "addr")key)by(unfold st5,st4,st3,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(Yhld st5 u5 p i key M5 P5 I5 A5 Room Keys)as Wk.
change(w2n(n2w 20:word 64))with 20 in K20;exists key;split;[exact Wk|split;lia].
Qed.
End QcFs.
Module QcFt.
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
Import Qet QhS Qa1 QU QaM QJ.
Local Opaque evaluate Yi.
Import QaZ QfC Qaa QQ Qaj QhE.
Import Parameters SourceSemantics.
Import Qi6 QYm Qdx Qad Qax ProtectedGlobal.
Import Q75 QWJ Qa6 Qn5 Qa0a Qx5 QaWL Qar QcFs.
Lemma descriptors_frame {F}(s t:state 64 F)arr cnt lo hi:YsE s arr cnt lo hi ->w2n arr+cnt*16<dimword 64 -> (forall a,w2n arr<=w2n a ->w2n a+8<=w2n arr+cnt*16 ->memory t a=memory s a) ->YsE t arr cnt lo hi.
Proof.
intros D Fit Keep j J;destruct(D j J)as(p0&n0& (Pd&Nd) &R);exists p0,n0;split;[|exact R].
destruct(Yzv arr j 8)as(A0&A8).
assert(W0:w2n(Ym7 arr(n2w j))=w2n arr+j*16)by(rewrite A0;apply Yo;lia).
assert(W8:w2n(Ym7 arr(n2w j)+n2w 8)%w=w2n arr+(j*16+8))by(rewrite A8;apply Yo;lia).
split;[rewrite Keep by lia;exact Pd|rewrite Keep by lia;exact Nd].
Qed.
Lemma row_cell_number p j:w2n p+j*24+24<=dimword 64 ->w2n(YgU p(n2w j)24+n2w 0)%w=w2n p+j*24.
Proof.
intro Room;assert(Jw:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w;apply N.mod_small;lia).
pose proof(YbC6 p(n2w j)0 ltac:(rewrite Jw;lia)ltac:(lia))as B;rewrite Jw in B;lia.
Qed.
Theorem decoded_rows_keys {F} p(s t:state 64 F)i ws:decoded_rows p s i ws t ->forall hp fp sp arr cnt lo hi limit,mapped s ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->YaI s hp fp sp ->YbA hp fp sp ->YsE s arr(w2n cnt)lo hi ->hi<=w2n hp ->w2n i+list.LENGTH ws<=limit ->limit<=w2n cnt ->limit<=Yj3 16 ->w2n p+limit*24<=w2n hp ->w2n arr+w2n cnt*16<=w2n p -> (forall j,w2n i<=j ->j<w2n i+list.LENGTH ws ->exists k,memory t(YgU p(n2w j)24+n2w 0)%w=panSem.Word k/\lo<=w2n k/\w2n k+20<=hi) /\ (forall j,j<w2n i ->memory t(YgU p(n2w j)24+n2w 0)%w=memory s(YgU p(n2w j)24+n2w 0)%w).
Proof.
intro History;induction History;intros hp fp sp arr cnt lo hi limit M P I Lst Ptr O Desc Hi Size Lc Cap Region Below.
- split;[cbn[list.LENGTH];intros j A B;lia|reflexivity].
- cbn[list.LENGTH]in Size;pose proof(w2n_lt hp)as Fit.
assert(Small:Yj3 16<dimword 64)by(vm_compute;reflexivity).
assert(Inc:w2n(i+n2w 1)%w=w2n i+1)by(apply Yo;lia).
assert(RoomI:w2n p+w2n i*24+24<=dimword 64)by lia.
destruct(Yhlh(dec_clock s)u hp fp sp p i arr cnt lo hi M Ptr O P I Lst Desc ltac:(lia)Hi RoomI H)as(key&Wk&Kl&Kh).
destruct(YbC4(dec_clock s)_ _ _ _ M Ptr O H)as(next&At&Ord&Grow).
assert(Pu:Ya u(strlit "recs")p)by(unfold Ya;rewrite(QaO.Ybf(strlit "recs")YHa eq_refl _ _ _ H Logic.I);exact P).
assert(Lu:FLOOKUP(locals u)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]))by(rewrite(QaO.Ybf(strlit "lst")YHa eq_refl _ _ _ H Logic.I);exact Lst).
pose proof(Yhy(strlit "i")YHa 1 eq_refl(dec_clock s)i I)as Next;rewrite H in Next.
assert(Sep:forall cell,w2n cell<w2n p+w2n i*24 ->forall off,In off[0;8;16] ->cell<>(YgU p i 24+n2w off)%w).
{ intros cell L off Off Eq;assert(Sm:off<24)by(destruct Off as[<-|[<-|[<-|[]]]];lia).
pose proof(YbC6 p i off RoomI Sm)as B;rewrite<-Eq in B;lia. }
assert(Du:YsE u arr(w2n cnt)lo hi).
{ apply(descriptors_frame(dec_clock s)u arr(w2n cnt)lo hi Desc ltac:(lia)).
intros a A B;apply(YbBy(dec_clock s)u hp fp sp p i a M Ptr O P I);[apply Sep;lia|lia|exact H]. }
destruct(IHHistory next fp sp arr cnt lo hi limit(YI _(dec_clock s)_ _ H M)Pu Next Lu At Ord Du ltac:(lia)ltac:(lia)Lc Cap ltac:(lia)Below)as(Tail&Earlier).
rewrite Inc in Tail,Earlier;split.
+intros j A B;cbn[list.LENGTH]in B;destruct(N.eq_dec j(w2n i))as[->|Ne];[|apply Tail;lia].
pose proof(Earlier(w2n i)ltac:(lia))as Ei;rewrite n2w_w2n in Ei.
exists key;rewrite n2w_w2n,Ei;exact(conj Wk(conj Kl Kh)).
+intros j J;rewrite(Earlier j ltac:(lia)).
apply(YbBy(dec_clock s)u hp fp sp p i _ M Ptr O P I);[|rewrite row_cell_number by lia;lia|exact H].
apply Sep;rewrite row_cell_number by lia;lia.
Qed.
Import QbXa Q6g QhT Qgn QfR QaA QtJ QbL.
  Theorem Yhli {F} (s t:state 64 F)ret hp fp sp src len:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Ya s(strlit "p")src ->Ya s(strlit "len")len ->w2n src+w2n len<=w2n hp ->evaluate(YbBX,s)=(Some(panSem.Return ret),t) ->exists p count,ret=panSem.RStruct[ValWord p;ValWord count] /\ YgOJ t p(w2n count)(fun k=>w2n src<=w2n k/\w2n k+20<=w2n src+w2n len).
Proof.
intros M P0 O0 Ps Ls Lim E;destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&slices&mid&last&A&L&Call&Body& ->).
assert(Fn:FLOOKUP Yi YbBT=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in A;unfold Ya in Ps,Ls;rewrite Ps,Ls in A;injection A as<-.
pose proof L as L';unfold lookup_code in L';rewrite(proj1 M),slices_lookup in L';destruct(_&&_)%bool in L';[injection L' as<- <- <-|discriminate L'].
lazymatch type of Call with evaluate(_,?st)=_=>set(c0:=st)in Call end.
assert(Pc:Ya c0(strlit "p")src)by(unfold c0,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Lc:Ya c0(strlit "len")len)by(unfold c0,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcmF c0 mid hp fp sp src len slices M P0 O0 Pc Lc Lim Call)as(n' &Sl&D0).
destruct(YbBj c0 mid _ _ _ _ M P0 O0 Call)as(n& -> &Bnd&Start&At&Ord& (_&_&SlicesLow) &_).
injection Sl as<-.
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(C:code bound=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
destruct(Ybc _ _ _ _ _ _ _ _ Body)as(args&pc' &ls' &sh&array&allocated&last' &Args&Look&Alloc&Tail& ->).
change(extra.OPT_MMAP(eval bound)[Panop Mul[YD2;panLang.Const(n2w 24)]]=Some args)in Args;cbn[extra.OPT_MMAP eval]in Args;destruct(eval bound YD2)as[[[count]| |]|]eqn:Cnt;try discriminate Args;injection Args as<-.
assert(Eq:eval bound YD2=Some(ValWord n))by(unfold bound,YD2;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Cnt in Eq;injection Eq as<-.
rewrite C in Look;set(p:=Yab hp(n2w(w2n count*16)))in*.
destruct(YAC _ _ _ _(dec_clock bound)allocated p fp sp array C At Ord Look Alloc)as(-> &Room&Ptr&Ok&AllocMem).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&end_& [= <-] &B& ->).
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(evaluate(Seq access_loop YT1,entry)=(Some(panSem.Return ret),end_))in B.
assert(No:@YaMh F(fun _=>False)access_loop)by(intros st fin val Q;exact(Ytm access_loop eq_refl _ _ _ Q)).
destruct(YdA access_loop YT1 entry end_ ret No B)as(finish&Loop&Done).
assert(P:Ya entry(strlit "recs")p)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Lst:FLOOKUP(locals entry)(strlit "lst")=Some(panSem.RStruct[ValWord hp;ValWord count]))by(unfold entry,bound;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Hp:heap_at entry(Yab p(count*n2w 24)%w))by(split;[apply Ptr|apply Ok]).
assert(MapB:mapped bound)by exact(YI _ c0 _ _ Call M).
assert(Map:mapped entry)by exact(YI _(set_locals ls'(dec_clock bound))_ _ Alloc MapB).
assert(Ne:eval entry YD2=Some(ValWord count))by(unfold YD2 in*;unfold entry;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Cnt).
destruct(YbBW entry finish _ _ _ Map P I Hp count Ne(N.le_0_l _)Loop)as(ws&q&Rows&_&_&Length).
assert(Size:w2n(count*n2w 24)%w=w2n count*24).
{ unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(w2n count*24<18446744073709551616);change(w2n count<=1944059872)in Bnd;lia. }
rewrite Size in Room.
assert(De:YsE entry hp(w2n count)(w2n src)(w2n src+w2n len)).
{ unfold YsE,descriptor in*;change(memory entry)with(memory allocated);rewrite AllocMem;exact D0. }
pose proof(w2n_lt(Yab p(count*n2w 24)%w))as Fit.
destruct(decoded_rows_keys _ _ _ _ _ Rows _ _ _ hp count(w2n src)(w2n src+w2n len)(w2n count)Map P I Lst Ptr Ok De ltac:(lia)ltac:(rewrite Length;cbn;lia)ltac:(lia)Bnd ltac:(lia)ltac:(lia))as(Keys&_).
assert(Mem:Yx end_=Yx finish).
{ rewrite evaluate_eqn in Done;cbn[YT1 evaluate_body]in Done;destruct(eval finish _)in Done;[|discriminate Done];destruct(_<=? _)in Done;[injection Done as _<-;reflexivity|discriminate Done]. }
pose proof(YuE _ _ _ _ Done)as V.
assert(Pf:Ya finish(strlit "recs")p)by(unfold Ya;rewrite(QaO.Ybf(strlit "recs")access_loop eq_refl _ _ _ Loop Logic.I);exact P).
assert(Nf:eval finish YD2=Some(ValWord count)).
{ unfold YD2 in*;cbn[eval]in Cnt|- *;rewrite(QaO.Ybf(strlit "lst")access_loop eq_refl _ _ _ Loop Logic.I);unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Cnt. }
cbn[YT1 eval extra.OPT_MMAP]in V;fold(eval finish YD2)in V;rewrite Pf,Nf in V;injection V as<-.
exists p,count;split;[reflexivity|].
change(w2n(n2w 0:word 64))with 0 in Keys,Length.
intros j J;destruct(Keys j ltac:(lia)ltac:(lia))as(k&W&K).
exists k;split;[|exact K].
change(memory end_(YgU p(n2w j)24)=panSem.Word k);rewrite(f_equal fst Mem:memory end_=memory finish).
rewrite<-(proj1 WORD_ADD_0(YgU p(n2w j)24));exact W.
Qed.
End QcFt.
Module QcFu.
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
Import Qam QN QT.
Open Scope N_scope.
Import Qet QU QaM QJ.
Local Opaque evaluate Yi.
Import QaB QaZ QfC Qaa QQ Qdb QhE QZ.
Import Parameters SourceSemantics.
Import QYm Qdx Qax ProtectedGlobal.
Import Q75 QWJ Qa6 Qn5 Q7K Qa0a Qx5 QbJL Qar QcFs.
Lemma descriptors_frame {F}(s t:state 64 F)arr cnt lo hi:YsE s arr cnt lo hi ->w2n arr+cnt*16<dimword 64 -> (forall a,w2n arr<=w2n a ->w2n a+8<=w2n arr+cnt*16 ->memory t a=memory s a) ->YsE t arr cnt lo hi.
Proof.
intros D Fit Keep j J;destruct(D j J)as(p0&n0& (Pd&Nd) &R);exists p0,n0;split;[|exact R].
destruct(Yzv arr j 8)as(A0&A8).
assert(W0:w2n(Ym7 arr(n2w j))=w2n arr+j*16)by(rewrite A0;apply Yo;lia).
assert(W8:w2n(Ym7 arr(n2w j)+n2w 8)%w=w2n arr+(j*16+8))by(rewrite A8;apply Yo;lia).
split;[rewrite Keep by lia;exact Pd|rewrite Keep by lia;exact Nd].
Qed.
Lemma row_cell_number p j:w2n p+j*24+24<=dimword 64 ->w2n(YgU p(n2w j)24+n2w 0)%w=w2n p+j*24.
Proof.
intro Room;assert(Jw:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w;apply N.mod_small;lia).
pose proof(YbC6 p(n2w j)0 ltac:(rewrite Jw;lia)ltac:(lia))as B;rewrite Jw in B;lia.
Qed.
Theorem decoded_rows_keys {F} p(s t:state 64 F)i ws:decoded_rows p s i ws t ->forall hp fp sp arr cnt lo hi limit,mapped s ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->YaI s hp fp sp ->YbA hp fp sp ->YsE s arr(w2n cnt)lo hi ->hi<=w2n hp ->w2n i+list.LENGTH ws<=limit ->limit<=w2n cnt ->limit<=Yj3 16 ->w2n p+limit*24<=w2n hp ->w2n arr+w2n cnt*16<=w2n p -> (forall j,w2n i<=j ->j<w2n i+list.LENGTH ws ->exists k,memory t(YgU p(n2w j)24+n2w 0)%w=panSem.Word k/\lo<=w2n k/\w2n k+20<=hi) /\ (forall j,j<w2n i ->memory t(YgU p(n2w j)24+n2w 0)%w=memory s(YgU p(n2w j)24+n2w 0)%w).
Proof.
intro History;induction History;intros hp fp sp arr cnt lo hi limit M P I Lst Ptr O Desc Hi Size Lc Cap Region Below.
- split;[cbn[list.LENGTH];intros j A B;lia|reflexivity].
- cbn[list.LENGTH]in Size;pose proof(w2n_lt hp)as Fit.
assert(Small:Yj3 16<dimword 64)by(vm_compute;reflexivity).
assert(Inc:w2n(i+n2w 1)%w=w2n i+1)by(apply Yo;lia).
assert(RoomI:w2n p+w2n i*24+24<=dimword 64)by lia.
destruct(Yhlh(dec_clock s)u hp fp sp p i arr cnt lo hi M Ptr O P I Lst Desc ltac:(lia)Hi RoomI H)as(key&Wk&Kl&Kh).
destruct(YbC4(dec_clock s)_ _ _ _ M Ptr O H)as(next&At&Ord&Grow).
assert(Pu:Ya u(strlit "recs")p)by(unfold Ya;rewrite(QaO.Ybf(strlit "recs")YHa eq_refl _ _ _ H Logic.I);exact P).
assert(Lu:FLOOKUP(locals u)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]))by(rewrite(QaO.Ybf(strlit "lst")YHa eq_refl _ _ _ H Logic.I);exact Lst).
pose proof(Yhy(strlit "i")YHa 1 eq_refl(dec_clock s)i I)as Next;rewrite H in Next.
assert(Sep:forall cell,w2n cell<w2n p+w2n i*24 ->forall off,In off[0;8;16] ->cell<>(YgU p i 24+n2w off)%w).
{ intros cell L off Off Eq;assert(Sm:off<24)by(destruct Off as[<-|[<-|[<-|[]]]];lia).
pose proof(YbC6 p i off RoomI Sm)as B;rewrite<-Eq in B;lia. }
assert(Du:YsE u arr(w2n cnt)lo hi).
{ apply(descriptors_frame(dec_clock s)u arr(w2n cnt)lo hi Desc ltac:(lia)).
intros a A B;apply(YbBy(dec_clock s)u hp fp sp p i a M Ptr O P I);[apply Sep;lia|lia|exact H]. }
destruct(IHHistory next fp sp arr cnt lo hi limit(YI _(dec_clock s)_ _ H M)Pu Next Lu At Ord Du ltac:(lia)ltac:(lia)Lc Cap ltac:(lia)Below)as(Tail&Earlier).
rewrite Inc in Tail,Earlier;split.
+intros j A B;cbn[list.LENGTH]in B;destruct(N.eq_dec j(w2n i))as[->|Ne];[|apply Tail;lia].
pose proof(Earlier(w2n i)ltac:(lia))as Ei;rewrite n2w_w2n in Ei.
exists key;rewrite n2w_w2n,Ei;exact(conj Wk(conj Kl Kh)).
+intros j J;rewrite(Earlier j ltac:(lia)).
apply(YbBy(dec_clock s)u hp fp sp p i _ M Ptr O P I);[|rewrite row_cell_number by lia;lia|exact H].
apply Sep;rewrite row_cell_number by lia;lia.
Qed.
Import QbXa Qgn QfR QtJ QbL QcFt QbJL Q1Y QbXj.
  Lemma Yhlj {F}(s t:state 64 F)arr idx p n hi ret:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")idx ->descriptor s arr idx p n ->w2n p+w2n n<=hi ->hi<dimword 64 ->evaluate(Yh guestFn_tx_list_item,s)=(Some(panSem.Return ret),t) ->exists a m,ret=panSem.RStruct[ValWord a;ValWord m] /\w2n p<=w2n a/\w2n a+w2n m<=hi.
Proof.
intros M A I(P&N)Fit High Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&fin&Args&Look&Call&Body& ->).
change(extra.OPT_MMAP(eval s)[panLang.Load One(indexed_address(strlit "arr")(strlit "i")16);panLang.Load One Yfjb]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(indexed_address(strlit "arr")(strlit "i")16)))as[v|]eqn:R in Args;[|discriminate Args].
destruct(eval s(panLang.Load One Yfjb))as[w|]eqn:S in Args;[injection Args as<-|discriminate Args].
destruct(Yg4 _ _ _ R)as(a& ->);destruct(Yg4 _ _ _ S)as(b& ->).
pose proof(YmE _ _ _ _(YuY s _ _ _ _ 16 A I)R)as W;change(memory s(Ym7 arr idx)=panSem.Word a)in W;rewrite P in W;injection W as<-.
pose proof(YmE _ _ _ _(Yfjc s arr idx A I)S)as W;rewrite N in W;injection W as<-.
rewrite(proj1 M)in Look;destruct(YaAo p n val hi(YaAn p n pc ls rt(dec_clock s)z val M Look Call)Fit High)as(flag&addr&size&total& -> &Low&Size&Pos&End&Range).
destruct(YOa _ _ _ _ _ _ _ Body)as(_&Done).
lazymatch type of Done with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(It:FLOOKUP(locals en)(strlit "it")=Some(panSem.RStruct[ValWord flag;ValWord addr;ValWord size;ValWord total]))by(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YuE _ _ _ _ Done)as V;cbn[eval extra.OPT_MMAP]in V;rewrite It in V;cbn in V;injection V as<-.
exists addr,size;split;[reflexivity|split;lia].
Qed.
Lemma Yhlk:FLOOKUP Yi(strlit "tx_list_item")=Some([(strlit "arr",One);(strlit "i",One)],(Yh guestFn_tx_list_item,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma Yhll:FLOOKUP Yi(strlit "decode_access_list")=Some([(strlit "p",One);(strlit "len",One)],(YbBX,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
  Theorem Yhlm {F}(s t:state 64 F)hp fp sp tx arr kk cnt lo hi:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Ya s(strlit "tx")tx ->w2n tx+400<=w2n hp ->Ya s(strlit "arr")arr ->Ya s(strlit "k")kk ->YsE s arr cnt lo hi ->w2n kk<cnt ->hi<=w2n hp ->evaluate(YbCe,s)=(None,t) ->exists p count,Yl t tx 208=panSem.Word p/\Yl t tx 216=panSem.Word count/\ YgOJ t p(w2n count)(fun k=>lo<=w2n k/\w2n k+20<=hi).
Proof.
intros M Ptr O Tx Before A K Desc Kc Hi E.
pose proof(w2n_lt hp)as Hfit.
destruct(Yhp _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&ret&mid&last&Args&L&Call&Body& ->).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A,K;rewrite A,K in Args;injection Args as<-.
rewrite(proj1 M)in L;pose proof L as L';unfold lookup_code in L';rewrite Yhlk in L';destruct(_&&_)%bool in L';[injection L' as<- <- <-|discriminate L'].
lazymatch type of Call with evaluate(_,?st)=_=>set(c1:=st)in Call end.
assert(Ac:Ya c1(strlit "arr")arr)by(unfold c1,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ic:Ya c1(strlit "i")kk)by(unfold c1,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Desc(w2n kk)Kc)as(p0&n0&Dd&L0&_&S0);rewrite n2w_w2n in Dd.
destruct(Yhlj c1 mid arr kk p0 n0 hi ret M Ac Ic Dd S0 ltac:(lia)Call)as(a&m& -> &Pa&Am).
assert(Low0:w2n(n2w 0:word 64)+8<=w2n hp)by(change(8<=w2n hp);pose proof(proj1 O)as H;unfold sourceBase in H;lia).
destruct(YbBv(strlit "tx_list_item")_ _ _ _ c1 mid _(n2w 0)ltac:(vm_compute;reflexivity)L M Call _ _ _ Ptr O Low0)as(n1&P1&O1&G1&_).
pose proof(YI _ _ _ _ Call M)as M1.
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in Body end.
destruct(Yhp _ _ _ _ _ _ _ Body)as(vs2&pc2&ls2&sh2&ret2&mid2&last2&Args2&L2&Call2&Body2& ->).
assert(Al:FLOOKUP(locals bound)(strlit "al")=Some(panSem.RStruct[ValWord a;ValWord m]))by(unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[extra.OPT_MMAP eval]in Args2;rewrite Al in Args2;cbn in Args2;injection Args2 as<-.
rewrite(proj1 M1:code bound=Yi)in L2;pose proof L2 as L2';unfold lookup_code in L2';rewrite Yhll in L2';destruct(_&&_)%bool in L2';[injection L2' as<- <- <-|discriminate L2'].
lazymatch type of Call2 with evaluate(_,?st)=_=>set(c2:=st)in Call2 end.
assert(Pc:Ya c2(strlit "p")a)by(unfold c2,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Lc:Ya c2(strlit "len")m)by(unfold c2,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Yhli c2 mid2 ret2 n1 fp sp a m M1 P1 O1 Pc Lc ltac:(lia)Call2)as(p&count& -> &Keys).
destruct(YbCM c2 mid2 _ n1 fp sp M1 P1 O1 Call2)as(p' &count' &ws&Eq&_&_&_& (next&_&_& (Hp1&_) &Rows)).
injection Eq as<- <-.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(bound2:=st)in Body2 end.
assert(Tb:Ya bound2(strlit "tx")tx)by(unfold bound2,bound,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tx).
assert(Pair:FLOOKUP(locals bound2)(strlit "acc")=Some(panSem.RStruct[ValWord p;ValWord count]))by(unfold bound2;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbCh bound2 last2 tx p count Tb Pair Body2)as(Base&Count&_&Clean).
exists p,count;split;[exact Base|split;[exact Count|]].
intros j J;destruct(Keys j J)as(k&W&Kb);exists k;split;[|lia].
assert(Jw:w2n(n2w j:word 64)<w2n count)by(rewrite w2n_n2w,N.mod_small;[exact J|pose proof(w2n_lt count);lia]).
destruct(Rows _ Jw)as(Rl&Rh).
pose proof(YgOo p(n2w j)ltac:(pose proof(proj1 O1)as H;unfold sourceBase in H;lia))as RS.
assert(T208:w2n(tx+n2w 208)%w=w2n tx+208)by(apply Yo;lia).
assert(T216:w2n(tx+n2w 216)%w=w2n tx+216)by(apply Yo;lia).
change(memory last2(YgU p(n2w j)24)=panSem.Word k).
rewrite Clean;[exact W|intro X;rewrite X in RS;lia|intro X;rewrite X in RS;lia].
Qed.
End QcFu.
Module QcFv.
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
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import QaZ QaD Qaa QQ QZ.
Import Parameters SourceSemantics.
Import Q75 QWJ Qa6 Qgn QfR Qar QtJ QbL Q9A Q1Y.
Import Qrl Qbb ProtectedGlobal QaO QU.
Import Q0v Q9T QaXR QaXQ QaXS QbXk QcFu QbXj Qx5.
  Lemma Yhln {F}(post last:state 64 F)ret tx tag next fp sp cell:mapped post ->Ya post(strlit "tx")tx ->Ya post(strlit "t")tag ->YaI post next fp sp ->YbA next fp sp ->w2n cell+8<=w2n next ->(forall d,224<=d<384 ->cell<>(tx+n2w d)%w) ->evaluate(after_access,post)=(Some(panSem.Return ret),last) ->memory last cell=memory post cell.
Proof.
intros M Tx Tag Ptr O Low Out Run.
rewrite following_access in Run;destruct(YaE YQi _ _ _ _ eq_refl Run)as(b&Blob&Tail).
assert(Tb:Ya b(strlit "tx")tx)by(unfold Ya;rewrite(QaO.Ybf(strlit "tx")YQi eq_refl _ _ _ Blob Logic.I);exact Tx).
assert(Tagb:Ya b(strlit "t")tag)by(unfold Ya;rewrite(QaO.Ybf(strlit "t")YQi eq_refl _ _ _ Blob Logic.I);exact Tag).
assert(Kb:exists q,YaI b q fp sp/\YbA q fp sp/\w2n next<=w2n q/\memory b cell=memory post cell).
{ destruct(classical_dec(tag=n2w 3))as[->|Other].
- exact(Ycpr post b cell tx M Tx Tag ltac:(intros d D;apply Out;lia)Blob next fp sp Ptr O Low).
- assert(SkipB:evaluate(YQi,post)=(None,post))by(apply(Ycpo post tag(n2w 3));assumption);rewrite SkipB in Blob;injection Blob as<-.
exists next;split;[exact Ptr|split;[exact O|split;[lia|reflexivity]]]. }
destruct Kb as(q&Q&Oq&Gq&Mb).
pose proof(YI _ _ _ _ Blob M)as Mb'.
destruct(YaE YXF _ _ _ _ eq_refl Tail)as(z&Auth&Done).
assert(Tz:Ya z(strlit "tx")tx)by(unfold Ya;rewrite(QaO.Ybf(strlit "tx")YXF eq_refl _ _ _ Auth Logic.I);exact Tb).
assert(Mz:memory z cell=memory b cell).
{ destruct(classical_dec(tag=n2w 4))as[->|Other].
- destruct(YbD0 b z cell tx Mb' Tb Tagb ltac:(apply Out;lia)ltac:(apply Out;lia)Auth q fp sp Q Oq ltac:(lia))as(_&_&_&_&E);exact E.
- assert(SkipA:evaluate(YXF,b)=(None,b))by(apply(Ycpo b tag(n2w 4));assumption);rewrite SkipA in Auth;injection Auth as<-;reflexivity. }
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Auth)(proj1 Mb'))as Cz.
destruct(YbCZ z last tx ret cell ltac:(intros d D;apply Out;lia)Cz Tz Done)as(_&Ml).
rewrite Ml,Mz,Mb;reflexivity.
Qed.
  Theorem Yhlo {F}(pre post last:state 64 F)ret hp fp sp tx tag arr kk cnt lo hi:mapped pre ->YaI pre hp fp sp ->YbA hp fp sp ->Ya pre(strlit "tx")tx ->Ya pre(strlit "t")tag ->tag<>n2w 0 ->w2n tx+400<=w2n hp ->Ya pre(strlit "arr")arr ->Ya pre(strlit "k")kk ->YsE pre arr cnt lo hi ->w2n kk<cnt ->hi<=w2n hp ->evaluate(YEA,pre)=(None,post) ->evaluate(after_access,post)=(Some(panSem.Return ret),last) ->ret=ValWord tx/\YgOq last tx(fun k=>lo<=w2n k/\w2n k+20<=hi).
Proof.
intros M P O Tx Tag Typed Size A K Desc Kc Hi Arm Run.
destruct(Ycpv pre post last ret hp fp sp tx tag M P O Tx Tag Typed Size Arm Run)as(Val&Widths).
split;[exact Val|split;[exact Widths|]].
pose proof(Ycpn _ _ _ _ _ _ _ M P O Tx Tag Typed Size Arm)as Table.
pose proof Arm as Arm';unfold YEA in Arm';rewrite evaluate_eqn in Arm';cbn[evaluate_body eval]in Arm';rewrite Tag in Arm'.
cbn[ValWord asm.word_cmp]in Arm';rewrite(bool_decide_eq_false_2 _ Typed)in Arm'.
change(evaluate(YbCe,pre)=(None,post))in Arm'.
destruct(Yhlm pre post hp fp sp tx arr kk cnt lo hi M P O Tx Size A K Desc Kc Hi Arm')as(p&count&B&C&Keys).
destruct Table as(p0&n0&ws0&B0&N0&_&_&_& (next&Ptr&Ord& (Start&Pn) &Region)).
rewrite B in B0;injection B0 as<-;rewrite C in N0;injection N0 as<-.
pose proof(YI _ _ _ _ Arm M)as Mp.
assert(Tp:Ya post(strlit "tx")tx)by(unfold Ya;rewrite(QaO.Ybf(strlit "tx")YEA eq_refl _ _ _ Arm Logic.I);exact Tx).
assert(Tagp:Ya post(strlit "t")tag)by(unfold Ya;rewrite(QaO.Ybf(strlit "t")YEA eq_refl _ _ _ Arm Logic.I);exact Tag).
pose proof(w2n_lt next)as Nfit;pose proof(w2n_lt hp)as Hfit.
assert(Keep:forall cell,w2n tx+384<=w2n cell ->w2n cell+8<=w2n next ->memory last cell=memory post cell).
{ intros cell L1 L2;apply(Yhln post last ret tx tag next fp sp cell Mp Tp Tagp Ptr Ord L2);[|exact Run].
intros d D Eq;rewrite Eq in L1;rewrite Yo in L1 by lia;lia. }
assert(Hd:forall d,d=208 \/d=216 ->Yl last tx d=Yl post tx d).
{ intros d D;unfold Yl;assert(Dd:d<224)by lia.
apply(Yhln post last ret tx tag next fp sp _ Mp Tp Tagp Ptr Ord);[rewrite Yo by lia;lia| |exact Run].
intros d' D' Eq;assert(X:w2n(tx+n2w d)%w=w2n(tx+n2w d')%w)by(rewrite Eq;reflexivity).
rewrite !Yo in X by lia;lia. }
intros p' n' Bp Bn;rewrite Hd in Bp,Bn by auto;rewrite B in Bp;injection Bp as<-;rewrite C in Bn;injection Bn as<-.
intros j J;destruct(Keys j J)as(k&W&Kb);exists k;split;[|exact Kb].
assert(Jw:w2n(n2w j:word 64)<w2n count)by(rewrite w2n_n2w,N.mod_small;[exact J|pose proof(w2n_lt count);lia]).
destruct(Region _ Jw)as(Rl&Rh).
pose proof(YgOo p(n2w j)ltac:(pose proof(proj1 O)as H;unfold sourceBase in H;lia))as RS.
rewrite Keep by lia;exact W.
Qed.
End QcFv.
Module QcFw.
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
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import QaD QQ QZ.
Import Parameters SourceSemantics.
Import Q75 QWJ Qa6 Qgn QfR Qar QtJ QbL Q9A Q1Y.
Import Qrl Qbb ProtectedGlobal QU.
Import Q0v Q9T QaXQ.
Import QbXk QaX.
Local Opaque Yi.
Theorem Yhlp {F}(pre post last:state 64 F)rv tx hp fp sp(P:word 64->Prop):mapped pre ->YaI pre hp fp sp ->YbA hp fp sp ->w2n tx+400<=w2n hp ->Ya pre(strlit "tx")tx ->Ya pre(strlit "t")(n2w 0) ->Yl pre tx 208=panSem.Word(n2w 0) ->Yl pre tx 216=panSem.Word(n2w 0) ->evaluate(YEA,pre)=(None,post) ->evaluate(after_access,post)=(Some(panSem.Return rv),last) ->rv=ValWord tx/\YgOq last tx P.
Proof.
intros M A O Room Tx Tag Base Count Arm Run.
assert(Skip:evaluate(YEA,pre)=(None,pre)).
{ unfold YEA;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite Tag.
change(evaluate(panLang.Skip,pre)=(None,pre));rewrite evaluate_eqn;reflexivity. }
rewrite Skip in Arm;injection Arm as<-;rewrite following_access in Run.
destruct(YaE YQi _ _ _ _ eq_refl Run)as(b&Blob&Tail).
assert(S3:evaluate(YQi,pre)=(None,pre))by(apply(Ycpo pre(n2w 0)(n2w 3));[exact Tag|discriminate]);rewrite S3 in Blob;injection Blob as<-.
destruct(YaE YXF _ _ _ _ eq_refl Tail)as(z&Auth&Done).
assert(S4:evaluate(YXF,pre)=(None,pre))by(apply(Ycpo pre(n2w 0)(n2w 4));[exact Tag|discriminate]);rewrite S4 in Auth;injection Auth as<-.
assert(Keep:forall k,k<288 ->rv=ValWord tx/\Yl last tx k=Yl pre tx k).
{ intros k K;refine(YbCZ pre last tx rv(tx+n2w k)%w _(proj1 M)Tx Done).
Unshelve. intros d D E;apply(proj1(YdC tx k d ltac:(change(k<18446744073709551616);lia)ltac:(change(d<18446744073709551616);lia)))in E;lia. }
destruct(Keep 208 ltac:(lia))as(R&B);destruct(Keep 216 ltac:(lia))as(_&Nn);rewrite Base in B;rewrite Count in Nn.
split;[exact R|split].
- exists(n2w 0),(n2w 0),[];split;[exact B|split;[exact Nn|split;[reflexivity|split;[exact(N.le_0_l _)|split;[exact Logic.I|]]]]].
split;[|intros j J;change(w2n j<0)in J;lia].
exists hp,fp,sp;split;[unfold YaI;rewrite(YbD3 _ _ _ _(proj1 M)Tx Done);exact A|].
split;[exact O|split;[exact Room|intros j J;change(w2n j<0)in J;lia]].
- intros p n _ C;rewrite Nn in C;injection C as<-;intros j J;change(j<0)in J;lia.
Qed.
End QcFw.
Module QcFx.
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
Import QU QaM Qa5 QJ.
Local Opaque evaluate Yi.
Import QaB QaZ QaD Qaa QQ QfA Qaj Qba QZ.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR Qar QtJ QbL Q9A Q1Y Qmz Qx5 Qb3b QZO QcFr Qb3c QcFt QcFv QbXk QcFu Qr0 Qcx QaXT.
Example after_slices_shape:exists sh er ea rest2,YKE=Dec(strlit "arr")sh(RField 0(Var Local(strlit "lst"))) (Seq(If(Cmp asm.NotEqual(RField 1(Var Local(strlit "lst")))(Var Local(strlit "nfields")))(Raise er ea)panLang.Skip)rest2) /\ spine_framed(strlit "arr")YbCf(Seq(If(Cmp asm.NotEqual(RField 1(Var Local(strlit "lst")))(Var Local(strlit "nfields")))(Raise er ea)panLang.Skip)rest2)=true.
Proof. do 4 eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Example k_range:pvrange(strlit "k")YbCf YKE 0 18446744073709551615=Some(6,8).
Proof. vm_compute;reflexivity. Qed.
Example after_slices_keys:prefix_target YbCf[strlit "tx"]YKE=Some(Seq YEA after_access).
Proof. reflexivity. Qed.
Example decoder_small:decls_good small Yz1=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yhlq {F} g eid arg(s t:state 64 F):evaluate(If g(Raise eid arg)panLang.Skip,s)=(None,t) ->eval s g=Some(ValWord(n2w 0)).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|fs|nm fs]|];try discriminate E;destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E.
- apply bool_decide_spec in Z;subst;reflexivity.
- rewrite(evaluate_eqn(Raise _ _))in E;cbn[evaluate_body]in E.
destruct(FLOOKUP _ _),(eval s arg);try discriminate E;destruct(_&&_)%bool;discriminate E.
Qed.
  Lemma Yhlr {F}(pre post:state 64 F)tag:mapped pre ->Ya pre(strlit "t")tag ->tag<>n2w 0 ->evaluate(YEA,pre)=(None,post) ->exists kk,Ya pre(strlit "k")kk.
Proof.
intros M Tag Nz Arm;unfold YEA in Arm;rewrite evaluate_eqn in Arm;cbn[evaluate_body eval]in Arm;rewrite Tag in Arm.
cbn[ValWord asm.word_cmp]in Arm;rewrite(bool_decide_eq_false_2 _ Nz)in Arm.
change(evaluate(YbCe,pre)=(None,post))in Arm.
destruct(Yhp _ _ _ _ _ _ _ Arm)as(vs&pc&ls&sh&ret&mid&last&Args&L&_).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals pre)(strlit "arr"))as[va|];[|discriminate Args].
destruct(FLOOKUP(locals pre)(strlit "k"))as[vk|]eqn:K;[|discriminate Args];injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),Yhlk in L.
destruct(_&&_)%bool eqn:B in L;[|discriminate L].
apply andb_true_iff in B as(_&B);apply bool_decide_spec in B.
inversion B as[|? ? ? ? _ R1];subst;inversion R1 as[|? ? ? ? Sk _];subst.
cbn in Sk;destruct(YfD vk(eq_sym Sk))as(kk& ->);exists kk;exact K.
Qed.
  Import QcFw QbJY.
Theorem Yhls {F}(s t:state 64 F)rv hp0 fp0 sp0 src n:mapped s ->YaI s hp0 fp0 sp0 ->YbA hp0 fp0 sp0 ->Ys9 small s ->Ya s(strlit "p")src ->Ya s(strlit "len")n ->w2n src+w2n n<=w2n hp0 ->evaluate(Yz1,s)=(Some(panSem.Return rv),t) ->exists(pre post last:state 64 F)tx hp fp sp,(forall off,off=208 \/off=216 ->Yl pre tx off=panSem.Word(n2w 0)) /\reached Yz1 s YEA pre/\mapped pre/\ Ya pre(strlit "tx")tx/\YaI pre hp fp sp/\YbA hp fp sp/\w2n tx+400<=w2n hp/\ evaluate(YEA,pre)=(None,post) /\evaluate(after_access,post)=(Some(panSem.Return rv),last) /\ Yx t=Yx last/\ exists arr(cnt:word 64),Ya pre(strlit "arr")arr/\YsE pre arr(w2n cnt)(w2n src)(w2n src+w2n n) /\ w2n src+w2n n<=w2n hp/\9<=w2n cnt/\(forall kk,Ya pre(strlit "k")kk ->w2n kk<w2n cnt).
Proof.
intros M P0 O0 W0 Ps Ls Room E.
destruct(Yhla s t rv hp0 fp0 sp0 src n M P0 O0 Ps Ls Room E)as(second&last&tx&h&cnt&fp&sp&Zero&R3&Body&Mem&M2&Tx&TxRoom&Lst&D&SrcH&P2&O2&SliceRoom&NF).
set(hp:=Yab h(n2w(w2n cnt*16)))in*.
pose proof(w2n_lt hp)as Hfit.
destruct(Yhc _ _ _ _ after_slices_keys _ _ _ _ _ R3 Body)as(pre&last' &Path3&R&Slots3&End).
destruct(YcMW small YenP Yz1 s YKE second(proj1 M)decoder_small W0 R3)as(W2&_).
destruct(YfM _ _ _ _ _ Path3)as(z&Run&Same).
destruct(Yend second z tx hp fp sp M2 W2 P2 O2 Tx ltac:(lia)Run)as(Pz&Keep).
assert(Pp:YaI pre hp fp sp)by(unfold YaI in*;rewrite<-(f_equal snd Same:globals z=globals pre);exact Pz).
assert(Kp:forall a,w2n tx+400<=w2n a ->w2n a+8<=w2n hp ->memory pre a=memory second a)by(intros a L1 L2;rewrite<-(f_equal fst Same:memory z=memory pre);exact(Keep a L1 L2)).
assert(Mp:mapped pre)by(split;[rewrite(YlT _ _ _ _ R);apply M|rewrite(YbJ _ _ _ _ R);apply M]).
assert(Tp:Ya pre(strlit "tx")tx)by(unfold Ya;rewrite(Slots3 _(or_introl eq_refl));exact Tx).
  destruct after_slices_shape as(sh&er&ea&rest2&Sh&Fa).
pose proof Path3 as Q;rewrite Sh in Q.
destruct(path_dec _ _ _ _ _ _ _ _ Q eq_refl)as(va&Eva&Q1).
cbn[eval]in Eva;rewrite Lst in Eva;cbn in Eva;injection Eva as<-.
pose proof(YfXf _ _ _ _ _ _ Q1 Fa)as Ap.
assert(Arr:Ya pre(strlit "arr")h)by(unfold Ya;rewrite Ap;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(path_seq _ _ _ _ _ _ Q1 eq_refl)as(x2&G&_).
pose proof(Yhlq _ _ _ _ _ G)as G0.
cbn[eval]in G0;cbn[set_var set_locals locals]in G0;rewrite !FLOOKUP_UPDATE in G0;cbn in G0;rewrite Lst in G0;cbn in G0.
destruct(FLOOKUP(locals second)(strlit "nfields"))as[[[nf]| |]|]eqn:Nf in G0;try discriminate G0.
cbn[ValWord asm.word_cmp]in G0.
assert(Cn:cnt=nf).
{ destruct(decide(cnt=nf))as[Eq|Ne];[exact Eq|].
change(Some(ValWord(if negb(bool_decide(cnt=nf))then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G0.
destruct(bool_decide(cnt=nf))eqn:Z in G0;[apply bool_decide_spec in Z;contradiction|injection G0 as G0;vm_compute in G0;discriminate G0]. }
subst nf;pose proof(NF cnt Nf)as Cr.
pose proof(YfXe(strlit "k")_ _ _ _ _ Path3 0 18446744073709551615 6 8 k_range ltac:(intros w _;pose proof(w2n_lt w);change(dimword 64)with 18446744073709551616 in*;lia))as Kr.
  assert(Dp:YsE pre h(w2n cnt)(w2n src)(w2n src+w2n n)).
{ apply(descriptors_frame second pre h(w2n cnt)_ _ D ltac:(lia)).
intros a A1 A2;apply Kp;lia. }
destruct(Ysl _ _ _ _ _ Path3 _ _ End)as(e3&E3&MG3);rewrite Body in E3;injection E3 as<-.
destruct(YaE YEA after_access pre last' rv eq_refl End)as(post&Arm&Rest).
exists pre,post,last',tx,hp,fp,sp;split.
{ intros off Qoff;unfold Yl;rewrite<-(f_equal fst Same:memory z=memory pre).
destruct(Yfk3 second z tx hp fp sp M2 P2 O2 Tx ltac:(intros xx shape0 Bad;discriminate)ltac:(lia)Run)as(_&W).
rewrite(W(tx+n2w off)%w);[exact(Zero off Qoff)| |];rewrite Yo by lia;lia. }
split;[eapply reached_child;[exact R|apply seq_left_run]|].
split;[exact Mp|split;[exact Tp|split;[exact Pp|split;[exact O2|split;[lia|split;[exact Arm|split;[exact Rest|split;[exact(eq_trans Mem MG3)|]]]]]]]].
exists h,cnt;split;[exact Arr|split;[exact Dp|split;[lia|split;[lia|]]]].
intros kk K;pose proof(Kr kk K);lia.
Qed.
  Theorem Yhlt {F}(s t:state 64 F)rv hp0 fp0 sp0 src n:mapped s ->YaI s hp0 fp0 sp0 ->YbA hp0 fp0 sp0 ->Ys9 small s ->Ya s(strlit "p")src ->Ya s(strlit "len")n ->w2n src+w2n n<=w2n hp0 ->evaluate(Yz1,s)=(Some(panSem.Return rv),t) ->exists tx,rv=ValWord tx/\YgOq t tx(fun k=>w2n src<=w2n k/\w2n k+20<=w2n src+w2n n).
Proof.
intros M P0 O0 W0 Ps Ls Room E.
destruct(Yhls s t rv hp0 fp0 sp0 src n M P0 O0 W0 Ps Ls Room E)as(pre&post&last&tx&hp&fp&sp&Zero&R&Mp&Tx&P&O&Before&Arm&Tail&Mem&arr&cnt&Ar&D&Hi&_&Kc).
destruct(Ycpw _ _ Arm)as(tag&Tag);exists tx.
assert(K:rv=ValWord tx/\YgOq last tx(fun k=>w2n src<=w2n k/\w2n k+20<=w2n src+w2n n)).
{ destruct(classical_dec(tag=n2w 0))as[->|Nonzero].
- exact(Yhlp pre post last rv tx hp fp sp _ Mp P O Before Tx Tag(Zero 208(or_introl eq_refl))(Zero 216(or_intror eq_refl))Arm Tail).
- destruct(Yhlr pre post tag Mp Tag Nonzero Arm)as(kk&Id).
exact(Yhlo pre post last rv hp fp sp tx tag arr kk(w2n cnt)(w2n src)(w2n src+w2n n)Mp P O Tx Tag Nonzero Before Ar Id D(Kc kk Id)Hi Arm Tail). }
split;[exact(proj1 K)|exact(YgOs _ _ _ _ Mem(proj2 K))].
Qed.
End QcFx.
Module QcFy.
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
Import Qa1 QU QaM QJ.
Local Opaque evaluate Yi.
Import QQ Qaj.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbL Q9A Qmz QZO Qb3c Qr0 QbY.
  Theorem Yhlu {F}(s t:state 64 F)rv src n:mapped s ->Ya s(strlit "p")src ->Ya s(strlit "len")n ->evaluate(Ym9,s)=(Some(panSem.Return rv),t) ->exists(entry finish:state 64 F),evaluate(Yz1,entry)=(Some(panSem.Return rv),finish) /\ mapped entry/\Yx entry=Yx s/\Yx t=Yx finish/\ Ya entry(strlit "p")src/\Ya entry(strlit "len")n/\Ys9 small entry.
Proof.
intros M Ps Ls Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(tx0&u&_&R& ->).
destruct(returned_decl _ _ _ _ _ _ _ R)as(rc&z&_&T& ->).
lazymatch type of T with evaluate(_,?st)=_=>set(caller:=st)in*end.
rewrite evaluate_eqn in T;cbn[evaluate_body]in T;rewrite fix_clock_evaluate in T.
rewrite(evaluate_eqn(panLang.Call _ _ _))in T;cbn[evaluate_body]in T.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate T].
assert(C:code caller=Yi)by apply M.
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate T].
destruct(clock caller=?0);[discriminate T|];rewrite fix_clock_evaluate in T.
assert(Fn:FLOOKUP Yi(strlit "decode_transaction_rlp")=Some([(strlit "p",One);(strlit "len",One)],(Yz1,One)))by(vm_compute;reflexivity).
pose proof L as L';unfold lookup_code in L';rewrite C,Fn in L';destruct(_&&_)%bool in L';[injection L' as<- <- <-|discriminate L'].
pose proof(YcMT small YenP caller _ _ _ _ _ C L)as(Gl&_).
assert(Av:vs=[ValWord src;ValWord n]).
{ cbn[OPT_MMAP eval]in Args;unfold caller,Ya in*;cbn[set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE in Args;cbn in Args;rewrite Ps,Ls in Args;injection Args as<-;reflexivity. }
subst vs.
destruct(evaluate(Yz1,set_locals _(dec_clock caller)))as[[res|]child]eqn:Call;[destruct res|];try discriminate T.
- destruct(negb _)in T;[discriminate T|];destruct(is_valid_value _ _ _ _)in T;[|discriminate T].
rewrite evaluate_eqn in T;cbn[evaluate_body eval set_kvar set_var set_locals locals]in T;rewrite FLOOKUP_UPDATE in T;destruct(decide(strlit "tx"=strlit "tx"));[|congruence].
destruct(_<=? _)in T;[injection T as<- <-|discriminate T].
eexists _,child;split;[exact Call|split;[exact M|split;[reflexivity|split;[reflexivity|]]]].
split;[unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|].
split;[unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact Gl].
- destruct(bool_decide _)in T;[destruct(FLOOKUP _ _)in T|];try discriminate T;destruct(_&&_)%bool in T;[|discriminate T].
rewrite(evaluate_eqn(Raise _ _))in T;cbn[evaluate_body]in T;destruct(FLOOKUP _ _)in T;[|discriminate T];destruct(eval _ _)in T;[|discriminate T];destruct(_&&_)%bool in T;discriminate T.
Qed.
    End QcFy.
Module QcFz.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae QN QT QU QQ Qac QG QJ Qak Qar.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbY Qmz QaX.
Import extra.
Import asm.
Import lemmas.
Import QaJ QcFi QUQ QcFm Qan.
Import QcFn QcFj QcFh QcFy QcFx QbXk QQK Qaj QpL Qcc QDx Qbj.
Theorem Yhlv {F}(start en:state 64 F)lower tx:mapped start ->reached QG.entry_call start Yaf en ->lower<=clock en -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdI iter ->YzS iter) ->Ya en(strlit "tx")tx -> (exists iter,reached QG.entry_call start YdI iter/\lower<=clock iter/\ forall bo arr pl rows n bs c,YbT iter bo arr pl rows n bs c ->YuN en bs(YeiV tx)) /\ YgOq en tx(fun key=>w2n YG<=w2n key/\w2n key+20<=w2n tx).
Proof.
intros M R Cut Input Name.
destruct(Ycp7 start en M R)as(u&At&Edge&G&Mem&Dom&I).
destruct(YhlL start u M At)as(iter&ls&rv&last&Site&Path&Enter&Run&Tx&Gu&Mu&_).
assert(Time:lower<=clock iter)by(pose proof(Yay _ _ _ _ Path);pose proof(YBD _ _ _ _ Edge);lia).
pose proof(Input iter Time Site)as Bd;pose proof Bd as(arr&n&j&pl&hp&Arr&Id&J&Rows& (old&fp&sp&Ap&O) &H&Fit).
pose proof(proj1 Ap)as Hp;unfold Yn in H;rewrite Hp in H;injection H as<-.
pose proof(path_mapped _ _ _ _ M Site)as Mi.
destruct Enter as(vs&Args&Look&Tick);destruct(YhlK iter arr n j pl vs Arr Id J Rows Args)as(src&len& -> &End).
pose proof(YhlR iter src len Bd Args)as Floor.
assert(Fn:FLOOKUP Yi(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(Ym9,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mi)in Look.
destruct(QcFh.YhlE(dec_clock iter)_ _ _ _ _ src len Fn Look)as(Ps&Ls).
destruct(Yhlu(set_locals ls(dec_clock iter))last rv src len Mi Ps Ls Run)as(rlp&finish&Dec&Mr&MG0&MG1&P&L&Good).
assert(A:YaI rlp old fp sp)by(unfold YaI;rewrite(f_equal snd MG0:globals rlp=globals iter);exact Ap).
destruct(Yhlt rlp finish rv old fp sp src len Mr A O Good P L ltac:(lia)Dec)as(out& -> &K).
pose proof(YhlQ u en out(proj1(path_mapped _ _ _ _ M At))Tx Edge)as Etx.
unfold Ya in Name,Etx;rewrite Etx in Name;injection Name as<-.
assert(EndMG:Yx en=Yx last)by(unfold Yx;rewrite G,Mem,Gu,Mu;reflexivity).
destruct(YgOs finish en out _(eq_trans EndMG MG1)K)as(Widths&Keys).
assert(Ar:YZ(set_locals ls(dec_clock iter)))by(exists old,fp,sp;exact(conj Ap O)).
destruct(YhlH(set_locals ls(dec_clock iter))last(ValWord out)src len old Mi Ar Ps Ls(proj1 Ap)ltac:(lia)Run)as(_&Eq&_);injection Eq as ->.
split.
{ exists iter;split;[exact Site|split;[exact Time|]];intros bo array payload rows count bs c Catalog.
apply(YeiW iter en bs payload rows count bo array c old Catalog(proj1 Ap)).
- rewrite(proj2(path_mapped _ _ _ _ M R)),(proj2 Mi);reflexivity.
- rewrite(reached_byte_order _ _ _ _ R),(reached_byte_order _ _ _ _ Site);reflexivity.
- intros a Lo Hi;rewrite Mem,Mu.
destruct(YcqC(set_locals ls(dec_clock iter))last old fp sp(ValWord old)a Mi Ap O Hi Run)as(next&_&_&_&Keep);exact Keep. }
split;[exact Widths|intros p count Pn Cn i Bound].
destruct(Keys p count Pn Cn i Bound)as(key&Word&Bnd);exists key;split;[exact Word|split;lia].
Qed.
End QcFz.
Module QcG0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QU QQ QG QJ Qak.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbY QaX.
Import extra.
Import asm.
Import lemmas.
Import Qan.
Import QbXk QQK QpL Qcc QcFz.
Theorem Yhlw {F}(start en:state 64 F)lower tx:mapped start ->reached QG.entry_call start Yaf en ->lower<=clock en -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdI iter ->YzS iter) ->Ya en(strlit "tx")tx -> (exists iter,reached QG.entry_call start YdI iter/\lower<=clock iter/\ forall bo arr pl rows n bs c,YbT iter bo arr pl rows n bs c ->YuN en bs(YeiV tx)) /\ YgOq en tx(fun key=>w2n YG<=w2n key).
Proof.
intros M R Cut Input Name.
destruct(Yhlv start en lower tx M R Cut Input Name)as(Origin&Width&Keys).
split;[exact Origin|split;[exact Width|]];intros p n Pn Cn j Bound.
destruct(Keys p n Pn Cn j Bound)as(key&Word&Low&High);exists key;auto.
Qed.
Theorem Yhlx {F}(start en:state 64 F)lower tx:mapped start ->reached QG.entry_call start Yaf en ->lower<=clock en -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdI iter ->YzS iter) ->Ya en(strlit "tx")tx ->YgOq en tx(fun key=>w2n YG<=w2n key).
Proof.
intros M R Cut Input Name;exact(proj2(Yhlw start en lower tx M R Cut Input Name)).
Qed.
End QcG0.
Module QcG1.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QdB Qai QQ QG QN QJ Qae QaT Qau Qat Qas Qcq Qab QcX QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QT.
Import QaM ProtectedGlobal Qak QEm.
Local Abbreviation mark:=(Yfv "sender").
Import Q8I Q8J QHm Qiz Qcc Qc4 Qlu QpL.
Definition Yhly(base top b:word 64)(bytes:N):=b=base/\bytes=w2n top-w2n base.
Theorem Yhlz {F}(start pre m:state 64 F)lower bs pl rows n bo arr c base tx log buf:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock pre ->reached QG.entry_call start Qc4.fresh_tx_call pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,m) ->YbT pre bo arr pl rows n bs c ->YuN pre bs(YeiV base) ->88<=w2n base ->(forall hp,Yn pre hp ->w2n base+400<=w2n hp) ->Ya3 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YcK bs pl rows n bo arr tx log buf(Yhly base tx)m.
Proof.
intros M B U P Cut At Run C Sep Floor Room Group.
destruct(YeiR start pre m lower bs pl rows n bo arr c M B U P Cut At Run C)as(_&Part).
pose proof Group as(h&os&fs&Hp&_&_&_&TxEnd&_&_&Bl&Tr&_&G&_).
destruct(Part tx log buf Group h os fs Bl Tr G)as(Old&_&_);pose proof(Room tx Old)as Fit.
split;[exact Group|split].
- intros hp H b bytes[-> ->];unfold Yn in H,Hp;rewrite Hp in H;injection H as<-;lia.
- intros hp old fresh H Bl' Tr' G' r I b bytes addr len[-> ->]Seg.
destruct(Part tx log buf Group hp old fresh Bl' Tr' G')as(_&_&Bind&Ready&New).
apply in_app_or in I as[I|I];unfold YU.
+right;exact(Sep tx old Bind Ready r I addr len Seg).
+left;pose proof(New r I addr len Seg);lia.
Qed.
End QcG1.
Module QcG2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae QN QT QU QQ QG QJ Qak.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbY QaX QVe QaR Qab Qai Qxa Qiz.
Import alignment.
Import Qpj QQK QcFo QcFp QcG0 QcG1 Qc4 QIE Qcq Qas.
Section Guarded.
Context {F:Type}(start first:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64).
Local Abbreviation guard:=(Ygx first bo arr pl rows n bs ws).
Hypothesis M:mapped start.
Hypothesis B:base_addr start=n2w sourceBase.
Hypothesis U:YB QG.entry_call start lower.
Hypothesis P:YA QG.entry_call start lower.
Hypothesis Seed:forall init,reached QG.entry_call start(Seq Yet YfC)init ->guard init.
Hypothesis Body:forall u v rv,reached QG.entry_call start Yaf u ->evaluate(Yaf,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->guard u ->guard v.
Theorem Yhm0 en m decoded ts log buf: (forall iter,lower<=clock iter ->reached QG.entry_call start YdI iter ->YzS iter) ->reached QG.entry_call start Yaf en ->lower<=clock en ->Ya en(strlit "tx")decoded ->evaluate(Qc4.fresh_tx_call,en)=(None,m) ->Ya3 m bs pl rows n bo arr ts log(BuilderKeyBuffer buf) ->YcK bs pl rows n bo arr ts log buf(Yhly decoded ts)m.
Proof.
intros Input At Cut Name Fresh Group.
destruct(YhlV start first lower bo arr pl rows n bs ws M B U P Seed Body en At Cut Input)as(obj&key&End& (Tx&Cell&K&Floor&h&fp&sp&Ap&Ord&Room) &_).
unfold Ya in Name,Tx;rewrite Name in Tx;injection Tx as<-.
destruct(Yhlw start en lower decoded M At Cut Input Name)as((it&Seen&Time&Blocks) &_).
destruct(YhlU start first lower bo arr pl rows n bs ws M B U P Seed Body it Seen Time)as(_& [_ Catalog] &_).
destruct(Yevm start first lower bo arr pl rows n bs ws en M B U P Seed Body At Cut)as(_& [_ Current] &_).
assert(Site:reached QG.entry_call start Qc4.fresh_tx_call en)by(eapply reached_child;[exact At|apply seq_left_run]).
apply(Yhlz start en m lower bs pl rows n bo arr ws decoded ts log buf M B U P Cut Site Fresh(Current ws eq_refl) (Blocks bo arr pl rows n bs ws(Catalog ws eq_refl))).
- change(2701132496<=w2n decoded)in Floor;lia.
- intros hp H;unfold Yn in H;rewrite(proj1 Ap)in H;injection H as<-;exact Room.
- exact Group.
Qed.
End Guarded.
End QcG2.
Module QcG3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QdB QN QJ QcA QaT Qau Qas Qcq Qab QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QT.
Import QaM ProtectedGlobal Qak QEm.
Import QS1 Qhj.
Local Abbreviation mark:=(Yfv "sender").
Import Q8I Q8J QHm Qiz Qlu Q0I.
Lemma Yhm1 {F}(s:state 64 F)bs pl rows n bo arr tx log builder:Ya3 s bs pl rows n bo arr tx log builder ->YHM s bs pl rows n bo arr tx log builder ->YpK s bs bo arr.
Proof.
intros(top&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&ND&Gr&Range)Sep h items Bind Ready.
assert(Eq:items=old).
{ apply(Yvu s h top bs _ items old Bind Bl Ready).
intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))). }
subst items;intros item I b len Seg;exact(Sep top old fresh Bl Tr Gr item(in_or_app _ _ _(or_introl I))b len Seg).
Qed.
Definition Yhm2(extra:word 64->N->Prop) (bo arr b:word 64)(len:N):=extra b len \/ (b=bo/\len=Ydl bo arr).
Lemma Yhm3 {F}(s:state 64 F)bs pl rows n bo arr tx log buf extra:YcK bs pl rows n bo arr tx log buf extra s ->w2n bo<=w2n arr ->YHM s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YcK bs pl rows n bo arr tx log buf(Yhm2 extra bo arr)s.
Proof.
intros(G&Bounds&Apart)Order Gap.
destruct(receipt_gap_layout s bs pl rows n bo arr tx log buf G Order Gap)as(_&Fits&Sep).
split;[exact G|split].
- intros h H b len[I|I];[exact(Bounds h H b len I)|exact(Fits h H b len I)].
- intros h old fresh H Bl Tr Gr item I b len c k[Q|Q]Seg; [exact(Apart h old fresh H Bl Tr Gr item I b len c k Q Seg)|exact(Sep h old fresh H Bl Tr Gr item I b len c k Q Seg)].
Qed.
End QcG3.
Module QcG4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QdB QN QJ QaT Qau Qas Qab QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QT.
Import QaM ProtectedGlobal Qak QEm.
Local Abbreviation mark:=(Yfv "sender").
Import Q8I Q8J QHm Qiz Q0I Q55.
Local Abbreviation price:= (Yfv "price").
Import Q7u QcG1 Qlu QbY.
Definition Yhm4 bs pl rows n bo arr ts log buf decoded b len:=YpM bs pl rows n bo arr ts log buf b len \/Yhly decoded ts b len.
Lemma Yhm5 {F}(s:state 64 F)bs pl rows n bo arr ts log buf decoded:YcK bs pl rows n bo arr ts log buf(Yhly decoded ts)s ->YcK bs pl rows n bo arr ts log buf(Yhm4 bs pl rows n bo arr ts log buf decoded)s.
Proof.
intros(G&Range&Sep).
destruct(Yeko s bs pl rows n bo arr ts log buf G)as(_&RangeH&SepH).
split;[exact G|split].
- intros h H b len[I|I];[exact(RangeH h H b len I)|exact(Range h H b len I)].
- intros h os fs H Bl Tr Gr item I b len x k[A|A]; [exact(SepH h os fs H Bl Tr Gr item I b len x k A)|exact(Sep h os fs H Bl Tr Gr item I b len x k A)].
Qed.
Import Q8N QcG3.
Definition Yhm6 bs pl rows n bo arr ts log buf decoded:=Yhm2(Yhm4 bs pl rows n bo arr ts log buf decoded)bo arr.
End QcG4.
Module QcG5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QJC QdB Qe3 Qan Qah Qai QQ QG QN QJ QY QaT Qau Qat Qay Qas Qab QU QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qaw QT QaJ QUb.
Import QaM ProtectedGlobal Qak QEm.
Import Qkp QHm Qiz Q55.
Import extra.
Import SiteTracker QbL Qcb.
Import QIm Qb30 Qb33 QbXr QVw QcEx QcFb QcG4 QcEq.
Theorem Yhm7 input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf c dir floor key decoded storage:let reg:=Ynx(Yhm6 bs pl rows n bo arr ts log buf decoded)key in let small:=Ynx(YpM bs pl rows n bo arr ts log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out Yf4 p ->caller_path Ye0 Yen e Yf4 p ->lower<=clock e ->FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals p)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=w2n decoded ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n ts ->w2n c+8<=w2n bs ->w2n buf+64<=w2n ts ->w2n bs+80<=w2n key ->Ya p(strlit "sender")key ->query_owned reg key ->YcK bs pl rows n bo arr ts log buf reg p ->query_owned small key ->YcK bs pl rows n bo arr ts log buf small p ->withdrawal_scan_catalog p bs pl rows n bo arr ts log buf c dir floor ->w2n ts+72<=w2n storage ->Yil ts storage p ->YcK bs pl rows n bo arr ts log buf reg e/\ forall b len a,reg b len ->YC b len a ->w2n bo<=w2n a ->w2n(YD bs)+52<=w2n a ->memory e a=memory p a.
Proof.
intros reg small D start U P Out Site Path Cut Bo J SB Bs Arr Dec Code Fl Ts Low Buf Fit Sender Q L Qs Ls C Order Empty.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(High:forall b len,reg b len ->w2n bs<=w2n b)by(intros b len[[[[_ H]|[->_]]|[->_]]|[->_]];lia).
assert(Own:w2n bs<=w2n(YD bs) ->reg(YD bs)64).
{ intro H;left;left;left;split;[apply QhV.active_key_region|exact H]. }
destruct(Yelf input ctxt s0 k out p e lower D Out Site Path Cut)as(bound&en&z&rv&Edge&Tail&Visit&Run&Time&InFrame&OutFrame&Name&BoundName).
assert(Se:Ya en(strlit "sender")key)by(unfold Ya;rewrite Name;exact Sender).
assert(Le:YcK bs pl rows n bo arr ts log buf reg en)by(change(YcK bs pl rows n bo arr ts log buf reg(Yj en));rewrite InFrame;exact L).
assert(Lse:YcK bs pl rows n bo arr ts log buf small en)by(change(YcK bs pl rows n bo arr ts log buf small(Yj en));rewrite InFrame;exact Ls).
pose proof(withdrawal_scan_catalog_frame p en _ _ _ _ _ _ _ _ _ _ _ _ InFrame C)as Ce.
destruct(Yhl3 input ctxt s0 k out en z lower key rv bs pl rows n bo arr ts log buf c dir floor reg D U P Out Visit Run Time Se SB ltac:(lia)Low Buf Code Ts High Own Q Le Ce)as(Lz&Cz&CheckWords).
assert(Ee:Yil ts storage en)by(change(Yil ts storage(Yj en));rewrite InFrame;exact Empty).
destruct(ordinary_check_storage input ctxt s0 k out en z lower bs pl rows n bo arr ts log buf c dir floor key storage rv D U P Out Visit Run Time SB ltac:(lia)Code Fl Ts Buf Low Fit Qs Se Lse Ce Order Ee)as(_&_&Ez).
assert(Lb:YcK bs pl rows n bo arr ts log buf reg bound)by(change(YcK bs pl rows n bo arr ts log buf reg(Yj bound));rewrite OutFrame;exact Lz).
assert(Eb:Yil ts storage bound)by(change(Yil ts storage(Yj bound));rewrite OutFrame;exact Ez).
pose proof(withdrawal_scan_catalog_frame z bound _ _ _ _ _ _ _ _ _ _ _ _ OutFrame Cz)as Cb.
pose proof(reached_child _ _ _ _ _ _ Site Edge)as Rb.
assert(Sb:Ya bound(strlit "sender")key)by(unfold Ya;rewrite BoundName;exact Sender).
destruct(Yelg input ctxt s0 k out bound e lower key D U P Out Rb Tail Cut Sb)as(q&Seen&End&Sq&Second).
destruct(Second bs pl rows n bo arr ts log buf c dir floor reg SB ltac:(lia)Low Buf ltac:(lia)High Q Lb Cb)as(Lq&Cq&LookupWords&Saved).
pose proof(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root Yf4 p)Edge)Seen)as Rq.
destruct(YYM start p lower bo M(Yac _ _ _ D)U P(reached_trans _ _ _ _ _ _ Out Site)ltac:(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia)Bo)as(sk&log0&_&_&Names).
destruct(Names _ _(reached_root Yf4 p))as(J0&_);rewrite J in J0;injection J0 as<-.
destruct(ordinary_edits_preserve_region input ctxt s0 k out p q e lower bs pl rows n bo arr ts log buf c dir floor key storage reg D U P Out Site Rq End Cut Bo(proj1(Names _ _ Rq))SB ltac:(lia)Arr Fl Ts Low Buf ltac:(lia)Fit Q Sq Order High(conj Lq(conj Cq(Saved storage ltac:(lia)Order Eb))))as((LeNd&_&_) &EditWords).
split;[exact LeNd|].
intros b len a R A Lo Hi.
rewrite(EditWords _ _ a R A ltac:(lia)),(LookupWords _ _ a R A).
change(memory(Yj bound)a=memory p a);rewrite OutFrame;change(memory z a=memory p a).
rewrite(CheckWords _ _ a R A ltac:(lia)ltac:(lia));exact(f_equal(fun st=>memory st a)InFrame).
Qed.
End QcG5.
Module QcG6.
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
Import QJ QaM QaX QbXk QhE QN QT QZ Qae.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Definition Yhm8 {F}(s:state 64 F) (tx top:word 64) :=w2n tx+400<=w2n top/\ forall p n,Yl s tx 208=panSem.Word p ->Yl s tx 216=panSem.Word n ->forall j,j<w2n n ->w2n(YgU p(n2w j)24)+8<=w2n top.
Lemma Yhm9 {F}(s:state 64 F)tx top P:Yn s top ->w2n tx+400<=w2n top ->YgOq s tx P ->Yhm8 s tx top.
Proof.
intros Hp Fit(L&_);split;[exact Fit|].
intros p n B C j J;destruct(YgOr s tx p n j L B C J)as(h&fp&sp& (H&_) &_&_&End).
unfold Yn in Hp;rewrite Hp in H;injection H as<-;exact End.
Qed.
Lemma YhmA {F}(s t:state 64 F)tx top:Yhm8 s tx top -> (forall d,d=208 \/d=216 ->Yl t tx d=Yl s tx d) ->Yhm8 t tx top.
Proof.
intros(Fit&Bound)Same;split;[exact Fit|].
intros p n B C;rewrite(Same 208(or_introl eq_refl))in B;rewrite(Same 216(or_intror eq_refl))in C;exact(Bound p n B C).
Qed.
End QcG6.
Module QcG7.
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
Import QJ QaM QaX Qar QbXk QN QT QZ Qae Qaa.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QcG6 Q1Y QWJ.
Lemma YhmB {F}(s t:state 64 F)decoded top next fp sp P:YgOq s decoded P ->Yn s top ->YaI t next fp sp ->YbA next fp sp ->w2n top<=w2n next ->(forall a,w2n decoded<=w2n a ->w2n a+8<=w2n top ->memory t a=memory s a) ->YgOq t decoded P/\Yhm8 t decoded top.
Proof.
intros(L&Keys)Hp At Ord Grow Words.
pose proof L as(p&n&widths&B&Count&Len&Sum&Stored& (h&f&st&Ap&_&Fit&Bound) &Above).
unfold Yn in Hp;rewrite(proj1 Ap)in Hp;injection Hp as<-.
assert(Header:forall d,d<=216 ->Yl t decoded d=Yl s decoded d).
{ intros d H;apply Words;rewrite Yo by(pose proof(w2n_lt h);lia);lia. }
assert(Width:forall j,j<w2n n ->memory t(YlV p(n2w j))=memory s(YlV p(n2w j))).
{ intros j J;assert(N:w2n(n2w j:word 64)<w2n n)by(rewrite w2n_n2w,N.mod_small;[exact J|pose proof(w2n_lt n);lia]).
apply Words;[specialize(Above _ N);lia|exact(Bound _ N)]. }
split;[split|].
- exists p,n,widths;split;[rewrite Header by lia;exact B|split;[rewrite Header by lia;exact Count|]].
split;[exact Len|split;[exact Sum|split]].
+eapply YbCg;[exact Stored|intros j J;apply Width;lia].
+split;[|exact Above];exists next,fp,sp;split;[exact At|split;[exact Ord|split;[lia|intros j J;specialize(Bound j J);lia]]].
- intros q count Q N j J;rewrite Header in Q,N by lia.
destruct(Keys q count Q N j J)as(key&Cell&K);exists key;split;[|exact K].
destruct(YgOr s decoded q count j L Q N J)as(h' &_&_& (H&_) &_&Lo&Hi).
rewrite(proj1 Ap)in H;injection H as<-;rewrite Words by lia;exact Cell.
- apply(YhmA s t decoded h(Yhm9 s decoded h P(proj1 Ap)Fit(conj L Keys))).
intros d[->| ->];apply Header;lia.
Qed.
End QcG7.
Module QcG8.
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
Import ProtectedGlobal.
Import QaM Qar QvB Qav QG QkC QiP QBV Qtb QzD.
Import FrameIterationWork Qa4.
Import QBy Qai Qci QbY QaX QIm.
Local Example transaction_environment_observer:forallb(YaF Ye0 YmW)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YhmC {F}(start e:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yen e ->lower<=clock e ->YZ e.
Proof.
intros M B U P At Cut.
refine(Yli Ye0 start e Yen lower transaction_environment_observer env_init_exclusion eq_refl eq_refl _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End QcG8.
Module QcG9.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QdB QN QJ QcA QaT Qau Qas Qcq Qab QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QT.
Import QRK QaM Qoy ProtectedGlobal Qak QEm.
Import QS1 QHm Qiz QU6.
Import extra.
Import SiteTracker QbL.
Import QIm QbY.
Local Example environment_path_slots:first_before(Yfv "price")Ye0(Ydn false)=Some Yf4/\ spine_slot Ye0(strlit "tx")(Ydn false)=true.
Proof. vm_compute;split;reflexivity. Qed.
Import QS1 QcA.
Definition YhmD {F}(s:state 64 F)bs pl rows n bo arr:=forall tx log buf,Ya3 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YHM s bs pl rows n bo arr tx log(BuilderKeyBuffer buf).
Lemma YhmE {F}(s:state 64 F)bs pl rows n bo arr tx log buf:Ya3 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YHM s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YhmD s bs pl rows n bo arr.
Proof.
intros(h&old&fresh&_&_&_&_&_&_&Ts&Bl&Tr&_&Gr&_)Gap tx' log' buf' (h' &os&fs&_&_&_&_&_&_&Ts' &_)top xs ys B T G.
rewrite Ts in Ts';injection Ts' as<-.
destruct(YqU s h top bs tx _ _ old fresh xs ys _ _ Bl Tr Gr B T G)as(<- & <-).
exact(Gap h old fresh Bl Tr Gr).
Qed.
End QcG9.
Module QcGA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qad Qae QN QT QU QQ Qac QJ QbY QaX QVe QaR Qab Qxa Qiz Qb11 QlD Qb15 Qaf Qb14 Qb1I Qaq Qb12 QEm Qb2F QbD Qbc QaM Qb1J Qbo.
Import alignment.
Import Qb2G.
Import SiteTracker QcV Qe8 Qav QrL Qad QbD Qdu Qag QaP Qcr Qrl Qbb Qan.
Import Q8c Qb2H QBs Qb2K Qb2I Qb2J Qaj Qb14 Qb11 Qb2F Qbc Qbo QEm Qb12 Qb15 Qb1J Qb1I QaM Qdo Qc7.
Import finite_map alist.
Import QN QT QJ Qaf Qav Qaq QaH Qaj.
Import asm.
Import Qaf QU QhQ QaM QaX Qa3 Qa6 Qad Qaj Qbb QQ QbL.
Import lemmas.
Import Qhz QtJ Qbo Qoa Qh7 Qag QfR Qac QaP Qcr Q17 Qan QU QaGB.
Import SiteTracker QwC QeL QrD Q8c Qb15 Qb1H Qbe.
Import Qb1I QEm Qdo Qae Qb1J QbD Qb1K Qb2G Qb2H Qb2I Qb2J QlD QBs QHm Qiz Qb11 Qb14.
Import extra.
Import QJ Qav QQ QaX QU QN QT Qad Qac Qaq Qaf Qaj Qan Qcr QlD Qae Qiz Qb1J QEm QaM Qbo Qbe Qb2v Qb2w Qb2t Qag Qb12 Qb14.
Import Qb2g Qb2I Qb2K Qb2H Qb2G SiteTracker Q17 Qey QcV Qr0 Qb3c.
  Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Definition Y5V:=Eval vm_compute in before_mark Ymc YvM.
Definition YhmF:=Eval vm_compute in YedO prefix_leaf Ymc Y5V.
Definition word_local(x:varname):bool:=existsb(fun n=>bool_decide(n=x))(map strlit["al_addrs";"nal";"al_keys";"nkeys";"index";"txh"]).
Definition is_one(sh:shape):bool:=match sh with One=>true|_=>false end.
Definition YhmG(sh:shape):bool:=match sh with Comb(One::One::_)=>true|_=>false end.
Definition YhmH(x:varname)(sh:shape):bool:=(negb(word_local x) ||is_one sh) && (negb(bool_decide(x=strlit "intrinsic")) ||YhmG sh).
Example guest_store_good:forallb(YcMN YhmH)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YhmI(v:exp 64):bool:=match v with|Var Local x=>word_local x|Op _ _|panLang.Const _=>true|panLang.Load One _=>true|RField i(Var Local x)=>bool_decide(x=strlit "intrinsic") &&(i<?2) |_=>false end.
Definition YhmJ(q:prog 64):=match q with|panLang.Store(Op asm.Add[Var Local k;panLang.Const c])v=>bool_decide(k=strlit "te") &&(w2n c<?193) &&YhmI v|_=>false end.
Example listed_checks:forallb(YedM prefix_leaf(fun f=>YedI f||Yejq f))(spine_pieces Ymc Y5V)=true/\ forallb(fun q=>negb(YedL q) ||YhmJ q)YhmF=true/\ forallb Yeen YhmF=true/\ excludes_site no_mark Y7l Y5V=true/\fw[]Y5V=true/\YD7 Y5V=true/\ excludes_site no_mark clean Y5V=true/\ forallb(YaF YhmJ clean)(functions guestAst)=true/\ forallb(fun k=>forallb(Qag.entry_ok k Yeef)(functions guestAst) &&keeps_key k Yeef Y5V)(map strlit["keccak_st";"keccak_pad"])=true/\ keeps_local(strlit "te")Y5V&&nobind(strlit "te")Y5V=true/\ filter Yef7 YhmF=[copy_site false;copy_site true] /\ first_mark Ymc YvM=Some Ykj/\ forallb Yeki YhmF=true/\decls_good YhmH Y5V=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example listed_binding:exists args,Y5V=DecCall(strlit "al_keys")One(strlit "alloc")args cut_key_tail.
Proof. eexists;vm_compute;reflexivity. Qed.
Lemma one_val(v:panSem.v 64):is_one(shape_of v)=true ->exists w,v=Val w.
Proof. destruct v;cbn;[eauto|discriminate|discriminate]. Qed.
Lemma YhmK(vs:list(panSem.v 64)):YhmG(shape_of(RStruct vs))=true ->exists w0 w1 rest,vs=Val w0::Val w1::rest.
Proof.
destruct vs as[|v0[|v1 rest]];cbn;try discriminate.
- destruct v0;cbn;discriminate.
- destruct v0,v1;cbn;try discriminate;eauto.
Qed.
Lemma YhmL {F}(u:state 64 F)v val:Ys9 YhmH u ->YhmI v=true ->eval u v=Some val ->list.LENGTH(flatten val)<=1.
Proof.
intros G Vo E.
destruct v as[w|k x|es|i e|nm fl|fld e|sh ad|ad|ad|op es|op es|cmp e1 e2|sh e1 e2| | |];cbn[YhmI]in Vo;try discriminate Vo.
- cbn[eval]in E;injection E as<-;cbn;lia.
- destruct k;[|discriminate Vo].
cbn[eval]in E;pose proof(G _ _ E)as Gx;unfold YhmH in Gx;rewrite Vo in Gx;cbn[negb orb andb]in Gx.
apply andb_true_iff in Gx as(One&_);destruct(one_val _ One)as(w& ->);cbn;lia.
- destruct e as[w|k y|es|j e'|nm fl|fld e'|sh' ad|ad|ad|op es|op es|cmp e1 e2|sh' e1 e2| | |];try discriminate Vo.
destruct k;[|discriminate Vo].
apply andb_true_iff in Vo as(Nm&Lt);apply bool_decide_spec in Nm;subst y;apply N.ltb_lt in Lt.
cbn[eval]in E;destruct(FLOOKUP(locals u)(strlit "intrinsic"))as[val0|]eqn:L;[|discriminate E].
pose proof(G _ _ L)as Gx;unfold YhmH in Gx;rewrite(proj2(bool_decide_spec _)eq_refl)in Gx.
apply andb_true_iff in Gx as(_&Ph);cbn[negb orb]in Ph.
destruct val0 as[w|vs|nm fl];try discriminate E.
destruct(YhmK vs Ph)as(w0&w1&rest& ->).
destruct(_<? _)%N in E;[|discriminate E];injection E as<-.
assert(I:i=0 \/i=1)by lia;destruct I as[->| ->];cbn;lia.
- destruct sh;try discriminate Vo;cbn[eval]in E.
destruct(is_wf_shape _ _);[|discriminate E];destruct(eval u ad)as[vv|];[|discriminate E];destruct vv as[wl| |];try discriminate E;destruct wl;try discriminate E.
unfold mem_load in E;cbn[mem_load_f]in E;destruct(classical_dec _);[injection E as<-;cbn;lia|discriminate E].
- cbn[eval]in E;destruct(extra.OPT_MMAP _ _);[|discriminate E];match type of E with context[if ?c then _ else _]=>destruct c end;[|discriminate E].
destruct(wordLang.word_op _ _);cbn in E;[injection E as<-;cbn;lia|discriminate E].
Qed.
Lemma YhmM q:YhmJ q=true ->exists c v,q=panLang.Store(Op asm.Add[Var Local(strlit "te");panLang.Const c])v/\w2n c<193/\YhmI v=true.
Proof.
intros T;unfold YhmJ in T.
repeat match type of T with context[match ?z with _=>_ end]=>destruct z;try discriminate T end.
repeat rewrite andb_true_iff in T;destruct T as((Nm&Lt) &Vo).
apply bool_decide_spec in Nm;subst;apply N.ltb_lt in Lt;eexists _,_;split;[reflexivity|auto].
Qed.
Import Qb2C.
Section Slots.
Context {F:Type}(t:state 64 F)(h te0 st pad x:word 64).
Hypothesis Mt:mapped t.
Hypothesis Ht:Yn t h.
Hypothesis Lt:w2n h<=w2n Yy.
Hypothesis Layout:Yb6 t st pad YG.
Hypothesis Te:Ya t(strlit "te")te0.
Hypothesis Above:w2n YG<=w2n x.
Hypothesis TeBelow:w2n te0+200<=w2n x.
Hypothesis Below:w2n x+8<=w2n h.
Hypothesis Good:Ys9 YhmH t.
Local Abbreviation body:=Y5V.
Local Abbreviation P:=(fun u:state 64 F=>memory u x=memory t x).
Lemma slot_same(u v:state 64 F):Yx v=Yx u ->P u ->P v.
Proof. clear TeBelow. intros E;cbv beta;rewrite(f_equal fst E:memory v=memory u);auto. Qed.
Lemma listed_call_in_root q u:reached body t q u ->call_mark q=true ->lreach body t q u.
Proof. clear TeBelow.
destruct listed_checks as(_&_&_&Root&_).
intros R Mk;destruct(YPj _ _ _ _ R)as[Lr|(p&s&f&args&b&ls&rt&Rp&Here&Enter&Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark Y7l p=true).
{ clear -Rp Mt Root;induction Rp;[exact Root|].
exact(YAN no_mark Y7l call_clean_calls _ _ _ _(YJ _ _(proj1 Mt)_ _ Rp)H IHRp). }
assert(Cl:Y7l f=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[excludes_site no_mark negb andb]in Cp;try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst[[tag[k hh]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(YJ _ _(proj1 Mt)_ _ Rp)as Cs.
pose proof(YeP call_mark Y7l call_clean_marks s f args b ls rt Cs Enter Cl)as Eb.
pose proof(YaU call_mark Y7l call_clean_marks b(set_locals ls(dec_clock s))_ _ Cs Eb(Yaa _ _ _ _ Lb))as Mk'.
congruence.
Qed.
Lemma listed_dest_fresh q f args u y:reached body t q u ->YN q f args ->Y9V f args=Some y ->memb y call_names=true ->exists p,FLOOKUP(locals u)y=Some(ValWord p) /\w2n h<=w2n p<=w2n Yy.
Proof. clear TeBelow.
destruct listed_checks as(_&_&_&_&Fw&Fl&_).
intros R Here Db My.
assert(Mk:call_mark q=true)by(destruct q;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[call_mark];rewrite Db;exact My).
pose proof(listed_call_in_root q u R Mk)as Lr.
assert(HA:forall z sh f args tl(s:state 64 F),lreach body t(DecCall z sh f args tl)s ->Yee1 f=true ->exists hp,Yn s hp/\w2n h<=w2n hp<=w2n Yy).
{ intros z sh f0 args0 tl s Ls Tf.
destruct(YpP YeeB body t s(DecCall z sh f0 args0 tl)(w2n h)tracked_observer_checked(proj1 Mt)Fl ltac:(exists h;split;[exact Ht|split;[lia|exact Lt]])(Yaa _ _ _ _ Ls)Tf)as(hp&Hp&Span).
exists hp;split;[exact Hp|exact Span]. }
destruct(Yeel body t(w2n h)(proj1 Mt)HA[]q u Fw(fun z I=>match I with end)Lr)as(env&Fq&Ok).
assert(D:dest_ok env f args=true).
{ destruct q;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[fw]in Fq;apply andb_true_iff in Fq;tauto. }
unfold dest_ok in D;rewrite Db,My in D;cbn[negb orb]in D.
unfold memb in D;apply existsb_exists in D as(k&In&E);apply bool_decide_spec in E;subst k.
exact(Ok y In).
Qed.
Lemma listed_sponge q u:reached body t q u ->Yb6 u st pad YG.
Proof. clear TeBelow.
destruct listed_checks as(_&_&_&_&_&_&_&_&K&_).
intros At;cbn[map forallb]in K;repeat rewrite Bool.andb_true_iff in K.
destruct K as((Cs&Bs) & (Cp&Bp) &_).
destruct(Yai _ _ Cs body t q u(proj1 Mt)Bs At)as(_&Gs).
destruct(Yai _ _ Cp body t q u(proj1 Mt)Bp At)as(_&Gp).
destruct Layout as(Ks&Kp&Rest);split;[rewrite Gs;exact Ks|split;[rewrite Gp;exact Kp|exact Rest]].
Qed.
  Lemma listed_copy_cursor u high:reached body t(copy_site high)u ->exists keys k,Ya u(strlit "al_keys")keys/\Ya u(strlit "k")(n2w k) /\Ybx3 keys k.
Proof. clear TeBelow.
intros At.
assert(Mark:call_mark(copy_site high)=true)by(destruct high;reflexivity).
pose proof(listed_call_in_root _ u At Mark)as Lex.
destruct listed_binding as(args&B).
rewrite B in Lex.
destruct(Yl9 _ _ _ _ _ _ _ _ Lex)as[(Bad&_)|(pc&ls&rt&val&last&Enter&Run&_&Tail)];[destruct high;discriminate Bad|].
pose proof(tracked_return t last(strlit "alloc")args pc ls rt val h(proj1 Mt)eq_refl Enter Run Ht)as ->.
exists h;apply(installed_copy_site(set_var(strlit "al_keys")(ValWord h)(set_locals(locals t)last))u h high); [exact(YI _ _ _ _ Run Mt)|apply YaT|exact Lt|exact Tail].
Qed.
Lemma slot_te_in_root a v u:reached body t(panLang.Store a v)u ->YhmJ(panLang.Store a v)=true ->lreach body t(panLang.Store a v)u.
Proof. clear TeBelow.
destruct listed_checks as(_&_&_&_&_&_&Root&TeClean&_).
intros R Ft;destruct(YPj _ _ _ _ R)as[Lr|(p&s&f&args&b&ls&rt&Rp&Here&Enter&Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark clean p=true).
{ clear -Rp Mt Root;induction Rp;[exact Root|].
exact(YAN no_mark clean clean_calls _ _ _ _(YJ _ _(proj1 Mt)_ _ Rp)H IHRp). }
assert(Cl:clean f=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[excludes_site no_mark negb andb]in Cp;try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst[[tag[k hh]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(YJ _ _(proj1 Mt)_ _ Rp)as Cs.
pose proof(YeP YhmJ clean TeClean s f args b ls rt Cs Enter Cl)as Eb.
pose proof(YaU YhmJ clean TeClean b(set_locals ls(dec_clock s))_ _ Cs Eb(Yaa _ _ _ _ Lb))as Mk.
congruence.
Qed.
Lemma YhmN q:YhmJ q=true -> (forall c v,q=panLang.Store(Op asm.Add[Var Local(strlit "te");panLang.Const c])v ->w2n c<193 ->w2n te0+w2n c<dimword 64/\ (w2n te0+w2n c+8<=w2n x \/w2n x<w2n te0+w2n c)) ->Yej body t P q.
Proof. clear Ht Lt Layout Above Below TeBelow.
destruct listed_checks as(_&_&_&_&_&_&_&_&_&Keep&_&_&_&Decls).
intros Ts Apart;destruct(YhmM q Ts)as(c&v& -> &Lc&Vo).
destruct(Apart c v eq_refl Lc)as(Fit&Where).
intros u r w At Pu Run _.
pose proof(path_mapped _ _ _ _ Mt At)as Mu.
pose proof(slot_te_in_root _ _ u At Ts)as Lr.
pose proof(Yjq _ _ _ _ _ Keep Lr)as Lte.
assert(Tu:Ya u(strlit "te")te0)by(unfold Ya in*;rewrite Lte;exact Te).
assert(Off:Yzx(strlit "te")(Op asm.Add[Var Local(strlit "te");panLang.Const c])=Some(w2n c))by(cbn[Yzx];destruct(decide _)as[_|N];[reflexivity|contradiction N;reflexivity]).
pose proof(Yaeh _ _ _ u te0 Off Tu)as A.
destruct(YcMW YhmH guest_store_good body t _ u(proj1 Mt)Decls Good At)as(Gu&_).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A in Run.
destruct(eval u v)as[val|]eqn:V;[|injection Run as _<-;exact Pu].
pose proof(YhmL u v val Gu Vo V)as Len.
cbn[ValWord]in Run;rewrite(proj2 Mu)in Run.
destruct(mem_stores _ _ _ _)as[mem|]eqn:W;injection Run as _<-;[|exact Pu].
assert(Ad:w2n(te0+n2w(w2n c))%w=w2n te0+w2n c).
{ rewrite n2w_w2n;unfold word_add;rewrite w2n_n2w,N.mod_small;[reflexivity|exact Fit]. }
cbn[memory set_memory];destruct Where as[Left|Right].
- rewrite(YenR _ _ _ _ W x ltac:(rewrite Ad;lia));exact Pu.
- rewrite(Yejd _ _ _ _ x W ltac:(rewrite Ad;lia));exact Pu.
Qed.
Lemma YhmO q:YhmJ q=true ->Yej body t P q.
Proof.
intros Site;apply(YhmN q Site);intros c v Eq LtC.
pose proof(w2n_lt x);split;[lia|left;lia].
Qed.
Lemma slot_memcpy q args:List.In q YhmF ->Yeen q=true ->YN q(strlit "memcpy")args ->YcR body t P q(strlit "memcpy")args.
Proof. clear TeBelow.
destruct listed_checks as(_&_&_&_&_&_&_&_&_&_&Copies&_).
intros Member In Here u b ls rt r v At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mt At)as Mu.
assert(On:Yef7 q=true)by(destruct q;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
assert(E:List.In q(filter Yef7 YhmF))by(apply filter_In;auto).
rewrite Copies in E;assert(Hq:exists high,q=copy_site high)by(destruct E as[<-|[<-|[]]];[exists false|exists true];reflexivity).
destruct Hq as(high& ->).
assert(Ea:args=Qb1K.copy_args high)by(destruct high;exact(eq_sym(proj2 Here))).
destruct(Yeeg u v(strlit "memcpy")args b ls rt r(proj1 Mu)ltac:(cbn[Yeea map List.In];tauto)Enter Run Flow)as(ret& ->).
destruct(listed_copy_cursor u high At)as(keys&k&Keys&K&Room).
pose proof(proj1(Yeeq _ _ args In Here)eq_refl)as Sh.
destruct args as[|d rest];[discriminate Sh|];unfold Yeem in Sh;destruct(YeeY d)as[y|]eqn:Ex;[|discriminate Sh].
assert(Db:Y9V(strlit "memcpy")(d::rest)=Some y)by(unfold Y9V;rewrite(proj2(bool_decide_spec _)eq_refl);exact Ex).
destruct(listed_dest_fresh _ _ _ u y At Here Db Sh)as(p&Ly&Lo&Hi).
pose proof(Yeeh u v(d::rest)b ls rt ret(w2n h)(proj1 Mu)Enter ltac:(intros vs dv nv Av D0 N2;rewrite Ea in Av;destruct(Yef8 u keys k high vs dv nv Keys K Room Av D0 N2)as(Base&Room' &Fit);split;[pose proof(Base d rest y p(eq_sym Ea)Ex Ly);lia|exact(conj Room' Fit)])Run)as Keep.
cbv beta;rewrite(Keep x Below);exact Pu.
Qed.
Lemma slot_keccak q args:Yeen q=true ->YN q(strlit "keccak256")args ->YcR body t P q(strlit "keccak256")args.
Proof. clear TeBelow.
intros In Here u b ls rt r v At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mt At)as Mu.
destruct(Yeeg u v(strlit "keccak256")args b ls rt r(proj1 Mu)ltac:(cbn[Yeea map List.In];tauto)Enter Run Flow)as(ret& ->).
pose proof(proj2(Yeeq q _ args In Here)(or_introl eq_refl))as Sh.
destruct args as[|a1[|a2[|a3[|a4 rest]]]];try discriminate Sh;destruct a3 as[|[]y| | | | | | | | | | | | | |];try discriminate Sh.
assert(Db:Y9V(strlit "keccak256")[a1;a2;Var Local y]=Some y)by(vm_compute;reflexivity).
destruct(listed_dest_fresh q _ _ u y At Here Db Sh)as(p&Ly&Lo&Hi).
pose proof(listed_sponge q u At)as(Ks&Kp&As&Ap&Sp1&Sp2).
change(w2n YG)with 2701132496 in Sp2.
pose proof(Yeei u v _ b ls rt ret st pad(fun a=>a=x)(proj1 Mu)Enter Ks Kp As Ap ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(intros a ->;change(w2n YG)with 2701132496 in Above;lia)ltac:(intros vs o Av N2;rewrite(Yeer u y a1 a2 p vs o Ly Av N2);split;[change(w2n Yy)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia|intros a ->;lia])Run)as Keep.
cbv beta;rewrite(Keep x eq_refl);exact Pu.
Qed.
Theorem YhmP: (forall q,List.In q YhmF ->YhmJ q=true ->Yej body t P q) ->spine_ok body t P Ymc body.
Proof. clear TeBelow.
intros Stores.
destruct listed_checks as(Check&Only&Shapes&_&_&Fl&_&_&_&_&_&_&Tracked&_).
apply(YedP body t P slot_same prefix_leaf _ Ymc _ Check).
- intros q In Leaf;unfold prefix_leaf in Leaf;destruct(arithmetic_read_only YedI q)eqn:Ro.
+intros u r v A Pu E _;apply(slot_same u v);[|exact Pu].
exact(YdD YedI YedJ q Ro u v r(YJ _ _(proj1 Mt)_ _ A)E).
+apply(Stores q In);apply List.forallb_forall with(x:=q)in Only;[|exact In];cbn beta in Only;cbn[orb]in Leaf;rewrite Leaf in Only;exact Only.
- intros q f args In Cal Here;cbn beta in Cal;destruct(YedI f)eqn:Rd.
+intros u b ls rt r v A Pu(vs&Args&Look&Tick)E _.
pose proof(YJ _ _(proj1 Mt)_ _ A)as Cu;rewrite Cu in Look.
apply(slot_same u v);[|exact Pu].
exact(YedJ f Rd vs b ls rt Look(set_locals ls(dec_clock u))v r Cu E).
+unfold Yejq in Cal;destruct(Yede f)eqn:Alloc.
*intros u b ls rt r v Rloc Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mt Rloc)as Mu.
assert(Family:List.In f YedV).
{ unfold Yede in Alloc;repeat rewrite Bool.orb_true_iff in Alloc;rewrite !bool_decide_spec in Alloc.
destruct Alloc as[[[->| ->]| ->]| ->];cbn[YedV map List.In];tauto. }
destruct(Yedd u v f args b ls rt r(proj1 Mu)Family Enter Run Flow)as(ret& ->).
assert(Tr:YeeB q=true).
{ apply List.forallb_forall with(x:=q)in Tracked;[|exact In].
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[Yeki]in Tracked;rewrite Alloc in Tracked;exact Tracked. }
destruct(YpP YeeB body t u q(w2n h)tracked_observer_checked(proj1 Mt)Fl ltac:(exists h;split;[exact Ht|lia])Rloc Tr)as(hu&Hu&Low&High).
destruct(Yee0 u v f args b ls rt ret hu Alloc Mu Enter Run Hu High)as(_&Keep&_).
cbv beta;rewrite(Keep x ltac:(lia));exact Pu.
*pose proof Shapes as Shq;apply List.forallb_forall with(x:=q)in Shq;[|exact In].
cbn in Cal;apply Bool.orb_true_iff in Cal;rewrite !bool_decide_spec in Cal;destruct Cal as[->| ->].
-- exact(slot_memcpy q args In Shq Here).
-- exact(slot_keccak q args Shq Here).
Qed.
Theorem YhmQ a: (forall q,List.In q YhmF ->YhmJ q=true ->Yej body t P q) ->caller_path Ymc Ykj a YvM t ->memory a x=memory t x.
Proof.
intros Stores Path;pose proof(YhmP Stores)as Ok.
apply(Yeew body t P Ymc ltac:(intros s0 t0 E;cbv beta;rewrite(f_equal(@memory _ _)E:memory t0=memory s0);auto) (fun _ _ _ _ _=>eq_refl)(fun _ _ _=>eq_refl)(fun _ _ _ _ _ _=>eq_refl)Ykj a _ t Path(reached_root _ _)Ok);reflexivity.
Qed.
Theorem YhmR a:caller_path Ymc Ykj a YvM t ->memory a x=memory t x.
Proof. apply YhmQ;intros q _;apply YhmO. Qed.
End Slots.
End QcGA.
Module QcGB.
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
Import Qam QN QT.
Open Scope N_scope.
Import QU QaM Qak QJ.
Local Opaque evaluate Yi.
Import Qdb Q4U Qde QaI QZ.
Definition copy_count:prog 64:=Store(increment(strlit "te")(n2w 152))(Yw1 280).
Definition YhmS:prog 64:=Store(increment(strlit "te")(n2w 144))(Yw1 272).
Definition YhmT:exp 64:=Cmp asm.NotEqual(Var Local(strlit "issc"))(Const(n2w 0)).
Definition YhmU:=If YhmT(Seq YhmS copy_count)Skip.
Definition YhmV:=match find_binding(strlit "issc")Yaf with Some(DecCall _ _ _ _(Seq _ q))=>q|_=>Skip end.
Local Opaque Yi evaluate YhmV.
Lemma YhmW {F} (s t:state 64 F)ret:evaluate(Yh guestFn_tx_is_setcode,s)=(Some(panSem.Return ret),t) ->exists tag,eval s(Yw1 0)=Some(ValWord tag) /\ret=ValWord(if decide(tag=n2w 4)then n2w 1 else n2w 0).
Proof.
intro E;change(evaluate(Seq(If(Cmp asm.Equal(Yw1 0)(Const(n2w 4))) (panLang.Return(Const(n2w 1)))Skip)(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
fold(eval s(Yw1 0))in E;destruct(eval s(Yw1 0))as[[[tag]| |]|]eqn:Tag;try discriminate E.
exists tag;split;[reflexivity|];cbn[asm.word_cmp ValWord]in E;destruct(decide(tag=n2w 4))as[->|Neq].
- change(evaluate(panLang.Return(Const(n2w 1)),s))with(evaluate(panLang.Return(Const(n2w 1)),s))in E.
rewrite(evaluate_eqn(panLang.Return _))in E;injection E as<- _;reflexivity.
- assert(Off:bool_decide(tag=n2w 4)=false)by(destruct(bool_decide(tag=n2w 4))eqn:O;[apply bool_decide_spec in O;contradiction|reflexivity]).
rewrite Off in E;rewrite(evaluate_eqn Skip)in E;cbn[evaluate_body]in E;rewrite(evaluate_eqn(panLang.Return _))in E;injection E as<- _;reflexivity.
Qed.
Lemma YhmX {F} (s t:state 64 F):evaluate(copy_count,s)=(None,t) ->exists te count,Ya s(strlit "te")te/\eval s(Yw1 280)=Some(ValWord count) /\Yl t te 152=panSem.Word count.
Proof.
intro E;destruct(Yuq _ _ _ _ E)as(v&V).
destruct(Yg4 _ _ _ V)as(count& ->).
destruct(FLOOKUP(locals s)(strlit "te"))as[[[te]| |]|]eqn:Te.
- pose proof(YbQ _ _ _ _ _ _(Ybg s _ te(n2w 152)Te)V E)as(_&Store&_).
exists te,count;auto.
- unfold copy_count in E;rewrite evaluate_eqn in E;cbn[evaluate_body increment eval OPT_MMAP option.OPTION_BIND]in E;rewrite Te in E;discriminate E.
- unfold copy_count in E;rewrite evaluate_eqn in E;cbn[evaluate_body increment eval OPT_MMAP option.OPTION_BIND]in E;rewrite Te in E;discriminate E.
- unfold copy_count in E;rewrite evaluate_eqn in E;cbn[evaluate_body increment eval OPT_MMAP option.OPTION_BIND]in E;rewrite Te in E;discriminate E.
Qed.
End QcGB.
Module QcGC.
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
Import QJ QG QN QT QU.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaM.
Import alist.
Import QcGB QZ Qaj QagC Q0v.
Lemma YhmY {F}(s t:state 64 F)tx pc ls rt v:code s=Yi ->Ya s(strlit "tx")tx ->Yl s tx 0<>panSem.Word(n2w 4) ->QJ.entry_call s(strlit "tx_is_setcode")[Var Local(strlit "tx")]pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->v=ValWord(n2w 0) /\memory t=memory s.
Proof.
intros C Tx Diff(vs&Args&L&_)Run.
cbn[extra.OPT_MMAP eval]in Args;rewrite Tx in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "tx_is_setcode")=Some([(strlit "tx",One)],(Yh guestFn_tx_is_setcode,One)))by(vm_compute;reflexivity).
destruct(YdSH s _ _ _ _ _ _ _ _ C Fn L)as(-> & -> & ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(T:Ya en(strlit "tx")tx)by(unfold Ya,en;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YhmW en t v Run)as(tag&Read& ->).
assert(Tag:Yl s tx 0=panSem.Word tag)by(exact(YbD5 en tx 0 tag T Read)).
split;[destruct(decide(tag=n2w 4))as[->|];[contradiction|reflexivity]|].
exact(f_equal fst(Ygp(fun _=>false)ltac:(intros f Bad;discriminate Bad) (Yh guestFn_tx_is_setcode)eq_refl en t _ C Run)).
Qed.
End QcGC.
Module QcGD.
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
Import QU QcGA QcGB QcGC Qcf Qbo Qak QJt SiteTracker QeL Qkp QaM QQ QJ Qaf QZ QN QrL QlD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YhmZ:=before_mark Ymc YhmV.
Definition Yhma:=DecCall(strlit "issc")One(strlit "tx_is_setcode")[Var Local(strlit "tx")] (Seq YhmU YhmZ).
Definition Yhmb(q:prog 64):bool:=match q with|panLang.Store dst _=>match Yzx(strlit "te")dst with Some n=>n=?152|None=>false end|_=>false end.
Example listed_guard_sites:binding_before_sites(Yfv "issc")Yhmb Y5V=Some Yhma/\ forallb(fun q=>negb(Yhmb q))(subs YhmZ)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yhmc {F}(t:state 64 F):mapped t -> (forall s,caller_path(Yfv "issc")Yhma s Y5V t ->exists tx,Ya s(strlit "tx")tx/\Yl s tx 0<>panSem.Word(n2w 4)) ->forall u,~reached Y5V t copy_count u.
Proof.
intros M NonType u At.
assert(Lex:lreach Y5V t copy_count u)by(exact(slot_te_in_root t M _ _ u At eq_refl)).
destruct listed_guard_sites as(Find&NoLater).
destruct(YeYI _ _ _ _ t u _ Find Lex eq_refl)as(s&Path&Tail).
destruct(NonType s Path)as(tx&Name&Diff).
destruct(Yl9 _ _ _ _ _ _ _ _ Tail)as[(Bad&_)|(pc&ls&rt&val&z&Ent&Run&_&Way)];[discriminate Bad|].
pose proof(YJ _ _(proj1 M)_ _(cut_path_reaches _ _ _ _ _ Path))as C.
destruct(YhmY s z tx pc ls rt val C Name Diff Ent Run)as(-> &_).
destruct(lreach_seq _ _ _ _ _ Way)as[(Bad&_)|[Inside|(last&_&Later)]];[discriminate Bad| |].
- destruct(YdMx _ _ _ _ _ _ Inside)as[(Bad&_)|(w&Guard&Child)];[discriminate Bad|].
assert(Off:w=n2w 0).
{ unfold YhmT in Guard;cbn[eval set_var set_locals locals]in Guard;rewrite FLOOKUP_UPDATE in Guard;injection Guard;auto. }
subst w;change(lreach panLang.Skip(set_var(strlit "issc")(ValWord(n2w 0))(set_locals(locals s)z))copy_count u)in Child.
pose proof(lreach_sub _ _ _ _ Child)as Bad;destruct Bad as[Bad|[]];discriminate Bad.
- pose proof(lreach_sub _ _ _ _ Later)as Member.
apply List.forallb_forall with(x:=copy_count)in NoLater;[discriminate NoLater|exact Member].
Qed.
End QcGD.
Module QcGE.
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
Import QU QcGA QcGB QaM Qan Qcr QQ Qae Qad Qaa Q17 QlD Qr0 QZ QJ QN QrL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Yhmd q:=match q with|panLang.Store dst _=>match Yzx(strlit "te")dst with|Some off=> (off+8<=?152) || (152<?off)|None=>true end|_=>true end.
Example listed_count_writers:filter(fun q=>YhmJ q&&negb(Yhmd q))YhmF=[copy_count].
Proof. vm_compute;reflexivity. Qed.
Theorem Yhme {F}(t a:state 64 F)h te st pad:mapped t ->Yn t h ->w2n h<=w2n Yy ->Yb6 t st pad YG ->Ya t(strlit "te")te ->w2n YG<=w2n te ->w2n te+200<=w2n h ->Ys9 YhmH t ->(forall u,~reached Y5V t copy_count u) ->caller_path Ymc Ykj a YvM t ->Yl a te 152=Yl t te 152.
Proof.
intros M H Lim Layout Te Low Room Good No Path;set(x:=(te+n2w 152)%w).
assert(Pos:w2n x=w2n te+152)by(unfold x;apply Yo;pose proof(w2n_lt h);lia).
change(memory a x=memory t x).
apply(YhmQ t h st pad x M H Lim Layout ltac:(lia)ltac:(lia)a);[|exact Path].
intros q InQ Site;destruct(Yhmd q)eqn:Other.
- apply(YhmN t te x M Te Good q Site);intros c v ->Size.
cbn[Yhmd Yzx]in Other;destruct(decide _)in Other;[|contradiction].
apply Bool.orb_true_iff in Other as[A|B];[apply N.leb_le in A|apply N.ltb_lt in B];pose proof(w2n_lt h);split;[lia|left;lia|lia|right;lia].
- assert(InBad:List.In q(filter(fun q=>YhmJ q&&negb(Yhmd q))YhmF)).
{ apply filter_In;split;[exact InQ|rewrite Site,Other;reflexivity]. }
rewrite listed_count_writers in InBad;destruct InBad as[<-|[]].
intros u r z At _ _ _;exact(False_rect _(No u At)).
Qed.
End QcGE.
Module QcGF.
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
Import QEm QRK Qan Qcr Qae Qad Qr0 QU6 QU QcGA Qak SiteTracker QeL QaM QQ QJ QZ QN QlD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcGD QcGE Q17.
Lemma Yhmf {F} root(start:state 64 F)P early late p q:first_before early late p=Some q ->spine_ok root start P late p ->spine_ok root start P early p.
Proof.
induction p;cbn[first_before spine_ok];intros Found Ok;lazymatch type of Found with context[if early ?node then _ else _]=>destruct(early node)eqn:Hit end;try exact I;lazymatch type of Found with context[if late ?node then _ else _]=>destruct(late node)eqn:Stop end;try discriminate Found.
all:try solve[apply IHp;assumption].
all:destruct Ok as[Head Tail];split;[exact Head|first[eapply IHp2|eapply IHp];eassumption].
Qed.
Example listed_tag_prefix:first_before(Yfv "issc")Ymc Y5V=Some Yhma/\ spine_slot(Yfv "issc")(strlit "tx")Y5V=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yhmg {F}(t s:state 64 F)h te tx st pad:mapped t ->Yn t h ->w2n h<=w2n Yy ->Yb6 t st pad YG ->Ys9 YhmH t ->Ya t(strlit "te")te ->Ya t(strlit "tx")tx ->w2n YG<=w2n tx ->w2n tx+8<=w2n te ->w2n te+200<=w2n h ->caller_path(Yfv "issc")Yhma s Y5V t ->Ya s(strlit "tx")tx/\Yl s tx 0=Yl t tx 0.
Proof.
intros M H Lim Lay Good Te Tx Low Older Room Path.
destruct listed_tag_prefix as(Find&Slots).
split;[unfold Ya;rewrite(Yyx _ _ _ _ _ _ Path Slots);exact Tx|].
unfold Yl;rewrite(proj1 WORD_ADD_0).
set(P:=fun u:state 64 F=>memory u tx=memory t tx).
assert(Ok:spine_ok Y5V t P Ymc Y5V).
{ apply(YhmP t h st pad tx M H Lim Lay Low ltac:(lia)).
intros q Member Site;apply(YhmN t te tx M Te Good q Site);intros c v Eq Size.
pose proof(w2n_lt h);split;[lia|right;lia]. }
apply(YeYR Y5V t P ltac:(intros u v Eq Pu;unfold P in*;rewrite(f_equal(@memory _ _)Eq:memory v=memory u);exact Pu)_ _ _ _ _ Path(reached_root _ _)(Yhmf _ _ P _ _ _ _ Find Ok));reflexivity.
Qed.
Theorem Yhmh {F}(t a:state 64 F)h te tx st pad:mapped t ->Yn t h ->w2n h<=w2n Yy ->Yb6 t st pad YG ->Ys9 YhmH t ->Ya t(strlit "te")te ->Ya t(strlit "tx")tx ->w2n YG<=w2n tx ->w2n tx+8<=w2n te ->w2n te+200<=w2n h ->Yl t tx 0<>panSem.Word(n2w 4) ->Yl t te 152=panSem.Word(n2w 0) ->caller_path Ymc Ykj a YvM t ->Yl a te 152=panSem.Word(n2w 0).
Proof.
intros M H Lim Lay Good Te Tx Low Older Room Different Zero Path.
transitivity(Yl t te 152);[apply(Yhme t a h te st pad M H Lim Lay Te ltac:(lia)Room Good);[|exact Path]|exact Zero].
apply(Yhmc t M);intros s Way.
destruct(Yhmg t s h te tx st pad M H Lim Lay Good Te Tx Low Older Room Way)as(Name&Same).
exists tx;rewrite Same;auto.
Qed.
End QcGF.
Module QcGG.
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
Import QJ QN QT Qaf Qbo QU.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QRK QQ Qaa QaZ QaM QY Qb36 Qko QrI Qb3c Qr0 QaN QbXn QIm Qak QbXp Q3b Qb38 Qcx QbXQ Qf9 Qw7.
Definition Yhmi(e:exp 64):option N:=match vsize[]e with Some n=>Some n|None=>value_bound e end.
Lemma Yhmj {F}(s:state 64 F)e v n:Ys9 Ypa s ->Yhmi e=Some n ->eval s e=Some v ->list.LENGTH(flatten v)<=n.
Proof.
intros Good Bound E;unfold Yhmi in Bound;destruct(vsize[]e)eqn:Static.
- injection Bound as<-;rewrite(YdhK[]s e v n0 ltac:(intros x sh Bad;discriminate Bad)E Static);lia.
- rewrite QrI.LENGTH_length;exact(Yd9d s e n v Good Bound E).
Qed.
Fixpoint bounded_record_prefix(n:nat)(key:mlstring)(limit:N)(mark:prog 64->bool)(p:prog 64) :option(prog 64):=match n with O=>Some p|S rest=>match p with Seq put tail=>if mark p then None else match Yell key put with Some(off,e)=>match Yhmi e with Some count=>if w2n off+8*count<=?limit then bounded_record_prefix rest key limit mark tail else None|None=>None end|None=>None end|_=>None end end.
Theorem Yhmk {F} n key limit mark p tail:bounded_record_prefix n key limit mark p=Some tail ->forall(s cut:state 64 F)base a,mapped s ->Ys9 Ypa s ->Ya s key base ->w2n base+limit<=w2n a ->evaluate(before_mark mark p,s)=(None,cut) ->exists u,reached p s tail u/\evaluate(before_mark mark tail,u)=(None,cut) /\ locals u=locals s/\globals u=globals s/\memory u a=memory s a.
Proof.
revert p;induction n as[|n IH];intros p;cbn[bounded_record_prefix];intros Found s cut base a M Good K High Run.
- injection Found as ->;exists s;repeat split;try assumption;apply reached_root.
- destruct p;try discriminate Found;destruct(mark(Seq p1 p2))eqn:Off in Found;[discriminate Found|].
destruct(Yell key p1)as[[w rhs]|]eqn:Id in Found;[|discriminate Found].
destruct(Yhmi rhs)as[count|]eqn:Width in Found;[|discriminate Found].
destruct(w2n w+8*count<=?limit)eqn:Bound in Found;[apply N.leb_le in Bound|discriminate Found].
cbn[before_mark]in Run;rewrite Off in Run;destruct(Ya2 _ _ _ _ Run)as(mid&Put&Rest).
pose proof(Yelm _ _ _ _ Id)as ->.
destruct(Y2U _ _ _ _ Put)as(v&Val).
pose proof(Yhmj s rhs v count Good Width Val)as Len.
destruct(YenS s mid _ rhs(base+w)%w v M(Ybg s _ _ w K)Val Put)as(G&W).
assert(D:w2n(base+w)%w=w2n base+w2n w)by(rewrite<-(n2w_w2n w)at 1;apply Yo;pose proof(w2n_lt a);lia).
specialize(W a ltac:(rewrite D;lia)).
pose proof(proj1(Ybm _ _ _ _ Put))as L.
assert(Km:Ya mid key base)by(unfold Ya;rewrite L;exact K).
assert(Gm:Ys9 Ypa mid)by(unfold Ys9;rewrite L;exact Good).
destruct(IH _ Found mid cut base a(YI _ _ _ _ Put M)Gm Km High Rest)as(u&Site&E&Lu&Gu&Wu).
exists u;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Put]|exact Site]|].
split;[exact E|];rewrite Lu,Gu,Wu;auto.
Qed.
Example environment_authorization_fields:bounded_record_prefix 6(strlit "te")152 YEm Ybxf=Some YgOw.
Proof. vm_compute;reflexivity. Qed.
Theorem Yhml {F}(s u:state 64 F)te:mapped s ->Ys9 Ypa s ->Ya s(strlit "te")te ->w2n te+152<dimword 64 ->caller_path YEm Yoi u Ybxf s ->memory u(te+n2w 152)%w=memory s(te+n2w 152)%w.
Proof.
intros M Good Te Fit Path;set(a:=(te+n2w 152)%w).
assert(Pos:w2n a=w2n te+152)by(unfold a;apply Yo;lia).
destruct(YfM _ _ _ _ _ Path)as(cut&Run&Same).
destruct(Yhmk _ _ _ _ _ _ environment_authorization_fields s cut te a M Good Te ltac:(lia)Run)as(mid&Visit&Tail&_&_&Words).
destruct array_cut_shapes as(_&_&_&Find&_&_&Mark).
destruct(Yelo _ _ _ _ Find mid cut Tail)as(at_array&last&Way&Rem&Mem&_).
rewrite(before_target _ _ Mark),evaluate_eqn in Rem;injection Rem as<-.
assert(C:code mid=Yi)by(exact(YJ _ _(proj1 M)_ _ Visit)).
destruct environment_count_cut as(_&_&Check).
assert(No:Ybki YgOw mid a(fun _=>false))by(intros f vs pc ls rt Bad;discriminate Bad).
pose proof(YgNv _ _ _ mid a _ _ _ _ C(YcTI _ _ mid a C No 8)Way(reached_root _ _)Check)as Word.
change(memory u a=memory s a);rewrite<-(f_equal fst Same:memory cut=memory u),Mem,Word;exact Words.
Qed.
Import Qb2D Q17 QaX Qac Qkp Qae Qad.
Theorem Yhmm {F}(s u t:state 64 F)te array n:mapped s ->Ys9 Ypa s ->Ya s(strlit "te")te ->w2n te+200<=w2n array ->caller_path YEm Yoi u Ybxf s ->Yn u array ->w2n array<=w2n Yy ->Ya u(strlit "nal")(n2w n) -> (n+1)*8<dimword 64 ->follows_route(binding_tail::Ybwf)Yoi u YvM t ->memory t(te+n2w 152)%w=memory s(te+n2w 152)%w.
Proof.
intros M Good Te Gap Path Hu Limit Nal Fit(q&b& [= <-] &Edge&Build).
pose proof(path_mapped _ _ _ _ M(cut_path_reaches _ _ _ _ _ Path))as Mu.
destruct(YbxG u b array n(proj1 Mu)Hu Limit Nal Fit Edge)as(Arr&_&_&Mem&_).
assert(Off:w2n(te+n2w 152)%w=w2n te+152)by(apply Yo;pose proof(w2n_lt array);lia).
assert(Mb:mapped b)by(exact(path_mapped _ _ _ _ Mu(reached_child _ _ _ _ _ _(reached_root _ _)Edge))).
rewrite(Yeji b t array(te+n2w 152)%w Mb Arr ltac:(lia)Build),Mem.
exact(Yhml s u te M Good Te ltac:(pose proof(w2n_lt array);lia)Path).
Qed.
Import QaNT QZ.
Example environment_allocation_sizes:decls_good Ypa Yen=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yhmn {F}(e u t:state 64 F)te array n:mapped e ->Ys9 Ypa e ->Yn e te ->aligned 3 te ->w2n te+200<=w2n array ->caller_path YEm Yoi u Yen e ->Yn u array ->w2n array<=w2n Yy ->Ya u(strlit "nal")(n2w n) -> (n+1)*8<dimword 64 ->follows_route(binding_tail::Ybwf)Yoi u YvM t ->Yl t te 152=Word(n2w 0).
Proof.
intros M Good Hp Al Room Path Hu Limit Nal Fit Route.
pose proof(proj2 after_edit_shape)as Shape;rewrite Shape in Path.
destruct(YRu YEm Yoi u e(strlit "te")One(strlit "te_new") []Ybxf eq_refl Path)as(pc&ls&rt&val&z&Ent&Run&Edge&Tail).
destruct Ent as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "te_new")=Some([],(Yh guestFn_te_new,One)))by(vm_compute;reflexivity).
pose proof(Yak e _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
destruct(YcS3(set_locals ls(dec_clock e))z te val(proj1 M)Hp Al ltac:(pose proof(w2n_lt array);lia)Run)as(-> &Zero).
lazymatch type of Tail with caller_path _ _ _ _ ?state=>set(b:=state)in*end.
rewrite<-Shape in Edge.
pose proof(reached_child _ _ _ _ _ _(reached_root _ _)Edge)as At.
pose proof(proj1(YcMW Ypa guest_sizes_good _ _ _ _(proj1 M)environment_allocation_sizes Good At))as Gb.
assert(Tb:Ya b(strlit "te")te)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold Yl;rewrite(Yhmm b u t te array n(path_mapped _ _ _ _ M At)Gb Tb Room Tail Hu Limit Nal Fit Route);exact Zero.
Qed.
End QcGG.
Module QcGH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qad QZ Qae QN QT QU QQ Qac QG QJ Qak Qar QbY QaX QVe QY QaR Qab QaJ Qai Qlu Qxa Qiz QpL QIm Qb11 QlD Qb15 Qaf Qb14 Qaq Qb12 QEm QaM Qkp Qb1J.
Import alignment.
Import Qb2G Qaa.
Import SiteTracker QcV Qdr Qea Qav Qad Qdu Qag QaP Qrl Qbb Qan.
Import Q8c Qb2H QBs Qb2I Qb14 Qkp Qb11 QEm Qb12 Qb15 Qb1J QaM Qc7 QIm.
Import finite_map alist.
Import QN QT QJ Qaf Qav Qaq QaH QG Qak.
Import asm.
Import Qaf QU QhQ QaM QaX QZ Qa3 Qa6 Qar Qad Qaa Qbb QQ QbL.
Import lemmas.
Import QaN Qhz QtJ Qoa QY Qh7 Qag QfR Qy5 QhE Q7q Q7V Qac QaP Q17 Qan Qaa QU Q3m.
Import SiteTracker QwC QeL QrD Q8c Qb15 Qbe.
Import QEm QG Qae Qb1J Qb2G Qb2H Qb2I QlD QIm QBs QHm Qiz Qb11 Qb14 Qkp.
Import extra.
Import QG QJ QQ QU QN QT Qad Qac Qaq Qdr Qaf QY QaJ Qan Qae Qiz Qb1J QEm QaM Qbe Qai Qb2q Qb33 Qkp Qb3A Qb12 Qb14 Qce.
Import Qb2g Qb2I Qb2H Qb2G QR4 SiteTracker QcV.
Import Qb2a Qb2X QcGA QbXp QbXq QbXa Q7V Q7q QbXY Qb2M Qfe QuP QbI Qch Qpa Qag Q3b Q17 QIm QaX QRK QU6 Qav Qc7 Qr0 Qak QlD QhE Qb3H Qb35 Qci QalS Qfj Qat QR3 QiP QfT QbXk QaXS Qar QZ Qaa.
Open Scope N_scope.
Fixpoint route_marks_off(ds:list lexical_edge)(mark:prog 64->bool)(p:prog 64):bool:=match ds with|[]=>true|d::rest=>negb(mark p) &&(match d with seq_second|binding_tail|declaration_tail=>true|_=>false end) &&match descend d p with Some q=>route_marks_off rest mark q|None=>false end end.
Example lr_checks:first_before YEm Ymc Yen=Some Yoi/\ first_before(Yfv "al_keys")Ymc Yoi=Some YvM/\ route_marks_off(binding_tail::Ybwf)(Yfv "al_keys")Yoi=true/\ spine_slot Ymc(strlit "al_addrs")YvM=true/\spine_slot Ymc(strlit "nal")YvM=true/\ spine_slot(Yfv "al_keys")(strlit "te")Yoi=true/\ check_marks[]YvM=true/\Yg5 YvM=true/\ excludes_site YmH YFg YvM=true/\ forallb(YaF(Yfv "m")Qc7.writer_family)(functions guestAst)=true/\ Yfv "m" Ykj=true/\ keeps_key(strlit "heap_ptr")(fun _=>false)YVG=true/\ decls_good YhmH QG.entry_call=true/\ spine_slot Ymc(strlit "nkeys")YvM=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yhmo {F} mark target(u s:state 64 F)k sh e b:mark(Dec k sh e b)=false ->caller_path mark target u(Dec k sh e b)s ->exists v,eval s e=Some v/\sh=shape_of v/\caller_path mark target u b(set_var k v s).
Proof. intros No Path;inversion Path;subst;try congruence;eauto. Qed.
Lemma Yhmp {F} ds mark goal(t:state 64 F):forall p s,route_marks_off ds mark p=true ->unique_route ds mark p goal ->caller_path mark goal t p s ->follows_route ds p s goal t.
Proof.
induction ds as[|d rest IH];intros p s Off U Path.
- cbn[unique_route]in U;destruct U as[->Mk].
inversion Path;subst;first[split;reflexivity|congruence].
- cbn[route_marks_off]in Off;repeat rewrite andb_true_iff in Off;destruct Off as((Nm&Kd) &Rest).
apply negb_true_iff in Nm.
cbn[unique_route]in U;destruct(descend d p)as[q|]eqn:D;[|contradiction].
destruct d;try discriminate Kd;destruct p;try discriminate D;cbn[descend]in D;injection D as<-.
+destruct(YwL _ _ _ _ _ _ Nm Path)as(mid&E&P').
exists p2,mid;split;[reflexivity|split;[exact(seq_right_run _ _ _ _ E)|exact(IH _ _ Rest(proj2 U)P')]].
+destruct(Yhmo _ _ _ _ _ _ _ _ Nm Path)as(v&Ev&Sh&P').
eexists _,_;split;[reflexivity|split;[exact(dec_run _ _ _ _ _ _ Ev Sh)|exact(IH _ _ Rest(proj2 U)P')]].
+destruct(YRu _ _ _ _ _ _ _ _ _ Nm Path)as(pc&ls&rt&val&z&_&_&Edge&P').
eexists _,_;split;[reflexivity|split;[exact Edge|exact(IH _ _ Rest(proj2 U)P')]].
Qed.
Definition Yhmq(p:prog 64):=match p with|DecCall k One f _ _=>bool_decide(k=strlit "al_addrs") &&bool_decide(f=strlit "alloc") |_=>false end.
Example array_alloc_closed:forallb(YaF Yhmq YmW)(functions guestAst)=true/\ forallb(YaF Yhmq YjX)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yhmr {F}(start u:state 64 F)lower hp:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yoi u ->lower<=clock u ->Yn u hp ->aligned 3 hp/\w2n hp<=w2n Yy.
Proof.
intros M B U P At Cut Ptr.
destruct array_alloc_closed as(C&I).
assert(A:YZ u).
{ refine(Yli Yhmq start u Yoi lower C I eq_refl eq_refl _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct A as(h&fp&sp& (H&_) &_&Lim&_&_&_&Al&_).
unfold Yn in Ptr;rewrite Ptr in H;injection H as<-;exact(conj Al Lim).
Qed.
Lemma Yhms {F}(a sn s1:state 64 F)mv tab:mapped a ->Yn a mv ->w2n mv<=w2n Yy ->reached Ykj a Yut sn ->child_run Yut sn YMm s1 ->Yn sn tab -> (forall k,k<>strlit "aa" ->k<>strlit "m" ->FLOOKUP(locals s1)k=FLOOKUP(locals a)k) /\w2n mv+176<=w2n tab<=w2n Yy/\ forall x,w2n x+8<=w2n mv ->memory s1 x=memory a x.
Proof.
intros M H Lim At Edge Htab.
destruct(Yelk a sn(proj1 M)At)as(cont&bound& [= <-] &Binds&Tail).
change(follows_route(List.repeat seq_second 7)Y11 bound Yut sn)in Tail.
change(child_run(DecCall(strlit "m")One(strlit "msg_new")[]Y11)a Y11 bound)in Binds.
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
assert(Diff:forall ls rt,~QJ.entry_call a(strlit "msg_new")[]Y11 ls rt).
{ intros ls rt(vs&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as E;vm_compute in E;discriminate. }
destruct(Yem6 a bound(strlit "m")(strlit "msg_new")[]Y11 mv M H Lim eq_refl Diff Binds)as(pc&ls&rt&ret&z& (vs&Args&Look&Tick) &Run& -> &Older&top&Top&Grow&Max).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(msg_new_heap(set_locals ls(dec_clock a))z ret mv(proj1 M)H Run)as(Nxt& ->).
set(b:=set_var(strlit "m")(ValWord mv)(set_locals(locals a)z))in*.
assert(Mb:mapped b)by(exact(YI _ _ _ _ Run M)).
destruct(Yelq 7(strlit "m")176(fun _=>false)Y11 Yut message_stores_checked b sn mv Tail Mb ltac:(apply YaT)ltac:(change(w2n Yy)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia))as(Lsn&Gsn&_&_&Low).
unfold Yn in Htab;rewrite Gsn in Htab;change(Yn z tab)in Htab.
unfold Yn in Nxt,Htab;rewrite Htab in Nxt;injection Nxt as Eq.
assert(Room:w2n mv+176<=w2n tab).
{ rewrite Eq;apply(YejO mv(n2w 176));change(w2n(n2w 176:word 64))with 176;change(w2n Yy)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia. }
change(Yn z top)in Top;unfold Yn in Top;rewrite Htab in Top;injection Top as<-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Faa:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
assert(Daa:forall ls rt,~QJ.entry_call sn(strlit "htab_new")(YHS 20 32)YMm ls rt).
{ intros ll rr(vv&_&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Faa L)as E;vm_compute in E;discriminate. }
rewrite aa_node_shape in Edge.
destruct(Yem6 sn s1(strlit "aa")(strlit "htab_new")(YHS 20 32)YMm tab Ms ltac:(unfold Yn;rewrite Gsn;exact Htab)Max eq_refl Daa Edge)as(pc2&ls2&rt2&ret2&z2&_&_&E2&Old2&_).
split;[intros k Ka Km;rewrite E2,Yhf by(intro Q;apply Ka;exact(eq_sym Q));change(FLOOKUP(locals sn)k=FLOOKUP(locals a)k);rewrite Lsn;unfold b;rewrite Yhf by(intro Q;apply Km;exact(eq_sym Q));reflexivity|].
split;[lia|intros x X;rewrite(Old2 x ltac:(lia)),(Low x ltac:(lia));exact(Older x X)].
Qed.
Example loop_keeps:QcV.keeps_local(strlit "al_addrs")YVG=true/\QcV.keeps_local(strlit "nal")YVG=true/\ forallb(Qag.entry_ok(strlit "heap_ptr")(fun _=>false))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
  Lemma Yhmt {F}(u t:state 64 F)array n:code u=Yi ->Yn u array ->w2n array<=w2n Yy ->Ya u(strlit "nal")(n2w n) ->(n+1)*8<dimword 64 ->follows_route(binding_tail::Ybwf)Yoi u YvM t ->Yn t(Yab array(n2w((n+1)*8))) /\Ya t(strlit "al_addrs")array/\Ya t(strlit "nal")(n2w n) /\ w2n array+(n+1)*8<=w2n(Yab array(n2w((n+1)*8))) /\w2n(Yab array(n2w((n+1)*8)))<=w2n Yy.
Proof.
intros C H Fit Nl Small(q&u1& [= <-] &Edge&Path).
destruct(YbxG u u1 array n C H Fit Nl Small Edge)as(A&Room&Limit&_&G&L).
destruct loop_keeps as(Ka&Kn&Closed).
assert(Kloop:Qag.keeps_key(strlit "heap_ptr")(fun _=>false)YVG=true)by(vm_compute;reflexivity).
rewrite address_builder_code in Path.
destruct Path as(q2&w1& [= <-] &E1&q3&w2& [= <-] &E2&q4&w3& [= <-] &E3&q5&w4& [= <-] &E4&_& ->).
inversion E1;subst;match goal with S:?l=(None,_)|- _=>lazymatch l with context[Ybw7]=>destruct(Ybm _ _ _ _ S)as(L1&G1)end end.
inversion E2;subst;inversion E3;subst.
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root Yoi u)Edge)E1)E2)E3)as Rst.
pose proof(YJ _ _ C _ _ Rst)as Cst.
inversion E4;subst;match goal with R:?f(YVG,?st)=(None,?fin)|- _=>pose proof(Yap(strlit "heap_ptr")(fun _=>false)Closed(YVG,st)Cst Kloop _ _ R)as Kh;pose proof(YeN(strlit "al_addrs")(YVG,st)Ka _ _ R(or_introl eq_refl))as La;pose proof(YeN(strlit "nal")(YVG,st)Kn _ _ R(or_introl eq_refl))as Ln end.
cbn[snd]in Kh,La,Ln.
split;[|split;[|split;[|split;[exact Room|exact Limit]]]].
- unfold Yn;rewrite Kh;change(FLOOKUP(globals w1)(strlit "heap_ptr")=Some(ValWord(Yab array(n2w((n+1)*8)))));rewrite G1,G,FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|contradiction No;reflexivity].
- unfold Ya;rewrite La,!Yhf by(unfold YvK;discriminate);rewrite L1,L,FLOOKUP_UPDATE.
destruct(decide _)as[_|No];[reflexivity|contradiction No;reflexivity].
- unfold Ya;rewrite Ln,!Yhf by(unfold YvK;discriminate);rewrite L1,L,FLOOKUP_UPDATE.
destruct(decide _)as[Q|_];[discriminate Q|exact Nl].
Qed.
Lemma Yhmu(array:word 64)j:w2n array+8*j+8<dimword 64 ->w2n(YgU array(n2w j)8)=w2n array+8*j.
Proof. intros B;unfold YgU;rewrite word_mul_n2w,Yo;lia. Qed.
  Definition Yhmv {F}(u:state 64 F)(array:word 64):=exists n be key,Ya u(strlit "nal")(n2w n) /\(n+1)*8<dimword 64/\ FLOOKUP(globals u)(strlit "be")=Some(ValWord be) /\memory u(be+n2w 32)%w=panSem.Word key/\ w2n key+27<=w2n array/\w2n YG<=w2n key/\ (0<n ->exists tx records,Ya u(strlit "tx")tx/\YT0 u tx records array array n/\ Yl u tx 216=panSem.Word(n2w n) /\Ycpt u tx).
  Theorem Yhmw {F}(start e a:state 64 F)lower mv tx:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ys9 YhmH start ->reached QG.entry_call start Yen e ->caller_path Ymc Ykj a Yen e ->lower<=clock a ->Yn a mv ->w2n mv<=w2n Yy ->Ya e(strlit "tx")tx ->YgOq e tx(fun k=>w2n YG<=w2n k) -> (forall u array,caller_path YEm Yoi u Yen e ->Yn u array ->Yhmv u array) ->warming_listed_rows a/\exists k,Ya a(strlit "nkeys")(n2w k) /\k<=92274688.
Proof.
intros M B U Sv Gs Re Path Ta Ha Hl Tx K Inputs.
set(P0:=fun k:word 64=>w2n YG<=w2n k).
destruct lr_checks as(F1&F2&Off&SlA&SlN&SlTe&Marks&Pure&NoMem&ExM&ObsM&_&Decls&SlK).
destruct output_floor_checks as(_&Closed&_).
destruct(Yw0 _ _ _ _ _ _ _ Path F1)as(u&PE&PU).
pose proof(reached_trans _ _ _ _ _ _ Re(cut_path_reaches _ _ _ _ _ PE))as Ru.
pose proof(YJ _ _(proj1 M)_ _ Ru)as Cu.
assert(Tu:lower<=clock u)by(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ PU));lia).
destruct(YbxJ start u Yoi M B eq_refl Ru)as(array&H&ArrLo&_).
assert(Hu:Yn u array)by exact H.
destruct(Yhmr start u lower array M B U Sv Ru Tu Hu)as(Al&Lim).
destruct(Inputs u array PE Hu)as(n&be&key&Nl&Small&Be&Cell&Low&BeneK&Rows).
  pose proof K as(L&_).
pose proof L as(p' &n' &ws&_&_&_&_&_& (hp&fp&sp&Ptr&Ok&Room&Region) &_).
assert(Band:YgOy e tx hp).
{ split;[exact Room|].
intros q nn Bq Bn j J;destruct(YgOr e tx q nn j L Bq Bn J)as(hp' &fp' &sp' &Ptr' &_&_&Hi).
destruct Ptr as(Hp&_);destruct Ptr' as(Hp' &_);rewrite Hp in Hp';injection Hp' as<-;exact Hi. }
assert(He:exists h,Yn e h/\w2n hp<=w2n h/\w2n h<=w2n Yy).
{ exists hp;split;[exact(proj1 Ptr)|split;[lia|destruct Ok as(_&Up&_);change(w2n hp<=2952790016)in Up;change(w2n hp<=2952790016);lia]]. }
destruct(YgP0 start e u tx hp P0 M Re PE Tx(proj2 K)Band He)as(Txu&Ku).
set(stop:=Yab array(n2w((n+1)*8))).
  destruct(Yw0 _ _ _ _ _ _ _ PU F2)as(t&PUT&PTA).
pose proof(Yhmp _ _ _ t Yoi u Off address_array_route PUT)as Route.
destruct(Yhmt u t array n Cu Hu Lim Nl Small Route)as(Ht&Aat&Nat&RoomS&LimS).
fold stop in Ht,RoomS,LimS.
assert(ArrStop:w2n array<=w2n stop)by lia.
assert(Rows':n=0 \/exists records,Ya u(strlit "tx")tx/\YT0 u tx records array stop n/\YgOJ u records n P0).
{ destruct(N.eq_dec n 0)as[Z|NZ];[left;exact Z|right].
destruct(Rows ltac:(lia))as(tx' &records&Tx' &Ins&G216&_).
unfold Ya in Tx',Txu;rewrite Txu in Tx';injection Tx' as<-.
exists records;split;[exact Txu|split;[exact(YgOR u tx records array array stop n Ins ArrStop)|]].
destruct Ins as(B208&_&_).
pose proof(Ku records(n2w n)B208 G216)as Kr.
rewrite w2n_n2w,N.mod_small in Kr by(change(dimword 64)with 18446744073709551616 in*;lia);exact Kr. }
assert(KeyStop:w2n key+27<=w2n stop)by lia.
assert(Ss:w2n(Yab array(n2w((n+1)*8)))<=w2n stop)by(unfold stop;lia).
assert(Arr:YPo t stop array(n+1) /\YgOK t array(n+1)P0).
{ destruct Rows' as[Z|(records&Txr&Ins&Kr)].
- exact(YgOQ u t tx(n2w 0)array stop n be key P0 Cu Hu Lim Small Nl Be Cell KeyStop BeneK Ss(or_introl Z)Route).
- exact(YgOQ u t tx records array stop n be key P0 Cu Hu Lim Small Nl Be Cell KeyStop BeneK Ss(or_intror(conj Txr(conj Ins Kr)))Route). }
destruct Arr as(Bounded&Keyed).
  destruct(YgOG start u array M B Ru Hu)as(te0&Teu&TeR).
assert(Tet:Ya t(strlit "te")te0)by(unfold Ya in*;rewrite(Yyx _ _ _ _ _ _ PUT SlTe);exact Teu).
pose proof(reached_trans _ _ _ _ _ _ Ru(cut_path_reaches _ _ _ _ _ PUT))as Rt.
pose proof(path_mapped _ _ _ _ M Rt)as Mt.
pose proof(Yejx start e YvM t M B Re(reached_trans _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ PE)(cut_path_reaches _ _ _ _ _ PUT)))as Lay.
destruct(YcMW YhmH guest_store_good QG.entry_call start YvM t(proj1 M)Decls Gs Rt)as(Gt&_).
  assert(NoInit:forall q st args,reached YvM t q st ->YN q(strlit "mem_init")args ->False).
{ intros q st args R Here;pose proof(YaU _ _ Closed _ _ _ _(proj1 Mt)NoMem R)as Absent.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Absent. }
assert(Ft:Ykf(Ylf(w2n stop))t)by(exists stop;split;[exact Ht|lia]).
destruct(YnQ YvM t(w2n stop)(proj1 Mt)NoInit(Yfv "m")ExM Marks Pure Ft Ykj a(cut_path_reaches _ _ _ _ _ PTA)ObsM)as(ha&Hha&Lha&_).
unfold Yn in Ha;rewrite Ha in Hha;injection Hha as<-.
pose proof(path_mapped _ _ _ _ Mt(cut_path_reaches _ _ _ _ _ PTA))as Ma.
assert(Aa:Ya a(strlit "al_addrs")array)by(unfold Ya in*;rewrite(Yyx _ _ _ _ _ _ PTA SlA);exact Aat).
assert(Na:Ya a(strlit "nal")(n2w n))by(unfold Ya in*;rewrite(Yyx _ _ _ _ _ _ PTA SlN);exact Nat).
  assert(Nk:exists k,Ya t(strlit "nkeys")(n2w k) /\k<=92274688).
{ destruct(N.eq_dec n 0)as[Z|NZ].
- subst n;exists 0;split;[exact(YekN u t array Cu Hu Lim Nl Route)|lia].
- destruct(Rows ltac:(lia))as(tx' &records&Tx' &Ins&G216&Lw).
exact(YekR u t tx' records array n be key Cu Hu Lim Small Tx' Nl Be Cell Low Ins(or_intror(conj Lw G216))Route). }
split;[|destruct Nk as(k&Nkt&Kb);exists k;split;[unfold Ya in*;rewrite(Yyx _ _ _ _ _ _ PTA SlK);exact Nkt|exact Kb]].
  intros sn s1 tab Rsn Edge Htab.
destruct(Yhms a sn s1 mv tab Ma Ha Hl Rsn Edge Htab)as(Loc&Room2&Older).
pose proof(path_mapped _ _ _ _ Ma(reached_child _ _ _ _ _ _ Rsn Edge))as M1.
exists(n2w n);split;[rewrite Loc by discriminate;exact Na|].
split;[rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616 in*;lia);change(dimword 64)with 18446744073709551616 in Small;lia|].
intros s j Ls Ms Ds Is J.
rewrite w2n_n2w,N.mod_small in J by(change(dimword 64)with 18446744073709551616 in*;lia).
destruct(Bounded j J)as(SlotRoom&key0&Mt0&K27).
destruct(Keyed j J)as(k0&Mk&Pk).
rewrite Mt0 in Mk;injection Mk as<-.
set(slot:=YgU array(n2w j)8)in*.
assert(SlotOff:w2n slot=w2n array+8*j).
{ apply Yhmu;change(dimword 64)with 18446744073709551616;change(w2n Yy)with 2952790016 in LimS;lia. }
assert(As:Ya s(strlit "al_addrs")array).
{ unfold Ya;rewrite(Ls(strlit "al_addrs")ltac:(discriminate)),Loc by discriminate;exact Aa. }
unfold P0 in Pk;change(w2n YG)with 2701132496 in Pk.
exists key0;split;[|split;[change(w2n(n2w 88:word 64))with 88;lia|lia]].
change(eval s(panLang.Load One(indexed_address(strlit "al_addrs")(strlit "i")8))=Some(ValWord key0)).
cbn[eval];rewrite(YuY s _ _ array(n2w j)8 As Is).
unfold mem_load;cbn[mem_load_f].
assert(Dom:pred_set.IN slot(memaddrs s)).
{ rewrite Ds,(proj2 M1).
unfold slot,YgU;rewrite word_mul_n2w.
apply(YdiK array(j*8));[change(w2n YG)with 2701132496 in ArrLo;unfold sourceBase;lia|apply N.mod_mul;discriminate|change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in LimS;lia|exact Al]. }
assert(Wf:is_wf_shape(structs s)One=true)by reflexivity.
rewrite Wf;cbn[ValWord];fold slot.
destruct(classical_dec(pred_set.IN slot(memaddrs s)))as[_|No];[|contradiction].
assert(Mid:memory s slot=memory s1 slot).
{ apply Ms;unfold YC;change(w2n(n2w 88:word 64))with 88;change(w2n YG)with 2701132496 in ArrLo;lia. }
assert(Fr:memory a slot=memory t slot).
{ apply(YhmR t stop te0 Yc1 Yc0 slot Mt Ht LimS Lay Tet ltac:(lia)ltac:(lia)ltac:(lia)Gt a PTA). }
rewrite Mid,(Older slot ltac:(lia)),Fr,Mt0;reflexivity.
Qed.
End QcGH.
Module QcGI.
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
Import QEm QRK Qan Qae Qad Qr0 QU6 QU QcGA Qak SiteTracker QeL Qkp QaM QQ QY QJ QZ QN QlD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcGF QcGG QIm QcGH QbXq QbXp Qb2D Q3b QaX QbXY Qb2M Qfj QG Qai Qac QlD Q17 QrI Qaq Qpa Qdr SiteTracker Qav Qea Qfe Qc7 QaJ QT QG0.
Example count_pointer_slots:spine_slot YEm(strlit "te")Ybxf=true/\ spine_slot(Yfv "al_keys")(strlit "tx")Yoi=true/\ spine_slot Ymc(strlit "te")YvM=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yhmx {F}(e u:state 64 F)te:mapped e ->Yn e te ->caller_path YEm Yoi u Yen e ->Ya u(strlit "te")te.
Proof.
intros M H Path;rewrite(proj2 after_edit_shape)in Path.
destruct(YRu YEm Yoi u e(strlit "te")One(strlit "te_new") []Ybxf eq_refl Path)as(pc&ls&rt&val&z& (vs&_&L&_) &Run&_&Tail).
assert(Fn:FLOOKUP Yi(strlit "te_new")=Some([],(Yh guestFn_te_new,One)))by(vm_compute;reflexivity).
pose proof(Yak e _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
destruct(QG0.new_environment_heap_prefix(set_locals ls(dec_clock e))z val(proj1 M)Run)as(h&Name& -> &_).
change(Yn e h)in Name;unfold Yn in H,Name;rewrite H in Name;injection Name as<-.
unfold Ya;rewrite(Yyx _ _ _ _ _ _ Tail(proj1 count_pointer_slots)).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem Yhmy {F}(start e a:state 64 F)lower tx te:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ys9 Ypa e ->Ys9 YhmH start ->reached QG.entry_call start Yen e ->caller_path Ymc Ykj a Yen e ->lower<=clock a ->Ya e(strlit "tx")tx ->Yn e te ->w2n YG<=w2n tx ->w2n tx+8<=w2n te ->Yl e tx 0<>panSem.Word(n2w 4) -> (forall u array,caller_path YEm Yoi u Yen e ->Yn u array ->exists n,Ya u(strlit "nal")(n2w n) /\(n+1)*8<dimword 64) ->Ya a(strlit "te")te/\(forall mv,Yn a mv ->w2n te+200<=w2n mv) /\Yl a te 152=panSem.Word(n2w 0).
Proof.
intros M Base U P Ge Gs Re Path Time Tx Hte Low Old Tag Count.
pose proof(path_mapped _ _ _ _ M Re)as Me.
destruct lr_checks as(F1&F2&Off&_&_&SlTe&Marks&Pure&NoMem&ExM&ObsM&_&Decls&_).
destruct(Yw0 _ _ _ _ _ _ _ Path F1)as(u&PE&PU).
destruct(Yw0 _ _ _ _ _ _ _ PU F2)as(t&PT&PA).
pose proof(reached_trans _ _ _ _ _ _ Re(cut_path_reaches _ _ _ _ _ PE))as Ru.
pose proof(reached_trans _ _ _ _ _ _ Ru(cut_path_reaches _ _ _ _ _ PT))as Rt.
pose proof(path_mapped _ _ _ _ M Ru)as Mu.
pose proof(path_mapped _ _ _ _ M Rt)as Mt.
pose proof(Yhmp _ _ _ t Yoi u Off address_array_route PT)as Route.
destruct(YbxJ start u Yoi M Base eq_refl Ru)as(array&Hu&_).
assert(Tu:lower<=clock u)by(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ PU));lia).
destruct(Yhmr start u lower array M Base U P Ru Tu Hu)as(_&Limit).
destruct(Count u array PE Hu)as(n&Nal&Fit).
pose proof(Yhmx e u te Me Hte PE)as Teu.
destruct(YgOG start u array M Base Ru Hu)as(te' &Te' &Room).
unfold Ya in Te';rewrite Teu in Te';injection Te' as<-.
destruct(Ybxe start e Yen M Base eq_refl Re)as(h0&H0&_&Limit0&Al).
unfold Yn in Hte;rewrite Hte in H0;injection H0 as<-.
assert(Hlim:w2n te<=w2n Yy)by exact Limit0.
pose proof(Yhmn e u t te array n Me Ge Hte Al Room PE Hu Limit Nal Fit Route)as Zero.
destruct(Yhmt u t array n(proj1 Mu)Hu Limit Nal Fit Route)as(Ht&_&_&End&EndLim).
assert(Tet:Ya t(strlit "te")te)by(unfold Ya;rewrite(Yyx _ _ _ _ _ _ PT SlTe);exact Teu).
destruct count_pointer_slots as(_&TxS&TeS).
assert(Txt:Ya t(strlit "tx")tx).
{ unfold Ya;rewrite(Yyx _ _ _ _ _ _ PT TxS),(Yyx _ _ _ _ _ _ PE QbXq.environment_tx_slot);exact Tx. }
assert(Head:Yl t tx 0=Yl e tx 0).
{ unfold Yl;rewrite(proj1 WORD_ADD_0).
destruct Route as(q&b& [= <-] &Edge&Build).
destruct(YbxG u b array n(proj1 Mu)Hu Limit Nal Fit Edge)as(Arr&_&_&Mem&_).
pose proof(path_mapped _ _ _ _ Mu(reached_child _ _ _ _ _ _(reached_root _ _)Edge))as Mb.
rewrite(Yeji b t array tx Mb Arr ltac:(lia)Build),Mem.
exact(YgOz start e u tx te M Re PE Hte Old Hlim). }
pose proof(Yejx start e YvM t M Base Re(reached_trans _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ PE)(cut_path_reaches _ _ _ _ _ PT)))as Lay.
pose proof(proj1(YcMW YhmH guest_store_good _ _ _ _(proj1 M)Decls Gs Rt))as Gt.
split;[unfold Ya;rewrite(Yyx _ _ _ _ _ _ PA TeS);exact Tet|].
split.
{ intros mv Ha.
destruct output_floor_checks as(_&Closed&_).
assert(NoInit:forall q st args,reached YvM t q st ->YN q(strlit "mem_init")args ->False).
{ intros q st args R Here;pose proof(YaU _ _ Closed _ _ _ _(proj1 Mt)NoMem R)as Absent.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Absent. }
set(stop:=Yab array(n2w((n+1)*8)))in*.
assert(Ft:Ykf(Ylf(w2n stop))t)by(exists stop;split;[exact Ht|lia]).
destruct(YnQ YvM t(w2n stop)(proj1 Mt)NoInit(Yfv "m")ExM Marks Pure Ft Ykj a(cut_path_reaches _ _ _ _ _ PA)ObsM)as(h&Hha&Lha&_).
unfold Yn in Ha;rewrite Ha in Hha;injection Hha as<-;lia. }
exact(Yhmh t a _ te tx _ _ Mt Ht EndLim Lay Gt Tet Txt Low Old ltac:(lia)ltac:(rewrite Head;exact Tag)Zero PA).
Qed.
End QcGI.
Module QcGJ.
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
Import QG QJ QY QU Qak QU6 QRK Qkp QaM QaX Qan Qai Qar QaXS QbXk QQ QN QT QZ Qae Qaa.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QcG6 QWJ QcG7 QbXq QcFz QbXi QbXj Q3m Q3b QIm QbXY QbXp QP3 Qci Qav QQK QbY QiP QfT Qbe Qaf Qad.
Local Example array_arena_exclusions:forallb(YaF YEm YmW)(functions guestAst)=true/\ forallb(YaF YEm YjX)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yhmz {F}(start e u:state 64 F)hp array:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yen e ->caller_path YEm Yoi u Yen e ->Yn e hp ->Yn u array ->w2n hp+200<=w2n array.
Proof.
intros M B Re Path H A.
pose proof(reached_trans _ _ _ _ _ _ Re(cut_path_reaches _ _ _ _ _ Path))as Ru.
destruct(YgOG start u array M B Ru A)as(te&Named&Order).
pose proof(YJ _ _(proj1 M)_ _ Re)as Ce.
rewrite(proj2 after_edit_shape)in Path.
destruct(YRu YEm _ u e(strlit "te")One(strlit "te_new") []Ybxf eq_refl Path)as(pc&ls&rt&rv&z&Ent&Run&Edge&Tail).
destruct Ent as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "te_new")=Some([],(Yh guestFn_te_new,One)))by(vm_compute;reflexivity).
pose proof(Yak e _ _ _ _ _ _ _ _ Ce Fn Look)as ->.
destruct(Ybxh(set_locals ls(dec_clock e))z rv Ce Run)as(ptr&G& -> &_).
change(Yn e ptr)in G;unfold Yn in G;rewrite H in G;injection G as<-.
assert(Keep:spine_slot YEm(strlit "te")Ybxf=true)by(vm_compute;reflexivity).
unfold Ya in Named;rewrite(Yyx _ _ _ _ _ _ Tail Keep)in Named.
rewrite(YaT _ _ _)in Named;injection Named as<-;exact Order.
Qed.
Lemma Yhn0 {F}(start u:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yoi u ->lower<=clock u ->YZ u.
Proof.
intros M B U P At Cut;destruct array_arena_exclusions as(A&I).
refine(Yli YEm start u Yoi lower A I eq_refl eq_refl _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
Theorem Yhn1 {F}(start pre e u:state 64 F)lower tx ts array:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdI iter ->YzS iter) ->reached QG.entry_call start Yaf pre ->lower<=clock pre ->Ya pre(strlit "tx")tx ->Yn pre ts ->reached QG.entry_call start Yen e ->Ya e(strlit "tx")tx ->Ycpt e tx ->Yhm8 e tx ts -> (forall a,w2n tx<=w2n a ->w2n a+8<=w2n ts ->memory e a=memory pre a) ->caller_path YEm Yoi u Yen e ->lower<=clock u ->Yn u array ->Ya u(strlit "tx")tx/\YgOq u tx(fun key=>w2n YG<=w2n key/\w2n key+20<=w2n tx) /\ exists n,Ya u(strlit "nal")(n2w n) /\(n+1)*8<dimword 64/\ (0<n ->exists records,Yl u tx 216=Word(n2w n) /\YT0 u tx records array array n).
Proof.
intros M B U P Input R Cut Named H Re Te Width Band Words Path Time A.
destruct(Yhlv start pre lower tx M R Cut Input Named)as(_&Pre&Keys).
assert(Header:forall off,off<=216 ->Yl e tx off=Yl pre tx off).
{ intros off Bound;pose proof(proj1 Band)as High;unfold Yl;apply Words;rewrite Yo by(pose proof(w2n_lt ts);lia);lia. }
assert(Ke:YgOq e tx(fun key=>w2n YG<=w2n key/\w2n key+20<=w2n tx)).
{ split;[exact Width|];intros q n Q N j J;rewrite Header in Q,N by lia.
destruct(Keys q n Q N j J)as(key&K&Span);exists key;split;[|exact Span].
destruct(YgOr pre tx q n j Pre Q N J)as(h&f&st& (Hh&_) &_&Lo&Hi).
unfold Yn in Hh;rewrite H in Hh;injection Hh as<-;rewrite Words by lia;exact K. }
pose proof(reached_trans _ _ _ _ _ _ Re(cut_path_reaches _ _ _ _ _ Path))as Ru.
destruct(Yhn0 start u lower M B U P Ru Time)as(h&fp&sp&Ap&Ord).
unfold Yn in A;rewrite(proj1 Ap)in A;injection A as<-.
pose proof Width as(q&count&widths&_&_&_&_&_& (old&f&stack&Ptr&OrdE&Fit&_) &_).
assert(Old:w2n old<=w2n Yy)by exact(proj1(proj2 OrdE)).
pose proof(Yhmz start e u old h M B Re Path(proj1 Ptr)(proj1 Ap))as Before.
destruct(YhmB e u tx old h fp sp _ Ke(proj1 Ptr)Ap Ord ltac:(lia) (fun a _ End=>YgOz start e u a old M Re Path(proj1 Ptr)End Old))as(Ku&_).
assert(Tu:Ya u(strlit "tx")tx)by(unfold Ya;rewrite(Yyx _ _ _ _ _ _ Path environment_tx_slot);exact Te).
split;[exact Tu|split;[exact Ku|]].
destruct(YgOn start u(proj1 M)Ru)as[Zero|(other&n&Name&Nal&Field)].
- exists 0;split;[exact Zero|split;[vm_compute;reflexivity|intros;lia]].
- unfold Ya in Name;rewrite Tu in Name;injection Name as<-.
exists(w2n n);rewrite n2w_w2n;split;[exact Nal|].
destruct(N.eq_dec(w2n n)0)as[->|Nonzero];[split;[vm_compute;reflexivity|intros;lia]|].
destruct(YgOp u tx n h(proj1 Ku)(proj1 Ap)Field ltac:(lia))as(records&Rows&Addr&Max&Bounds).
split;[change(dimword 64)with 18446744073709551616;lia|].
intros Pos;exists records;split;[exact Field|split;[exact Rows|split;[exact Addr|]]].
intros j J;assert(Cast:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w,N.mod_small;[reflexivity|pose proof(w2n_lt n);lia]).
split;[apply Bounds;lia|].
destruct(proj2 Ku records n Rows Field j J)as(key&K&Low&High).
exists key;split;[exact K|lia].
Qed.
End QcGJ.
Module QcGK.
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
Import QG QJ QU Qak QRK Qkp QaM QaX Qan QaJ Qai QaXS QbXk QQ QN QT Qaw Qah Qae.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QcG6 QWJ Q3b QIm QbXp QaJ QQK QbY QiP Qad QcGJ QcGH QcGA QR4 QlD QawU Qr0.
Lemma Yhn2 {F} ds(s t:state 64 F):evaluate_decls s ds=Some t ->locals t=locals s.
Proof.
revert s t;induction ds as[|d ds IH];intros s t E;[injection E as<-;reflexivity|].
destruct d;rewrite evaluate_decls_cons_cases in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:?;cbn beta iota zeta in E end;try discriminate E;apply IH in E;exact E.
Qed.
Lemma Yhn3 input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->Ys9 YhmH(set_clock k s0).
Proof.
intros D;change(gl_map YhmH(locals s0));rewrite(Yhn2 _ _ _ D);apply YcMP.
Qed.
Definition Yhn4 {F}(s:state 64 F)(array:word 64):=exists be key,FLOOKUP(globals s)(strlit "be")=Some(ValWord be) /\memory s(be+n2w 32)%w=Word key/\ w2n YG<=w2n key/\w2n key+27<=w2n array.
Theorem Yhn5 {F}(start pre e a:state 64 F)lower tx ts:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdI iter ->YzS iter) ->reached QG.entry_call start Yaf pre ->lower<=clock pre ->Ya pre(strlit "tx")tx ->Yn pre ts ->reached QG.entry_call start Yen e ->Ya e(strlit "tx")tx ->Ycpt e tx ->Yhm8 e tx ts -> (forall x,w2n tx<=w2n x ->w2n x+8<=w2n ts ->memory e x=memory pre x) ->caller_path Ymc Ykj a Yen e ->lower<=clock a ->forall u array,caller_path YEm Yoi u Yen e ->Yn u array ->Yhn4 u array ->Yhmv u array/\Ycpt u tx/\Ya u(strlit "tx")tx.
Proof.
intros M B U P Input At Cut Named H Re Te Width Band Words Path Time u array Ou Hp(be&key&Be&Key&Low&High).
destruct(Yw0 _ _ _ _ _ _ _ Path(proj1 lr_checks))as(other&Early&Tail).
pose proof(Y07 _ _ other u _ _ Early Ou)as ->.
assert(Tu:lower<=clock u)by(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail));lia).
destruct(Yhn1 start pre e u lower tx ts array M B U P Input At Cut Named H Re Te Width Band Words Ou Tu Hp)as(Name&K&n&Nal&Size&Rows).
split;[|exact(conj(proj1 K)Name)].
exists n,be,key;split;[exact Nal|split;[exact Size|split;[exact Be|split;[exact Key|split;[exact High|split;[exact Low|]]]]]].
intros Pos;destruct(Rows Pos)as(records&Field&Data);exists tx,records;exact(conj Name(conj Data(conj Field(proj1 K)))).
Qed.
Theorem Yhn6 input ctxt s0 k pre e a lower tx ts mv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdI iter ->YzS iter) ->reached QG.entry_call start Yaf pre ->lower<=clock pre ->Ya pre(strlit "tx")tx ->Yn pre ts ->reached QG.entry_call start Yen e ->Ya e(strlit "tx")tx ->YgOq e tx(fun key=>w2n YG<=w2n key) ->Yhm8 e tx ts -> (forall x,w2n tx<=w2n x ->w2n x+8<=w2n ts ->memory e x=memory pre x) ->caller_path Ymc Ykj a Yen e ->lower<=clock a ->Yn a mv ->w2n mv<=w2n Yy -> (forall u array,caller_path YEm Yoi u Yen e ->Yn u array ->Yhn4 u array) ->warming_anchor_inputs a.
Proof.
intros D start U P Input At Cut Named H Re Te Keys Band Words Path Time Ha Limit Beneficiary.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yac _ _ _ D)as B.
assert(Inputs:forall u array,caller_path YEm Yoi u Yen e ->Yn u array ->Yhmv u array).
{ intros u array Ou Hp;exact(proj1(Yhn5 start pre e a lower tx ts M B U P Input At Cut Named H Re Te(proj1 Keys)Band Words Path Time u array Ou Hp(Beneficiary u array Ou Hp))). }
destruct(Yhmw start e a lower mv tx M B U P(Yhn3 input ctxt s0 k D)Re Path Time Ha Limit Te Keys Inputs)as(Rows&Count);exact(conj Count Rows).
Qed.
End QcGK.
Module QcGL.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QJC QdB Qe3 Qan Qah Qai QQ QG QN QJ Qaf QY Qae QaT Qau Qas Qab QU QaP.
Import panLang.
Import Qaw QT QaJ QUb.
Import QaM Qoy ProtectedGlobal Qak QEm.
Import Qkp Q8I Q8J QHm Qiz Qp9 Q0I Q55 QcG2 QcG1 Qpj Qlu Qc4 QQK QbY Q8N QVw QgF Qag Qez Qa7 QjO QcFo QbS QcG3 Q7u.
Import extra.
Import Qb2o Qb2y SiteTracker QbL.
Import Qb2z Qb30 Qb33 QgF QcF1 Q8N QVw Qag Qez Qa7 QHm QcEt QbXX QqP QG QJ QN QT QU QQ QY Qaw Qah Qaf Qai QaJ Qak QbY Qc4 Qae Qab Qoy Qiz Qas Qe3 QaM.
Import Parameters.
Import Qe3 Qas QG QN QT QJ Qaf QQ QY Qae.
Import QHm Qak Qoy Qc4 QaA Qdm Qai QcG4 QcFD QcFC QbS.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation mark:=(Yfv "sender").
Local Abbreviation price:= (Yfv "price").
  Lemma Yhn7 {F}(en mid:state 64 F):evaluate(Qc4.fresh_tx_call,en)=(None,mid) ->clock mid<clock en.
Proof.
intros Fresh.
pose proof(Ykz _ _ _ _ Fresh)as Positive.
destruct(YbM _ _ _ _ _ Fresh Logic.I)as(vs&pc&ls&rt&val&z&_&_&Body&_& ->).
pose proof(evaluate_clock _ _ _ _ Body)as T;change(clock z<=clock en-1)in T;change(clock z<clock en);lia.
Qed.
  Theorem Yhn8 input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let guard:=Ygx first bo arr pl rows n bs ws in YB QG.entry_call start lower ->YA QG.entry_call start lower -> (forall init,reached QG.entry_call start(Seq Yet YfC)init ->guard init) -> (forall u v r,reached QG.entry_call start Yaf u ->evaluate(Yaf,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->guard u ->guard v) -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdI iter ->YzS iter) ->reached QG.entry_call start Yaf en ->Ya en(strlit "tx")decoded ->evaluate(Qc4.fresh_tx_call,en)=(None,m) ->caller_path price Yf4 p(Ydn false)m ->lower<=clock p ->mapped first ->Yob start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bs<=w2n arr ->exists key ts log buf dir floor,let regions:=Ynx(Yhm6 bs pl rows n bo arr ts log buf decoded)key in Ya p(strlit "sender")key/\w2n bs+80<=w2n key/\query_owned regions key/\ w2n arr+128<=floor/\w2n arr+128<=w2n buf/\w2n buf+64<=w2n ts/\ YcK bs pl rows n bo arr ts log buf regions p/\withdrawal_scan_catalog p bs pl rows n bo arr ts log buf ws dir floor/\ FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo) /\FLOOKUP(globals p)(strlit "journal")=Some(ValWord log) /\ query_owned(Ynx(YpM bs pl rows n bo arr ts log buf)key)key/\ YcK bs pl rows n bo arr ts log buf(Ynx(YpM bs pl rows n bo arr ts log buf)key)p/\ Yn en ts/\(forall a,w2n bs<=w2n a ->(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->w2n a+8<=w2n ts ->memory p a=memory en a) /\ exists storage,w2n ts+72<=w2n storage/\Yil ts storage p.
Proof.
intros D start guard U P Seed Body Input At Name Fresh Path Time Mf Output Low Sponge Bo Arr.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as B.
assert(Tm:lower<=clock m)by(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
assert(Te:lower<=clock en)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(Ycm _ _ _ U P)as(Up&Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(Yhn7 _ _ Fresh);lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached QG.entry_call start YdI iter ->YzS iter)by(intros iter T R;exact(Input iter ltac:(lia)R)).
destruct(Yevm start first(lower+1)bo arr pl rows n bs ws en M B Up Spair Seed Body At Earlier)as(_&Inv&Word&Rows).
set(cells:=fun c:word 64=>c=ws).
destruct(YUr start lower bo arr pl rows n bs cells en m M B U P At Fresh Tm ltac:(exists ws;reflexivity)ltac:(intros c ->;exact Low)Inv)as(Im&Tabs).
assert(Seen:reached Yaf en(Ydn false)m)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Mid.
assert(Site:reached QG.entry_call start Qc4.fresh_tx_call en)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(YeiS start en m lower bs pl rows n bo arr ws M B U P Te Site Fresh(proj2 Inv ws eq_refl)Rows)as(Old&Gap).
destruct(Y1B start en m false lower bo arr pl rows n bs ws M B U P At Fresh Tm(proj2 Inv ws eq_refl)Low)as(ts&log&buf&dir&floor&J&_&_&Fl&Buf&Al&Size&G&Cat&_).
pose proof(Yhm0 start first(lower+1)bo arr pl rows n bs ws M B Up Spair Seed Body en m decoded ts log buf Ip At Earlier Name Fresh G)as Region.
destruct(ordinary_admission_route_layout input ctxt s0 k m p lower D U P Mid Time Path)as(alloc&key&Head&Heap&Sender&Lift).
destruct(ordinary_sender_allocation_layout start first m alloc lower bs pl rows n bo arr cells ts log buf ws dir floor M B U P Mid Head ltac:(pose proof Tm;lia)Mf Output Im Fl Buf Size G Cat Bo(eq_trans Old Word)Gap)as(Ga&Ca&Words&La).
destruct(Lift bs pl rows n bo arr ts log buf ws dir floor _ Sponge ltac:(lia) (La _(Yhm3 m bs pl rows n bo arr ts log buf _(Yhm5 m bs pl rows n bo arr ts log buf decoded Region)ltac:(pose proof(proj1 Im)as(_&_&_&_&_&_&_&Span&_);lia) (Gap ts log buf G)))Ca)as(Fit&Q&L&C&RecoverWords).
destruct(ordinary_admission_storage input ctxt s0 k first en m p lower bs pl rows n bo arr cells ts log buf ws dir floor D U P Mid Time Path Mf Output Im Fl Buf Size G Cat Sponge Bo(eq_trans Old Word)Gap Site Fresh)as(other&storage&Sender2&_&Qsmall&Lsmall&_&Sl&Rt&Order).
unfold Ya in Sender,Sender2;rewrite Sender in Sender2;injection Sender2 as<-.
pose proof(cut_path_reaches _ _ _ _ _ Path)as R;pose proof(reached_trans _ _ _ _ _ _ Seen R)as FromPre.
pose proof(YJ _ _(proj1 M)_ _ At)as Code.
destruct(YhlV start first(lower+1)bo arr pl rows n bs ws M B Up Spair Seed Body en At Earlier Ip)as(obj&recip&Dlo& (Obj&_) &_).
unfold Ya in Name,Obj;rewrite Name in Obj;injection Obj as<-.
destruct(Ytx start en m lower M B Site U P Te Fresh)as(top&Htop&Tsm&_&_&_&FreshWords).
pose proof G as(h&_&_&H&_&_&_&Th&_&Gt&_);rewrite Tsm in Gt;injection Gt as ->.
pose proof Ga as(ah&_&_&Ha&_&_&_&AF&_).
unfold Yn in Heap,Ha;rewrite Heap in Ha;injection Ha as<-.
destruct Inv as((oh&sk&block&ref&_&_&_&_& (Ob&_) &_) &_).
exists key,ts,log,buf,dir,floor;do 8(split;[assumption|]).
split;[rewrite(proj2(Yai _ _(proj1 block_output_name_checked)_ _ _ _ Code(eq_refl:keeps_key(strlit "bo")Yn6 Yaf=true)FromPre));exact Ob|].
split;[rewrite(proj2(Yai _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ Code(eq_refl:keeps_key(strlit "journal")Ydx Yaf=true)FromPre));exact J|].
split;[exact Qsmall|split;[exact Lsmall|split;[exact Htop|split]]].
- intros a Lo Side Hi;rewrite(RecoverWords a Lo ltac:(lia)),(Words h a H Side ltac:(lia)).
apply FreshWords;unfold sourceBase;change(2701132496<=w2n bs)in Sponge;lia.
- exists storage;exact(conj Order(conj Sl Rt)).
Qed.
End QcGL.
Module QcGM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QdB Qan Qah Qai QQ QG QN QJ QY Qae QaT Qau Qat Qay Qas Qaa QZ Qab QU QaP.
Import panLang.
Import Qaw QT QaJ QUb.
Import QRK QaM Qoy ProtectedGlobal Qak QEm.
Import QS1 Qhj Qkp QHm Qiz Qp9 Q0I QU6.
Import extra.
Import SiteTracker QbL Qcb.
Import QIm.
Import QcG4 QcG5 Qb3I QaA QcG7 QcG8 QcG0 QbXk QcG6 Qhj Q0I QS1 QUb QcG2 Qpj Qlu QQK QcFo QbS QcG3 QgF Qbg QaW QcEh QRK QHm QqP QU6 QG QJ QN QT QU QQ QY Qaw Qah Qai QaJ Qak QbY Qc4 QZ Qae Qab Qoy Qiz Qas QaM.
Import Parameters.
Import Qas QG QN QT QJ QQ QY Qae.
Import QHm Qak Qoy Qc4 QaA Qai QcG4 QbS QcG9 QcGL.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Example environment_path_slots:first_before(Yfv "price")Ye0(Ydn false)=Some Yf4/\ spine_slot Ye0(strlit "tx")(Ydn false)=true.
Proof. vm_compute;split;reflexivity. Qed.
  Theorem Yhn9 input ctxt s0 k first en m e lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let guard:=Ygx first bo arr pl rows n bs ws in YB QG.entry_call start lower ->YA QG.entry_call start lower -> (forall init,reached QG.entry_call start(Seq Yet YfC)init ->guard init) -> (forall u v r,reached QG.entry_call start Yaf u ->evaluate(Yaf,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->guard u ->guard v) -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdI iter ->YzS iter) ->reached QG.entry_call start Yaf en ->evaluate(Qc4.fresh_tx_call,en)=(None,m) ->caller_path Ye0 Yen e(Ydn false)m ->lower<=clock e ->mapped first ->Yob start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YD bs)+64<=w2n arr+128 ->YhmD e bs pl rows n bo arr/\YpK e bs bo arr/\ (forall a,w2n bo<=w2n a ->w2n a<w2n bo+88 ->w2n a+8<=w2n arr+128 ->w2n(YD bs)+52<=w2n a ->memory e a=memory en a) /\ YVo e/\exists decoded ts,Ya en(strlit "tx")decoded/\Ya e(strlit "tx")decoded/\ Yn en ts/\FLOOKUP(globals e)(strlit "ts")=Some(ValWord ts) /\ (forall a,w2n decoded<=w2n a ->w2n a+8<=w2n ts ->memory e a=memory en a) /\ YgOq e decoded(fun key=>w2n YG<=w2n key) /\Yhm8 e decoded ts.
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as B.
assert(Te:lower<=clock en)by(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(Ycm _ _ _ U P)as(Up&Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(Yhn7 _ _ Fresh);pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached QG.entry_call start YdI iter ->YzS iter)by(intros iter T R;exact(Input iter ltac:(lia)R)).
destruct(YhlV start first(lower+1)bo arr pl rows n bs ws M B Up Spair Seed Body en At Earlier Ip)as(decoded&recipient&Dec& (Named&Rc&Rng&RF&hp&fp&sp&Ap&_&Room) &Al&KR).
destruct(Yw0(Yfv "price")Ye0 _ _ _ _ _ Path(proj1 environment_path_slots))as(p&Head&Tail).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct(Yhn8 input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded D U P Seed Body Input At Named Fresh Head ltac:(lia)Mf Output Low Sponge Bo ltac:(lia))as(key&ts&log&buf&dir&floor&Sender&Fit&Q&Fl&Buf&Size&L&C&BoP&J&Qs&Ls&Hts&PriceWords&storage&Above&Empty).
assert(Rm:reached QG.entry_call start(Ydn false)m)by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ Rm(cut_path_reaches _ _ _ _ _ Head))as Rp.
destruct ProofBatch0117.QcEh.admission_after_output as(Closed&Allowed&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd&out&Marked&Ro&Site).
pose proof(Yc3 Yim _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_&_&_&Only&_).
rewrite Only in I;destruct I as[<-|[]].
destruct(Yhm7 input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf ws dir floor key decoded storage D U P Ro Site Tail Time BoP J Sponge Bo Arr Dec Code Fl ltac:(lia)Low Size Fit Sender Q L Qs Ls C Above Empty)as(Layout&Words).
pose proof(proj1 Layout)as Group.
pose proof Group as(h&_&_&H&_&_&_&Hroom&_&Ts&_).
assert(Range:forall b len,(b=bo/\len=Ydl bo arr) ->Ynx(Yhm6 bs pl rows n bo arr ts log buf decoded)key b len)by(intros b len I;left;right;exact I).
assert(Gap:YHM e bs pl rows n bo arr ts log(BuilderKeyBuffer buf)).
{ apply layout_receipt_gap;split;[exact Group|split].
- intros hh Ph b0 len I;exact(proj1(proj2 Layout)hh Ph b0 len(Range _ _ I)).
- intros hh old fresh Ph Bl Tr Gr item I b0 len x l Own Sg;exact(proj2(proj2 Layout)hh old fresh Ph Bl Tr Gr item I b0 len x l(Range _ _ Own)Sg). }
split;[exact(YhmE e bs pl rows n bo arr ts log buf Group Gap)|].
split;[exact(Yhm1 e bs pl rows n bo arr ts log _ Group Gap)|split].
{ intros a Lo Side Hi After.
rewrite(Words bo(Ydl bo arr)a(Range _ _(conj eq_refl eq_refl))ltac:(unfold YC,Ydl;lia)Lo After).
apply PriceWords;lia. }
unfold Yn in Hts;rewrite(proj1 Ap)in Hts;injection Hts as<-.
assert(Et:Ya e(strlit "tx")decoded).
{ unfold Ya;rewrite(Yyx _ _ _ _ _ _ Path(proj2 environment_path_slots)).
destruct(YbM _ _ _ _ _ Fresh Logic.I)as(vs&pc&ls&rt&v&post&_&_&_&_& ->);exact Named. }
assert(Keep:forall a,w2n decoded<=w2n a ->w2n a+8<=w2n hp ->memory e a=memory en a)by(intros a Lo Hi;exact(eq_trans(Words decoded(w2n hp-w2n decoded)a(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))ltac:(unfold YC;lia)ltac:(lia)ltac:(lia))(PriceWords a ltac:(lia)ltac:(right;lia)Hi))).
split.
- exists decoded,recipient,h;split;[exact Et|split;[exact Al|split;[exact RF|split;[exact H|split;[lia|split]]]]].
+unfold Yl;rewrite Keep;[exact Rc| |];rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
+destruct KR as[Z|Lo];[now left|destruct Rng as[Z|Hi];[now left|right;lia]].
- exists decoded,hp;split;[exact Named|split;[exact Et|split;[exact(proj1 Ap)|split;[exact Ts|split;[exact Keep|]]]]].
destruct(YhmC start e lower M B U P(reached_trans _ _ _ _ _ _ Rm(cut_path_reaches _ _ _ _ _ Path))Time)as(next&ef&esp&Ep&Eo).
unfold Yn in H;rewrite(proj1 Ep)in H;injection H as<-.
exact(YhmB en e decoded hp next ef esp _(Yhlx start en lower decoded M At Te Input Named) (proj1 Ap)Ep Eo ltac:(lia)Keep).
Qed.
Theorem YhnA input ctxt s0 k first en m e lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let guard:=Ygx first bo arr pl rows n bs ws in YB QG.entry_call start lower ->YA QG.entry_call start lower -> (forall init,reached QG.entry_call start(Seq Yet YfC)init ->guard init) -> (forall u v r,reached QG.entry_call start Yaf u ->evaluate(Yaf,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->guard u ->guard v) -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdI iter ->YzS iter) ->reached QG.entry_call start Yaf en ->evaluate(Qc4.fresh_tx_call,en)=(None,m) ->caller_path Ye0 Yen e(Ydn false)m ->lower<=clock e ->mapped first ->Yob start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YD bs)+64<=w2n arr+128 ->YVo e/\exists decoded ts,Ya en(strlit "tx")decoded/\Ya e(strlit "tx")decoded/\ Yn en ts/\FLOOKUP(globals e)(strlit "ts")=Some(ValWord ts) /\ (forall a,w2n decoded<=w2n a ->w2n a+8<=w2n ts ->memory e a=memory en a) /\ YgOq e decoded(fun key=>w2n YG<=w2n key) /\Yhm8 e decoded ts.
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code.
exact(proj2(proj2(proj2(Yhn9 input ctxt s0 k first en m e lower bs pl rows n bo arr ws D U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code)))).
Qed.
End QcGM.
Module QcGN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT QdG QbY Qrg Qme Qvs QCt QeV.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yg9:=(Yh guestFn_process_general_purpose_requests).
Import ProtectedGlobal QwX Qiz.
Import extra.
Import QagY.
Import Qb24 QVJ Qxa Q1N QHm QZy Qb25.
Section Pipeline.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(Ylu bo arr pl rows n bs cells).
End Pipeline.
End QcGN.
Module QcGO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT QdG QbY Qrg Qme Qvs QCt QeV.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yg9:=(Yh guestFn_process_general_purpose_requests).
Import ProtectedGlobal QwX Qiz.
Import extra.
Import QagY.
Import Qb24 QVJ Qxa Q1N QHm QZy Qb26 Qb25.
Section Pipeline.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(Ylu bo arr pl rows n bs cells).
End Pipeline.
End QcGO.
Module QcGP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT QdG QbY Qrg Qme Qvs QCt QeV.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yg9:=(Yh guestFn_process_general_purpose_requests).
Import ProtectedGlobal QwX Qiz.
Import extra.
Import QagY.
Import Qb24 QVJ Qxa Q1N QHm QZy Qb25 QcGO Qb26 Qb27.
Section Pipeline.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(Ylu bo arr pl rows n bs cells).
End Pipeline.
End QcGP.
Module QcGQ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT QdG QbY Qrg Qme Qcc Qvs QCt QZ Qae Qad QeV.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yg9:=(Yh guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=YbT.
Local Abbreviation heap_bound s:=(forall hp,Yn s hp ->w2n hp<=w2n Yy).
Import Qab Qiz Qas QaM QHm Qxa Qlu Qb3W.
Section Stages.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs:word 64) (cells:word 64->Prop).
Local Abbreviation inv:=(Ylu bo arr pl rows n bs cells).
Local Abbreviation tables:=(YeYP bo arr pl rows n bs cells).
Local Abbreviation layout:=(fun s:state 64 F=>inv s/\YpK s bs bo arr).
Variables guard entry_facts entry_interval:state 64 F->Prop.
Local Abbreviation cell s:=(Yl s bo 24).
End Stages.
End QcGQ.
Module QcGR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QQ QJ Qar.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbY Qmz QaX.
Import extra.
Import QaV8 QgX.
Import asm.
Import lemmas.
Import QaR QVe QDx QgX QaV8 Qaa.
Theorem YhnB {F}(s t:state 64 F)arr n pl hp fp sp rv:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->w2n arr+16*n<=w2n hp ->Ychy s arr n pl ->evaluate(Ym9,s)=(Some(panSem.Return rv),t) ->Ychy t arr n pl/\exists next,YaI t next fp sp/\YbA next fp sp/\w2n hp+400<=w2n next.
Proof.
intros M Ptr Ord Extent Rows Run;pose proof(w2n_lt hp)as Dim.
assert(Keep:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Low;destruct(YcqC s t hp fp sp rv a M Ptr Ord Low Run)as(endp&_&_&_&Cell);exact Cell. }
split.
- intros j J;destruct(Rows j J)as(p&l&P&L&R);exists p,l;unfold YmO in*;rewrite !Keep by(rewrite Yo by lia;lia);auto.
- pose proof(proj1 Ord)as Lower;unfold sourceBase in Lower.
destruct(YcqC s t hp fp sp rv(n2w 0)M Ptr Ord ltac:(change(8<=w2n hp);lia)Run)as(next&P&O&Fit&_);exists next;auto.
Qed.
End QcGR.
Module QcGS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae QN QT QJ Qar.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbY QaX.
Import extra.
Import QaV8.
Import asm.
Import lemmas.
Import QaR QVe QaV8 QQK Qaj.
Lemma YhnC {F}(s t:state 64 F)arr n pl:Yx t=Yx s ->Yeuq s arr n pl ->Yeuq t arr n pl.
Proof.
intros E(Rows&hp&H& (h&fp&sp&Ptr&Ord) &Pl&Size).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
split;[unfold Ychy in*;rewrite Mem;exact Rows|exists hp;split;[unfold Yn;rewrite Gl;exact H|]].
split;[exists h,fp,sp;split;[unfold YaI;rewrite Gl;exact Ptr|exact Ord]|auto].
Qed.
End QcGS.
Module QcGT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae QN QT QQ QG QJ Qar.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVe QbY QaX QaR.
Open Scope N_scope.
Import QaP Qcb QaM QaX.
Import extra.
Import ProtectedGlobal.
Import Qai Qah.
Import SourceSemantics.
Import Qai QBy Qtb Qaw QaY3 QaP QgF QVe QvC Qagx Qci Qbg Qav Qc7.
Local Example loop_after_output: (forallb(cut_entry Yim Ycox Yv3)(functions guestAst)=true/\ Yfu Yim Ycox Yv3 QG.entry_call=true/\ Yfu Yim Ycox Yv3 Yet=false/\ forallb(YaF Ycox Qc7.writer_family)(functions guestAst)=true/\ excludes_site Ycox Qc7.writer_family YtK=true/\ forallb(YaF Ycox YQm)(functions guestAst)=true/\excludes_site Ycox YQm Yqv=true/\ Ycox Yas=false/\Ycox(Seq Yqv YsO)=false/\Ycox Yet=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YhnD input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yet head ->lower<=clock head ->exists bs bo hp,FLOOKUP(globals head)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals head)(strlit "bo")=Some(ValWord bo) /\ w2n bs+80<=w2n bo/\w2n bo+88<=w2n hp/\Yn head hp/\YZ head.
Proof.
intros D start U P At Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yac _ _ _ D)as B.
destruct(YS7 _ _ start head lower loop_after_output M B U P At Cut)as(bo&out&Bo&Out&H&Path).
destruct(YdVU input ctxt s0 k out bo D M Out H)as(bs&Before&Stable).
destruct(YdIj _ _ start head lower loop_after_output M B U P At Cut)as(bo' &hp&E&Hp&Gap&Limit).
rewrite Bo in E;injection E as<-.
exists bs,bo,hp;split;[exact(Stable _ _ Path)|split;[exact Bo|split;[exact Before|split;[exact Gap|split;[exact Hp|]]]]].
eapply(Yli Ycox start head Yet lower);try eassumption;try reflexivity.
Qed.
End QcGT.
Module QcGU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QZ QN QT QU QQ QG QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVe QbY QaX QaJ QaR.
Open Scope N_scope.
Import QaP QaZ QaM QaX QU.
Import extra.
Import Qag QnX ProtectedGlobal.
Import Qai Qah.
Import SourceSemantics.
Import Qai QBy Qtb Qaw QaY3 QaP Qbx QdG Qaf Qgr Qb62 Qfw Qb64 QQK Qb65 Qb66.
Theorem YhnE input ctxt s0 k t lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock t ->reached QG.entry_call start Yeur t ->Yeul start lower ->exists pl arr count bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\w2n pl+136<=w2n bs/\w2n arr+16*w2n count<=w2n bs/\(0<w2n count ->w2n pl+136<=w2n arr) /\Yeuw start arr(w2n count)pl/\Ya t(strlit "pl")pl/\ Yl t pl 32=Word arr/\Ya t(strlit "ntx")count/\Yeuq t arr(w2n count)pl.
Proof.
intros D start Prior Saved Cut Root Calls.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yac _ _ _ D)as Base.
destruct(YeW _ _ _ _ _ _ transaction_pointer_from_history(proj1 M)Root)as(s&Visit&Path).
destruct(Yeup input ctxt s0 k s lower D Prior Saved ltac:(pose proof(Yay _ _ _ _(YdH _ _ _ _ _ Path));lia)Visit Calls)as(pl&bs&n&Pl&Ntx&Front&Small&Block&Floor&Count&Rows).
destruct(Yeuh start s t pl bs n lower M Base Prior Saved Visit Path Cut Block Front Floor Pl Ntx Count Rows)as(Pl' &N' &C' &R&hp&Ptr&Low&High).
pose proof R as(Room&arr&cnt&A&L&Bound&Order&Size&Values);rewrite C' in L;injection L as E;change(dimword 64)with 18446744073709551616 in E;rewrite !N.mod_small in E by lia;subst cnt.
exists pl,arr,(n2w n),bs;rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
split;[rewrite(proj2(Yai _ _(proj1 QnX.block_pointer_after_init)YhV s _ t(YJ _ _(proj1 M)_ _ Visit)eq_refl(YdH _ _ _ _ _ Path)));exact Block|].
split;[exact Room|split;[exact Size|split;[exact Order|]]].
split;[exists t,bs;exact(conj Root(conj Pl'(conj N'(conj A(conj Small(conj Front(conj Room(conj Size R))))))))|split;[exact Pl'|split;[exact A|split;[exact N'|]]]].
split;[exact Values|exists hp;split;[exact Ptr|split;[exact(ProofBatch0078.Qb66.Yeuv start t lower M Base Prior Saved Root Cut)|lia]]].
Qed.
End QcGU.
Module QcGV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae QN QT QQ Qac QG QJ Qak.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbY QaX.
Import extra.
Import QaV8.
Import asm.
Import lemmas.
Import QaR QVe QaV8 QcGR QQK Qaz Qap QcGS.
Theorem YhnF {F}(start s t:state 64 F)arr n pl:mapped start ->reached QG.entry_call start YdI s ->evaluate(YdI,s)=(None,t) ->Yeuq s arr n pl -> (forall en z ret,reached YdI s Yaf en ->evaluate(Yaf,en)=(Some(panSem.Return ret),z) ->Yeuq en arr n pl ->Ychy z arr n pl) ->Ychy t arr n pl.
Proof.
intros M At Run Inp Process;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YaC YE YdI s)as(k&Work).
destruct(YaiE s t k(proj1 Ms)Run Work)as(d&dz&en&z&tx&ret&dc&pc&D&_&_&Dom&Code&Begin&Mid&End&Exec&_&_&Visit&_).
pose proof(f_equal fst End:memory t=memory z)as Same.
unfold Ychy;rewrite Same;fold(Ychy z arr n pl).
apply(Process en z ret Visit Exec), (YhnC dz en _ _ _ Mid).
destruct(YhnC s d arr n pl Begin Inp)as(Rows&h&Hp& (hp&fp&sp&Ptr&Ord) &Below&Fit).
unfold Yn in Hp;rewrite(proj1 Ptr)in Hp;injection Hp as<-.
assert(Md:mapped d)by(split;[rewrite Code;apply Ms|rewrite Dom;apply Ms]).
destruct(YhnB d dz arr n pl hp fp sp tx Md Ptr Ord Fit Rows D)as(After&next&P&O&Room).
split;[exact After|exists next;split;[apply P|split;[exists next,fp,sp;auto|split;lia]]].
Qed.
End QcGV.
Module QcGW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QU QG QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbY QaX.
Import extra.
Import QaTl Qdc.
Import asm.
Import lemmas.
Import QaR QVe QQK QaJ Qb66 Qb64 Qb65 Qbx Qai QaTl.
Import SourceSemantics.
Import QcGU ProtectedGlobal.
Import QaP Qb68 Qgu Qd3.
Local Lemma timed_pointer_block input ctxt s0 k init lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start(Seq Yet YfC)init ->lower<=clock init ->Yeul start lower ->exists arr count pl bs,FLOOKUP(globals init)(strlit "bs")=Some(ValWord bs) /\w2n pl+136<=w2n bs/\w2n arr+16*w2n count<=w2n bs/\(0<w2n count ->w2n pl+136<=w2n arr) /\Yif start pl/\Ybd start pl/\Yeuw start arr(w2n count)pl/\Ya init(strlit "ptxs")arr/\Ya init(strlit "ntx")count/\Yeuq init arr(w2n count)pl.
Proof.
intros D start Prior Saved Visit Cut Calls.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YeW _ _ _ _ _ _ transaction_pointer_path C Visit)as(s&At&Path).
destruct(YhnE input ctxt s0 k s lower D Prior Saved ltac:(pose proof(Yay _ _ _ _(YdH _ _ _ _ _ Path));lia)At Calls)as(pl&arr&count&bs&Bs&PlFit&Size&Order&Track&Pl&Cell&Num&Table).
assert(Time:lower<=clock s)by(pose proof(Yay _ _ _ _(YdH _ _ _ _ _ Path));lia).
pose proof(Yev0 input ctxt s0 k s pl lower D Prior Saved At Time Pl)as Digit.
pose proof(Yev1 input ctxt s0 k s pl lower D Prior Saved At Time Pl)as Nibble.
destruct Path as(p&mid& [= <-] &E1&q&last& [= <-] &E2&_& <-);inversion E1;subst;inversion E2;subst.
lazymatch goal with Read:eval s _=Some ?v|- _=>assert(Addr:eval s(Op Add[loc "pl";panLang.Const(n2w 32)])=Some(ValWord(pl+n2w 32)%w))by(cbn[eval loc extra.OPT_MMAP];rewrite Pl;reflexivity);pose proof(YcgC s _ _ _ _ Addr Cell Read)as ->end.
exists arr,count,pl,bs;split;[exact Bs|split;[exact PlFit|split;[exact Size|split;[exact Order|split;[exact Digit|split;[exact Nibble|]]]]]];split;[exact Track|];unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|exact(conj Num Table)].
Qed.
Definition iteration_descriptor_ceiling {F}(iter:state 64 F):Prop:=forall bs p len,FLOOKUP(globals iter)(strlit "bs")=Some(ValWord bs) ->extra.OPT_MMAP(eval iter)decode_args=Some[ValWord p;ValWord len] ->w2n p+w2n len+8<=w2n bs.
End QcGW.
Module QcGX.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QZ Qae QN QT QU QQ Qac QG QJ Qak.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbY QaX.
Import extra.
Import asm.
Import lemmas.
Import QaJ QcFk QQK QUQ QcFm Qan.
Import QcFn.
Theorem YhnG {F}(start en:state 64 F)lower(bs tx:word 64):mapped start ->reached QG.entry_call start Yaf en ->lower<=clock en -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdI iter ->YzS iter/\ forall p len,extra.OPT_MMAP(eval iter)decode_args=Some[ValWord p;ValWord len] ->w2n p+w2n len<=w2n bs) ->Ya en(strlit "tx")tx ->exists key,Yl en tx 152=panSem.Word key/\ (key=n2w 0 \/w2n YG<=w2n key/\w2n key+20<=w2n bs) /\ forall hp,Yn en hp ->w2n tx+400<=w2n hp.
Proof.
intros M R Cut Input Named.
destruct(Ycp7 start en M R)as(u&At&Edge&G&Mem&_).
pose proof(Yay _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge))as Tu.
destruct(YhlN start u M At(fun iter Site To=>proj1(Input iter ltac:(pose proof(Yay _ _ _ _ To);lia)Site)))as(iter&p&len&base&key&To&Site&Args&Hp&Tx&Cell&K&Low&top&fp&sp&Ptr&Ord&Fit).
pose proof(YhlQ u en base(proj1(path_mapped _ _ _ _ M At))Tx Edge)as Local.
unfold Ya in Named,Local;rewrite Named in Local;injection Local as<-.
destruct(Input iter ltac:(pose proof(Yay _ _ _ _ To);lia)Site)as(Bd&Hi).
pose proof(YhlR iter p len Bd Args)as Floor.
specialize(Hi p len Args).
exists key;split;[unfold Yl in*;rewrite Mem;exact Cell|split].
- destruct K as[Zero|Range];[now left|right;lia].
- intros hp H;unfold Yn in H;rewrite G,(proj1 Ptr)in H;injection H as<-;exact Fit.
Qed.
End QcGX.
Module QcGY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QZ Qae QN QT QU QQ QG QJ Qak.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbY QaX QVe QaR Qab Qai Qxa Qiz.
Import alignment.
Import Qpj QQK Qan QcFo QcGW QcGX Qaa.
Import extra.
Section Guarded.
Context {F:Type}(start first:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64).
Local Abbreviation guard:=(Ygx first bo arr pl rows n bs ws).
Hypothesis M:mapped start.
Hypothesis B:base_addr start=n2w sourceBase.
Hypothesis U:YB QG.entry_call start lower.
Hypothesis P:YA QG.entry_call start lower.
Hypothesis Seed:forall init,reached QG.entry_call start(Seq Yet YfC)init ->guard init.
Hypothesis Body:forall u v rv,reached QG.entry_call start Yaf u ->evaluate(Yaf,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->guard u ->guard v.
Theorem YhnH en(e:state 64 F)tx ts: (forall iter,lower<=clock iter ->reached QG.entry_call start YdI iter ->YzS iter/\iteration_descriptor_ceiling iter) ->reached QG.entry_call start Yaf en ->lower<=clock en ->Ya en(strlit "tx")tx ->Yn en ts -> (forall a,w2n tx<=w2n a ->w2n a+8<=w2n ts ->memory e a=memory en a) ->exists key,Yl e tx 152=panSem.Word key/\ (key=n2w 0 \/w2n YG<=w2n key/\w2n key+20<=w2n bs).
Proof.
intros Input At Cut Named Hp Keep.
assert(Span:forall iter,lower<=clock iter ->reached QG.entry_call start YdI iter ->YzS iter/\forall p len,extra.OPT_MMAP(eval iter)decode_args=Some[ValWord p;ValWord len] ->w2n p+w2n len<=w2n bs).
{ intros iter Time Site;destruct(Input iter Time Site)as(Bd&Ceiling);split;[exact Bd|].
destruct(YhlU start first lower bo arr pl rows n bs ws M B U P Seed Body iter Site Time)as(_& [_ Catalog] &_).
pose proof(proj1(proj1(Catalog ws eq_refl)))as Bs.
intros p len Args;pose proof(Ceiling bs p len Bs Args);lia. }
destruct(YhnG start en lower bs tx M At Cut Span Named)as(key&Cell&Range&Fit).
specialize(Fit ts Hp);exists key;split;[|exact Range].
unfold Yl in*;rewrite Keep;[exact Cell| |];rewrite Yo by(pose proof(w2n_lt ts);lia);lia.
Qed.
End Guarded.
End QcGY.
Module QcGZ.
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
Import QaD QbXw Q9x QgF Qag Qbx Qaw QHG QFA QbXP Qan Qah QaJ Qa7 QaE QbXu QQ Qac Qai QJ Qre QY QG Qby Qae Qak.
Open Scope N_scope.
Import QN.
Local Opaque evaluate Yi guestAst.
Import QoW QHn.
Theorem YhnI input ctxt s0 k lower en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yaf en ->lower<=clock en ->exists be bo key,(YewB start lower ->YgP6 start lower ->memory en(be+n2w 32)%w=Word key) /\w2n YG<=w2n key/\w2n key+27<=w2n bo/\ w2n(be+n2w 32)%w+8<=w2n bo/\forall q t,reached Yaf en q t ->FLOOKUP(globals t)(strlit "be")=Some(ValWord be) /\FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\ (forall bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->w2n bs+72<=w2n(be+n2w 32)%w) /\ (forall sk,FLOOKUP(globals t)sk_key=Some(ValWord sk) ->w2n sk+64<=w2n(be+n2w 32)%w) /\ (forall log,FLOOKUP(globals t)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n(be+n2w 32)%w).
Proof.
intros D start U Pv En Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as Base.
destruct(YIM start en M En)as(initial&head&ordinal&ls&rv&last&Init&ToEn&_).
pose proof(Yay _ _ _ _ ToEn)as Te.
destruct(YgP5 input ctxt s0 k initial lower D M Base U Pv Init ltac:(lia))as(b&Rb&Route&Loop).
pose proof(YdH _ _ _ _ _ Route)as ToInit;pose proof(Yay _ _ _ _ ToInit)as Ti.
destruct(YXZ start b lower M Base U Pv Rb ltac:(lia))as(before&Rbefore&ToB&BeB&Entry).
pose proof(Yay _ _ _ _ ToB)as Tb.
destruct(YYg input ctxt s0 k lower D U Pv before Rbefore ltac:(lia))as(be&hp&Be&Hp&Room&Digit&Loc).
pose proof(proj1 Loc)as Sponge.
destruct location_keys_checked as(CSk&CJ&CBs&CNib&CWs).
assert(KeepAt:forall key allowed q t,forallb(Qag.entry_ok key allowed)(functions guestAst)=true ->keeps_key key allowed Yo6=true ->reached Ylt b q t ->FLOOKUP(globals t)key=FLOOKUP(globals before)key).
{ intros key allowed q t Cl K R;exact(proj2(Yai _ _ Cl _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))K(reached_trans _ _ _ _ _ _ ToB R))). }
pose proof(path_mapped _ _ _ _ M Rbefore)as Mb;pose proof(path_mapped _ _ _ _ M Rb)as Mfs.
assert(KeepBe:forall q t,reached Ylt b q t ->FLOOKUP(globals t)(strlit "be")=Some(ValWord be)).
{ intros q t R;rewrite(proj2(Yai _ _ environment_name_checked _ _ _ _(proj1 Mfs) (eq_refl:keeps_key(strlit "be")Yn6 Ylt=true)R)),BeB;exact Be. }
destruct(Entry(be+n2w 32)%w hp Hp Room)as(Mfirst&BoB).
assert(KeepBo:forall q t,reached Ylt b q t ->FLOOKUP(globals t)(strlit "bo")=Some(ValWord hp)).
{ intros q t R;rewrite(proj2(Yai _ _(proj1 block_output_name_checked)_ _ _ _(proj1 Mfs) (eq_refl:keeps_key(strlit "bo")Yn6 Ylt=true)R));exact BoB. }
assert(ToEnF:reached Ylt b Yaf en)by exact(reached_trans _ _ _ _ _ _ ToInit ToEn).
destruct(YgNu input ctxt s0 k before lower D U Pv ltac:(lia)Rbefore)as(st&raw&env&hdr&_&_&_&_&EnvName&RawKey&Floor&KeyEnd&cap&Top&Limit&_).
rewrite Be in EnvName;injection EnvName as<-. unfold Yn in Hp;rewrite Hp in Top;injection Top as<-.
exists be,hp,(raw+n2w 32)%w;split.
{ intros Ret Sys.
destruct(YewE input ctxt s0 k en lower D M Base U Pv Ret En Cut)as(earlier&Init2&_&_&Words).
assert(earlier=initial)by(exact(Yew0 start earlier initial M Init2 Init));subst earlier.
  assert(Kloop:memory initial(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ apply(Loop(be+n2w 32)%w hp);[|intros q bs R Bs|exact BoB|exact Room].
- intros p u v E R Ru Run Cv;exact(Sys p u v be E Ru(KeepBe _ _ R)Run Cv).
- rewrite(KeepAt _ _ _ _ CBs(eq_refl:keeps_key(strlit "bs")Ydx Yo6=true)R)in Bs.
exact(proj2(proj2(proj2(proj2(proj2 Loc))))bs Bs). }
assert(Kentry:memory en(be+n2w 32)%w=memory initial(be+n2w 32)%w).
{ apply(Words hp be(KeepBo _ _ ToInit)(KeepBe _ _ ToInit)Room). }
now rewrite Kentry,Kloop,Mfirst. }
split;[exact Floor|split;[lia|split;[exact Room|]]].
intros q t Rt;pose proof(reached_trans _ _ _ _ _ _ ToEnF Rt)as R.
split;[exact(KeepBe _ _ R)|split;[exact(KeepBo _ _ R)|]].
destruct Loc as(_&_&_&Skey&Jr&Bslot).
split;[intros bs N|split;[intros sk N|intros log N]].
- rewrite(KeepAt _ _ _ _ CBs(eq_refl:keeps_key(strlit "bs")Ydx Yo6=true)R)in N;exact(Bslot bs N).
- rewrite(KeepAt _ _ _ _ CSk(eq_refl:keeps_key sk_key Ydx Yo6=true)R)in N;exact(Skey sk N).
- rewrite(KeepAt _ _ _ _ CJ(eq_refl:keeps_key(strlit "journal")Ydx Yo6=true)R)in N;exact(Jr log N).
Qed.
End QcGZ.
Module QcGa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QavN Qau QcP QbG Qbh QaT Qbl Qay Qab QN QT QJ Qae Qava Qa0 QaP Qa8 Qas.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import lemmas.
Import QbG QcP Qau Qa0 Qbh Qbl Qae Qa8 Qhx Qhi QcJ QT QJ QaT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Import Parameters.
Import QaX Qae.
Import SourceSemantics.
Import Qbl QaT.
Import lemmas.
Import Qhf QbY QcJ Qab Qfw Qhi Qas QbG Qbh Qau Qay.
Import alignment.
Import QIE Qb6P.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition YhnJ {F}(s:state 64 F)bs pl rows count bo arr tx log buf:=forall hp old fresh,Yn s hp ->List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->Yd6 s hp(YdF(YbC bs pl rows count log bo arr(BuilderKeyBuffer buf)tx)tx)(old++fresh) ->forall item,List.In item(old++fresh) ->Yav(Yevn bs bo)item.
  Theorem YhnK {F}(s:state 64 F)bs pl rows count bo arr tx log buf(regions:word 64->N->Prop):YcK bs pl rows count bo arr tx log buf regions s ->YhnJ s bs pl rows count bo arr tx log buf ->88<=w2n(YD bs) ->w2n(YD bs)+24<=w2n bo ->YcK bs pl rows count bo arr tx log buf(fun b n=>regions b n \/Yevn bs bo b n)s.
Proof.
intros(Active&Ext&Apart)Gap Lo Room.
pose proof Active as(hp&old&fresh&H&_&_&_&_&_&_&_&_&_&_&Bounds).
assert(BoTop:w2n bo+72<=w2n hp).
{ assert(Owned:YdF(YbC bs pl rows count log bo arr(BuilderKeyBuffer buf)tx)tx bo 72)by(unfold YdF,YbC,journal_output_regions,YL7;tauto).
destruct(Bounds _ _ Owned);lia. }
split;[exact Active|split].
- intros h Hh b n[R|(-> & ->)];[exact(Ext h Hh b n R)|].
unfold Yn in H,Hh;rewrite H in Hh;injection Hh as<-;lia.
- intros h o f Hh Bl Tr Gr item In b n c k[R|G]S;[exact(Apart h o f Hh Bl Tr Gr item In b n c k R S)|exact(Gap h o f Hh Bl Tr Gr item In b n c k G S)].
Qed.
  End QcGa.
Module QcGb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QdB Qai QQ QG QN QJ QaT Qau Qat Qay Qas Qcq Qab QcX QaP.
Import panLang.
Import QT.
Import QaM ProtectedGlobal Qak QEm.
Import Q8I Q8J QHm Qiz Q0I Q7u QcG1 Qlu Qc4 QbY Qcc Q8N QcG3.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QpL Qcc Qat Qau QJ QQ Qai Qak QbY Qab Qiz Qlu Qay QN QT Qc4 QaX Qxa QG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QavN Qau QaT Qay Qab QN QT QJ QQ QG Qat Qava QcX Qj9 QaP Qcq Qa8 Qas.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import lemmas.
Import Qcq Qau Qa8 Qat Qhx QT QJ QQ QaT Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Import Parameters.
Import Qak QQ QaX QG.
Import SourceSemantics.
Import QaT QG.
Import lemmas.
Import Qak Qhf QbY Qab Qfw Qas Qau Qay Qat.
Import alignment.
Import Qcq QcG4 QTW QcGa Qlu QpL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation mark:=(Yfv "sender").
Local Abbreviation price:= (Yfv "price").
  Theorem YhnL {F}(start pre m:state 64 F)lower bs pl rows n bo arr c:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock pre ->reached QG.entry_call start Qc4.fresh_tx_call pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,m) ->YbT pre bo arr pl rows n bs c ->YkB pre bs bo ->w2n(YD bs)<=w2n bo ->w2n bo<=w2n arr ->forall tx log buf,Ya3 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YhnJ m bs pl rows n bo arr tx log buf.
Proof.
intros M B U P Cut At Run C Rows KeyBo Order tx log buf Group h os fs _ Bl Tr G item In.
destruct(YeiR start pre m lower bs pl rows n bo arr c M B U P Cut At Run C)as(_&Part).
destruct(Part tx log buf Group h os fs Bl Tr G)as(Ptr&Bound&Bind&Ready&Fresh).
apply List.in_app_or in In;destruct In as[Io|If].
- exact(Rows tx os Bind Ready item Io).
- intros b k x len(-> & ->)Seg;pose proof(Fresh item If x len Seg);unfold YU;left;lia.
Qed.
  End QcGb.
Module QcGc.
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
Import Qcb Qkp Qe3 QU Qaw QIm Qan Qah QaJ QaE QaM QQ QIE Qb30 QcEx QcEq Q55 QUb Qb33 QVw QJC Qai QJ Qab QcFb QY Qat QbXr QG Qay Qak.
Open Scope N_scope.
Import QN.
Local Opaque evaluate Yi guestAst.
Theorem YhnM input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf c dir floor key storage(reg:word 64->N->Prop):let small:=Ynx(YpM bs pl rows n bo arr ts log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out Yf4 p ->caller_path Ye0 Yen e Yf4 p ->lower<=clock e ->FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals p)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n ts ->w2n c+8<=w2n bs ->w2n buf+64<=w2n ts ->w2n bs+80<=w2n key ->Ya p(strlit "sender")key -> (forall b len,reg b len ->w2n bs<=w2n b) -> (w2n bs<=w2n(YD bs) ->reg(YD bs)64) ->query_owned reg key ->YcK bs pl rows n bo arr ts log buf reg p ->query_owned small key ->YcK bs pl rows n bo arr ts log buf small p ->withdrawal_scan_catalog p bs pl rows n bo arr ts log buf c dir floor ->w2n ts+72<=w2n storage ->Yil ts storage p ->YcK bs pl rows n bo arr ts log buf reg e/\ forall b len a,reg b len ->YC b len a ->w2n bs<=w2n a ->(w2n bo<=w2n a \/w2n log+YP<=w2n a) ->w2n(YD bs)+52<=w2n a ->memory e a=memory p a.
Proof.
intros small D start U P Out Site Path Cut Bo J SB Bs Arr Code Fl Ts Low Buf Fit Sender High Own Q L Qs Ls C Order Empty.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yelf input ctxt s0 k out p e lower D Out Site Path Cut)as(bound&en&z&rv&Edge&Tail&Visit&Run&Time&InFrame&OutFrame&Name&BoundName).
assert(Se:Ya en(strlit "sender")key)by(unfold Ya;rewrite Name;exact Sender).
assert(Le:YcK bs pl rows n bo arr ts log buf reg en)by(change(YcK bs pl rows n bo arr ts log buf reg(Yj en));rewrite InFrame;exact L).
assert(Lse:YcK bs pl rows n bo arr ts log buf small en)by(change(YcK bs pl rows n bo arr ts log buf small(Yj en));rewrite InFrame;exact Ls).
pose proof(withdrawal_scan_catalog_frame p en _ _ _ _ _ _ _ _ _ _ _ _ InFrame C)as Ce.
destruct(Yhl3 input ctxt s0 k out en z lower key rv bs pl rows n bo arr ts log buf c dir floor reg D U P Out Visit Run Time Se SB ltac:(lia)Low Buf Code Ts High Own Q Le Ce)as(Lz&Cz&CheckWords).
assert(Ee:Yil ts storage en)by(change(Yil ts storage(Yj en));rewrite InFrame;exact Empty).
destruct(ordinary_check_storage input ctxt s0 k out en z lower bs pl rows n bo arr ts log buf c dir floor key storage rv D U P Out Visit Run Time SB ltac:(lia)Code Fl Ts Buf Low Fit Qs Se Lse Ce Order Ee)as(_&_&Ez).
assert(Lb:YcK bs pl rows n bo arr ts log buf reg bound)by(change(YcK bs pl rows n bo arr ts log buf reg(Yj bound));rewrite OutFrame;exact Lz).
assert(Eb:Yil ts storage bound)by(change(Yil ts storage(Yj bound));rewrite OutFrame;exact Ez).
pose proof(withdrawal_scan_catalog_frame z bound _ _ _ _ _ _ _ _ _ _ _ _ OutFrame Cz)as Cb.
pose proof(reached_child _ _ _ _ _ _ Site Edge)as Rb.
assert(Sb:Ya bound(strlit "sender")key)by(unfold Ya;rewrite BoundName;exact Sender).
destruct(Yelg input ctxt s0 k out bound e lower key D U P Out Rb Tail Cut Sb)as(q&Seen&End&Sq&Second).
destruct(Second bs pl rows n bo arr ts log buf c dir floor reg SB ltac:(lia)Low Buf ltac:(lia)High Q Lb Cb)as(Lq&Cq&LookupWords&Saved).
pose proof(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root Yf4 p)Edge)Seen)as Rq.
destruct(YYM start p lower bo M(Yac _ _ _ D)U P(reached_trans _ _ _ _ _ _ Out Site)ltac:(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia)Bo)as(sk&log0&_&_&Names).
destruct(Names _ _(reached_root Yf4 p))as(J0&_);rewrite J in J0;injection J0 as<-.
set(watch:=fun v:state 64 HostMemory.HostMemory=>forall b len a,reg b len ->YC b len a ->w2n bs<=w2n a ->(w2n bo<=w2n a \/w2n log+YP<=w2n a) ->memory v a=memory q a).
destruct(ordinary_edits_regions watch input ctxt s0 k out p q e lower bs pl rows n bo arr ts log buf c dir floor key storage reg D U P Out Site Rq End Cut Bo(proj1(Names _ _ Rq))SB ltac:(lia)Arr Fl Ts Low Buf ltac:(lia)Fit Q Sq Order High ltac:(intros u v Eq W b len a R A Lo Outside;rewrite Eq;exact(W _ _ _ R A Lo Outside))ltac:(intros balance u v r R Jv Name0 Live RunE TimeE Journal Keep W b len a Reg A Lo Outside;rewrite(Keep _ _ a Reg A ltac:(destruct Outside;lia));exact(W _ _ _ Reg A Lo Outside))ltac:(intros u v r R RunE Keep W b len a Reg A Lo Outside;rewrite(Keep a Lo);exact(W _ _ _ Reg A Lo Outside)) (conj Lq(conj Cq(Saved storage ltac:(lia)Order Eb)))ltac:(intros ? ? ? ? ? ? ?;reflexivity))as((LeNd&_&_) &EditWords).
split;[exact LeNd|].
intros b len a R A Lo Outside Hi.
rewrite(EditWords _ _ a R A Lo Outside),(LookupWords _ _ a R A).
change(memory(Yj bound)a=memory p a);rewrite OutFrame;change(memory z a=memory p a).
rewrite(CheckWords _ _ a R A ltac:(lia)ltac:(lia));exact(f_equal(fun st=>memory st a)InFrame).
Qed.
End QcGc.
Module QRV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT QIm QRK QaM Qay QqP Qoy Qak QbY QaE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Example price_before_environment:first_before(Yfv "price")Ye0(Ydn false)=Some Yf4.
Proof. vm_compute;reflexivity. Qed.
Import Qau QIE QcA QpL.
Import List.
Lemma YhnN {F}(s:state 64 F)bs pl rows n bo arr ts log buf reg:YcK bs pl rows n bo arr ts log buf reg s ->YuN s bs(fun xs=>forall r,List.In r xs ->Yav reg r).
Proof.
intros((h&old&fresh&Ptr&A&Cap&Bs&Ts&B&T&Bl&Tr&ND&Gr&Bounds) &Fit&Apart)hp xs Bind Ready.
assert(Eq:xs=old).
{ apply(Yvu s hp h bs _ xs old Bind Bl Ready).
intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))). }
subst xs;intros r I;exact(Apart h old fresh Ptr Bl Tr Gr r(in_or_app _ _ _(or_introl I))).
Qed.
Definition YhnO {F}(s:state 64 F)(bs bo:word 64):=forall env,FLOOKUP(globals s)(strlit "be")=Some(ValWord env) ->let a:=(env+n2w 32)%w in w2n a+8<=w2n bo/\w2n(YD bs)+64<=w2n a/\ forall log,FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n a.
End QRV.
Module QcGd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QdB Qan Qah Qai QQ QG QN QJ QY Qae QaT Qau Qay Qas Qaa QZ Qab QU QaP.
Import panLang.
Import Qaw QT QaJ.
Import QRK QaM Qoy ProtectedGlobal Qak QEm.
Import Qkp QHm Qiz Qp9.
Import extra.
Import SiteTracker QbL.
Import QIm.
Import QcFn QcGI QcGK QcGH QcGJ QcGA QrI Qr0 QlD QawU QcG2 Qpj QQK QcFo QRK QHm QqP QG QJ QN QT QU QQ QY Qaw Qah Qai QaJ Qak QbY Qc4 QZ Qae Qab Qoy Qiz Qas QaM.
Import Parameters.
Import Qas QG QN QT QJ QQ QY Qae.
Import QHm Qak Qoy Qc4 Qai QcGM.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Theorem YhnP input ctxt s0 k first en m e lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let guard:=Ygx first bo arr pl rows n bs ws in YB QG.entry_call start lower ->YA QG.entry_call start lower -> (forall init,reached QG.entry_call start(Seq Yet YfC)init ->guard init) -> (forall u v r,reached QG.entry_call start Yaf u ->evaluate(Yaf,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->guard u ->guard v) -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdI iter ->YzS iter) ->reached QG.entry_call start Yaf en ->evaluate(Qc4.fresh_tx_call,en)=(None,m) ->caller_path Ye0 Yen e(Ydn false)m ->lower<=clock e ->mapped first ->Yob start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YD bs)+64<=w2n arr+128 ->forall decoded,Ya e(strlit "tx")decoded ->Yl e decoded 152=Word(n2w 0) ->Yl e decoded 0<>Word(n2w 4).
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code decoded Name Zero Tag.
destruct(YhnA input ctxt s0 k first en m e lower bs pl rows n bo arr ws D U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code)as(_&tx&top&FirstName&Local&_&_&Keep&_&Size&_).
unfold Ya in Name,Local;rewrite Name in Local;injection Local as<-.
assert(F0:w2n(decoded+n2w 0)%w=w2n decoded+0)by(apply Yo;pose proof(w2n_lt top);lia).
assert(F152:w2n(decoded+n2w 152)%w=w2n decoded+152)by(apply Yo;pose proof(w2n_lt top);lia).
unfold Yl in Zero,Tag;rewrite Keep in Zero,Tag by lia.
refine(YhlT start en lower decoded _ At _ Input FirstName Zero Tag).
- exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
- pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia.
Qed.
Theorem YhnQ input ctxt s0 k first en m e a lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let guard:=Ygx first bo arr pl rows n bs ws in YB QG.entry_call start lower ->YA QG.entry_call start lower -> (forall init,reached QG.entry_call start(Seq Yet YfC)init ->guard init) -> (forall u v r,reached QG.entry_call start Yaf u ->evaluate(Yaf,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->guard u ->guard v) -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdI iter ->YzS iter) ->reached QG.entry_call start Yaf en ->evaluate(Qc4.fresh_tx_call,en)=(None,m) ->caller_path Ye0 Yen e(Ydn false)m ->lower<=clock e ->mapped first ->Yob start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YD bs)+64<=w2n arr+128 ->caller_path Ymc Ykj a Yen e ->lower<=clock a -> (forall decoded,Ya e(strlit "tx")decoded ->Yl e decoded 152=Word(n2w 0)) ->exists te,Yn e te/\w2n YG<=w2n te/\Ya a(strlit "te")te/\(forall mv,Yn a mv ->w2n te+200<=w2n mv) /\Yl a te 152=Word(n2w 0).
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code Way Ta Null.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yac _ _ _ D)as B.
assert(Rm:reached QG.entry_call start(Ydn false)m)by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ Rm(cut_path_reaches _ _ _ _ _ Path))as Re.
destruct(YhnA input ctxt s0 k first en m e lower bs pl rows n bo arr ws D U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code)as((tx&key&te&Tx&_&Floor&Hp&Room&_)&decoded&top&Named&Te&Htop&_&Words&Keys&Band).
unfold Ya in Te;rewrite Tx in Te;injection Te as<-.
assert(Different:Yl e tx 0<>panSem.Word(n2w 4)).
{ exact(YhnP input ctxt s0 k first en m e lower bs pl rows n bo arr ws D U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code tx Tx(Null tx Tx)). }
assert(Gs:Ys9 Ypa start)by(change(gl_map Ypa(locals s0));rewrite(Yhn2 _ _ _ D);apply YcMP).
pose proof(proj1(YcMW Ypa guest_sizes_good QG.entry_call start Yen e(proj1 M)eq_refl Gs Re))as Ge.
exists te;split;[exact Hp|split;[lia|]].
apply(Yhmy start e a lower tx te M B U P Ge(Yhn3 input ctxt s0 k D)Re Way Ta Tx Hp Floor ltac:(lia)Different).
intros u array Ou H;destruct(Yw0 _ _ _ _ _ _ _ Way(proj1 lr_checks))as(u' &First&Rest).
pose proof(Y07 _ _ u' u _ _ First Ou)as ->.
assert(Tu:lower<=clock u)by(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Rest));lia).
destruct(Yhn1 start en e u lower tx top array M B U P Input At ltac:(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia)Named Htop Re Tx(proj1 Keys)Band Words Ou Tu H)as(_&_&naddr&Naddr&Size&_);exists naddr;auto.
Qed.
End QcGd.
Module QTn.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QdB QN QJ QaT Qau Qay Qas Qab QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QT.
Import QaM ProtectedGlobal QEm.
Import QHm Qiz.
Import extra.
Import SiteTracker QbL.
Import Qiz QqP Qxa QHm QlD QbY.
Import Qb3W QcGQ QHz QRV.
Definition YhnR {F}(start site:state 64 F)bo arr pl rows n bs c:=YPd start site bo arr pl rows n bs c(YD bs) /\YhnO site bs bo.
End QTn.
Module QcGe.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QdB Qah Qai QQ QG QJ Qae QaT Qau Qas Qab QU Qad QcX QaP.
Import panLang.
Import Qaw QT QaJ.
Import QaM Qoy ProtectedGlobal Qak QEm.
Import Qkp QHm Qiz Qp9.
Import extra.
Import SiteTracker QbL.
Import QIm QXx Qb2j QcF5 Qxa QHm Qb8 QR4 QlD Qb3I QHz QaE QcF8 QcF9 QdB QaT Qau QcX QaP.
Import QqP QG QJ QT QU QQ Qaw Qah Qai QaJ Qak QbY Qc4 Qcc Qae Qad Qab Qoy Qiz Qas QaM Qa5.
Import Parameters.
Import Qc4 Qak Qoy QHm.
Import QcFD QR4 Qas Qae QG QJ Qa5 QaJ Qai QU QT QQ Qah QIm QlD Qb3I Qad QHz Qhv Qiz Qcc.
Import words.
Import asm.
Import QT QJ QbY QQ Qai Qc7 Qak QG.
Import alignment.
Import QVe QaR QaJ QaX Q4l QHm Qoy Qc4 Qa5 QaM Qak.
Import Qad Qae QT QU QQ QG QJ Qak QbY QaX QVe QaR Qab QaJ Qai Qxa Qiz Qcc QcFZ QcFa Q2a Qpj QcFD.
Open Scope N_scope.
  Theorem guarded_invocation_site input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let inv:=Ylu bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory)in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YaO b ->lower<=clock b ->Ya b(strlit "pl")pl ->mapped first ->YbT first bo arr pl rows n bs ws ->YeiM start first bs pl rows n bo arr ->Yob start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr -> (forall init,reached QG.entry_call start(Seq Yet YfC)init ->Ygx first bo arr pl rows n bs ws init) -> (forall u v rv,reached QG.entry_call start Yaf u ->evaluate(Yaf,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->Ygx first bo arr pl rows n bs ws u ->Ygx first bo arr pl rows n bs ws v) -> (forall pre mid e a mv,reached QG.entry_call start Yaf pre ->inv pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,mid) ->caller_path Ye0 Yen e(Ydn false)mid ->lower<=clock e ->caller_path Ymc Ykj a Yen e ->caller_path Ymc Ykj a(Ydn false)mid ->lower<=clock a ->Yn a mv ->w2n mv<=w2n Yy ->warming_anchor_inputs a/\YVo e) -> (forall pre mid e,reached QG.entry_call start Yaf pre ->inv pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,mid) ->caller_path Ye0 Yen e(Ydn false)mid ->lower<=clock e ->YhkN e bs pl rows n bo arr bo/\YVo e/\Yg3d e bs/\YhkP e lower) ->forall sc,reached QG.entry_call start YcQ sc ->lower<=clock sc ->YPd start sc bo arr pl rows n bs ws bo/\ (forall log,FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n arr+128) /\ (forall msg,Ya sc(strlit "m")msg ->YbV sc msg 152/\YbV sc msg 160).
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Init Body Warm EnvS sc Site TimeS.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as B.
destruct(Yh88 start sc M Site)as(en&mid&Ren&Fresh&Path).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tsm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tme.
destruct(Yevm start first lower bo arr pl rows n bs ws en M B U P Init Body Ren ltac:(lia))as(Men&Ien&Word&Rows).
destruct(YUr start lower bo arr pl rows n bs(fun c=>c=ws)en mid M B U P Ren Fresh ltac:(lia) (ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Ien)as(Im&Tables).
destruct(ordinary_prefix_layout_links_reach input ctxt s0 k b first lower bs pl rows n bo arr ws(fun c=>c=ws)D U P Beacon TimeB Name Mf Catalog Receipt Seed(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Warm en mid sc Ren Ien(conj Word Rows)Fresh Path TimeS Im Tables)as(Lk&_&_&e&PathE&TimeE&_&_&_&_&Cat).
destruct(EnvS en mid e Ren Ien Fresh PathE TimeE)as(Prot&RS&IR&Cnt).
split;[exact(Cat bo BoLo BoArr(conj Prot(conj RS IR))Cnt ws eq_refl)|split;[|exact Lk]].
intros log Js;exact(Yhl2 en mid sc bo arr pl rows n bs(fun c=>c=ws)ws log(proj1 Men)Ien eq_refl Fresh Path Js).
Qed.
End QcGe.
Module QcGf.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QdB Qan Qah Qai QQ QG QN QJ QaT Qau Qay Qas Qab QaP.
Import panLang.
Import Qaw QT QaJ.
Import QaM Qoy ProtectedGlobal Qak QEm.
Import Qkp QHm Qiz Qp9.
Import extra.
Import SiteTracker QbL.
Import QIm.
Import Qb3I QcG9 QcGA Qr0 QlD QcG2 Qpj QQK QcFo QbS QHm QqP QG QJ QN QT QQ Qaw Qah Qai QaJ Qak QbY Qc4 Qab Qoy Qiz Qas QaM.
Import Parameters.
Import Qas QG QN QT QJ QQ.
Import Qak Qoy Qc4 Qai.
Import QqP Qxa QHm QlD Qb3I QcG9 Qpj QcFo QQK QbY QbS Qb3W QcGQ QHz QcGW QcGY QcF9 QcGd QcGM QcGL.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Theorem YhnS input ctxt s0 k(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let guard:=Ygx first bo arr pl rows n bs ws in YB QG.entry_call start lower ->YA QG.entry_call start lower -> (forall init,reached QG.entry_call start(Seq Yet YfC)init ->guard init) -> (forall u v r,reached QG.entry_call start Yaf u ->evaluate(Yaf,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->guard u ->guard v) -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdI iter ->YzS iter/\iteration_descriptor_ceiling iter) ->mapped first ->Yob start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YD bs)+64<=w2n arr+128 ->forall en m e,reached QG.entry_call start Yaf en ->evaluate(Qc4.fresh_tx_call,en)=(None,m) ->caller_path Ye0 Yen e(Ydn false)m ->lower<=clock e ->YhmD e bs pl rows n bo arr/\YVo e/\Yg3d e bs/\YhkP e lower.
Proof.
intros D start guard U P Init Body Spans Mf Output Low Sponge Bo Arr Code en m e At Fresh Path Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as B.
assert(Input:forall iter,lower<=clock iter ->reached QG.entry_call start YdI iter ->YzS iter)by(intros iter T0 R0;exact(proj1(Spans iter T0 R0))).
destruct(Yhn9 input ctxt s0 k first en m e lower bs pl rows n bo arr ws D U P Init Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code)as(Gap&RowsE&Kept&RecipientSeed&tx&ts&Name&Ne&H&Ts&Keep&_).
destruct(Ycm _ _ _ U P)as(Up&Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(Yhn7 _ _ Fresh);pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
destruct(YhnH start first(lower+1)bo arr pl rows n bs ws M B Up Spair Init Body en e tx ts(fun iter Time0 At0=>Spans iter ltac:(lia)At0)At Earlier Name H Keep)as(key&Cell&Range).
split;[exact Gap|split;[exact RecipientSeed|split;[exists tx,key;auto|]]].
intro a;exact(YhnQ input ctxt s0 k first en m e a lower bs pl rows n bo arr ws D U P Init Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code).
Qed.
End QcGf.
Module QJ0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q5y Qcc QG Qb8 Qai1 Qcg QQ Qah QJ QN QT Qac Qab QY QU Qai Qan Qay QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qk7 QaoJ.
Theorem YhnT input ctxt s0 k b sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->reached YaO b(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->exists bo arr pl rows n bs cell,FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) /\Ya b(strlit "pl")pl/\ w2n YG<=w2n cell/\w2n cell+8<=w2n bs/\YbT b bo arr pl rows n bs cell.
Proof.
intros D start At Body Cut U P;pose proof(reached_trans _ _ _ _ _ _ At Body)as Sys.
destruct(YeF7 input ctxt s0 k sys lower D Sys Cut U P)as(b' &first&bo&arr&pl&rows&n&bs&At' &FirstBody&Same&Which&J&W&Index&hp&directory&parts&keybuf&Dir&Floor&Range&Key&Views&Block&Buffer&KeyReg&Cell).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yfo start b b'(proj1 M)At At')as<-.
destruct(Ydsy input ctxt s0 k sys lower D Sys Cut U P)as(b0&top&ws&lo&hi&base0&r&Site&_&H&Layout&O).
pose proof(Yfo start b b0(proj1 M)At Site)as<-.
pose proof Layout as(_&_&Front&Early&_&Ws&_&Base&_).
destruct W as(Pl&B&Lo&PlEnd&Rlo&Rend&Row&Count).
rewrite B in Base;injection Base as<-.
pose proof O as(Before&_).
pose proof(reached_trans _ _ _ _ _ _ At FirstBody)as First.
assert(Bfirst:FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yj first))(strlit "bs")=Some(ValWord bs));rewrite Same;exact B).
destruct(Ym4 input ctxt s0 k first _ first D First(reached_root _ _))as(owner&Owner&Sk).
rewrite Bfirst in Owner;injection Owner as<-.
assert(KeyEnd:w2n(YD bs)+64<=w2n arr+128).
{ pose proof J as(h0&key&log&_&tab&_&K&_&_&_&LoLog&JEnd&OEnd&_).
rewrite Sk in K;injection K as<-;lia. }
exists bo,arr,pl,rows,n,bs,ws;split;[exact Ws|split;[exact Pl|split;[lia|split;[exact Before|]]]].
apply(Yyf first b bo arr pl rows n bs ws(path_mapped _ _ _ _ M First)(eq_sym Same)).
split.
- split;[exact Bfirst|split;[exact Lo|split;[exact PlEnd|split;[exact Rlo|split;[exact Rend|]]]]].
change(Yl(Yj first)pl 48=Word rows/\Yl(Yj first)pl 56=Word n).
rewrite Same;exact(conj Row Count).
- split;[exists(n2w 0);exact J|split;[exact Index|]].
exists hp,directory,parts,(fun _=>False),(fun _ _ _ _=>False),keybuf,(w2n arr+128).
split;[exact Dir|split;[exact Views|split;[exact Floor|split;[lia|split;[exact Key|]]]]].
exact(conj KeyEnd(conj Block(conj(Cell ws ltac:(lia)Before)(conj Buffer KeyReg)))).
Qed.
End QJ0.
Module QSO.
Import Qab QaM.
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
Import QwO QbXs Qb2i QeE Qag QoW Qre QbY QaX QG QQ QN QT QJ QaJ Qai Qac QgF QY Qaj.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdW QdG QeW QR3 Qaf QcZ.
Definition YhnU(p:prog 64):=Yevu p&&negb(Yevt p).
Fixpoint history_tail_check(p:prog 64):bool:=if YlA p then true else match p with|Dec _ _ _ q=>history_tail_check q|Seq a b=>(Ymw no_reads a||YhnU a) &&history_tail_check b|_=>false end.
Example history_tail_checked:history_tail_check YhV=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhnV {F} root(start fin:state 64 F)target p s(P:state 64 F->Prop): (forall a b,Yx a=Yx b ->P a ->P b) -> (forall a u v,YhnU a=true ->reached root start a u ->evaluate(a,u)=(None,v) ->clock fin<=clock v ->P u ->P v) ->caller_path YlA target fin p s ->history_tail_check p=true ->code s=Yi ->reached root start p s ->clock fin<=clock s/\(P s ->P fin).
Proof.
intros Same Effect Way;induction Way;intros Check Code Root.
- split;auto using N.le_refl.
- cbn[history_tail_check]in Check;rewrite H in Check.
destruct(IHWay Check Code(reached_child _ _ _ _ _ _ Root(dec_run _ _ _ _ _ _ H0 H1)))as(Time&Keep).
split;[exact Time|intro Init;apply Keep;exact(Same s(set_var k v s)eq_refl Init)].
- cbn[history_tail_check]in Check;rewrite H in Check;apply andb_true_iff in Check as(Left&Tail).
destruct(IHWay Tail(eq_trans(evaluate_code_invariant _ _ _ _ H0)Code) (reached_child _ _ _ _ _ _ Root(seq_right_run _ _ _ _ H0)))as(Time&Keep).
split;[eapply N.le_trans;[exact Time|exact(evaluate_clock _ _ _ _ H0)]|intro Init;apply Keep].
apply orb_true_iff in Left as[Read|Allowed].
+eapply Same;[symmetry;exact(Ygp _(@YhH F)_ Read _ _ _ Code H0)|exact Init].
+eapply Effect;[exact Allowed|eapply reached_child;[exact Root|apply seq_left_run]|exact H0|exact Time|exact Init].
- cbn[history_tail_check]in Check;rewrite H in Check;discriminate Check.
Qed.
Local Lemma open_declaration {F} mark target(u s:state 64 F)k sh e q:mark(Dec k sh e q)=false ->caller_path mark target u(Dec k sh e q)s ->exists v,eval s e=Some v/\sh=shape_of v/\caller_path mark target u q(set_var k v s).
Proof. intros No Path;inversion Path;subst;try congruence;eauto. Qed.
Theorem YhnW input ctxt s0 k initial lower bo off:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start(Seq Yet YfC)initial ->lower<=clock initial ->off+8<=88 ->exists b bret h hret,reached QG.entry_call start Ylt b/\ follows_route Yevq Ylt b(Seq Yet YfC)initial/\ evaluate(YjV,b)=(None,bret) /\reached Ylt b Yju h/\ Yj h=Yj bret/\clock h<=clock bret/\evaluate(YgI,h)=(None,hret) /\clock initial<=clock hret/\ (FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo) ->memory initial(bo+n2w off)%w=memory hret(bo+n2w off)%w).
Proof.
intros D start M B U P Site Time Small.
destruct(YLq start initial M Site)as(b&At&Path);pose proof(proj1(path_mapped _ _ _ _ M At))as C.
pose proof(YtA _ _ _ _ _ b initial systems_loop_route(proj1 system_effects_checked)C Path)as Way.
change(caller_path YlA(Seq Yet YfC)initial(Seq YjV Yon)b)in Way.
destruct(YwL YlA _ initial b YjV Yon eq_refl Way)as(bret&Beacon&Next).
pose proof(proj1 history_prefix_shape)as Shape;rewrite Shape in Next.
destruct(open_declaration YlA _ initial bret(strlit "lasth")One Ycts(Seq YCp Yju)eq_refl Next)as(val&Arg&Valid&More).
destruct(YwL YlA _ initial _ YCp Yju eq_refl More)as(h&Hash&History).
change(caller_path YlA(Seq Yet YfC)initial(Seq YgI YhV)h)in History.
destruct(YwL YlA _ initial h YgI YhV eq_refl History)as(hret&Run&Tail).
assert(Rb:reached Ylt b Yon bret)by(eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Beacon)]).
assert(Rh:reached Ylt b Yju h).
{ rewrite Shape in Rb;eapply reached_child;[eapply reached_child;[exact Rb|apply dec_run;eassumption]|apply seq_right_run;exact Hash]. }
assert(Rt:reached Ylt b YhV hret)by(eapply reached_child;[exact Rh|apply seq_right_run;exact Run]).
assert(Cut:clock initial<=clock hret)by(exact(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))).
exists b,bret,h,hret;split;[exact At|split;[exact Path|split;[exact Beacon|split;[exact Rh|split;[|split;[|split;[exact Run|split;[exact Cut|]]]]]]]].
- exact(YCa(fun x:state 64 HostMemory.HostMemory=>x)no_reads ltac:(intros f Bad;discriminate Bad)_(proj2(proj2 history_prefix_shape)) (set_var(strlit "lasth")val bret)h None(eq_trans(evaluate_code_invariant _ _ _ _ Beacon)C)Hash).
- exact(evaluate_clock _ _ _ _ Hash).
- intros Bo;set(addr:=(bo+n2w off)%w).
assert(Same:forall(s t:state 64 HostMemory.HostMemory),Yx s=Yx t ->memory s addr=memory hret addr ->memory t addr=memory hret addr).
{ intros s t E Old;rewrite<-(f_equal fst E:memory s=memory t);exact Old. }
refine(proj2(YhnV _ b initial _ _ _(fun s=>memory s addr=memory hret addr)Same _ Tail history_tail_checked(YJ _ _ C _ _ Rt)Rt)eq_refl).
intros p s t Mark R Step ClockBound Old;rewrite<-Old;apply andb_true_iff in Mark as[Class No];apply negb_true_iff in No.
assert(Name:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo))by(rewrite(proj2(Yai _ _(proj1 block_output_name_checked)_ _ _ _ C(eq_refl:keeps_key(strlit "bo")Yn6 Ylt=true)R));exact Bo).
pose proof(reached_trans _ _ _ _ _ _ At R)as Visit;pose proof(evaluate_clock _ _ _ _ Step)as T.
destruct(Yevv p Class)as[->|[->|Bad]];[| |congruence].
+eapply Yel2;[exact M|exact B|exact U|exact P|exact Visit|lia|exact Name|exact Small|exact Step].
+exact(YgP2 input ctxt s0 k s t lower bo off D M B U P Visit ltac:(lia)Name Small Step).
Qed.
End QSO.
Module QcGg.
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
Import Qaw QaH Qa4 FrameIterationWork.
Import QaR Qbq QjT Qbm Qaj Qdu.
Import Qnw Qaa QaU QaG SiteTracker QbM QY Qw4.
Import QwY QU1 QQa Qag Qck QhQ Qak QZ QT Qao Qai Qnr Qaf QJ Qab QN QG Qdg QiS Qje QQ Qah Qac Qaq QmG Qjz.
Import Base.
Import SourceSemantics.
Import QT Qah QaE QQ QbM Qac Qai Qaf Qaq QJ QY QN QG Qay Qak QZ Qao Qbm QaG Qjz QcF Qaj.
Import Parameters.
Import extra.
Import Q1K QZT QcF QxB QF5 Qa6 Qaw.
Import QbE5 QbB1 QbAy QAT QpC QbB0 Qai Qab QbM.
Import QiS SiteTracker.
Import Qje Qaa Qjz QaG QQ Qdu Qaj QG QJ Qaf QN QT Qaq QY QaU QU1 Qao Qag Qck QZ Q9d Qm3 QbQg QQa.
Import list.
Import QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qje.
Import QfG.
Import QbM.
Import QT QN QaP Qao QaG QaH FrameIterationWork QJ Qab.
Import QaC Qbs QQ Qag ProtectedGlobal Qae Qad QY.
Import QZ Qaa Qak Qaq QaU Qac Qaj Qck Qbm Qa6 QDC Qub Qwi Qa3 Qbz QPj Qgz QjT Qbq QG Qaf Qaw QaR Qah Qkt Qa4 Qex QAU Q5O Qai.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QjT QgV QmJ.
Import Q1K QfG QZT QcF QG QQ QT QN QJ Qaa Qaw Qah QZ QY Qab QF5 QxB Qaq Qai Qdg Qaf Qag Qck.
Import QaG Qaj Q8V FrameIterationWork Qex Qgz QaH Qao.
Import Relations.
Import Qbq Qai Qa4 FrameIterationWork QaG Qaa Qex Qa3 QY Qac QZ QaR QaH.
Import panSem.
Import Qbz Qao Qaa QZ Qa3 Qab.
Import lemmas.
Import QT QN QQ QdL.
Import asm.
Import Qqo Qa6 Qmk.
Import QZ Qaa Qj4 QfR.
Import alignment.
Import QsL Qck QE6 Qtb Qcu.
Import QP8 QaG.
Import FrameIterationWork.
Import QzF Qos.
Import Qai QT QN QQ QZ Qc2 Qao Qa3 Qoa Qa6 Qbm Qak Qaf Qac QY Qah Qaa QG QJ Qae.
Import Qag ProtectedGlobal Qau Qa8.
Import Qab Qaj QLu QaM QIL Qaq QCI.
Import Qbq.
Import finite_map alist.
Import QN QT QJ Qaf QPa QG QPO Qoz Qaq Qtb QbL QZ Qao Qak QBF Qaj QQ Qcu QsL Qkt QU5 QE6.
Import QY Qa4 FrameIterationWork.
Import Qac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmJ QG QuK Qi2 QbY Qe4 QSV Qak.
Import Qa4 FrameIterationWork QvO Qzk QZ QaR QfR.
Import Qa3 Qgz.
Import Qaq Qaf Qdg ProtectedGlobal.
Import QY QkC QiP Qad QN QQ QT QJ.
Import alist.
Import panProps.
Import Qgb QvB.
Import QBV Qtb QzD Qa4 QBy QBW QCD.
Import Qmk.
Import MessageFields.
Import QG5.
Import QIS QJk Qdg QuX QbZ.
Import Qem QRI Qwf.
Import QU2 Qgz Qbz QAt.
Import BBJump.
Import BBSwap.
Import BBPc.
Import Qgk QV5.
Import BBCopy.
Import Qdu QpM QRU Qzt Qb5d Q9P Q9F Qb5e Qb5f QCJ.
Import Qcu QjJ QcB QaQ Q2I QcF Qub.
Import QQ2.
Import QPP QTK QFg QsL QzF Qko QkC QT QN QaP Qao.
Import Qaa QZ QaG Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs QQ Qag ProtectedGlobal Qae Qad QY.
Import QaU Qak Qaq Qac Qaf.
Import Qaj Quw PlacedSites.
Import Qxh Qa6 Qc2 Qbm RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QKY Qhx QGD Qah Qa7 Qeg QcY Qai Qgv Qoz QhQ QIy QK9 Qjb QKL QbL QsC Qck QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import Qaw QKy QLG Qfw QbG QcP Qas Qay Qf7 QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY QcJ Qhi QaE Qa8 QlU QLx QqP QKW.
Import words alignment.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qa7 Qks Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Import Qkm.
Import Qv8 QDD QL7 QaE QCO.
Import Qw5 Qmx FirstDirectRows Qas Qg7.
Import QaC QbU QcP QbG QaQ Qez Qa7 QDM.
Import Qit QSM QaT QjN QRz QRU Qbs.
Import QbZ QuX.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow QrD QwC Qo7 QpC CoreSites3 Qr0 Qko.
Import QIB LinDom LinRel.
Import QEw QbQz.
Import QRn.
Import Qeg.
Import Q7S QbRZ.
Import QadW.
Import Qo3 QaMd QCF QAx.
Import Qdu QcF Qaqm Qw4.
Import QPP SiteTracker QFg QeL QsL QzF.
Import Qau QkC Qh8 QTK Qai QY Qbq Qoz QaX QaG Qgv QG5.
Import Q4L.
Import Qzk.
Import FrameIterationWork Qex.
Import QvO Qc2.
Import ProtectedGlobal.
Import Qaj QaH Qaf QG Qah Qag Qck Qaq QaU QD7 QaP.
Import QDC Qwi Qa4 Qgz Qub Q8v QbL Qak Qcu Qbm Qa3 Qkt Qbz Qaw QdL Qmk.
Import QaR QfR Qqm QJ.
Import Qae Qad Qbb Qao QZ Qa6 Qaa QN QT QnJ QQ Qab Q2f Qac QPr.
Import SourceAllocation.
Import QU2.
Import Qhz QlD Qi7 Qo3.
Import Qlh.
Import QeL QZO.
Import Qmk Qj4.
Import QaP Qa6.
Import QBF MessageFields.
Import QwY Qje QiS Qjz QaG.
Import QD7 Q2f Qkj QRI Qwi.
Import QAt Qbz QmG QQa.
Import Qub Qbq QbM.
Import Qos Qfs Qgz Qa4 Q9c QaQ Q0J Qgk Ql8 QV5.
Import SiteTracker.
Import QaU Qkt.
Import FrameIterationWork.
Import Qa9F Qa3 Qc2 Qbm Qao QE6 Qck Qa3D.
Import QbF2 QbZ QSV.
Import Qh7 Qhx QbL Qbb Qg7.
Import Qas QaC.
Import QlU QcY Qks Qjb QbG Qai.
Import QN QT QJ Qaf QaM Qc7 ProtectedGlobal.
Import Qa7 QQ QY QaX Qae Qad Qaq Qah QaT QG Qaw QZ Qaa Qac Qak Qaj Qhf Qag QbY QcJ Qab Qay Qau Qfw Qhi QaE Qa8 QcP QbU Qbs.
Import Ast HostMemory.
Import QIL QbU Qadp.
Import QcP QbG Qg7.
Import QlU.
Import Qay.
Import QaC QnJ Qau Qa8.
Import QaP Qh5 Qeg QmM Qai Qhl Qgv Qj7 Qh7 QaT Qa7 QaYE Qks QcY Qjb.
Import QG QaM Qab QbM.
Import Qdg QaH Qaj Qaq Qae Qak Qc7 QkC QU2 QaQ Qbs Qad QlD QeL Ql8 QY Qo3.
Import Qag QAt.
Import Qaw Qah QPj.
Import ProtectedGlobal.
Import FrameIterationWork Qex.
Import Qdu Qkj Qfs Qwi QN QT Qaa QZ Qao QQ Qa6 QaG Qgz Qub Qbb Qa3 Qard QJ Qaf Qac Qbm Qc2.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import QgV QmJ.
Import Q0J.
Import QbCU QbCY QbCX Qgk QbCP QbCe Qo7 QbCk Qard Qem QeL QbDO Qo3.
Import QvW QbDS QV5.
Import QnJ Qmk.
Import Qit.
Import QD7 QsL.
Import Qh5.
Import QXJ.
Import QadP Qwi Qgz QbC8.
Import QbD2 Qfs Qkj Qbz.
Import QiS Qje Qaqq.
Import Qjz QAt QjT Q7r.
Import Qhf QcJ Qfw Qhi.
Import Qoa QLu.
Import Qos.
Import QSK Qub.
Import Qgv QiP.
Import QzD QaCq Qhz.
Import QacV QIL.
Import ReachReturning Q0h.
Import QLT.
Import Qgn Qzk.
Import ReachKey.
Import QkC QDK QaMl.
Import QzF.
Import QbS5 QCI.
Import QbS6 Qbq QaR.
Import QbC5 QbC4 Qcu.
Import Q9c QbCH.
Import BBCall QbC7.
Import QbY.
Import QbZ.
Import QavS Qt8 Qazj Qazk.
Import Qjb.
Import QcY QlU.
Import Qh7.
Import Qg7.
Import Qoz QTO Qhl Qeg Qj7.
Import FrameIterationWork.
Import QTP Qgb.
Import Qrl Qex QvO Qa4.
Import Q6O.
Import Q5N.
Import QLe QNp.
Import Qa7.
Import QhQ Qb0z QcCk.
Import QbQX Qkf.
Import Qacu.
Import QaMt QZT QBa.
Import QyC Qck QO1 QQA Qbm Qaw QcB QbKQ Qj5 QfG Qbs Qdg QaH Qfv Qah Qai Qf7 Qay QSN QWM.
Import Qdu QcF.
Import QcP QbG QaT.
Import QVa QfQ Qlh QxB Q2v QUN QbOc QbM Qazp.
Import QaX Qa3 Qa6 QIy Qaq.
Import Qhx ProtectedGlobal.
Import QbL Qc2 QDi QaG QF5 QbLV.
Import QpM SiteTracker.
Import QcCu Qbb Qas QbKu QTe QHr QaU Q6M Qaj Qi7 Qv8 QaE Qao QBs Qb12 Qb15 Qb14 Qb1J Q8c Qaa Qc7 QaM Qak Qiz QlD Q5B Qawe QaQ QaC QbU.
Import Qfr Qb48 Qg8 QdB Qag Qaf Qac Q8b Qb4h Qau Qa8 Qae QJ QZ Qad QY Qab QQ QG QN QT QaP Qb4i.
Import Qb4j Qln Qr7.
Import pan_commonProps.
Import Qay QcJ Qas QcP Qfw QaE Qit Qln.
Import QbG.
Import QbKu QUN Q0d QUi.
Import QbOc Qazp QbN4.
Import Qr7 Qfr Qj5 QfQ QcF Qb0j Qb3e Qkf QbU QaM.
Import ProtectedGlobal.
Import Qbb Qrl QaP Qhl.
Import Qarr.
Import QatS QdB QBR Qg8 QaC QaQ Q5B QvW QWO.
Import QaT.
Import QTe Q2v QxB QnJ Q8c Qaw QHr QlD Qau Qa8 QbJ9 Qab QF5 Qag Qck QaX QIJ Qb1c Qo7 Qb1f Qb1Y Qeg.
Import QN QT QJ Qaf Qaq QY Qad Qac SiteTracker Qak Qae Qaa QZ.
Import QFg Qi7 QeL QEw QQ Qkm Qao QHP Qc7 QG Qah Qdu QpM Qaj QaU QbJn QDT.
Import QbK5 QbJu QbJw QbEY QbEq Qi7 Q6M Qb7Q.
Import Qa7 Q2v QTe QHr QxB QBJ QaE Qez Qaw Qay Qc7 Qas.
Import QrD QeL SiteTracker.
Import QUN QpM QbJd Q0d QUi QaC QaT QcP QbG QbU QWO Qau Qa8 QlD Q8c QaM QfR QaMl QQ Qdu QaQ Qj5 QfQ Qr7 Qfr Qg8 Qaa Qac Qah QWM Qab Qb0j Qak Qhx QaU QJ Qaf Qaq Qag Qck QaP QN Qaj QT.
Import ProtectedGlobal.
Import Qao QZ QG QkC QcF QY Qad Qae QbN4.
Import HostMemory.
Import QbCq Qa4 Qgn QfR Qrl.
Import QeL.
Import Qi7.
Import Ql8 Qo3.
Import Qj5 QfQ Qg8 QUi QHr QTe QlD QaQ Qkf Qao.
Import QdB QbG QaT QcP Qau Qay Qas Qab Qa8 QqP Q5r Qb2s.
Import QWO QQw Q5B QcDA Qbb.
Import QGD ProtectedGlobal.
Import Q6M.
Import Q2v SiteTracker QxB.
Import Qagi.
Import Qks QlU QbN4.
Import Qaa.
Import QbKM Qdg QkC QiP QfG.
Import Qdu Qaj QaCn QhQ QbL QZ Qc7 QaH Qa7 Qjb QT Qac Qhf QaM Qag QaMl Qaw Qah QaP QQ QWM QcY Qai Qaqw Qaf Qgv Qaq QJ QY QN Qae QaU QG Qak Qad QbKO.
Import Qao Q7L QaC QbU Qas QaT Qaa.
Import Qhx.
Import Qdu Qab QaU QQ QG Qaf Qac Qbs Qae QcB QaQ QN QT ProtectedGlobal QcF.
Import Qad QsC QDK QDT QJ QY Qaq Qag QZ Qak Qi7 Qaj QlD.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import QbIU Qak.
Import Qhx Q6M Qaj QaU QcDL QxB.
Import SiteTracker.
Import Qr7 Qfr Qg8 QbJd.
Import ProtectedGlobal.
Import Qrl Qbb QaP Qau Qa8 QlD QG QT QN QJ Qaf QY QQ Qao Qbs Qab QZ Qac Qad Qae Qaa.
Import Parameters.
Import Qgv QcB QFk Qb4E QHR Qww Qbs Qb4i Qfr QaQ QaC Qas QbU Qac Qg8 QbKU QcDL QQ Qaf QT QN QZ QJ QG QY Qab QaM QaX QaE Qaa Qo3 Qrl Qae.
Import Qit QbL Qdv Qkf.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw Qag CoreSites2 QaU Qad SiteTracker Qi7 Qak Qaj QuY Qj4 Qc2 Qbm Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import Qdu.
Import list rich_list.
Import Qko QbL QDK.
Import QaU Q6M Qaq QxB QG Qaw Qe9 QiP Qai Qc7 QT Qaa QaM QQ Qac Qab Qaf QJ QY Qae Qak Qad QN Qbs.
Import QbJd QcDI.
Import FunctionalExtensionality PropExtensionality.
Import QcDI.
Import Qdg Qj5 Qai QBa Qfv QaH QbL Qao QbQX QfG QlU Qbb Qac QcJ Qhi Q7r QbG QcP QaC QTe.
Import Qaq Qaw Qah Qay QT Qag Qa7 QaE QQ Qaf QJ QY QN QG Qak Qad Qdv QcB QbU QaP QBJ Qf7 Qez QbN4.
Import QaT Qau Qbs Qae Qaa QZ Qab Qww.
Import QcEe QcDl Q7O QcDb QcEf QcEg.
Open Scope N_scope.
  Theorem YhnX input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->Yhk6(strlit "set_delegation")start(lower+1).
Proof.
intros D start U P p s child msg bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Rp Prep Ts Act Fr K Lp Sc Recip en V E site args Here.
intros s1 body ls rt r t1 At P1 Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(AtP:reached QG.entry_call start preparation p)by exact(reached_trans _ _ _ _ _ _ Rp(Yea1 p)).
pose proof(path_mapped _ _ _ _ M AtP)as Mp.
pose proof(reached_trans _ _ _ _ _ _ AtP V)as Ren.
pose proof(path_mapped _ _ _ _ M Ren)as Men.
pose proof(path_mapped _ _ _ _ Men At)as Ms1.
assert(Fn:FLOOKUP Yi(strlit "set_delegation")=Some([],(YcA,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&Args&Look&Tick).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms1)Fn Look)as Shape;subst body.
assert(Rcall:reached Ya1 en YcA(set_locals ls(dec_clock s1))).
{ eapply reached_child;[exact At|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];eauto using called_run,bound_run. }
set(call:=set_locals ls(dec_clock s1))in*.
assert(Same:Yx call=Yx p)by exact(eq_trans(Yfzd en call(proj1 Men)Rcall)E).
pose proof(path_mapped _ _ _ _ Men Rcall)as Mc.
assert(DomC:memaddrs call=memaddrs p)by(rewrite(proj2 Mc),(proj2 Mp);reflexivity).
assert(BeC:be call=be p)by(rewrite(YHw _ _ _ _(reached_trans _ _ _ _ _ _ Ren Rcall)),(YHw _ _ _ _ AtP);reflexivity).
destruct Sc as(bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&stop&fence&first&owns&S&Ix&B88&Pk&Cover&Opk&BsA&ArrF&Jp&StP&RdP&JbP).
assert(Own:owns fence(w2n first-w2n fence))by exact(Cover fence(w2n first-w2n fence)(or_intror(conj eq_refl eq_refl))).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
pose proof(Yzg p call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns Mp(f_equal fst Same)(f_equal snd Same)DomC BeC Own(conj S Ix))as ScanC.
assert(ActC:FLOOKUP(globals call)(strlit "ev")=Some(ValWord child))by(rewrite(f_equal snd Same:globals call=globals p);exact Act).
assert(Rd:eval call Y9w=Some(ValWord msg)).
{ apply(Ye4 call child 112 msg ActC(Ycn call child 112 Mc Fr ltac:(lia)eq_refl)).
unfold Yl;rewrite(f_equal fst Same:memory call=memory p);exact K. }
pose proof(evaluate_clock _ _ _ _ Prep)as Tps.
assert(RecC:YsN call msg bs).
{ destruct(Recip bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)fence first owns S)as(ptr&L&Hh&A&B).
exists ptr;unfold Yl in*;rewrite(f_equal fst Same:memory call=memory p);auto. }
assert(Kind:exists raised ret,r=YdN raised ret).
{ destruct r as[[| | | |v|tag v|event]|];try contradiction;[exists false,v;reflexivity|cbn[Yah]in Flow;subst tag;exists true,v;reflexivity]. }
destruct Kind as(raised&ret& ->).
destruct(YfjI call t1 raised ret bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns Mc ScanC Own Rd RecC Run)as(written&second&stop2&head&last&te&ben&auths&count&r2&CutBody).
pose proof CutBody as(H&Base&Order&St&New&Sg&Fg&Site&Ev&Good&Clock&End&_&_&_&_&Wh&Sh&_).
assert(Pcall:Yvb call bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child).
{ apply(Yfp0 s1 call _ _ _ _ _ _ _ _ _ _ _ _ _ Fr eq_refl eq_refl eq_refl(fun a _ _=>eq_refl)P1). }
pose proof St as(hh&aa&Hh&Alh&Limh&_).
pose proof(YhhK call head bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child written hh Pcall Fg H Hh Alh Limh Fr)as Phead.
assert(T1:clock s<=clock t1)by exact(Ya8 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ V Rcall)Prep Run).
assert(Rhead:reached QG.entry_call start YgP head)by exact(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Ren Rcall)Site).
destruct(Yfon call head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first written stop2 owns Mc(proj1 ScanC)(proj2 ScanC)B88 H Fg(proj1 New)(proj1(proj2 New))(proj2(proj1(proj2(proj2 New)))))as(Directory&_&Lookup&IndexCover).
pose proof(Yfos written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns head stop2 Base(Yfgc head written second stop2 Base Order St New)(proj1 New)Directory Lookup IndexCover)as InitialLayout.
set(watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w).
assert(Outside:forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a).
{ pose proof(proj1 Pcall)as(hpR&_&_&_&HR&_&_&_&_&_&MsgR&TopR&_).
assert(Ew:hpR=written)by(pose proof H as Hc;unfold Yn in HR,Hc;rewrite HR in Hc;injection Hc as ->;reflexivity);subst hpR.
pose proof(proj1 Fr)as Lw;change(w2n Yy<=w2n child)in Lw;pose proof(proj1(proj2 Fr))as Up;change(w2n child+280<=2965299200)in Up.
intros a[->|[->|[->|[->| ->]]]].
1-3:right;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
all:left;rewrite Yo by(pose proof(w2n_lt written);lia);lia. }
destruct(Yfui input ctxt s0 k call D(reached_trans _ _ _ _ _ _ Ren Rcall))as(st&bsF&wsF&Vst&FromSt&Room&Sp&Keys).
assert(Pre:owns(n2w 88)(w2n bs+80-88))by exact(Cover _ _(YkW bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)).
assert(BsW:w2n bs<=w2n written).
{ pose proof(proj1(proj1 ScanC))as(hw&_&_&_&Hw&_&_&W1&W2&W3&W4&W5&_).
pose proof(YmI _ hw written Hw H)as Ew;subst hw;lia. }
assert(Jcall:FLOOKUP(globals call)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal snd Same:globals call=globals p);exact Jp).
assert(Scall:storage_before call tx fence).
{ apply(YEq p call tx fence StP DomC);[rewrite(f_equal snd Same:globals call=globals p);reflexivity|intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst Same))]. }
pose proof JbP as LogArr.
pose proof(proj1(proj1 ScanC))as(hc9&os9&fs9&wr9&Hc9&Alc9&Limc9&BsTx9&TxF9&FM9&MF9&FH9&Gbs9&Gts9&_&_&_&_&_&Bounds9).
destruct(YA3 input ctxt s0 k st YcA call bs tx D Vst FromSt Gbs9 Gts9 BsTx9)as(log0&KL9&LT9&Jst9).
assert(KeepJ:forall key p0 u0,Y7O key ->reached YeH st p0 u0 ->FLOOKUP(globals u0)key=FLOOKUP(globals st)key).
{ intros key0 p0 u0[Stable All]R0;exact(proj2(Yai _ _ All _ _ _ _(YJ _ _(proj1 M)_ _ Vst)Stable R0)). }
destruct journal_globals_fixed as(JournalK&CapacityK).
pose proof(KeepJ _ _ _ JournalK FromSt)as Kc9;rewrite Jcall,Jst9 in Kc9;injection Kc9 as E09;subst log0.
assert(BsH9:w2n bs<=w2n Yy)by lia.
pose proof(YlH bs BsH9)as KLo.
destruct(Yzz start st M(Yac _ _ _ D)Vst)as(buf09&actual9&stop09& (Gj9&_&Cap9&_) &_).
assert(JNames:forall hs,lreach YgP head Yi7 hs ->forall p0 u,reached Yi7 hs p0 u ->YbF u log).
{ intros hs LexH p0 u R0.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ FromSt Site)(Yaa _ _ _ _ LexH))R0)as Full.
unfold YbF;rewrite(KeepJ _ _ _ JournalK Full),(KeepJ _ _ _ CapacityK Full);repeat split;auto. }
pose proof(YmI _ hc9 written Hc9 H)as Ehc9;subst hc9.
assert(OwnKb:owns(YD bs)64).
{ apply Cover;unfold YS,Yaj,YdF,YbC,journal_output_regions,YL7,YcuI;left;left;right;right;right;left;left;left;split;reflexivity. }
assert(OwnLog:owns log YP).
{ apply Cover;unfold YS,Yaj,YdF,YbC,journal_output_regions,YL7,YcuI;left;left;right;right;right;left;right;split;reflexivity. }
destruct(Bounds9 _ _ OwnKb)as(_&_&KW).
destruct(Bounds9 _ _ OwnLog)as(_&_&JWl).
assert(KHi:w2n(YD bs)+64<=w2n tx)by lia.
assert(KeyArr:w2n(YD bs)+64<=w2n arr+128)by lia.
assert(JLo:w2n bs+80<=w2n log)by lia.
pose proof LT9 as JHi;pose proof LogArr as JArr.
assert(Lay:opened_child_layout p child).
{ destruct(Yg3a start p(proj1 M)AtP)as(o0&ls0&rt0&child0&t0&m0&Ro&Enter0&Run0&Ep&_).
pose proof(evaluate_clock _ _ _ _ Prep)as Cp;change(clock s<=clock p)in Cp.
rewrite Ep in Cp;change(clock s<=clock t0)in Cp.
destruct(Y15 input ctxt s0 k o0 ls0 rt0 t0 child0 lower D U P Ro Enter0 Run0 ltac:(lia))as(_&Lay0).
pose proof Lay0 as(_&Ev0&_).
pose proof Act as Act0;unfold YF in Act0;rewrite Ep in Act0;change(FLOOKUP(globals t0)(strlit "ev")=Some(ValWord child))in Act0.
rewrite Ev0 in Act0;injection Act0 as E0;subst child0;rewrite Ep;exact Lay0. }
destruct(YcvU input ctxt s0 k st D Vst)as(bs0&nib&Gb&Gn&RoomN).
pose proof(path_mapped _ _ _ _ M Vst)as Mst.
assert(Bs0:bs0=bsF).
{ pose proof(proj1(Keys YeH st ltac:(constructor)))as Kb;rewrite Gb in Kb;injection Kb as E0;exact E0. }
subst bs0.
assert(Stable:keeps_key YaG Ytq YeH=true)by(vm_compute;reflexivity).
assert(NibK:forall p0 u,reached YeH st p0 u ->FLOOKUP(globals u)YaG=Some(ValWord nib)).
{ intros p0 u R0;rewrite(proj2(Yai _ _(proj1 nibble_key_checked)_ _ _ _(proj1 Mst)Stable R0));exact Gn. }
assert(BsH:w2n bsF<=w2n Yy).
{ pose proof(proj1(Keys _ _(reached_trans _ _ _ _ _ _ FromSt Site)))as Kh.
pose proof(proj1(proj1 Sg))as(hq&os0&fs0&ws0&Hq&Alq&Limq&BsTx&TxF&FM&MF&FH&Gbs&_).
rewrite Gbs in Kh;injection Kh as Eb;rewrite<-Eb;lia. }
pose proof(path_mapped _ _ _ _ M Rhead)as Mh.
set(J:=fun u:state 64 HostMemory.HostMemory=>(YlO written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u(fun _ _=>False) /\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbI u msg) /\ YiY u written second/\forall a,watch a ->memory u a=memory head a) /\ Yvb u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc7 u tx).
assert(SameJ:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->J x ->J y).
{ intros x y Mx Eq Dm Bm Jx.
assert(Eo:(fun(b:word 64)(len:N)=>owns b len \/False)=owns).
{ apply functional_extensionality_dep;intro b;apply functional_extensionality_dep;intro len;apply propositional_extensionality;tauto. }
assert(Rx:Y7 x bs tx msg fence first(fun b len=>owns b len \/(fun(_:word 64)(_:N)=>False)b len)).
{ cbv beta;rewrite Eo;exact(proj1(proj1(proj1(proj2(proj1 Jx))))). }
exact(proj1(@YhiW _(fun _ _=>False)head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns(fun _ _=>False)bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mx Pre ltac:(lia)Eq Dm Bm(conj Jx Rx))). }
assert(ActAll:forall q u,reached YgP head q u ->YF u child).
{ intros q u Rq;pose proof(proj2(Yai _ _(proj1 active_writer_table)_ call _ _(proj1 Mc)delegation_keeps_active(reached_trans _ _ _ _ _ _ Site Rq)))as G0.
unfold YF;rewrite G0;exact ActC. }
assert(Shead:storage_before head tx fence).
{ apply(YEq call head tx fence Scall(proj1(proj2 Fg))).
- pose proof(proj1(proj1 Sg))as(hH&_&_&_&_&_&_&_&_&_&_&_&_&GtsH&_);rewrite GtsH,Gts9;reflexivity.
- intros cS LoS HiS;apply(proj2(proj2(proj2(proj2 Fg))));left;lia. }
assert(Rcall2:Yc7 call tx)by exact(Yhjy p call tx RdP(f_equal fst Same)(f_equal snd Same)DomC BeC).
assert(Rhead2:Yc7 head tx).
{ pose proof Fg as(_&DomH&BeH& (hp0&top0&Hp0&Ht0&Le0) &KeepH).
pose proof(YmI _ hp0 written Hp0 H)as E0;subst hp0.
apply(YGw call head tx written top0 Rcall2 H Ht0 Le0 DomH BeH ltac:(lia)).
intros a Ha;apply KeepH;left;exact Ha. }
assert(Jhead:J head).
{ exact(conj(conj InitialLayout(conj Sg(conj(Yfgc head written second stop2 Base Order St New)(fun _ _=>eq_refl))))(conj Phead(conj Shead Rhead2))). }
pose proof St as(hh0&aa0&Hh0&Alh0&Limh0&_).
assert(SubA:forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len).
{ intros b len[A|(-> & ->)];[exact(Cover b len A)|exact Opk]. }
assert(Jlast:J last).
{ refine(Yhht head last r2 J(lower+1)Mh Ev Good ltac:(lia)SameJ _ Jhead).
intros s2 o2 t2 Lex2 Run2 Flow2 Cut2 Js2.
exact(Yhjx input ctxt s0 k head en p call child written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF wsF nib log hh0(lower+1)D Rhead Vst(reached_trans _ _ _ _ _ _ FromSt Site)Ren E Lay(reached_trans _ _ _ _ _ _ Rcall Site)(proj1 Mc)Site U P Room RoomN Sp BsH(fun p0 u0 R0=>conj(proj1(Keys p0 u0 R0))(conj(proj2(Keys p0 u0 R0))(NibK p0 u0 R0)))ActAll SubA Fr BsO TxO Own Pre BsA ArrF BsW ltac:(lia)OwnKb KLo KHi KeyArr KW OwnLog JLo JHi JArr JWl JNames Wh Sh ltac:(intros Ews;rewrite Ews in Order;lia)ltac:(lia)Hh0 ltac:(lia)Outside s2 o2 t2 Lex2 Run2 Flow2 Cut2 Js2). }
destruct Jlast as(_&Plast&_).
exact(Yfp0 last t1 _ _ _ _ _ _ _ _ _ _ _ _ _ Fr(f_equal(@globals _ _)End)(f_equal(@memaddrs _ _)End)(f_equal(@be _ _)End) (fun a _ _=>f_equal(fun m=>m a)(f_equal(@memory _ _)End))Plast).
Qed.
End QcGg.
Module QcGh.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QdB Qan Qai QQ QG QN QJ Qae QaT Qau Qay Qas Qab QU Qad QcX QaP.
Import panLang.
Import QT.
Import QaM Qoy ProtectedGlobal Qak QEm.
Import QHm Qiz Qp9.
Import extra.
Import SiteTracker QbL.
Import QIm QXx Qb2j QcF5 Qxa QHm Qb8 QR4 QlD Qb3I QHz QaE QcF9 QdB Qan QaT Qau Qay QcX QaP.
Import QqP QG QJ QN QT QU QQ Qai Qak QbY Qc4 Qcc Qae Qad Qab Qoy Qiz Qas QaM Qa5.
Import Parameters.
Import Qc4 Qak Qoy QHm.
Import QR4 Qas Qan Qae QG QJ Qa5 Qai QU QN QT QQ QIm QlD Qb3I Qad QHz Qhv Qiz Qcc.
Import words.
Import asm.
Import QT QN QJ QbY QQ Qai Qc7 Qak QG.
Import alignment.
Import QVe QaR QaX Q4l QHm Qoy Qc4 Qa5 QaM Qak.
Import Qad Qae QN QT QU QQ QG QJ QaX QVe QaR Qab Qxa Qiz QcGA Qr0 QlD.
Import Qak Qoy Qcc Qc4 Qai.
Import Qb3I Qpj QQK QbY QcGN QcGP QcGO QXx Qb3W QcGQ QHz QcGW QcF9 QcGe QcGf.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Theorem guarded_invocation_site_closed input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let inv:=Ylu bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory)in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YaO b ->lower<=clock b ->Ya b(strlit "pl")pl ->mapped first ->YbT first bo arr pl rows n bs ws ->YeiM start first bs pl rows n bo arr ->Yob start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n(YD bs)+64<=w2n arr+128 -> (forall init,reached QG.entry_call start(Seq Yet YfC)init ->Ygx first bo arr pl rows n bs ws init) -> (forall u v rv,reached QG.entry_call start Yaf u ->evaluate(Yaf,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->Ygx first bo arr pl rows n bs ws u ->Ygx first bo arr pl rows n bs ws v) -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdI iter ->YzS iter/\iteration_descriptor_ceiling iter) -> (forall pre mid e a mv,reached QG.entry_call start Yaf pre ->inv pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,mid) ->caller_path Ye0 Yen e(Ydn false)mid ->lower<=clock e ->caller_path Ymc Ykj a Yen e ->caller_path Ymc Ykj a(Ydn false)mid ->lower<=clock a ->Yn a mv ->w2n mv<=w2n Yy ->warming_anchor_inputs a/\YVo e) ->forall sc,reached QG.entry_call start YcQ sc ->lower<=clock sc ->YPd start sc bo arr pl rows n bs ws bo/\ (forall log,FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n arr+128) /\ (forall msg,Ya sc(strlit "m")msg ->YbV sc msg 152/\YbV sc msg 160).
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Sponge BsBo Code Init Body Spans Warm.
apply(guarded_invocation_site input ctxt s0 k b first lower bs pl rows n bo arr ws D U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Init Body Warm).
intros pre mid e Rpre _ Fresh Path Time.
exact(YhnS input ctxt s0 k first lower bs pl rows n bo arr ws D U P Init(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia)Gu)Spans Mf Seed Low Sponge BsBo BoArr Code pre mid e Rpre Fresh Path Time).
Qed.
End QcGh.
Module Qt9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qcc QG Qb8 Qai1 QQ Qah QJ QN QT Qab Qai.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qk7.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QeB Qb23 Qb28 Qb27 Qgi Qgd Qcc QXx.
Definition YhnY {F}(first:state 64 F)bs pl rows n bo arr ws:=exists rcs count logs logdata stable data,Yph first bo(w2n data+128)[(80,count);(72,stable);(56,arr);(40,logs);(32,rcs);(64,n2w 0)] /\ YUh first(w2n data+128) /\w2n bo+88<=w2n rcs/\ w2n rcs+w2n count*16+16<=w2n logs/\w2n logs+24<=w2n logdata/\w2n logdata+128<=w2n arr/\ w2n arr+128<=w2n stable/\w2n stable+24<=w2n data/\ Yfa first logs logdata 0 16/\Yfa first stable data 0 16/\ YeiJ first logs bs pl rows n bo arr(fun c=>c=ws).
Theorem YhnZ input ctxt s0 k sys lower b first bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start body sys ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YaO b ->Yj first=Yj b ->YbT first bo arr pl rows n bs ws ->YhnY first bs pl rows n bo arr ws.
Proof.
intros D start Sys Cut U P At Frame C.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yei9 input ctxt s0 k sys lower D Sys Cut U P)as(b' &out&rcs&req&count&logs&logdata&stable&data&At' &_&Space&Size&Head&End&Stable&Data&Fields&Installed&Lw&Sw).
assert(b'=b)by(exact(Yfo start b' b(proj1 M)At' At));subst b'.
assert(F:Yph first out(w2n data+128)[(80,count);(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)]).
{ change(Yph(Yj first)out(w2n data+128)[(80,count);(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)]);rewrite Frame;exact Fields. }
assert(I:YUh first(w2n data+128)).
{ change(YUh(Yj first)(w2n data+128));rewrite Frame;exact Installed. }
assert(L:Yfa first logs logdata 0 16).
{ change(Yfa(Yj first)logs logdata 0 16);rewrite Frame;exact Lw. }
assert(S:Yfa first stable data 0 16).
{ change(Yfa(Yj first)stable data 0 16);rewrite Frame;exact Sw. }
pose proof C as(_& (idx&h&key&log&hdr&tab&_&_&_&_&_&_&_&_& (Bo&_&_&F0) &_) &_).
rewrite(proj1 F)in Bo;injection Bo as<-.
destruct(F0 56 arr(or_introl eq_refl))as(_&_&Arr).
destruct(proj2(proj2(proj2 F))56 req ltac:(cbn;tauto))as(_&_&Req).
rewrite Req in Arr;injection Arr as<-.
destruct(YeiN input ctxt s0 k sys lower b first bs pl rows n out req ws D Sys Cut U P At Frame C)as(pub&rr&cnt&_&_&_&Bs&_&_&Miss).
destruct(proj1(proj2(proj2 F)))as(hp&H&Fit&Hi).
exists rcs,count,logs,logdata,stable,data.
refine(conj F(conj I(conj Space(conj Size(conj Head(conj End(conj Stable(conj Data(conj L(conj S _)))))))))).
apply(YeiL first hp bs pl rows n out req(fun c=>c=ws)logs logdata 0 16 H Hi ltac:(vm_compute;reflexivity)ltac:(lia)L);try lia;try exact L.
- intros c ->;exact C.
- intros dst Lo _;apply Miss;lia.
Qed.
End Qt9.
Module QUp.
Import Base.
Import panSem.
Import QZ QOF Qab QKR.
Lemma Yhna {F}(s t:state 64 F)bs tx msg fence first:Yj t=Yj s ->YNM s bs tx msg fence first ->YNM t bs tx msg fence first.
Proof.
intros Frame(sender&regions&Cell&Query&Tables);exists sender,regions;split.
- exact(eq_trans(f_equal(fun z=>Yl z msg 16)Frame)Cell).
- exact(conj Query(YvF s t bs tx msg fence first regions Frame Tables)).
Qed.
End QUp.
Module QUj.
Import Base Classical.
Import words.
Import panSem.
Import Qbs Qnh QZ Qaa.
Open Scope N_scope.
Definition YSF(msg te a:word 64):=a=(msg+n2w 8)%w \/a=(te+n2w 152)%w \/a=(msg+n2w 104)%w.
Lemma Yhnb {F}(s t:state 64 F)msg te:Yhv s msg te -> (forall a,YSF msg te a ->memory t a=memory s a) ->Yhv t msg te.
Proof.
intros(Cap&Gap&Link&Zero)Keep;split;[exact Cap|split;[exact Gap|split]];unfold Yl in*;rewrite Keep;auto;unfold YSF;auto.
Qed.
Lemma Yhnc {F}(site route:state 64 F)ls msg te packet stop: (Yl site msg 24=Word(n2w 0) ->Yhv site msg te) ->table_heap_frame(set_locals ls(dec_clock site))route packet stop ->w2n msg+176<=w2n packet ->Yl route msg 24=Word(n2w 0) ->Yhv route msg te.
Proof.
intros Source Frame Room Zero.
assert(Older:forall a,w2n a+8<=w2n packet ->memory route a=memory site a)by(exact(table_older_words _ _ _ _ Frame)).
assert(Bound:w2n msg+176<dimword 64)by(pose proof(w2n_lt packet);lia).
unfold Yl in Zero;rewrite Older in Zero by(rewrite Yo by lia;lia).
pose proof(Source Zero)as E;pose proof E as(_&Gap&_).
apply(Yhnb site route msg te E);intros a[->|[->| ->]];apply Older;rewrite Yo by lia;lia.
Qed.
Lemma Yhnd {F}(s:state 64 F)msg te a:Yhv s msg te ->YSF msg te a ->w2n te<=w2n a/\w2n a+8<=w2n msg+176.
Proof.
intros(Cap&Gap&_) [->|[->| ->]];change(w2n msg+176<=2952790016)in Cap;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Definition Yhne {F}(s:state 64 F)msg te:=Yhv s msg te/\Yl s msg 104=Word(n2w 0).
Lemma Yhnf {F}(s t:state 64 F)msg te:Yhne s msg te -> (forall a,YSF msg te a ->memory t a=memory s a) ->Yhne t msg te.
Proof.
intros(E&Code)Keep;split;[exact(Yhnb s t msg te E Keep)|].
unfold Yl;rewrite(Keep _(or_intror(or_intror eq_refl)));exact Code.
Qed.
End QUj.
Module QPT.
Import Base Classical.
Import words alignment.
Import panSem.
Import QlD QHq Qdl QcA Qau QbO Qae QZ Qaa Qd6 Qat Qbs QaQ Qkf QbU QU.
Open Scope N_scope.
Definition Yhng {F}(s:state 64 F)bs tx msg fence first owns:=exists key(extra:word 64->N->Prop),Yl s msg 32=Word key/\ Y7 s bs tx msg fence first(fun b len=>owns b len \/extra b len) /\ Yca 20(fun b len=>owns b len \/extra b len)key.
Theorem Yhnh {F}(s t:state 64 F)bs tx msg fence first packet stop owns:88<=w2n msg ->Yeia s bs tx fence ->YejM s msg msg ->YaW s bs tx msg fence first owns ->table_heap_frame s t packet stop ->w2n packet+24<=w2n stop ->Yhng t bs tx msg fence first(Yaj owns packet stop).
Proof.
intros Low(cold&added&Cb&Ct&Cready) (_&key&lo&hi&hp&warm&Cell&H&_&_&Lo&Size&End&Query&Cw&Separated)Tables Frame Growth.
destruct Tables as(h&os&fs&ws&P&Al&Max&Bl&Tx&Fence&After&Bound&Bs&Ts&B&T&W&Group&ND&Bounds).
pose proof(eq_trans(eq_sym H)P)as E;injection E as<-.
assert(Cold:os=cold).
{ apply(Yvu s hp fence bs _ _ _ B Cb).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- intros r I;exact(Cready r(in_or_app _ _ _(or_introl I))). }
assert(Added:fs=added).
{ apply(Yvu s hp fence tx _ _ _ T Ct).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- intros r I;exact(Cready r(in_or_app _ _ _(or_intror I))). }
assert(Warm:ws=warm).
{ apply(Yvu s hp hp msg _ _ _ W Cw).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I)))).
- intros r I;exact(proj1(Separated r I)). }
subst cold added warm.
set(extra:=fun(b:word 64)(len:N)=>b=lo/\len=w2n hi-w2n lo).
set(wide:=fun b len=>owns b len \/extra b len).
assert(Full:YaW s bs tx msg fence first wide).
{ exists hp,os,fs,ws;do 13(split;[assumption|]);split;[|split;[exact ND|]].
- split;[|exact(proj2 Group)];intros r I;destruct(proj1 Group r I)as(R&A);split;[exact R|].
intros b len d size[O|(-> & ->)]Seg;[exact(A b len d size O Seg)|].
apply in_app_or in I as[C|G];[pose proof(Ydo s fence r d size(Cready r C)Seg);unfold YU;lia|exact(proj2(Separated r G)d size Seg)].
- intros b len[O|(-> & ->)];[exact(Bounds b len O)|];lia. }
destruct Frame as[H0 H1 Al1 Span BG TG Dom Byte Keep].
pose proof(eq_trans(eq_sym P)H0)as E;injection E as<-.
pose proof(YcyT s t bs tx msg fence first hp stop wide Full H0 H1 Al1 ltac:(lia)BG TG Dom Byte Keep)as G.
set(final:=fun b len=>Yaj owns hp stop b len \/extra b len).
exists key,extra;split.
- unfold Yl in*;rewrite Keep;[exact Cell|rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
- split.
+apply(Yd3 t bs tx msg fence first(Yaj wide hp stop)final);[unfold final,Yaj,wide;tauto|now apply YAr].
+destruct Query as(Fit&Words);split;[exact Fit|intros a Q;destruct(Words a Q)as(b&len&R&C);exists b,len;exact(conj(or_intror R)C)].
Qed.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import QGe Qb4C QlA QJ QT QN Qbw QxP.
Definition Y3l {F}(s:state 64 F)bs tx msg fence first owns:=YepM s bs tx msg fence first owns/\ forall key,Ya s(strlit "addr")key ->Yl s msg 32=Word key.
Lemma Yhni {F}(s:state 64 F)bs tx msg fence first owns ls rt:code s=Yi ->Ya s(strlit "msg")msg ->Yhng s bs tx msg fence first owns ->QJ.entry_call s(strlit "account_deployable")YEs(Yh guestFn_account_deployable)ls rt ->Y3l(set_locals ls(dec_clock s))bs tx msg fence first owns.
Proof.
intros C Msg(key&extra&Cell&Rows&Query)(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
rewrite C in Look.
destruct(Yeb _ _ _ _ _ _ _ _ Fn Look)as(w& -> &Local&_).
change(extra.OPT_MMAP(eval s)[panLang.Load One(increment(strlit "msg")(n2w 32))]=Some[ValWord w])in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(increment(strlit "msg")(n2w 32))))as[v|]eqn:Read; [injection Args as ->|discriminate Args].
destruct(YJV s(strlit "msg")32 w Read)as(ptr&Named&Value).
unfold Ya in Msg,Named;rewrite Msg in Named;injection Named as<-;rewrite Cell in Value;injection Value as<-.
split.
2:{ intros actual K;change(FLOOKUP ls(strlit "addr")=Some(ValWord actual))in K;rewrite Local in K;injection K as<-;exact Cell. }
exists key,extra;split;[exact Local|split;[|exact Query]].
pose proof Rows as(h&os&fs&ws&Hp&Al&Max&_).
exact(YGk s(set_locals ls(dec_clock s))bs tx msg fence first h h _ Rows Hp Hp Al(conj(N.le_refl _)Max)eq_refl eq_refl eq_refl eq_refl(fun a _=>eq_refl)).
Qed.
Theorem Yhnj {F}(site route:state 64 F)ls ptr bs tx msg fence first packet stop owns:code route=Yi ->owns bs 80 ->Yeia site bs tx fence ->YaW site bs tx msg fence first owns ->Yl site msg 24=Word ptr ->(ptr=n2w 0 ->YejM site msg msg) ->table_heap_frame(set_locals ls(dec_clock site))route packet stop ->w2n msg+176<=w2n packet ->w2n packet+24<=w2n stop ->Ya route(strlit "msg")msg ->Yl route msg 24=Word(n2w 0) ->forall loc rt,QJ.entry_call route(strlit "account_deployable")YEs(Yh guestFn_account_deployable)loc rt ->Y3l(set_locals loc(dec_clock route))bs tx msg fence first(Yaj owns packet stop).
Proof.
intros C Bs Cold Tables Target Key Frame Room Span Named Zero loc rt Enter.
assert(SiteFrame:table_heap_frame site route packet stop)by(destruct Frame;constructor;assumption).
unfold Yl in Zero;rewrite(table_older_words _ _ _ _ SiteFrame)in Zero by(rewrite Yo by(pose proof(w2n_lt packet);lia);lia).
unfold Yl in Target;rewrite Target in Zero;injection Zero as Eq.
pose proof Tables as(h&os&fs&ws&_&_&_&Bl&Tx&Mt&_&_&_&_&_&_&_&_&_&Fits).
pose proof(Fits bs 80 Bs).
exact(Yhni route bs tx msg fence first _ loc rt C Named(Yhnh site route bs tx msg fence first packet stop owns ltac:(lia)Cold(Key Eq)Tables SiteFrame Span)Enter).
Qed.
Import QFk.
Import Qab Qaj.
Lemma Yhnk {F}(s t:state 64 F)bs tx msg fence first owns:Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Yhng s bs tx msg fence first owns ->Yhng t bs tx msg fence first owns.
Proof.
intros Data Dom Byte(key&extra&Field&Gr&Query).
pose proof(f_equal fst Data:memory t=memory s)as Mem;pose proof(f_equal snd Data:globals t=globals s)as Gl.
pose proof Gr as(h&os&fs&ws&H&A&Max&_).
exists key,extra;split;[unfold Yl;rewrite Mem;exact Field|split;[|exact Query]].
refine(YGk s t bs tx msg fence first h h _ Gr H _ A(conj(N.le_refl _)Max)_ _ Dom Byte _).
- unfold Yn;now rewrite Gl.
- now rewrite Gl.
- now rewrite Gl.
- intros;now rewrite Mem.
Qed.
Definition Yhnl {F}(s:state 64 F)bs tx msg fence first owns:=Yv7 s tx fence/\Yhng s bs tx msg fence first owns.
Lemma Yhnm {F}(s t:state 64 F)bs tx msg fence first owns:Yj t=Yj s ->Yhnl s bs tx msg fence first owns ->Yhnl t bs tx msg fence first owns.
Proof.
intros E(S&K);split;[change(Yv7(Yj t)tx fence);now rewrite E|].
exact(Yhnk s t bs tx msg fence first owns(f_equal(@Yx F)E) (f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)K).
Qed.
Import QUj Qnh.
Lemma Yhnn {F}(site route:state 64 F)ls ptr msg te packet stop:Yl site msg 24=Word ptr ->(ptr=n2w 0 ->YejM site msg msg) -> (Yl site msg 24=Word(n2w 0) ->Yhv site msg te) ->table_heap_frame(set_locals ls(dec_clock site))route packet stop ->w2n msg+176<=w2n packet ->Yl route msg 24=Word(n2w 0) ->Yhne route msg te.
Proof.
intros Target Range Empty Frame Room Zero;split;[exact(Yhnc site route ls msg te packet stop Empty Frame Room Zero)|].
assert(Older:forall i,i<=168 ->Yl route msg i=Yl site msg i).
{ intros i Bound;unfold Yl;apply(table_older_words _ _ _ _ Frame);rewrite Yo by(pose proof(w2n_lt packet);lia);lia. }
rewrite Older in Zero by lia;rewrite Target in Zero;injection Zero as E.
rewrite Older by lia;exact(proj1(Range E)).
Qed.
End QPT.
Module QSj.
Import Base Classical.
Import words alignment.
Import panSem.
Import QlD QZ Qaa Qbs.
Open Scope N_scope.
Definition Yyl {F}(s:state 64 F)msg:=forall key,Yl s msg 32=Word key ->aligned 3 key=true/\w2n msg+176<=w2n key.
Lemma YI9 {F}(s t:state 64 F)msg:Yl t msg 32=Yl s msg 32 ->Yyl s msg ->Yyl t msg.
Proof. intros Eq Before key At;apply Before;now rewrite<-Eq. Qed.
Lemma Yhno {F}(site route:state 64 F)ls ptr msg packet stop:Yl site msg 24=Word ptr ->(ptr=n2w 0 ->YejM site msg msg) ->table_heap_frame(set_locals ls(dec_clock site))route packet stop ->w2n msg+176<=w2n packet ->Yl route msg 24=Word(n2w 0) ->Yyl route msg.
Proof.
intros Target Range Frame Room Zero.
assert(Older:forall i,i<=168 ->Yl route msg i=Yl site msg i).
{ intros i Bound;unfold Yl;apply(table_older_words _ _ _ _ Frame);rewrite Yo by(pose proof(w2n_lt packet);lia);lia. }
rewrite Older in Zero by lia;rewrite Target in Zero;injection Zero as E.
destruct(Range E)as(_&k&lo&hi&hp&warm&Cell&H&Al&Floor&_).
apply(YI9 site route msg(Older 32 ltac:(lia))).
intros key At;rewrite Cell in At;injection At as<-;auto.
Qed.
End QSj.
Module QcGi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbR9 QcU QJ QbD Qab Qbn QaG QQ QT QU Qac.
Open Scope N_scope.
Definition Yhnp:exp 64:=Var Local(strlit "child").
Definition Yhnq:=match Yjc with Seq(If g _ _)_=>g|_=>Const(n2w 0)end.
Definition set_ev(e:exp 64):=Assign Global(strlit "ev")e.
Definition Yhnr:=Yuw(strlit "state_restore")[Var Local(strlit "snapshot")].
Example deposit_tail_shape:Yjc=Seq(If Yhnq(Dec(strlit "parent")One(Var Global(strlit "ev")) (Seq(set_ev Yhnp) (Dec(strlit "err")One(Const(n2w 0)) (Seq YEt(Seq(set_ev(Var Local(strlit "parent")))(panLang.Return Yhnp))))))panLang.Skip) (Seq Yhnr(panLang.Return Yhnp)).
Proof. reflexivity. Qed.
Local Opaque evaluate Yjc YEt.
Section Scope.
Context {F:Type}(root:prog 64)(start:state 64 F).
Definition Yhns(before after:state 64 F->Prop)(p:prog 64):=forall s r t,reached root start p s ->before s ->evaluate(p,s)=(r,t) ->YaZ r ->after t.
Lemma scoped_seq A B C p q:Yhns A B p ->(forall s,B s ->C s) ->Yhns B C q ->Yhns A C(Seq p q).
Proof.
intros Left Done Right s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(L:reached root start p s)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(evaluate(p,s))as[[out|]u]eqn:P in E.
- injection E as<- <-;apply Done;exact(Left s _ u L Live P Flow).
- exact(Right u r t(reached_child _ _ _ _ _ _ At(seq_right_run p q s u P))(Left s _ u L Live P I)E Flow).
Qed.
Lemma scoped_decl(A B C:state 64 F->Prop)k sh e q: (forall s v,A s ->eval s e=Some v ->B(set_var k v s)) -> (forall s t,Yj t=Yj s ->C s ->C t) ->Yhns B C q ->Yhns A C(Dec k sh e q).
Proof.
intros Push Pop Run s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;contradiction].
destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|injection E as<- <-;contradiction].
lazymatch type of E with context[evaluate(q,?st)]=>set(en:=st)in E end.
destruct(evaluate(q,en))as[o u]eqn:Q in E;injection E as<- <-.
eapply(Pop u);[reflexivity|];exact(Run _ _ u(reached_child _ _ _ _ _ _ At(dec_run k sh e q s v V Sh))(Push s v Live V)Q Flow).
Qed.
Lemma Yhnt A B g p q:Yhns A B p ->Yhns A B q ->Yhns A B(If g p q).
Proof.
intros L R s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|]eqn:G;try solve[injection E as<- <-;contradiction].
pose proof(branch_run g p q s w G)as Path;destruct(negb _)in Path,E; [exact(L s r t(reached_child _ _ _ _ _ _ At Path)Live E Flow)|exact(R s r t(reached_child _ _ _ _ _ _ At Path)Live E Flow)].
Qed.
Lemma Yhnu(A B:state 64 F->Prop)e: (forall s v,reached root start(set_ev e)s ->A s ->eval s e=Some v ->B(set_global(strlit "ev")v s)) ->Yhns A B(set_ev e).
Proof.
intros Apply s r t At Live E Flow;unfold set_ev in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;contradiction].
destruct(is_valid_value _ _ _ _);injection E as<- <-;[exact(Apply s v At Live V)|contradiction].
Qed.
Context(P:state 64 F->Prop)(frame message:word 64).
Let named(s:state 64 F):=P s/\Ya s(strlit "child")frame/\Ya s(strlit "msg")message.
Let active(s:state 64 F):=P s/\YF s frame.
Hypothesis M:mapped start.
Hypothesis same:forall s t,Yj t=Yj s ->P s ->P t.
Hypothesis ev_write:forall s v,mapped s ->P s ->P(set_global(strlit "ev")v s).
Let before_finish(s:state 64 F):=active s/\Ya s(strlit "msg")message.
Hypothesis catch:forall s r t,reached root start YEt s ->active s ->Ya s(strlit "msg")message ->evaluate(YEt,s)=(r,t) ->YaZ r ->active t.
Hypothesis restore:Yej root start P Yhnr.
Lemma return_child_keeps_P:Yej root start P(panLang.Return Yhnp).
Proof.
intros s r t At Ps E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;injection E as _<-;match goal with|-P ?st=>exact(same s st eq_refl Ps)end.
Qed.
Theorem Yhnv:Yhns named P Yjc.
Proof.
rewrite deposit_tail_shape;apply(scoped_seq named P P);[|auto|apply(scoped_seq P P P);[exact restore|auto|exact return_child_keeps_P]].
apply Yhnt.
- apply(scoped_decl named named P);[|exact same|].
+intros s v(Ps&Name&Msg)_;split;[exact(same s(set_var(strlit "parent")v s)eq_refl Ps)|].
split;unfold Ya in*;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;assumption.
+apply(scoped_seq named before_finish P);[|intros s A;exact(proj1(proj1 A))|].
*apply Yhnu;intros s v At(Ps&Name&Msg)E;change(FLOOKUP(locals s)(strlit "child")=Some v)in E.
unfold Ya in Name;rewrite Name in E;injection E as<-.
split;[|exact Msg];split;[apply ev_write;[exact(path_mapped _ _ _ _ M At)|exact Ps]|].
unfold YF;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;reflexivity.
*apply(scoped_decl before_finish before_finish P);[|exact same|].
{ intros s v((Ps&Ev) &Msg)_;split;[exact(conj(same s(set_var(strlit "err")v s)eq_refl Ps)Ev)|].
unfold Ya;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;exact Msg. }
apply(scoped_seq before_finish active P);[intros s r t At(A&Msg)E Flow;exact(catch s r t At A Msg E Flow)|intros s A;exact(proj1 A)|].
apply(scoped_seq active P P);[|auto|exact return_child_keeps_P].
apply Yhnu;intros s v At(Ps&_)_;exact(ev_write s v(path_mapped _ _ _ _ M At)Ps).
- intros s r t At(Ps&_)E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as _<-;exact Ps.
Qed.
End Scope.
End QcGi.
Module QcGj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbR9 QcGi QEm QaM QcU QdV Qfv Qdu Qaj Qab Qbc QQ QG Qac QJ Qao Qbs QN QT QU Qak QbL QaH Q1F Qww Qkm QlA QlD QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yhnw:=Seq(Yuw(strlit "mark_account_created")[Var Local(strlit "target")]) (Seq(Yuw(strlit "increment_nonce")[Var Local(strlit "target")])Yfp).
Local Abbreviation clear:= (Yuw(strlit "destroy_storage")[Var Local(strlit "target")]).
Local Abbreviation target_exp:=(panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 32)])).
Local Abbreviation target_decl:=(Dec(strlit "target")One target_exp(Seq clear Yhnw)).
Lemma Yhnx {F} mark target(u s:state 64 F)key sh f args b:mark(DecCall key sh f args b)=false ->caller_path mark target u(DecCall key sh f args b)s ->exists pc ls rt v mid,QJ.entry_call s f args pc ls rt/\ evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\ child_run(DecCall key sh f args b)s b(set_var key v(set_locals(locals s)mid)) /\ caller_path mark target u b(set_var key v(set_locals(locals s)mid)).
Proof. intros Off Path;inversion Path;subst;try congruence;eauto 10 using continuation_run. Qed.
Lemma Yhny {F} mark target(u s:state 64 F)key sh e b:mark(Dec key sh e b)=false ->caller_path mark target u(Dec key sh e b)s ->exists v,eval s e=Some v/\sh=shape_of v/\caller_path mark target u b(set_var key v s).
Proof. intros Off Path;inversion Path;subst;try congruence;eauto 6. Qed.
Theorem Yhnz {F}(en site:state 64 F)msg tx fence:mapped en ->Ya en(strlit "msg")msg ->storage_before en tx fence ->caller_path(YoX(strlit "process_message"))Yfp site creation_body en ->exists z,reached creation_body en Yhnw z/\ caller_path(YoX(strlit "process_message"))Yfp site Yhnw z/\ Yx z=Yx en/\memaddrs z=memaddrs en/\be z=be en/\ forall key,Yl en msg 32=Word key ->Ya z(strlit "target")key.
Proof.
intros M Msg Storage Path;set(mk:=YoX(strlit "process_message"))in*.
destruct(Yhnx mk Yfp site en(strlit "snapshot")One(strlit "state_snapshot") []target_decl eq_refl Path)as(p&ls&rt&value&mid& (vs&Args&Look&Tick) &Snap&Step&DecPath).
set(d:=set_var(strlit "snapshot")value(set_locals(locals en)mid))in*.
assert(Rd:reached creation_body en target_decl d)by(exact(reached_child _ _ _ _ _ _(reached_root _ _)Step)).
rewrite(proj1 M)in Look.
pose proof(Yb3 10(strlit "state_snapshot")eq_refl vs p ls rt Look(set_locals ls(dec_clock en))mid _(proj1 M)Snap)as Data.
destruct(evaluate_invariants _ _ _ _ Snap)as(D&_&B&_).
assert(Md:mapped d)by(exact(path_mapped _ _ _ _ M Rd)).
assert(DecStep:exists v,eval d target_exp=Some v/\One=shape_of v/\caller_path mk Yfp site(Seq clear Yhnw)(set_var(strlit "target")v d)).
{ exact(Yhny _ _ _ _ _ _ _ _ eq_refl DecPath). }
destruct DecStep as(v&Read&Sh&SeqPath).
assert(Word:exists w,v=ValWord w).
{ exact(YfD v(eq_sym Sh)). }
destruct Word as(w& ->);set(caller:=set_var(strlit "target")(ValWord w)d)in*.
assert(Rc:reached creation_body en(Seq clear Yhnw)caller)by(eapply reached_child;[exact Rd|eapply dec_run;[exact Read|reflexivity]]).
destruct(QlD.YwC _ _ mk Yfp site _ _ caller Rc SeqPath eq_refl)as(z&Clear&Rest&Rz).
destruct(Y6i caller z _ _ Clear)as(pc&env&sh&v&fin& (argv&Actual&Lookup&Ck) &Execute&Shape& ->).
assert(Fn:FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(Yh guestFn_destroy_storage,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Md)Fn Lookup)as ->.
assert(Empty:storage_before(set_locals env(dec_clock caller))tx fence).
{ refine(YEq en _ tx fence Storage D _ _).
- rewrite(f_equal snd Data:globals mid=globals en);reflexivity.
- intros a _ _;exact(f_equal(fun x=>fst x a)Data). }
pose proof(YRv(set_locals env(dec_clock caller))fin v Md(Yemk _ tx fence Empty)Execute)as Clean.
destruct(evaluate_invariants _ _ _ _ Execute)as(D1&_&B1&_).
exists(set_locals(locals caller)fin);split;[exact Rz|split;[exact Rest|split;[exact(eq_trans Clean Data)|split;[exact(eq_trans D1 D)|split;[exact(eq_trans B1 B)|]]]]].
intros key Cell;assert(Nd:Ya d(strlit "msg")msg)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg).
destruct(YJV d(strlit "msg")32 w Read)as(ptr&Named&ReadCell).
unfold Ya in Nd,Named;rewrite Nd in Named;injection Named as<-.
change(Yl mid msg 32=Word w)in ReadCell;unfold Yl in ReadCell;rewrite(f_equal fst Data:memory mid=memory en)in ReadCell;change(Yl en msg 32=Word w)in ReadCell;rewrite Cell in ReadCell;injection ReadCell as<-.
unfold caller,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QcGj.
Module QcGk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QFk Qb4E Qb3T Q3n QcB QaQ Qkf Qkq QaC Qat Qa0 QaT Qau QbC QaA QeF QaD Qb4C QT QQ Qab Qas QbU QZ Qaa.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_mark_account_created).
Local Abbreviation spec:=(Build_record_table 56 20 24 8).
Theorem Yho0 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:let regular:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbE st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in(forall b len,regular b len ->owns b len) ->mapped s ->reg s ->YepM s bs tx msg fence first owns ->evaluate(body,s)=(Some(panSem.Return ret),t) -> (Yv7 s tx fence ->Yv7 t tx fence) /\reg t/\forall b len a,owns b len ->YC b len a ->memory t a=memory s a.
Proof.
intros regular reg Base M(Tables&Cat)(key&extra&Local&Group&Query)Run.
set(wide:=fun b len=>owns b len \/extra b len).
pose proof Group as(h&old&fresh&warm&Hp&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
assert(Member:List.In spec tx_rows)by(cbn[tx_rows List.In];tauto).
destruct(Ybq s tx _ fresh spec Tx Member)as(pre&stored&post&Rows& (Slot&_)).
change(evaluate(Seq(Yec 56 "addr")(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaE(Yec 56 "addr")(panLang.Return(Const(n2w 0)))s t ret eq_refl Run)as(mid&Mark&Tail);apply Yp4 in Tail;subst t.
destruct(Yl4 s mid 56 "addr" tx(Yq stored)key(proj1 M)Ts Slot Local Mark)as(en&fin&value&Dst&K&V&Entry&E&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Cell:Yl en tx 56=Word(Yq stored)).
{ change(Yl(Yj en)tx 56=Word(Yq stored));rewrite Entry;exact(proj2 Slot). }
destruct(YepD false en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop spec(Yq stored)key(n2w 1)value wide(fun b len R=>or_introl(Base b len R))Me(Ygz s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry(conj Group Cat))Member ltac:(cbn;tauto)Cell(proj1 Query)(proj2 Query)Dst K V E)as((Gr&Catalog) &Words).
split.
{ intro Old.
assert(Seed:Yv7 en tx fence).
{ change(Yv7(Yj en)tx fence);now rewrite Entry. }
assert(G:Y7 en bs tx msg fence first wide).
{ exact(proj1(Ygz s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry(conj Group Cat))). }
assert(Preserve:forall off,off<=64 ->Yl fin tx off=Yl en tx off).
{ intros off Hi;unfold Yl;apply(Words tx 72);[left;apply Base;left;left;right;auto|].
pose proof G as(h0&os&fs&ws0&_&_&_&_&Fit&_).
unfold YC;rewrite Yo by(pose proof(w2n_lt fence);lia);lia. }
change(Yv7(Yj mid)tx fence);rewrite Exit;split.
- exact(YepQ en fin bs tx msg fence first wide false spec(Yq stored)key(n2w 1)value G Member ltac:(discriminate)Cell Me Dst K V E(proj1 Seed) (Preserve 32 ltac:(lia))).
- exact(Yems en fin bs tx msg fence first wide false spec(Yq stored)key(n2w 1)value G Member ltac:(discriminate)Cell Me Dst K V E(proj2 Seed) (Preserve 16 ltac:(lia))). }
split.
- apply(Ygz fin(empty_locals mid)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit).
exact(conj(Yd3 fin bs tx msg fence first wide owns(fun b len R=>or_introl R)Gr)Catalog).
- intros b len a R W.
exact(eq_trans(f_equal(fun z=>memory z a)Exit)(eq_trans(Words b len a(or_introl R)W)(f_equal(fun z=>memory z a)Entry))).
Qed.
End QcGk.
Module QcGl.
Import QZ QlD.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcGj Qww QbR9 QcGi QEm QaM QjP QcU QdV QCQ Qfv QaWV QdR QSR Qdu QbD Qaj Qab QQ QG Qac QJ Qaf Qaq Qbn QFP QaU Qao QbJ Qae Qad Qbs QN QT QU Qak QbL QaH.
Open Scope N_scope.
Local Example creation_message_site:prefix_target(YoX(strlit "process_message"))[strlit "msg"]creation_body=Some(DecCall(strlit "child")One(strlit "process_message")[Var Local(strlit "msg")]Yjc).
Proof. reflexivity. Qed.
Lemma Yho1 {F}(s:state 64 F)p ls rt msg:code s=Yi ->Ya s(strlit "msg")msg ->QJ.entry_call s(strlit "create_finish")[Var Local(strlit "msg");Var Local(strlit "child")]p ls rt ->Ya(set_locals ls(dec_clock s))(strlit "msg")msg.
Proof.
intros C Msg(vs&V&L&_).
cbn[extra.OPT_MMAP eval]in V;rewrite Msg in V;destruct(FLOOKUP(locals s)(strlit "child"))as[kid|]in V;[injection V as<-|discriminate V].
assert(Fn:FLOOKUP Yi(strlit "create_finish")=Some([(strlit "msg",One);(strlit "child",One)],(Yh guestFn_create_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-;reflexivity|discriminate L].
Qed.
Section Return.
Context {F:Type}(entry last:state 64 F)(v:panSem.v 64)(P:state 64 F->Prop).
Local Abbreviation root:=creation_body.
Hypotheses(M:mapped entry)(Run:evaluate(root,entry)=(Some(panSem.Return v),last)).
Hypothesis same:forall s t,Yj t=Yj s ->P s ->P t.
Hypothesis move:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Hypothesis ev_write:forall s val,mapped s ->P s ->P(set_global(strlit "ev")val s).
Hypothesis empty:Yiq entry(strlit "evm_empty").
Hypothesis heap:forall s,P s ->exists h,Yn s h/\alignment.aligned 3 h/\w2n h<=w2n Yy.
Hypothesis transfer:forall s t h,mapped s ->table_heap_frame s t h h ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->P s ->P t.
Hypothesis restore:forall q args,YN q(strlit "state_restore")args ->YcR root entry P q(strlit "state_restore")args.
Hypothesis finish:forall q args s p ls rt r z child msg,Ya entry(strlit "msg")msg ->Ya(set_locals ls(dec_clock s))(strlit "msg")msg ->YN q(strlit "create_finish")args ->reached root entry q s ->P s ->QaG.YF s child ->YH child ->QJ.entry_call s(strlit "create_finish")args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yah r ->P z.
Hypothesis placed:forall s t fr,reached root entry Yco s ->evaluate(Yco,s)=(Some(panSem.Return(ValWord fr)),t) ->YH fr.
Local Opaque evaluate Yi Yjc YEt.
Lemma Yho2 args:Yej root entry P(Yuw(strlit "state_restore")args).
Proof.
refine(Y1X root entry P(fun _=>false)(fun g=>bool_decide(g=strlit "state_restore"))_ M move _ _ _).
- intros q Bad;discriminate Bad.
- intros q g es H Here;apply bool_decide_spec in H;subst g;exact(restore q es Here).
- cbn[Yuw Ye8 local_destination];apply bool_decide_spec;reflexivity.
Qed.
Local Abbreviation after_mark:=(Seq(Yuw(strlit "increment_nonce")[Var Local(strlit "target")])Yfp).
Theorem Yho3 msg tx fence(Q:state 64 F->Prop):Ya entry(strlit "msg")msg ->storage_before entry tx fence -> (forall s t,mapped s ->Yx s=Yx entry ->memaddrs s=memaddrs entry ->be s=be entry ->(forall key,Yl entry msg 32=Word key ->Ya s(strlit "target")key) ->evaluate(Yuw(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->P s ->P t/\Q t) -> (forall s t,reached root entry(Yuw(strlit "increment_nonce")[Var Local(strlit "target")])s ->Q s ->P s ->evaluate(Yuw(strlit "increment_nonce")[Var Local(strlit "target")],s)=(None,t) ->P t) -> (forall s ls rt fr mid,caller_path(YoX(strlit "process_message"))Yfp s root entry ->reached root entry Yfp s ->QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Yco ls rt ->Ya(set_locals ls(dec_clock s))(strlit "msg")msg ->P s ->evaluate(Yco,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord fr)),mid) ->P mid) ->P entry ->P last.
Proof.
intros Msg Storage Mark Nonce Process Initial.
destruct(Yhc _ _ _ _ creation_message_site root entry entry last v(reached_root _ _)Run)as(s&end_&Path&At&Slots&Eval).
destruct(Yhnz entry s msg tx fence M Msg Storage Path)as(z&AtZ&Rest&Data&Dom&Byte&Named).
destruct(QlD.YwC root entry _ Yfp s _ after_mark z AtZ Rest eq_refl)as(marked&Execute&After&AtMark).
destruct(Mark z marked(path_mapped _ _ _ _ M AtZ)Data Dom Byte Named Execute(move entry z M Data Dom Byte Initial))as(Pm&Key).
destruct(QlD.YwC root entry _ Yfp s _ Yfp marked AtMark After eq_refl)as(charged&Inc&EndPath&_).
pose proof(Qb3b.YUv _ _ _ _ EndPath eq_refl)as SameSite;subst charged.
pose proof(Nonce marked s(reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))Key Pm Inc)as Ps.
destruct(Ykp _ _ _ _ _ Path _ _ Eval)as(u&U&Close);rewrite Run in U;injection U as<-.
destruct(YR5 _ _ _ _ _ root entry s end_ v At Eval)as(vs&p&ls&rt&val&mid&last_&Args&Look&Inside&Child&InTail&Tail&End).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(Yak s _ _ _ _ _ _ _ _(proj1 Ms)process_decl Look)as ->.
destruct(YfD val(YpG _ _ _ _ _ _ _ _ _ _ _ _ _ Eval Args Look Child))as(fr& ->).
pose proof(Y0v _ _ _ _ _ _ _ _ Eval)as Tick.
assert(Enter:QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Yco ls rt)by(exists vs;repeat split;try assumption;lia).
assert(MsgCall:Ya(set_locals ls(dec_clock s))(strlit "msg")msg).
{ assert(Smsg:Ya s(strlit "msg")msg)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Msg).
cbn[extra.OPT_MMAP eval]in Args;rewrite Smsg in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),process_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look];reflexivity. }
pose proof(Process s ls rt fr mid Path At Enter MsgCall Ps Child)as B.
set(en:=set_var(strlit "child")(ValWord fr)(set_locals(locals s)mid))in*.
assert(Name:Ya en(strlit "child")fr)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Message:Ya en(strlit "msg")msg).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(Slots(strlit "msg") (or_introl eq_refl));exact Msg. }
assert(Catch:forall x r out,reached root entry YEt x ->P x/\QaG.YF x fr ->Ya x(strlit "msg")msg ->evaluate(YEt,x)=(r,out) ->YaZ r ->P out/\QaG.YF out fr).
{ apply Yg6i;[exact M|exact(placed _ _ _ Inside Child)|exact empty|exact same|exact move|exact heap|exact transfer|].
intros q f es[->| ->]Here u p ls0 rt0 r outstate Visit Previous Active Origin Enter0 Exec Flow.
- destruct(Origin eq_refl)as(-> &Bound).
exact(finish q _ u p ls0 rt0 r outstate fr msg Msg(Yho1 u p ls0 rt0 msg(YJ _ _(proj1 M)_ _ Visit)Bound Enter0)Here Visit Previous Active(placed _ _ _ Inside Child)Enter0 Exec Flow).
- exact(restore q es Here u p ls0 rt0 r outstate Visit Previous Enter0 Exec Flow). }
pose proof(Yhnv root entry P fr msg M same ev_write Catch(Yho2[Var Local(strlit "snapshot")])en _ last_ InTail(conj(same mid en eq_refl B)(conj Name Message))Tail I)as L.
apply(same last_ last);[rewrite Close,End;reflexivity|exact L].
Qed.
End Return.
End QcGl.
Module QcGm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QcB Qbs Qae QQ.
Open Scope N_scope.
  Theorem Yho4 {F}(s:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes v:mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->YbE(set_global(strlit "ev")v s)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes.
Proof.
intros M Owned Room Reg.
pose proof(proj1 Reg)as(h&old&fresh&warm&Ptr&Al&Max&_).
assert(Names:forall k,k<>strlit "ev" ->FLOOKUP(globals(set_global(strlit "ev")v s))k=FLOOKUP(globals s)k).
{ intros k K;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "ev"=k));congruence. }
apply(Yhr s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M Reg Owned Room).
- constructor;[exact Ptr|unfold Yn;rewrite Names by discriminate;exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|apply Names;discriminate|apply Names;discriminate|reflexivity|reflexivity|reflexivity].
- apply Names;discriminate.
- apply Names;discriminate.
Qed.
End QcGm.
Module QcGn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbR9 QU QcGl QcB Qkq QBa QQ QJ Qab Qac QcF Qbs QT Qao QFk QbEn.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_increment_nonce).
Section Nonce.
Context {F:Type}(entry last:state 64 F)(ret:panSem.v 64) (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N) (owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition Yho5 f:=forall en z v,reached body entry f en -> (forall key,Ya entry(strlit "addr")key ->Ya en(strlit "addr")key) ->reg en ->Yv7 en tx fence ->evaluate(f,en)=(Some(panSem.Return v),z) ->reg z/\forall a,watch a ->memory z a=memory en a.
Definition Yho6:=forall en z v,reached body entry(Yh guestFn_get_account)en -> (forall key,Ya entry(strlit "addr")key ->Ya en(strlit "addr")key) ->reg en ->Yv7 en tx fence ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return v),z) ->Yv7 z tx fence/\ reg z/\forall a,watch a ->memory z a=memory en a.
Definition Yho7(Q:state 64 F->Prop):=let f:=Yh guestFn_modify_state_commit in forall en z v,reached body entry f en -> (forall key,Ya entry(strlit "addr")key ->Ya en(strlit "addr")key) ->reg en ->Yv7 en tx fence ->evaluate(f,en)=(Some(panSem.Return v),z) ->Q z/\reg z/\forall a,watch a ->memory z a=memory en a.
Theorem Yho8(Q:state 64 F->Prop): (forall s t,Yj t=Yj s ->Q s ->Q t) ->mapped entry ->evaluate(body,entry)=(Some(panSem.Return ret),last) ->reg entry ->Yv7 entry tx fence ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->Yho6 ->Yho7 Q ->Q last/\reg last/\forall a,watch a ->memory last a=memory entry a.
Proof.
intros FrameQ M Run Init Cold Owned Room Before Read Commit.
set(P:=fun s:state 64 F=>reg s/\forall a,watch a ->memory s a=memory entry a).
assert(SameP:forall s t,Yj t=Yj s ->P s ->P t).
{ intros s t E(R&W);split;[exact(Ygz s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)). }
refine(YfVV entry last ret(fun s=>Yv7 s tx fence/\P s) (fun s=>Q s/\P s)M(conj Cold(conj Init(fun _ _=>eq_refl)))_ _ _ _ _ _ Run).
- intros s t E(C&R);split;[change(Yv7(Yj t)tx fence);now rewrite E|exact(SameP s t E R)].
- intros s t E(Q0&Ps);exact(conj(FrameQ s t E Q0)(SameP s t E Ps)).
- intros en z v At Arg(C&R&W)Ev;destruct(Read en z v At Arg R C Ev)as(C0&Final&Keep).
exact(conj C0(conj Final(fun a K=>eq_trans(Keep a K)(W a K)))).
- intros pre _(_& (Gr&_) &_);destruct Gr as(h&os&fs&ws0&Ptr&A&Max&_);exists h;auto.
- intros pre updated h top At(C&R&W)Frame Names.
split;[exact(Yemw pre updated bs tx msg fence first owns h top(proj1 R)C Frame)|].
split;[refine(Yhr pre updated _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top(path_mapped _ _ _ _ M At)R Owned Room Frame _ _);apply Names;cbn;tauto|].
pose proof(proj1 R)as(h0&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as<-.
intros a K;rewrite(table_older_words _ _ _ _ Frame);[exact(W a K)|pose proof(Before a K);pose proof(Fits packet bytes Owned);lia].
- intros en z v At Arg(C&R&W)Ev;destruct(Commit en z v At Arg R C Ev)as(Qend&Final&Keep).
exact(conj Qend(conj Final(fun a K=>eq_trans(Keep a K)(W a K)))).
Qed.
End Nonce.
End QcGn.
Module QcGo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QcB Qkf Qkq QaT Qau QT QN QQ Qab QU Qas QZ QFk QPT Qkm QbR9 QcGk Qbw QJ.
Import extra.
Import QcGn QJ Qd6.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_increment_nonce).
Definition Yho9 {F}(s:state 64 F)bs tx msg fence first owns:= (exists key,Ya s(strlit "target")key/\Yl s msg 32=Word key) /\ Yhng s bs tx msg fence first owns/\Yv7 s tx fence.
Section Nonce.
Context {F:Type}(entry:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s o:=(YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first o packet bytes).
Definition YhoA:=forall en fin v key(extra:word 64->N->Prop),let wide:=fun b len=>owns b len \/extra b len in reached QcU.creation_body entry body en ->evaluate(body,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->Ya en(strlit "addr")key ->Yca 20 wide key ->reg en wide ->Yv7 en tx fence ->Yho6 en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide watch/\ Yho5 en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide watch(Yh guestFn_modify_state_commit).
Definition YhoB(Q:state 64 F->Prop):=forall en fin v key(extra:word 64->N->Prop),let wide:=fun b len=>owns b len \/extra b len in reached QcU.creation_body entry body en ->evaluate(body,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->Ya en(strlit "addr")key ->Yca 20 wide key ->reg en wide ->Yv7 en tx fence ->Yho6 en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide watch/\ Yho7 en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide watch Q.
Theorem YhoC(s t:state 64 F)(Q:state 64 F->Prop): (forall u v,Yj v=Yj u ->Q u ->Q v) ->let call:=Yuw(strlit "increment_nonce")[Var Local(strlit "target")]in mapped s ->reached QcU.creation_body entry call s ->lower<=clock t ->Yho9 s bs tx msg fence first owns ->reg s owns ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->YhoB Q ->evaluate(call,s)=(None,t) ->Q t/\reg t owns/\forall a,watch a ->memory t a=memory s a.
Proof.
intros FrameQ call M At Time((arg&LocalKey&Cell) & (key&extra&Target&Gr&Operand) &Cold)R Owned Room Before Children Ev.
rewrite Target in Cell;injection Cell as<-.
destruct(Y6i s t _ _ Ev)as(pc&ls&sh&v&fin&Enter&Execute&Shape& ->).
pose proof Enter as(args&Actual&Lookup&Tick).
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(body,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Lookup;destruct(Yeb _ _ _ _ _ _ _ _ Fn Lookup)as(w& -> &Addr& ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold Ya in LocalKey;rewrite LocalKey in Actual;injection Actual as<-.
set(en:=set_locals ls(dec_clock s))in*;set(wide:=fun b len=>owns b len \/extra b len).
assert(Ren:reg en wide)by(exact(Ygz s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(conj Gr(proj2 R)))).
assert(Visit:reached QcU.creation_body entry body en)by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
destruct(Children en fin v key extra Visit Execute Time Addr Operand Ren Cold)as(Read&Commit).
destruct(Yho8 en fin v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide watch Q FrameQ M Execute Ren Cold(or_introl Owned)Room Before Read Commit)as(Qend&Final&Keep).
pose proof(Ygz fin(set_locals(locals s)fin)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Final)as(G&C).
split;[exact(FrameQ fin(set_locals(locals s)fin)eq_refl Qend)|split];[exact(conj(Yd3 _ bs tx msg fence first wide owns(fun b len R=>or_introl R)G)C)|exact Keep].
Qed.
Theorem YhoD(s t:state 64 F):let call:=Yuw(strlit "increment_nonce")[Var Local(strlit "target")]in mapped s ->reached QcU.creation_body entry call s ->lower<=clock t ->Yho9 s bs tx msg fence first owns ->reg s owns ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->YhoA ->evaluate(call,s)=(None,t) ->reg t owns/\forall a,watch a ->memory t a=memory s a.
Proof.
intros call M At Time Mark R Own Room Before Children Run.
refine(proj2(YhoC s t(fun _=>True) (fun _ _ _ _=>Logic.I)M At Time Mark R Own Room Before _ Run)).
intros en fin v key extra wide NAt Ev Cut Addr Query R0 Cold.
destruct(Children en fin v key extra NAt Ev Cut Addr Query R0 Cold)as(Read&Commit).
split;[exact Read|intros u z rv Reach Arg Reg Rows Ret;exact(conj Logic.I(Commit u z rv Reach Arg Reg Rows Ret))].
Qed.
End Nonce.
End QcGo.
Module QcGp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQo QbR4 QbRB QbRC QcGo QbR9 QZ QU Qww QcGl QcB Qkq QbJ QBa QQ QG QcU Qae QJ Qaj Qab Qac QY QaV Qaq QcF QcGm Qbs QaU QT Qao Qad.
Open Scope N_scope.
Import Qb8y.
Local Example finish_body:YoE(strlit "create_finish")=Yh guestFn_create_finish.
Proof. vm_compute;reflexivity. Qed.
Import QaM QdV QaH.
Section Registration.
Context {F:Type}(entry:state 64 F)(lower:N) (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N) (owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition YhoE:=forall s ls rt child z,caller_path(YoX(strlit "process_message"))Yfp s creation_body entry ->reached creation_body entry Yfp s ->QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Yco ls rt ->let call:=set_locals ls(dec_clock s)in Ya call(strlit "msg")msg ->evaluate(Yco,call)=(Some(panSem.Return(ValWord child)),z) ->lower<=clock z ->reg call ->(forall a,watch a ->memory call a=memory entry a) ->reg z/\forall a,watch a ->memory z a=memory call a.
Definition YhoF:=forall q args s child ls rt r z,reached creation_body entry q s ->YN q(strlit "state_restore")args ->QJ.entry_call s(strlit "state_restore")args child ls rt ->let call:=set_locals ls(dec_clock s)in evaluate(child,call)=(r,z) ->Yah r ->lower<=clock z ->reg call ->reg z/\forall a,watch a ->memory z a=memory call a.
Definition YhoG:=YhoE/\YhoF.
Definition YhoH(call:state 64 F)ptr:=exists finish install last val,reached creation_body entry(Yh guestFn_create_finish)finish/\ reached(Yh guestFn_create_finish)finish YET install/\ evaluate(YET,install)=(Some(panSem.Return val),last) /\ reached YET install(Yh guestFn_set_code)call/\ Yn install ptr/\Yf1e install call ptr/\Ya install(strlit "msg")msg/\ w2n msg+176<=w2n ptr/\forall a,watch a ->memory install a=memory entry a.
Definition YhoI:=YhoG/\ (forall site fin hp len value,reached creation_body entry(Yh guestFn_set_code)site ->YhoH site hp ->Ya site(strlit "code")hp ->Ya site(strlit "code_len")len ->w2n len<=65536 ->w2n hp+w2n len<=w2n Yy ->evaluate(Yh guestFn_set_code,site)=(Some(panSem.Return value),fin) ->lower<=clock fin ->reg site ->reg fin/\forall a,watch a ->memory fin a=memory site a).
Theorem YhoJ last val:mapped entry ->evaluate(creation_body,entry)=(Some(panSem.Return val),last) ->lower<=clock last ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->Yiq entry(strlit "evm_empty") -> (forall s t fr,reached creation_body entry QaH.Yco s ->evaluate(QaH.Yco,s)=(Some(panSem.Return(ValWord fr)),t) ->YH fr) ->Ya entry(strlit "msg")msg ->storage_before entry tx fence -> (forall(s t:state 64 F),mapped s ->Yx s=Yx entry ->memaddrs s=memaddrs entry ->be s=be entry -> (forall key,Yl entry msg 32=Word key ->Ya s(strlit "target")key) ->evaluate(Yuw(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->reg s ->Yho9 t bs tx msg fence first owns/\reg t/\forall a,watch a ->memory t a=memory s a) ->YhoA entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch ->YhoI ->reg entry ->reg last/\forall a,watch a ->memory last a=memory entry a.
Proof.
intros M Run Time Owned Room Before Empty Place Msg Storage Mark Nonce((Process&Restore) &Install)Init.
set(P:=fun s:state 64 F=>reg s/\forall a,watch a ->memory s a=memory entry a).
assert(Same:forall s t,Yj t=Yj s ->P s ->P t).
{ intros s t E(R&W);split;[exact(Ygz s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)). }
assert(Heap:forall s,P s ->exists h,Yn s h/\alignment.aligned 3 h/\w2n h<=w2n Yy).
{ intros s((G&_) &_);destruct G as(h&old&fresh&warm&Ptr&Al&Max&_);exists h;auto. }
assert(Transfer:forall s t h,mapped s ->table_heap_frame s t h h ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->P s ->P t).
{ intros s t h Ms Fr A I(R&W);split;[exact(Yhr s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr A I)|].
pose proof(proj1 R)as(h0&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(table_heap_before _ _ _ _ Fr)as Eq;pose proof(eq_trans(eq_sym Ptr)Eq)as Ident;injection Ident as<-.
intros a K;rewrite(table_older_words _ _ _ _ Fr);[exact(W a K)|pose proof(Before a K);pose proof(Fits packet bytes Owned);lia]. }
assert(Move:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E D B Ps;destruct(Heap _ Ps)as(h&Ptr&Al&Max).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
apply(Transfer s t h Ms);[constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact D|exact B|intros a _;now rewrite Mem]|now rewrite Gl|now rewrite Gl|exact Ps]. }
refine(Yho3 entry last val P M Run Same Move _ Empty Heap Transfer _ _ Place msg tx fence(fun s=>Yho9 s bs tx msg fence first owns)Msg Storage _ _ _(conj Init(fun _ _=>eq_refl))).
- intros s v Ms(R&W);split;[exact(Yho4 s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ v Ms Owned Room R)|exact W].
- intros q args Here s child ls rt r z At(R&W)Enter E Flow.
pose proof(YbD creation_body entry q s(strlit "state_restore")args child ls rt At Here Enter)as Visit.
pose proof(YaP _ _ _ _ Visit)as T;rewrite Run,E in T;cbn[snd]in T.
destruct(Restore q args s child ls rt r z At Here Enter E Flow ltac:(lia) (Ygz s(set_locals ls(dec_clock s))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R))as(Rt&Keep).
exact(conj Rt(fun a K=>eq_trans(Keep a K)(W a K))).
- intros q args s body ls rt r z child message Original BoundMsg Here At Ps Active Fr Enter E Flow.
unfold Ya in Original,Msg;rewrite Msg in Original;injection Original as<-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Fn:body=Yh guestFn_create_finish).
{ rewrite(YEV _ _ _ _ _ _(proj1 Ms)Enter).
exact finish_body. }
subst body;set(call:=set_locals ls(dec_clock s))in*.
pose proof(YbD creation_body entry q s _ args _ ls rt At Here Enter)as Visit.
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
+destruct(Yg6m P child Fr Move Heap Transfer call z ret Ms Active(Same s call eq_refl Ps)E)as(len&site&done_&Path&Narg&Small&MsgSlot&Act&ExecInit&Exec&Close).
apply Close;pose proof(reached_trans _ _ _ _ _ _ Visit Path)as To.
assert(R:reg done_/\forall a,watch a ->memory done_ a=memory site a).
{ refine(Yg6S site done_ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch len _(path_mapped _ _ _ _ M To)Owned Room Before Narg Small _ Exec I(proj1 ExecInit)).
intros x fin hp v Step Code Len Range Ptr Addr Rx Ex.
pose proof(reached_trans _ _ _ _ _ _ To Step)as AtSet.
pose proof(YaP _ _ _ _ AtSet)as T;rewrite Run,Ex in T;cbn[snd]in T.
refine(Install x fin hp len v AtSet _ Code Len Small Range Ex ltac:(lia)Rx).
exists call,site,done_,ret;refine(conj Visit(conj Path(conj Exec(conj Step(conj Ptr(conj Addr(conj _(conj _(proj2 ExecInit))))))))).
- unfold Ya;rewrite MsgSlot;exact BoundMsg.
- pose proof(proj1(proj1 ExecInit))as(h&os&fs&ws0&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(eq_trans(eq_sym H)Ptr)as Equal;injection Equal as<-;pose proof(Bounds packet bytes Owned);lia. }
exact(conj(proj1 R)(fun a K=>eq_trans(proj2 R a K)(proj2 ExecInit a K))).
+change(tag=strlit "EvmErr")in Flow;subst tag.
exact(Yg6r P child Fr Move Heap Transfer call z err Ms(conj(Same s call eq_refl Ps)Active)E).
- intros s t Ms Data Dom Byte Named Eval(Rs&Old);destruct(Mark s t Ms Data Dom Byte Named Eval Rs)as(Key&Rt&Keep).
exact(conj(conj Rt(fun a W=>eq_trans(Keep a W)(Old a W)))Key).
- intros s t At Key(Rs&Old)Eval;pose proof(YaP _ _ _ _ At)as T;rewrite Run,Eval in T;cbn[snd]in T.
destruct(YhoD entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch s t(path_mapped _ _ _ _ M At)At ltac:(lia)Key Rs Owned Room Before Nonce Eval)as(Rt&Keep).
exact(conj Rt(fun a W=>eq_trans(Keep a W)(Old a W))).
- intros s ls rt fr z Path At Enter Name(R&W)Ev.
pose proof(YbD creation_body entry Yfp s(strlit "process_message") [Var Local(strlit "msg")]Yco ls rt At ltac:(split;reflexivity)Enter)as Inside.
pose proof(YaP _ _ _ _ Inside)as Cut;rewrite Run,Ev in Cut;cbn[snd]in Cut.
destruct(Process s ls rt fr z Path At Enter Name Ev ltac:(lia) (Ygz s(set_locals ls(dec_clock s))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R)W)as(Rt&Cells).
exact(conj Rt(fun a Wa=>eq_trans(Cells a Wa)(W a Wa))).
Qed.
End Registration.
End QcGp.
Module QcGq.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QBa Qb4C Q7L QTc Qj5 QcB QT QG QQ QJ Qaf Qac Qas QaC QbU.
Open Scope N_scope.
Import SourceSemantics.
Import Qb3p Qai Qd3 Qan Qhp QhG QY QU.
Import panProps.
Import Qb3n Qah Qkf.
Import finite_map.
Import string.
Import mlstring.
Import QbG QFk Qb4E Qd6 Qbs.
Import panLang.
Import QfZ Q0j Qb3q Qdu.
Theorem creation_read_cold_return(body:prog 64)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val:YWY body ->Ye8 Yme(phrase_tree_check YU3 Y9S 7)body=true ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let registered:=fun s=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->wrapper_packet_origin start lower body en msg packet ->reached QG.entry_call start body en ->evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (exists key,Ya en(strlit "addr")key/\Yca 20 owns key) ->Yep4 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch body ->registered en ->Yv7 en tx fence ->Yv7 mid tx fence/\registered mid/\forall a,watch a ->memory mid a=memory en a.
Proof.
intros Source Checked D start registered U P Nib Sponge Pl Root At Run Cut Room Before Sub Key Updates Init Storage.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Protect:owns(n2w 88)(w2n bs+80-88)).
{ apply Sub;left;left;left;unfold YbC;right;right;right;right;right;auto. }
refine(Yep8 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch Room(Sub _ _(or_intror(conj eq_refl eq_refl)))Before body Checked(fun s=>Yv7 s tx fence)mid val _ _ _ Me Run Cut Updates Init Storage).
- intros s z h top Reg Frame Q.
pose proof(proj1 Reg)as(h0&os&fs&ws0&Ptr&_&_&_&_&Fm&Ff&Fh&_).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as<-.
refine(Yemu s z bs tx msg fence first owns(proj1 Reg)Protect Q(table_memory_domain _ _ _ _ Frame)(table_byte_order _ _ _ _ Frame)(table_transaction_pointer _ _ _ _ Frame)_).
intros a L H;apply(table_older_words _ _ _ _ Frame);lia.
- intros site f args x child ls rt r z ->;exact(YepS body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Source Me Sub Key site args x child ls rt r z).
- intros child x z v Kind To Ev End Reg Q.
destruct(proj2 Updates child x z v Kind To Ev End Reg)as(Rz&_).
pose proof(proj1 Reg)as(h&os&fs&ws0&Ptr&_&Max&TxLo&_&Fm&Ff&Fh&_&Ts&_).
pose proof(proj1 Rz)as(h0&os0&fs0&ws1&_&_&_&_&_&_&_&_&_&TsZ&_).
pose proof(reached_trans _ _ _ _ _ _ At To)as Visit.
destruct(wrapper_path_nibble input ctxt s0 k lower body en msg packet child x pl D Root To Nib)as(nib&Bound&Gap).
pose proof(YJ _ _(proj1 M)_ _ Visit)as Code.
refine(Yemu x z bs tx msg fence first owns(proj1 Reg)Protect Q(proj1(evaluate_invariants _ _ _ _ Ev))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Ev))))(eq_trans TsZ(eq_sym Ts))_).
intros a L H;destruct Kind as[->| ->].
+apply(YkF x z a v Code);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia)Bound);try assumption;lia.
+apply(YEN x z a v Code);[|exact Ev].
apply(YE0 input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia)Bound);try assumption;lia.
Qed.
Theorem deployable_storage_return input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let body:=Yh guestFn_account_deployable in let registered:=fun s=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->wrapper_packet_origin start lower body en msg packet ->reached QG.entry_call start body en ->evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (exists key,Ya en(strlit "addr")key/\Yca 20 owns key) ->Yep6 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch ->registered en ->Yv7 en tx fence ->Yv7 mid tx fence/\registered mid/\forall a,watch a ->memory mid a=memory en a.
Proof.
apply(creation_read_cold_return(Yh guestFn_account_deployable)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val(or_introl eq_refl)deployable_body_checked).
Qed.
End QcGq.
Module QcGr.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QBa Qb4C Q7L Qj5 QcB QT QG QQ QJ Qaf Qac Qat Qas QaC QbU.
Open Scope N_scope.
Import SourceSemantics.
Import Qb3p Qb3o Qai Qd3 Qan Qhp QhG QY QU.
Import panProps.
Import Qb3n Qah Qkf.
Import finite_map.
Import string.
Import mlstring.
Import QFk QcGq Qd6 Qbs.
Import panLang.
Import QfZ Q0j Qdu Qb3q.
Local Abbreviation getter:=(Yh guestFn_get_account).
Example nonce_getter_checked:Ye8 Yme(phrase_tree_check YU3 Y9S 7)getter=true.
Proof. vm_compute;reflexivity. Qed.
Theorem nonce_getter_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word 64->Prop)en mid val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let reg:=fun s=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet) -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (forall a,watch a ->exists b len,owns b len/\YC b len a) ->Ya en(strlit "addr")key ->Yca 20 owns key ->reg en ->Yv7 en tx fence ->Yv7 mid tx fence/\reg mid/\forall a,watch a ->memory mid a=memory en a.
Proof.
intros D start reg U P Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Addr Operand Init Cold.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
refine(creation_read_cold_return getter input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val(or_intror(or_introl eq_refl))nonce_getter_checked D U P Nib Sponge Bl Origin Root Run Time Room(fun a W=>proj2(Range a W))Sub(ex_intro _ key(conj Addr Operand))_ Init Cold).
split;[exact(Y9O getter en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch(or_intror(or_introl eq_refl))Me Sub Covered(ex_intro _ key(conj Addr Operand)))|].
intros body x z v Kind At Ev Cut R.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet body x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(YJ _ _(proj1 M)_ _ To)as C.
split.
- exact(account_witness_mode false body input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns Kind ltac:(apply Sub;left;left;left;right;right;right;right;right;auto)D To Bound ltac:(lia)ltac:(lia)ltac:(lia)U P R Ev Cut).
- destruct(proj1 R)as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
intros a W;destruct(Range a W);pose proof(Fits packet(w2n stop-w2n packet)(Sub _ _(or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
+apply(YkF x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
+apply(YEN x z a v C);[|exact Ev].
apply(YE0 input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
Qed.
End QcGr.
Module QcGs.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QBa Qb4C Q7L Qj5 QcB QT QG QQ QJ Qaf Qac Qat Qas QaC QbU.
Open Scope N_scope.
Import SourceSemantics.
Import Qb3p Qb3o Qai Qd3 Qan Qhp QhG QY QU.
Import panProps.
Import Qb3n Qah Qkf.
Import finite_map.
Import string.
Import mlstring.
Import QFk Qd6 Qbs.
Import panLang.
Import QfZ Q0j Qdu Qb3q.
Local Abbreviation getter:=(Yh guestFn_get_account).
Import QcGr Q7L.
Local Abbreviation pre_getter:=(Yh guestFn_get_pre_state_account).
Import Qdu Q7L.
Local Example pre_getter_checked:Ye8 Yme(phrase_tree_check YU3 Y9S 7)pre_getter=true.
Proof. vm_compute;reflexivity. Qed.
Theorem registered_account_read_updates body(reader:body=getter \/body=pre_getter)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word 64->Prop)en mid val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower body en msg packet ->reached QG.entry_call start body en ->evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet) -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (forall a,watch a ->exists b len,owns b len/\YC b len a) ->Ya en(strlit "addr")key ->Yca 20 owns key ->Yep4 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch body.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Addr Operand.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
split;[exact(Y9O body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch(or_intror reader)Me Sub Covered(ex_intro _ key(conj Addr Operand)))|].
intros sub x z v Kind At Ev Cut R.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower body en msg packet sub x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(YJ _ _(proj1 M)_ _ To)as C.
split.
- exact(account_witness_mode false sub input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns Kind ltac:(apply Sub;left;left;left;right;right;right;right;right;auto)D To Bound ltac:(lia)ltac:(lia)ltac:(lia)U P R Ev Cut).
- destruct(proj1 R)as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
intros a W;destruct(Range a W);pose proof(Fits packet(w2n stop-w2n packet)(Sub _ _(or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
+apply(YkF x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
+apply(YEN x z a v C);[|exact Ev].
apply(YE0 input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
Qed.
Theorem YhoK body(reader:body=getter \/body=pre_getter)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word 64->Prop)en mid val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let reg:=fun s=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower body en msg packet ->reached QG.entry_call start body en ->evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet) -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (forall a,watch a ->exists b len,owns b len/\YC b len a) ->Ya en(strlit "addr")key ->Yca 20 owns key ->reg en ->reg mid/\forall a,watch a ->memory mid a=memory en a.
Proof.
intros D start reg U P Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Addr Operand Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
refine(proj2(Yep8 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch Room(Sub _ _(or_intror(conj eq_refl eq_refl))) (fun a W=>proj2(Range a W))body ltac:(destruct reader as[->| ->];[exact nonce_getter_checked|exact pre_getter_checked]) (fun _=>True)mid val ltac:(intros;exact I)ltac:(intros;exact I)ltac:(intros;exact I)Me Run Time _ Init I)).
exact(registered_account_read_updates body reader input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val key D U P Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Addr Operand).
Qed.
Theorem YhoL input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word 64->Prop)en mid val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let reg:=fun s=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet) -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (forall a,watch a ->exists b len,owns b len/\YC b len a) ->Ya en(strlit "addr")key ->Yca 20 owns key ->reg en ->reg mid/\forall a,watch a ->memory mid a=memory en a.
Proof. apply(YhoK getter(or_introl eq_refl)). Qed.
End QcGs.
Module QcGt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QcB QQ Qae QJ Qab Qbs QT Qad.
Open Scope N_scope.
Import QbAb Qb3i QbU Qb2.
Import alignment.
Theorem YhoM {F}(s t:state 64 F)bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns hp top lo:let reg:=fun st extra=>YbE st bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes in mapped s ->reg s owns ->owns(n2w 88)(w2n bs+80-88) ->Yn s hp ->Yn t top ->aligned 3 top ->88<=w2n hp ->w2n hp+32<=w2n top<=w2n Yy ->lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->reg t(Yaj owns hp top).
Proof.
intros reg M Init Prefix H T Al Base Span L F0 Ix Names Dom Byte Mem.
pose proof(proj1 Init)as(mark&old&fresh&warm&Ptr&A&Max&_).
unfold Yn in Ptr;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp))in H;rewrite H in Ptr;injection Ptr as<-.
  set(u:=set_memory(fun a=>if w2n a<? lo then memory t a else memory s a)s).
assert(Iu:reg u owns).
{ refine(Yeo8 false s u bs pl rows count bo arr tx log buf ws dir floor packet bytes msg fence first hp hp lo owns Prefix M Init H H A(conj(N.le_refl _)Max)L F0 Ix(fun _ _=>eq_refl)eq_refl eq_refl _).
intros a Above End;change((if w2n a<? lo then memory t a else memory s a)=memory s a).
destruct(N.ltb_spec(w2n a)lo);[lia|reflexivity]. }
split.
- refine(Y8P u t bs tx msg fence first hp top owns _ _(proj1 Iu)H T Al ltac:(lia) (Names _(or_introl eq_refl)) (Names _(or_intror(or_introl eq_refl)))Dom Byte _).
+intros b len[B|[-> ->]];[now left|right;lia].
+intros a End;change(memory t a=(if w2n a<? lo then memory t a else memory s a)).
destruct(N.ltb_spec(w2n a)lo);[reflexivity|now apply Mem].
- exact(proj2(Yeo8 false s t bs pl rows count bo arr tx log buf ws dir floor packet bytes msg fence first hp top lo owns Prefix M Init H T Al ltac:(lia)L F0 Ix Names Dom Byte Mem)).
Qed.
End QcGt.
Module QcGu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbRC QcGo QbR9 QU QcGl QcB Qkq QBa QQ QG QcU Qae QJ Qab Qac QY QaV QcF Qbs QT Qao Qad.
Open Scope N_scope.
Import QlD QcGp QcGt Q69 QJi Q3d Qan Qkf QbU.
Import alignment.
Section Hash.
Context {F:Type}(entry:state 64 F)(lower:N) (bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N) (owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s extra:=(YbE s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).
Definition YhoN:=YhoG entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch/\ forall call site fin hp ptr len value,reached creation_body entry(Yh guestFn_set_code)call ->YhoH entry msg watch call ptr ->reached(Yh guestFn_set_code)call Yjj site ->Yn call hp ->Ya site(strlit "h")hp ->aligned 3 hp ->Ya site(strlit "code")ptr ->Ya site(strlit "code_len")len ->FLOOKUP(locals site)(strlit "addr")=FLOOKUP(locals call)(strlit "addr") ->w2n len<=65536 ->w2n ptr+w2n len<=w2n Yy ->let top:=Yab hp(n2w 32)in w2n hp+32<=w2n top ->Yn site top ->evaluate(Yjj,site)=(Some(panSem.Return value),fin) ->lower<=clock fin ->reg site(Yaj owns hp top) ->reg fin(Yaj owns hp top) /\forall a,watch a ->memory fin a=memory site a.
Theorem YhoO start:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start creation_body entry ->owns(n2w 88)(w2n bs+80-88) ->owns packet bytes ->w2n YG<=w2n bs ->w2n YG<=floor ->w2n YG<=w2n arr+128 -> (forall a,watch a ->w2n YG<=w2n a/\w2n a+8<=w2n packet) ->YhoN ->YhoI entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch.
Proof.
intros M Base Root Prefix Owned Bfloor Floor Ifloor Watches(Other&Updates);split;[exact Other|].
intros call fin ptr len value Path Origin Code Len Small Range Run Cut Init.
pose proof(reached_trans _ _ _ _ _ _ Root Path)as To.
pose proof(path_mapped _ _ _ _ M To)as Mc.
pose proof(proj1 Init)as(hp&os&fs&ws0&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(Fits packet bytes Owned)as Fit.
destruct(YfrB call fin hp len _ _ _ value Mc Ptr Max Len(YfrE start call M Base To)Run)as(site&last&Visit&Hash&Size&Names&H&Room&Keys&Dom&Byte&Mem&Exec&Last).
set(top:=Yab hp(n2w 32))in*.
assert(Group:reg site(Yaj owns hp top)).
{ refine(YhoM call site bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns hp top(w2n YG)Mc Init Prefix Ptr H(Ymf _ _)ltac:(lia)Room Bfloor Floor Ifloor Keys Dom Byte Mem). }
assert(Cut':lower<=clock last)by(pose proof(YaP _ _ _ _ Visit)as T;rewrite Run,Exec in T;cbn[snd]in T;lia).
destruct(Updates call site last hp ptr len value Path Origin Visit Ptr Hash Al ltac:(unfold Ya;rewrite Names by discriminate;exact Code)Size(Names(strlit "addr")ltac:(discriminate)ltac:(discriminate))Small Range(proj1 Room)H Exec Cut' Group)as((Gr&Cat) &Keep).
split.
- refine(Ygz last fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Last(conj _ Cat)).
exact(Yd3 last bs tx msg fence first _ owns(fun b n R=>or_introl R)Gr).
- intros a W;rewrite(f_equal(fun x=>memory x a)Last:memory fin a=memory last a),(Keep a W);apply Mem;pose proof(Watches a W);lia.
Qed.
End Hash.
End QcGu.
Module QcGv.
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
Open Scope N_scope.
Import alignment.
Import Qas Qau Qfw Qae QaT Qa8 QT QJ QaP Qit QdB QcB Q0i Qab QIq QHR Qww.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Definition commit_rows {F}(s:state 64 F)tx fence:=storage_before s tx fence/\exists hp,Yn s hp/\YRr s tx hp.
Import QbLd.
End QcGv.
Module QZm.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qb0b QeX Qbc Qaj QT Qaf Qac QQ QN QJ Qab.
Local Abbreviation destroy:= (Yh guestFn_destroy_storage).
Local Abbreviation mark:= (Yh guestFn_htab_set).
Local Abbreviation make_key:= (Yh guestFn_sk_make).
Local Abbreviation del:= (Yh guestFn_jdel).
Local Opaque evaluate Yi guestAst arithmetic_reader Yh.
Theorem YhoP {F}(en t:state 64 F)(P:state 64 F->Prop)ret:mapped en ->evaluate(destroy,en)=(Some(panSem.Return ret),t) -> (forall s z,Yj z=Yj s ->P s ->P z) -> (forall s z,mapped s ->Yx z=Yx s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z) -> (forall b u v value,(b=mark \/b=make_key \/b=del) ->reached destroy en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->P u ->P v) ->P en ->P t.
Proof.
intros M Run Lift Same Step Start.
destruct destroy_directory_checks as(Control&Mark&Make&Delete).
assert(Calls:Yyg destroy en P destroy_callee).
{ intros f vs body ls sh Allowed Lookup u v value Visit Eval Inv.
apply(Lift v(Yj v)eq_refl).
pose proof(Lift(Yj u)u eq_refl Inv)as Iu.
unfold destroy_callee in Allowed;repeat rewrite orb_true_iff in Allowed.
destruct Allowed as[[[Pure|W]|W]|W].
- destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_).
exact(Same u v(path_mapped _ _ _ _ M Visit) (@Yb3 F 10 f Pure vs body ls sh Lookup u v _(YJ _ _(proj1 M)_ _ Visit)Eval)D B Iu).
- apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup;rewrite Mark in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
exact(Step mark u v value(or_introl eq_refl)Visit Eval Iu).
- apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup;rewrite Make in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
exact(Step make_key u v value(or_intror(or_introl eq_refl))Visit Eval Iu).
- apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup;rewrite Delete in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
exact(Step del u v value(or_intror(or_intror eq_refl))Visit Eval Iu). }
apply(Lift(Yj t)t eq_refl).
exact(YNu destroy en P(proj1 M)(fun _=>false)destroy_callee Calls ltac:(intros p No;discriminate No)destroy Control en t _(reached_root _ _)Run Logic.I(Lift en(Yj en)eq_refl Start)).
Qed.
End QZm.
Module QcGw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX Qae.
Import SourceSemantics.
Import Qbl QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qhf QbY Qab Qbh Qau Qfw Qa0 Qa8 Qat.
Import alignment.
Import QcP QbG QbC Qdi QaC.
Import Qsz QoL QaK Qgm Qg7 ProtectedGlobal.
Import Qas QST QaQ Qb8X Qb8Y Qb8Z QHl QmE Qsj.
Local Opaque Yi evaluate.
Import Qkx Qo0.
Theorem YhoQ {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns spec tab ret:let regular:=YdF(YbC bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->Y7 s bs tx msg fence first owns ->Ym6 s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yl s tx(record_offset spec)=Word tab ->mapped s ->Ya s(strlit "t")tab ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) -> (ret=ValWord(n2w 1) ->forall hp r,Yn s hp ->YaV s tx spec r ->Ybi s hp r ->YDv s r) ->Y7 t bs tx msg fence first owns/\Ym6 t bs pl rows n bo arr tx log buf cell dir floor packet bytes/\ forall b len a,owns b len ->YC b len a ->memory t a=memory s a.
Proof.
intros reg Cover Tables Cat Spec Mut Slot M Arg Run Links.
destruct(Yf0K s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first transaction_fields spec tab ret owns Cover Tables Spec Slot M Arg Run Links)as(After&Words&_).
split;[exact After|split;[|exact Words]].
destruct Tables as(hp&os&fs&ws&Hp&Align&Lim&BsEnd&TxEnd&Fence&Msg&Top&Bs&Ts&Bl&Tr&Warm&Gr&Unique&Bounds).
destruct Cat as(h&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Packet&Gap).
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
assert(OS:os=old).
{ apply(Ywq s hp hp bs _ os old Bl B);intros q I.
- exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl I)))). }
assert(FS:fs=fresh).
{ apply(Ywq s hp hp tx _ fs fresh Tr T);intros q I.
- exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror I)))). }
subst os fs;rewrite map_app in Unique;apply NoDup_app_remove_r in Unique.
destruct(Ybq s tx _ _ spec T Spec)as(pre&r&post&Eq&Bind).
assert(R:List.In r fresh)by(rewrite Eq;apply in_or_app;right;now left).
pose proof(in_or_app old fresh r(or_intror R))as I.
pose proof(proj1(proj1 Group r I))as Live.
pose proof Bind as((_&At) &_);rewrite Slot in At;injection At as Addr.
assert(ArgR:Ya s(strlit "t")(Yq r))by(congruence).
destruct(Yf0M s t hp dir parts records zones r index bs tx(old++fresh)(w2n hp)ret M Dir(YeDR _ _ _ _ _ _ _ Dir(N.le_refl _)) (Sep r I)I Name Ready Apart Live ArgR Run)as(DirT&IxT&NameT&ReadsT).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Fit:w2n tx+72<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(New:YYX t hp(Yq r)(Yau r)(table_stride r)(table_arrays_at r)).
{ destruct(classical_dec(ret=ValWord(n2w 1)))as[Ok|Miss].
- exact(proj1(Yd4W s t hp r ret Live(Links Ok hp r Hp Bind Live)(proj1 M)ArgR Run)).
- pose proof(YaXt s t ret(proj1 M)Run Miss)as E.
destruct Live as(L&W&Wide&Content);apply(Yma s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl Dom Byte).
intros;now rewrite(f_equal(@memory 64 F)E:memory t=memory s). }
assert(GroupT:Ydd t hp reg(old++fresh)).
{ assert(E:old++fresh=(old++pre)++r::post)by(rewrite Eq,<-app_assoc;reflexivity).
rewrite E in Unique,Group|-*.
exact(proj1(Yd3V s t hp reg(old++pre)r post Group Unique Dom Byte(YwH s t r hp ret Live(proj1 M)ArgR Run)New)). }
exists hp,parts,records,zones,old,fresh,index.
split;[exact(proj1 DirT)|split;[exact DirT|split]].
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply(Words bs 80 a);[apply Cover;left;left;left;auto|exact C]]|exact B].
intros row Irow;apply in_app_or in Irow as[Old|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ Old)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 Fit);[|split;[exact Dom|intros a C;apply(Words tx 72 a);[apply Cover;left;right;auto|exact C]]|exact T].
intros row Irow;unfold tx_rows in Irow;cbn[List.In]in Irow;repeat destruct Irow as[<-|Irow];try contradiction;reflexivity|| (vm_compute;discriminate).
+split;[exact GroupT|split].
*exact(Yf0L s t hp tx old fresh reg r spec ret Group Unique T R Spec Bind Mut Strong(or_intror(conj eq_refl eq_refl))Fit(proj1 M)ArgR Run).
*exact(conj Sep(conj NameT(conj Width(conj Start(conj IxT(conj Apart(conj Scratch(conj Safe(conj Floor(conj Bound(conj Regions(conj Packet Gap)))))))))))).
Qed.
End QcGw.
Module QcGx.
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
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qas Qau QbG Qa0 Qat Qfw Qae QaK QaC QaT Qa8 QU QQ QT QJ QZ QaP Qb2 QaE Qit QdB Qac Qab Qkq Qb4F QHR QbU.
Import Qdv QbLe Qb8p QcGw Qb0R QcB Qbs Qkf.
Local Abbreviation del:=(Yh guestFn_jdel).
Theorem YhoR {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec dst key rv:let base:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbE st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in mapped s ->(forall b len,base b len ->owns b len) ->YbF s log ->YbX bs tx log bo arr floor ->w2n msg+176<=w2n packet ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yl s tx(record_offset spec)=Word dst ->Yf1C s dst ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->reg s ->evaluate(del,s)=(Some(panSem.Return rv),t) ->reg t/\forall b len a,owns b len ->YC b len a -> ~(w2n log<=w2n a<w2n log+YP) ->memory t a=memory s a.
Proof.
intros base reg M Base(J&Cap) (Before&Bo&Arr&Tx&Floor)Room Spec Mut Slot Linked Tab Key R Run.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Ali&Max&BL&TL&MF&Ff&Fh&_&Ts&_&_&_&_&_&Bounds).
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len B;apply Base;now left).
assert(Tables:Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by(exact(Yd3 s bs tx msg fence first owns _ Cover(proj1 R))).
destruct(Yeat del s s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first dst key rv M Tables Before ltac:(lia)J Cap Tab Key(reached_root _ _)Run)as[Early|(en&last&v&At&Del&Frame&_&Arg&_&Fields&_&hp&top&H&Next&Al&Span&Bs&Txs&Acc&Ix&Dom&Byte&Journal)].
- pose proof(f_equal fst Early:memory t=memory s)as Mem;pose proof(f_equal snd Early:globals t=globals s)as Gl.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Fr:table_heap_frame s t h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Ali|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact D|exact B|intros;now rewrite Mem]. }
split;[refine(Yhr s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M R(Base _ _(or_intror(conj eq_refl eq_refl)))Room Fr _ _);now rewrite Gl|intros;now rewrite Mem].
- pose proof(eq_trans(eq_sym Ptr)H)as Equal;injection Equal as<-.
assert(Older:Yyo s en h log)by(intros a Fit Out;exact(Journal a(or_introl Fit)Out)).
assert(Own:owns log YP)by(apply Cover;left;left;unfold YbC;right;right;right;left;right;auto).
assert(Names:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)nm=FLOOKUP(globals s)nm)by(intros nm[<-|[<-|[<-|[<-|[]]]]];assumption).
pose proof(YepU s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top M R H Next Al Span Before ltac:(lia)ltac:(lia)ltac:(lia)Own Names Dom Byte Older)as Ren.
assert(Fit:record_offset spec+8<=72)by(unfold tx_rows in Spec;cbn[List.In]in Spec;repeat destruct Spec as[<-|Spec];try contradiction;vm_compute;discriminate).
pose proof(eq_trans(Fields _ Fit)Slot)as Field.
pose proof(Yfqk s en bs tx msg fence first owns h top spec dst log(proj1 R)H Next(proj1 Span)Own Spec Slot Linked Dom Byte Older)as Link.
destruct(YhoQ en last bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns spec dst v Cover(proj1 Ren)(proj2 Ren)Spec Mut Field(path_mapped _ _ _ _ M At)Arg Del)as(G&C&Words).
+intros _ h0 row H0((_&Sel) &_)Ready;exact(Link _ row H0 ltac:(congruence)Ready).
+split;[exact(Ygz last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(conj G C))|].
intros b len a O Cell Away;rewrite(f_equal(fun z=>memory z a)Frame:memory t a=memory last a),(Words b len a O Cell).
apply Older;[destruct(Bounds b len O)as(_&_&Hi);destruct Cell;lia|exact Away].
Qed.
End QcGx.
Module Q4b.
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
Import Qay QZ.
Open Scope N_scope.
Import alignment.
Import Qau QbO Qa0 QeN Qat Qfw Qae QaT Qa8 QQ QT QJ QZ QaP QkK Qel Qbi QaQ Qit QdB Qbl QbC Qdi Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT Qaa Qit QQ Qab QJ Qat Qae.
Open Scope N_scope.
Import Qbi Qbl QbC Qdi Qa0 Qa8 QaQ Qqv Qln QBR QVG QcB.
Theorem YhoS {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns p len:mapped s ->YbE s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes -> (p=buf/\len=64 \/p=YD bs/\len=52/\w2n p+52<=w2n arr+128) ->w2n bs+80<=w2n p ->w2n p+len<=w2n tx ->owns p 64 ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n p \/w2n p+len<=w2n a ->memory t a=memory s a) ->YbE t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes.
Proof.
intros M(Tables&hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Packet&IX)Choice Before After Own G Dom Byte Write.
pose proof Tables as(h&os&fs&ws&Ptr&Al&Max&Bl&Tr&Fence&Msg&Top&_).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Stop:Yn t hp)by(unfold Yn;rewrite G;exact H).
assert(Size:len<=64)by(destruct Choice as[[_ ->]|[_[->_]]];lia).
assert(WordFrame:forall b n a,YU b n p len ->YC b n a ->memory t a=memory s a).
{ intros b k a Far[L U];apply Write;destruct Far;[left|right];lia. }
destruct(YAq s bs tx msg fence first hp owns Tables H)as(os0&fs0&ws0&Block&Tx&Warm&Gr&Recover).
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,YV r b n ->YC b n a ->memory t a=memory s a).
{ intros r I b k a Seg C;apply(WordFrame b k a);[|exact C].
destruct(proj2(proj1 Gr r I)p 64 b k Own Seg);unfold YU;[right|left];lia. }
assert(BoEq:old=os0).
{ apply(YhX s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(YhX s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs/\n=80 \/b=tx/\n=72 \/b=msg/\ n=176) ->YC b n a ->memory t a=memory s a).
{ intros b k a[[-> ->]|[[-> ->]|[-> ->]]] [L U];apply Write;[left|right|right];lia. }
assert(Full:Y7 t bs tx msg fence first owns).
{ apply(Recover t hp Stop Al(conj(N.le_refl _)Max)ltac:(now rewrite G)ltac:(now rewrite G)Dom Byte).
intros a[C|[C|[C|(r&base&k&I&S&C)]]];[apply(FKeep _ _ _(or_introl(conj eq_refl eq_refl))C)|apply(FKeep _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))C)|apply(FKeep _ _ _(or_intror(or_intror(conj eq_refl eq_refl)))C)|exact(RowWords r I base k a S C)]. }
pose proof Regions as(Bs&TxR&Pivot&Buf&Key).
assert(Protected:YcL parts records zones p len)by(destruct Choice as[(-> & ->)|(-> & -> &_)];assumption).
assert(Dt:YcW t hp dir parts records zones).
{ destruct Protected as(Cover&Rows&Zones);pose proof Dir as(_&_&_&_&_&C).
eapply(Yp7 s t hp hp dir parts parts records zones Dir M Dom Byte Stop(N.le_refl _) (or_introl eq_refl)ltac:(now rewrite G)).
intros b k Piece a W;exact(WordFrame b k a(YCS s hp dir parts records zones p len C Cover Rows Zones b k Piece)W). }
assert(Move:forall r,YaD s hp r ->(forall b k a,YV r b k ->YC b k a ->memory t a=memory s a) ->YaD t hp r).
{ intros r(Base&W&Wide&Live)Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Yf8 s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl Dom Byte Kept). }
assert(Ix:YaD t hp index).
{ apply(Move index Ready);intros b k a S W;apply(WordFrame b k a);[|exact W].
destruct Choice as[(-> & ->)|(-> & -> &E)].
- destruct(Scratch buf 64 b k(conj eq_refl eq_refl)S);[right|left];lia.
- right;pose proof(Ydo s hp index b k Ready S);lia. }
split;[exact Full|exists hp,parts,records,zones,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity].
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
- eapply Ylx;[exact Group|reflexivity|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _(or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _(or_introl I)))].
destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yl in*;rewrite<-Slot;symmetry;apply(FKeep tx 72 _(or_intror(or_introl(conj eq_refl eq_refl)))).
unfold YC;assert(i+8<=72)by(cbn in Off;lia);rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- now rewrite G.
Qed.
End Q4b.
Module QZd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qb0a QbML QcC QT QU QQ QN QJ QbU Qat Qac Q3n QhV Qay QaC QcB Qas QaT Qa0 Qcw Qa8 QaP.
Open Scope N_scope.
Local Abbreviation destroy:= (Yh guestFn_destroy_storage).
Local Abbreviation mark:= (Yh guestFn_htab_set).
Lemma reached_mark_key {F}(en s:state 64 F)key:code en=Yi ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->w2n key+52<=dimword 64 ->reached destroy en mark s ->Ya s(strlit "key")key.
Proof.
intros M Buf Fit At.
destruct ProofBatch0074.Qb0a.storage_clear_set_checked as(Decl&Parents&Root&Off&Mark&_).
destruct(Ygi ProofBatch0074.Qb0a.YebF(fun _=>false)ProofBatch0074.Qb0a.is_set Decl Parents destroy en s mark M Root Off At Mark)as(p&u&Path&_& [No|(f&args&ls&rt&Tag&Called&Entry& ->)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f.
exact(Yfsr en u p args key ls rt M Buf Fit Path Called Entry).
Qed.
Theorem YhoT {F}(en s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:let key:=YD bs in let base:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbE st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in mapped en ->(forall b len,base b len ->owns b len) ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->reached destroy en mark s ->reg s ->evaluate(mark,s)=(Some(panSem.Return ret),t) ->reg t/\forall b len a,owns b len ->YC b len a ->memory t a=memory s a.
Proof.
intros key base reg M Cover Name At Init Run.
assert(Own:owns key 64)by(apply Cover;left;left;apply QhV.active_key_region).
pose proof(proj1 Init)as(h&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&Ts&_&_&_&_&_&Bounds).
destruct(Bounds key 64 Own)as(_&_&Hi).
assert(Fit:w2n key+52<=dimword 64)by(pose proof(w2n_lt h);lia).
destruct(Y3h en s tx(proj1 M)At Ts)as(dst&k&_&Cell&T&K&V).
pose proof(reached_mark_key en s key(proj1 M)Name Fit At)as Key.
set(spec:=Build_record_table 24 52 56 32).
apply(YepD false s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop spec dst key(n2w 1)ret owns Cover(path_mapped _ _ _ _ M At)Init).
- unfold tx_rows;cbn[List.In];tauto.
- change(List.In 24[8;24;40;56]);cbn;auto.
- exact Cell.
- exact Fit.
- assert(Al:aligned 3 key)by(apply aligned_align).
apply aligned_iff in Al;change(w2n key mod 8=0)in Al.
intros a(j&J& ->);change(j<52)in J;exists key,64;split;[exact Own|].
unfold YC;rewrite(YoB key 52 j Fit J).
pose proof(N.div_mod(w2n key)8 ltac:(discriminate)).
pose proof(N.div_mod(w2n key+j)8 ltac:(discriminate)).
pose proof(N.mod_lt(w2n key+j)8 ltac:(discriminate));lia.
- exact T.
- exact Key.
- exact V.
- exact Run.
Qed.
End QZd.
Module QcGy.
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
Import Qay QZ.
Open Scope N_scope.
Import alignment.
Import Qas Qau Qa0 Qat Qfw Qae QaC QaT Qa8 QQ QT QJ QZ QaP QaE Qit QdB QbC QcB Qac Qab Qkq QIq QHR QbU Qaa.
Import panLang.
Import Q5S QE7 Qbs Qaa.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Import QbLf Qb8p QNX Qdv QaV.
Open Scope N_scope.
Import QZm QcGx Q4b QZd QhV Qf7 QUl Qec Qbb.
Local Abbreviation mark:=(Yh guestFn_htab_set).
Local Abbreviation make_key:=(Yh guestFn_sk_make).
Local Abbreviation del:=(Yh guestFn_jdel).
Theorem YhoU {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word64->Prop)ret:let base:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbE st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in let key:=YD bs in mapped en ->(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet -> (forall a,watch a ->exists b len,owns b len/\YC b len a) -> (forall a,watch a ->~(w2n log<=w2n a<w2n log+YP)) -> (forall a,watch a ->w2n a+8<=w2n key \/w2n key+52<=w2n a) ->YbF en log ->YbX bs tx log bo arr floor ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->w2n key+52<=w2n arr+128 -> (forall u v value tab,reached clear_storage en del u ->Yl u tx 32=Word tab ->reg u ->evaluate(del,u)=(Some(panSem.Return value),v) ->lower<=clock v ->Yf1C u tab) ->reg en ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->reg t/\forall a,watch a ->memory t a=memory en a.
Proof.
intros base reg key Map Base Room Cover Away Scratch(J&Cap)Geo Buf End Links Init Run Cut.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(OwnTx:owns tx 72)by(apply Base;left;left;right;auto).
assert(OwnKey:owns key 64)by(apply Base;left;left;apply QhV.active_key_region).
pose proof Geo as(Lo&Hi&Arr&Tx&Floor).
pose proof(proj1 Init)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_).
assert(Fit:w2n(tx+n2w 32)%w=w2n tx+32)by(rewrite Yo by(pose proof(w2n_lt h);lia);reflexivity).
assert(Low:w2n bs+80<=w2n key)by(apply YlH;lia).
set(seen:=fun a=>watch a \/a=(tx+n2w 32)%w).
assert(Saved:forall a,seen a ->exists b len,owns b len/\YC b len a).
{ intros a[W| ->];[exact(Cover a W)|exists tx,72;split;[exact OwnTx|unfold YC;lia]]. }
assert(Outside:forall a,seen a ->~(w2n log<=w2n a<w2n log+YP))by(intros a[W| ->];[exact(Away a W)|lia]).
set(P:=fun s:state 64 F=>reg s/\forall a,seen a ->memory s a=memory en a).
enough(Result:P t)by(exact(conj(proj1 Result)(fun a W=>proj2 Result a(or_introl W)))).
refine(YhoP en t P ret Map Run _ _ _(conj Init(fun _ _=>eq_refl))).
- intros s z E(R&W);split;[exact(Ygz s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun st=>memory st a)E)(W a A)).
- intros s z Ms Data Dom Byte(R&W).
clear h os fs ws0 Ptr Max BL TL MF Ff Fh.
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(Yhr s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
intros a Wa;rewrite Mem;exact(W a Wa).
- intros b u v value Kind At Eval(R&W).
pose proof(path_mapped _ _ _ _ Map At)as Mu.
pose proof(YnC en u clear_storage b(or_intror(or_introl eq_refl))Code At)as Bind.
destruct Kind as[->|[->| ->]].
+destruct(YhoT en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value Map Base Buf At R Eval)as(Rt&Cells).
split;[exact Rt|intros a Wa;destruct(Saved a Wa)as(bb&len&O&C);exact(eq_trans(Cells bb len a O C)(W a Wa))].
+assert(KeyName:FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord key))by(rewrite Bind;[exact Buf|cbn[transfer_table_bindings List.map List.In];tauto]).
destruct(YjT u v key value(proj1 Mu)KeyName ltac:(pose proof(w2n_lt tx);lia)Eval)as(G&Cells).
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);split.
*exact(YhoS u v bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns key 52 Mu R(or_intror(conj eq_refl(conj eq_refl End)))Low ltac:(lia)OwnKey G D B Cells).
*intros a Wa;rewrite(Cells a);[exact(W a Wa)|destruct Wa as[Wa| ->];[exact(Scratch a Wa)|right;lia]].
+destruct(YZu en u tx Code At Ts)as(tab&arg&_&Slot&Tab&Arg).
assert(Field:Yl u tx 32=Word tab)by(unfold Yl;rewrite(W _(or_intror eq_refl));exact Slot).
assert(Names:YbF u log)by(split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
pose proof(YaP _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
set(spec:=Build_record_table 32 20 24 8).
destruct(YhoR u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec tab arg value Mu Base Names Geo Room ltac:(unfold tx_rows,spec;cbn[List.In];tauto)ltac:(vm_compute;intuition discriminate)Field(Links u v value tab At Field R Eval ltac:(lia))Tab Arg R Eval)as(Rt&Cells).
split;[exact Rt|intros a Wa;destruct(Saved a Wa)as(bb&len&O&C);exact(eq_trans(Cells bb len a O C(Outside a Wa))(W a Wa))].
Qed.
End QcGy.
Module QcGz.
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
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qas Qau Qa0 Qat Qfw QaC QaT Qa8 QU QQ QN QT QJ QZ QaP QaQ Qit QdB QcB QFk Qac Qab Qb4E Qkq QIq QHR Qd6 QbU.
Import panLang.
Import Q5S QeX QE7 Qbs.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Import QbLf Qb8p QNX QaV.
Open Scope N_scope.
Import QcGw Qb8q Qkf Qay2 Qaaw Qeg QlD.
Local Abbreviation undo:=(Yh guestFn_state_restore).
Local Abbreviation insert:=(Yh guestFn_htab_set).
Local Abbreviation del:=(Yh guestFn_htab_del).
Local Example undo_control:checked_frame_control Yd44 YeKm undo=true.
Proof. reflexivity. Qed.
Local Opaque evaluate Yi guestAst Yh.
Section Replay.
Context {F:Type}(en:state 64 F)(lower:N) (bs pl rows n bo arr tx log buf ws dir:word64)(floor:N)(msg fence first packet stop:word64) (owns:word64->N->Prop)(watch:word64->Prop).
Let bytes:=w2n stop-w2n packet.
Let base:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Local Abbreviation reg s:=(YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition YhoV(body:prog 64)(u:state 64 F):=exists spec tab,List.In spec tx_rows/\~List.In(record_offset spec)[8;24;40;56] /\ Yl u tx(record_offset spec)=Word tab/\Ya u(strlit "t")tab/\Yf1C u tab/\ (body=insert ->exists key value(wide:word64->N->Prop),Ya u(strlit "key")key/\Ya u(strlit "value")value/\ (forall b len,owns b len ->wide b len) /\Y7 u bs tx msg fence first wide/\Yca(record_key_size spec)wide key).
Definition YhoW:=forall body u v val,(body=insert \/body=del) ->reached undo en body u ->reg u ->evaluate(body,u)=(Some(panSem.Return val),v) ->lower<=clock v ->YhoV body u \/ (reg v/\forall a,watch a ->memory v a=memory u a).
Theorem YhoX t ret:mapped en ->(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet -> (forall a,watch a ->exists b len,owns b len/\YC b len a) ->YhoW ->reg en ->evaluate(undo,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->reg t/\forall a,watch a ->memory t a=memory en a.
Proof.
intros M Base Room Cover Sites Init Run Cut.
set(P:=fun u:state 64 F=>reg u/\forall a,watch a ->memory u a=memory en a).
assert(Lift:forall s z,Yj z=Yj s ->P s ->P z).
{ intros s z E(R&W);split;[exact(Ygz s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun st=>memory st a)E)(W a A)). }
assert(Calls:Yyg undo en P YeKm).
{ intros f vs body ls rt Name L u v val At Ev Iu.
assert(Which:body=insert \/body=del).
{ unfold YeKm in Name;apply Bool.orb_true_iff in Name as[N|N];apply bool_decide_spec in N;subst f.
- lookup_merge_table_body L(Yh guestFn_htab_set);auto.
- lookup_merge_table_body L(Yh guestFn_htab_del);auto. }
destruct(Lift(Yj u)u eq_refl Iu)as(R&W).
apply(Lift v(Yj v)eq_refl).
pose proof(YaP _ _ _ _ At)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
destruct(Sites body u v val Which At R Ev ltac:(lia))as[Operand|(Rv&Cells)].
2:{ exact(conj Rv(fun a A=>eq_trans(Cells a A)(W a A))). }
destruct Operand as(spec&tab&S&Mut&Slot&Tab&Links&Values).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct Which as[->| ->].
- destruct(Values eq_refl)as(key&value&wide&K&V&Inc&Group&Fit&Words).
destruct(Yf1F false u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop spec tab key value val wide(fun b len B=>Inc _ _(Base _ _ B))Mu(conj Group(proj2 R))S Mut Links Slot Fit Words Tab K V Ev)as(_& (Gw&C) &Cells).
split;[exact(conj(Yd3 v bs tx msg fence first wide owns Inc Gw)C)|].
intros a A;destruct(Cover a A)as(b&len&O&FitW);exact(eq_trans(Cells b len a(Inc _ _ O)FitW)(W a A)).
- destruct(YhoQ u v bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns spec tab val(fun b len B=>Base _ _(or_introl B)) (proj1 R)(proj2 R)S Mut Slot Mu Tab Ev)as(G&C&Cells).
+intros _ h row H((_&Field) &_)Ready;exact(Links _ row H ltac:(congruence)Ready).
+split;[exact(conj G C)|]. intros a A;destruct(Cover a A)as(b&len&O&FitW);exact(eq_trans(Cells b len a O FitW)(W a A)). }
assert(Assign:forall p,Yd44 p=true ->YGP undo en P p).
{ intros p Is;destruct p;try discriminate Is;destruct v;try discriminate Is;apply bool_decide_spec in Is;subst.
intros u v r At Ev Good Iu;destruct(Lift(Yj u)u eq_refl Iu)as(R&W).
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
rewrite evaluate_eqn in Ev;cbn[evaluate_body]in Ev.
destruct(eval u e);try destruct(is_valid_value _ _ _ _);injection Ev as<- <-;try exact Iu.
apply(Lift _(Yj _)eq_refl);split;[|exact W].
eapply Yhr with(hp:=h)(top:=h);[exact Mu|exact R|apply Base;right;auto|exact Room| | |].
- constructor;try reflexivity;[exact Ptr|exact Ptr|exact Al|exact(conj(N.le_refl _)Max)].
- reflexivity.
- reflexivity. }
apply(Lift(Yj t)t eq_refl).
exact(YNu undo en P(proj1 M)Yd44 YeKm Calls Assign undo undo_control en t _(reached_root _ _)Run Logic.I(Lift en(Yj en)eq_refl(conj Init(fun _ _=>eq_refl)))).
Qed.
End Replay.
End QcGz.
Module QcH0.
Import Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbRB QbRC QcGo QbR9 QZ QU QcGl QcB Qkq QBa QQ QG QcU Qae QJ Qab Qac QY QaV Qaq QcF Qbs QaU QT QN Qao Qad.
Open Scope N_scope.
Import QlD QcGp QJi Qkf QbU.
Import alignment.
Import Q0K QaT QcGu QbLw Qa0 Qb8p QbLf Qas Qdv QaE Qd6 QaC Qat Qac QcGy Qay Qcg QcGz Qada QdK QIv Qak.
Section Writers.
Context {F:Type}(entry:state 64 F)(lower:N) (bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64) (owns:word 64->N->Prop)(watch:word 64->Prop).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation reg s extra:=(YbE s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).
Definition Y7u:=Build_record_table 48 32 32 8.
Local Abbreviation undo:=(Yh guestFn_state_restore).
Definition YhoY:=forall q args s ls rt rv z,reached creation_body entry q s ->YN q(strlit "state_restore")args ->QJ.entry_call s(strlit "state_restore")args undo ls rt ->let call:=set_locals ls(dec_clock s)in evaluate(undo,call)=(Some(panSem.Return rv),z) ->lower<=clock z ->reg call owns ->FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") ->YhoW call lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch.
Theorem YhoZ:mapped entry -> (forall b n,Yaj(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->w2n msg+176<=w2n packet ->(forall a,watch a ->exists b n,owns b n/\YC b n a) ->YhoY ->forall q args s body ls rt r z,reached creation_body entry q s ->YN q(strlit "state_restore")args ->QJ.entry_call s(strlit "state_restore")args body ls rt ->let call:=set_locals ls(dec_clock s)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->reg call owns ->reg z owns/\forall a,watch a ->memory z a=memory call a.
Proof.
intros M Base Room Covered Replay.
intros q args s body ls rt r z At Here Enter call Ev Flow Time R.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(undo,One)))by(vm_compute;reflexivity).
destruct(YcN s z _ _ _ _ _ _(proj1 Ms)restore_quiet Enter Ev Flow)as(rv& ->).
pose proof Enter as(vs&Args&Lookup&Tick).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lookup)as ->.
destruct(classical_dec(FLOOKUP(locals call)(strlit "snap")=FLOOKUP(globals call)(strlit "journal_n")))as[Eq|Ne].
- pose proof(YdCj call z rv Eq Ev)as ->.
exact(conj(Ygz call(empty_locals call)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R)(fun _ _=>eq_refl)).
- exact(YhoX call lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch z rv Ms Base Room Covered(Replay q args s ls rt rv z At Here Enter Ev Time R Ne)R Ev Time).
Qed.
Definition Yhoa(process:Prop):= (process/\YhoY) /\ forall call site hash ptr len,reached creation_body entry(Yh guestFn_set_code)call ->YhoH entry msg watch call ptr ->reached(Yh guestFn_set_code)call Yjj site ->Yn call hash ->Ya site(strlit "h")hash ->aligned 3 hash ->Ya site(strlit "code")ptr ->Ya site(strlit "code_len")len ->FLOOKUP(locals site)(strlit "addr")=FLOOKUP(locals call)(strlit "addr") ->w2n len<=65536 ->w2n ptr+w2n len<=w2n Yy ->let top:=Yab hash(n2w 32)in let wide:=Yaj owns hash top in w2n hash+32<=w2n top ->Yn site top -> (forall x fin v tab desc,reached Yjj site(Yh guestFn_jset)x ->Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->Yl x tx 48=Word tab ->reg x wide ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),fin) ->lower<=clock fin ->Yf1C x tab) /\ (forall x fin v key,reached Yjj site(Yh guestFn_modify_state_commit)x ->Ya x(strlit "addr")key ->Yca 20 wide key ->reg x wide ->evaluate(Yh guestFn_modify_state_commit,x)=(Some(panSem.Return v),fin) ->lower<=clock fin -> (forall u z value tab,reached(Yh guestFn_modify_state_commit)x(Yh guestFn_jset)u ->Yl u tx 16=Word tab ->reg u wide ->evaluate(Yh guestFn_jset,u)=(Some(panSem.Return value),z) ->lower<=clock z ->Yf1C u tab) /\ (forall u z value,reached(Yh guestFn_modify_state_commit)x(Yh guestFn_destroy_storage)u ->reg u wide ->evaluate(Yh guestFn_destroy_storage,u)=(Some(panSem.Return value),z) ->lower<=clock z ->forall d last rv tab,reached(Yh guestFn_destroy_storage)u(Yh guestFn_jdel)d ->Yl d tx 32=Word tab ->reg d wide ->evaluate(Yh guestFn_jdel,d)=(Some(panSem.Return rv),last) ->lower<=clock last ->Yf1C d tab)).
Definition Yhob:=Yhoa(YhoE entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Theorem Yhoc:mapped entry -> (forall b n,Yaj(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->YbF entry log ->YbX bs tx log bo arr floor ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) -> (forall a,watch a ->exists b n,owns b n/\YC b n a) -> (forall a,watch a ->~(w2n log<=w2n a<w2n log+YP)) -> (forall(extra:word 64->N->Prop)x fin key v,(forall b n,owns b n ->extra b n) ->reached creation_body entry(Yh guestFn_get_account)x ->Ya x(strlit "addr")key ->Yca 20 extra key ->reg x extra ->evaluate(Yh guestFn_get_account,x)=(Some(panSem.Return v),fin) ->lower<=clock fin ->reg fin extra/\forall a,watch a ->memory fin a=memory x a) -> (forall u,reached creation_body entry(Yh guestFn_destroy_storage)u ->installed_key_address u) ->w2n(YD bs)+52<=w2n arr+128 -> (forall a,watch a ->w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a) ->watch(msg+n2w 32)%w ->(exists key,Yl entry msg 32=Word key/\Yca 20 owns key) ->Yhob ->YhoN entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch.
Proof.
intros M Base J Geo Room Before Covered Away Getter KeyAt KeyEnd Scratch WatchMsg(key&AtEntry&OwnedKey) ((Process&Replay) &Writers);split.
{ split;[exact Process|].
exact(YhoZ M Base Room Covered Replay). }
intros call site fin hash ptr len value At Origin Path H Hash Al Code Len Addr Small Bound top Fit Hp Exec End Init.
set(wide:=Yaj owns hash top).
set(P:=fun x:state 64 F=>reg x wide/\forall a,watch a ->memory x a=memory site a).
assert(Ms:mapped site)by exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At Path)).
assert(Owned:wide packet bytes)by(left;apply Base;right;auto).
destruct(Writers call site hash ptr len At Origin Path H Hash Al Code Len Addr Small Bound Fit Hp)as(Strong&Account).
assert(Address:Ya call(strlit "addr")key).
{ destruct Origin as(finish&install&last&rv&_&_&_&_&_& (m&k&AtInstall&Address&Field) &Message&FloorMsg&Keep).
unfold Ya in AtInstall,Message;rewrite Message in AtInstall;injection AtInstall as<-.
specialize(Field ltac:(rewrite Yo by(pose proof(w2n_lt ptr);lia);lia)).
unfold Yl in AtEntry,Field;rewrite(Keep _ WatchMsg),AtEntry in Field;injection Field as<-;exact Address. }
assert(Query:Yca 20 wide key).
{ destruct OwnedKey as(BoundKey&Words);split;[exact BoundKey|].
intros a Read;destruct(Words a Read)as(b&n&O&FitW);exists b,n;exact(conj(or_introl O)FitW). }
refine(Yfr7 site P tx ptr len hash Ms _ _ _ _ _ fin value _ Hash Code Len Exec(conj Init(fun _ _=>eq_refl))).
- intros x y E(R&W);split;[exact(Ygz x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)).
- intros x(((hp&os&fs&ws0&Ptr&Ali&Max&_) &_) &_);exists hp;auto.
- intros x y hp next Mx Frame Keys(R&W);split.
+refine(Yhr x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp next Mx R Owned Room Frame _ _);apply Keys;cbn;tauto.
+pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as Same;injection Same as<-.
intros a K;rewrite(table_older_words _ _ _ _ Frame);[exact(W a K)|pose proof(Fits packet bytes Owned);pose proof(Before a K);lia].
- intros x out v tab desc Visit Tab Key Val Slot(R&Prev)Run.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Visit))as To.
pose proof(YaP _ _ _ _ Visit)as T;rewrite Exec,Run in T;cbn[snd]in T.
assert(S:Yf1C x tab)by exact(Strong x out v tab desc Visit Tab Key Val Slot R Run ltac:(lia)).
assert(Q:Yca 32 wide hash).
{ split;[pose proof(w2n_lt top);lia|intros a W;exists hash,(w2n top-w2n hash);split;[right;auto|]].
apply(Y0d hash top hash 32 Al(Ymf _ _) (N.le_refl _)Fit a W). }
pose proof(YmB creation_body entry _ x log(proj1 M)ltac:(split;reflexivity)To J)as Names.
destruct(Yfql x out bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide Y7u tab hash desc v(path_mapped _ _ _ _ M To) (fun b n B=>or_introl(Base b n B))Names Geo ltac:(unfold tx_rows,Y7u;cbn[List.In];tauto)ltac:(unfold Y7u;cbn;lia)Slot ltac:(vm_compute;intuition discriminate)S Q Tab Key Val R Run)as(Rt&Cells).
split;[exact Rt|intros a K;destruct(Covered a K)as(b&n&O&Cell);exact(eq_trans(Cells b n a(or_introl O)Cell(Away a K))(Prev a K))].
- intros b x out v Kind Visit K(R&Prev)Run;pose proof(YaP _ _ _ _ Visit)as T;rewrite Exec,Run in T;cbn[snd]in T.
assert(Name:Ya x(strlit "addr")key)by(apply K;unfold Ya;rewrite Addr;exact Address).
assert(Keep:reg out wide/\forall a,watch a ->memory out a=memory x a).
{ destruct Kind as[->| ->].
- exact(Getter wide x out key v(fun b n O=>or_introl O) (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Visit))Name Query R Run ltac:(lia)).
- destruct(Account x out v key Visit Name Query R Run ltac:(lia))as(Ln&Clear).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Visit))as To.
pose proof(YmB creation_body entry _ x log(proj1 M)ltac:(split;reflexivity)To J)as Names.
refine(Yhi6 x out lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide watch key v(path_mapped _ _ _ _ M To)Name Query(fun b n B=>or_introl(Base b n B))Room _ Away Names Geo Ln _ R Run ltac:(lia)).
+intros a W;destruct(Covered a W)as(b&n&O&FitW);exists b,n;exact(conj(or_introl O)FitW).
+intros u z rv ClearAt Ru ClearRun ClearTime.
pose proof(reached_trans _ _ _ _ _ _ To ClearAt)as AtU.
destruct(KeyAt u AtU)as(bs0&Bs0&Buf0).
pose proof(proj1 Ru)as(h0&os&fs&ws0&Ptr&_&_&_&_&_&_&_&Bs&_).
rewrite Bs in Bs0;injection Bs0 as<-.
pose proof(YmB creation_body entry _ u log(proj1 M)ltac:(split;reflexivity)AtU J)as Ju.
refine(YhoU u z lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide watch rv(path_mapped _ _ _ _ M AtU) (fun b n B=>or_introl(Base b n B))Room _ Away Scratch Ju Geo Buf0 KeyEnd(Clear u z rv ClearAt Ru ClearRun ClearTime)Ru ClearRun ClearTime).
intros a W;destruct(Covered a W)as(b&n&O&FitW);exists b,n;exact(conj(or_introl O)FitW). }
exact(conj(proj1 Keep)(fun a W=>eq_trans(proj2 Keep a W)(Prev a W))).
- destruct(proj1 Init)as(h&os&fs&ws0&_&_&_&_&_&_&_&_&_&Ts&_);exact Ts.
Qed.
End Writers.
End QcH0.
Module QcH1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QcGo QcB QZ Qww QQ QcU QdV QaM QJ Qaj Qab Qac Qbs QU Qae QbR9 QT QcGj QlD Qb3b.
Open Scope N_scope.
Section Prefix.
Context {F:Type}(entry:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Theorem Yhod(s:state 64 F)(Q:state 64 F->Prop):mapped entry ->Ya entry(strlit "msg")msg ->storage_before entry tx fence ->caller_path(YoX(strlit "process_message"))Yfp s creation_body entry ->lower<=clock s ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) -> (forall x y,Yj y=Yj x ->Q x ->Q y) -> (forall(u z:state 64 F),mapped u ->Yx u=Yx entry ->memaddrs u=memaddrs entry ->be u=be entry -> (forall key,Yl entry msg 32=Word key ->Ya u(strlit "target")key) ->evaluate(Yuw(strlit "mark_account_created")[Var Local(strlit "target")],u)=(None,z) ->reg u ->Yho9 z bs tx msg fence first owns/\reg z) ->YhoB entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch Q ->reg entry ->Q s.
Proof.
intros M Msg Storage Path Time Owned Room Before Frame Mark Nonce Init.
destruct(Yhnz entry s msg tx fence M Msg Storage Path)as(z&AtZ&Rest&Data&Dom&Byte&Named).
destruct(QlD.YwC creation_body entry _ Yfp s _ _ z AtZ Rest eq_refl)as(marked&Execute&After&AtMark).
pose proof(proj1 Init)as(h&os&fs&ws0&Ptr&Al&Max&_).
pose proof(f_equal fst Data:memory z=memory entry)as Mem.
pose proof(f_equal snd Data:globals z=globals entry)as Gl.
assert(Fr:table_heap_frame entry z h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a _;now rewrite Mem]. }
pose proof(Yhr entry z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M Init Owned Room Fr ltac:(now rewrite Gl)ltac:(now rewrite Gl))as Rz.
destruct(Mark z marked(path_mapped _ _ _ _ M AtZ)Data Dom Byte Named Execute Rz)as(Key&Reg).
destruct(QlD.YwC creation_body entry _ Yfp s _ Yfp marked AtMark After eq_refl)as(charged&Inc&EndPath&_).
pose proof(Qb3b.YUv _ _ _ _ EndPath eq_refl)as Same;subst charged.
pose proof(reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))as AtNonce.
exact(proj1(YhoC entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch marked s Q Frame(path_mapped _ _ _ _ M AtMark)AtNonce Time Key Reg Owned Room Before Nonce Inc)).
Qed.
Lemma Yhoe(Q:state 64 F->Prop):YhoB entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch Q ->YhoA entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch.
Proof.
intros Calls en fin v key extra wide NAt Ev Cut Addr Query R Cold.
destruct(Calls en fin v key extra NAt Ev Cut Addr Query R Cold)as(Read&Commit).
split;[exact Read|intros u z rv Reach Arg Reg Rows Ret;exact(proj2(Commit u z rv Reach Arg Reg Rows Ret))].
Qed.
End Prefix.
End QcH1.
Module QcH2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qww QFk Q0i QcB QaQ Qkf Qkq QaC Qat QaT Qau Qb4C QT QN QQ Qab QU Qas QbU QZ Qaa QPT Qkm QbR9 QcGk Qbw QxP QJ Qaj.
Import extra.
Open Scope N_scope.
Theorem Yhof {F}(en s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns:let regular:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun u=>YbE u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in(forall b len,regular b len ->owns b len) ->mapped s ->reg s ->Yhng en bs tx msg fence first owns ->Yx s=Yx en ->memaddrs s=memaddrs en ->be s=be en -> (forall key,Yl en msg 32=Word key ->Ya s(strlit "target")key) ->evaluate(Yuw(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) -> (Yv7 en tx fence ->Yv7 t tx fence) /\ (exists key,Ya t(strlit "target")key/\Yl t msg 32=Word key) /\Yhng t bs tx msg fence first owns/\reg t/\forall b len a,owns b len ->YC b len a ->memory t a=memory s a.
Proof.
intros regular reg Base M R Key Data Dom Byte Named Ev.
pose proof(Yhnk en s bs tx msg fence first owns Data Dom Byte Key)as K.
destruct K as(key&extra&Field&Gr&Operand).
assert(LocalKey:Ya s(strlit "target")key).
{ apply Named;unfold Yl in*;now rewrite(f_equal fst Data:memory s=memory en)in Field. }
destruct(Y6i s t _ _ Ev)as(pc&ls&sh&v&fin& (args&Actual&Lookup&Tick) &Execute&Shape& ->).
assert(Fn:FLOOKUP Yi(strlit "mark_account_created")=Some([(strlit "addr",One)],(Yh guestFn_mark_account_created,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Lookup;destruct(Yeb _ _ _ _ _ _ _ _ Fn Lookup)as(w& -> &Addr& ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold Ya in LocalKey;rewrite LocalKey in Actual;injection Actual as<-.
set(call:=set_locals ls(dec_clock s))in*.
assert(Reg:reg call)by(exact(Ygz s call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R)).
set(wide:=fun b len=>owns b len \/extra b len).
assert(Group:Y7 call bs tx msg fence first wide).
{ pose proof Gr as(h&os&fs&ws0&Ptr&A&Max&_).
exact(YGk s call bs tx msg fence first h h _ Gr Ptr Ptr A(conj(N.le_refl _)Max)eq_refl eq_refl eq_refl eq_refl(fun a _=>eq_refl)). }
assert(KR:YepM call bs tx msg fence first wide).
{ exists key,(fun _ _=>False);split;[exact Addr|split].
- exact(Yd3 call bs tx msg fence first wide(fun b len=>wide b len \/False)ltac:(intros b len[B|[]];exact B)Group).
- destruct Operand as(Fit&Words);split;[exact Fit|intros a W;destruct(Words a W)as(b&len&O&C);exists b,len;exact(conj(or_introl O)C)]. }
destruct(Yho0 call fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide v(fun b len O=>or_introl(Base b len O))M(conj Group(proj2 Reg))KR Execute)as(Account&Final&Keep).
set(out:=set_locals(locals s)fin).
pose proof(Ygz fin out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Final)as(G&C).
pose proof Group as(h&os&fs&ws0&Ptr&_&_&_&_&Fm&Mf&_).
assert(FinalCell:Yl out msg 32=Word key).
{ unfold Yl;change(memory fin(msg+n2w 32)%w=Word key);rewrite(Keep fence(w2n first-w2n fence));[exact Field|left;apply Base;left;right;auto|].
unfold YC;rewrite Yo by(pose proof(w2n_lt first);lia);lia. }
split.
{ intro Old;change(Yv7 fin tx fence);apply Account.
pose proof(f_equal fst Data:memory s=memory en)as Mem.
pose proof(f_equal snd Data:globals s=globals en)as Globals.
change(Yv7 s tx fence);destruct Old as(Storage&Row);split.
- apply(YEq en s tx fence Storage Dom);[now rewrite Globals|intros;now rewrite Mem].
- apply(YWU en s tx fence Row Dom Byte);[unfold Yl;now rewrite Mem|intros;now rewrite Mem]. }
split;[exists key;exact(conj LocalKey FinalCell)|split;[exists key,extra;exact(conj FinalCell(conj G Operand))|]].
split;[exact(conj(Yd3 out bs tx msg fence first wide owns(fun b len R=>or_introl R)G)C)|].
intros b len a O H;exact(Keep b len a(or_introl O)H).
Qed.
End QcH2.
Module QcH3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ Qao QbK QfG QaG QaH QJ Qa4 FrameIterationWork Qap Qaz QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao FrameIterationWork.
Import Parameters.
Import Qex Qcu QjJ QcB Qkq Qbs Q6I Qb6L Qb6I Qb4e QsB.
Theorem Yhog {F}(s t:state 64 F)rv k bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes(owns:word 64->N->Prop)(watch:word 64->Prop):mapped s ->YBJ s ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall a,watch a ->w2n a+8<=w2n packet) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->source_work YE driver s=Some k ->YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->k<=99+YevZ/\YbE t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\forall a,watch a ->memory t a=memory s a.
Proof.
intros M Ready Owned Room Before Run Work R.
set(P:=fun x:state 64 F=>YbE x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\forall a,watch a ->memory x a=memory s a).
change(k<=99+YevZ/\P t).
apply(Yevh s t rv k P M Ready Run Work).
- intros x y E(Rx&W);split;[exact(Ygz x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Rx)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)).
- intros x y Mx Root(Rx&W).
destruct(Yer1 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch x y Mx Owned Room Root Rx)as(Ry&Words).
exact(conj Ry(fun a A=>eq_trans(Words a A)(W a A))).
- intros en last err v Eq Arg Body(Re&W).
destruct Ready as(ev&rec&w&Ev&Fr&Low&Emp&Cur&Gap&Rest).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Eq;exact M).
assert(A:YF en ev)by(change(YF(Yj en)ev);rewrite Eq;exact Ev).
assert(Em:empty_word en)by(change(empty_word(Yj en));rewrite Eq;exact Emp).
assert(Cr:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal(@globals _ _)Eq:globals en=globals s);exact Cur).
destruct(Yux en last ev rec err v Me Em A Fr Cr Low Gap Arg Body)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
pose proof(proj1 Re)as(hp&os&fs&warm&Ptr&Al&Max&_);change(w2n hp<=scratchStart)in Max.
destruct(YerJ en last hp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch Me Ptr Owned Room Before Dom Byte Keys(fun p B=>Words p ltac:(lia))Re)as(Rz&Keep).
exact(conj Rz(fun a A0=>eq_trans(Keep a A0)(W a A0))).
- exact(conj R(fun _ _=>eq_refl)).
Qed.
End QcH3.
Module QcH4.
Import QN Qak QZ.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QBa Qb4C Q7L Qj5 QcB QT QG QQ QJ Qaf Qac Qas QaC QbU.
Open Scope N_scope.
Import SourceSemantics.
Import Qb3p QcX Qai Qd3 Qan QaQ QY Qaq QU Qad.
Import panProps.
Import Qah Qkf.
Import finite_map.
Import string.
Import mlstring.
Import QFk Qd6 Qbs.
Import panLang.
Import QfZ Q0j Qdu Qb3q.
Local Abbreviation getter:=(Yh guestFn_get_account).
Import QcGr Q7L.
Local Abbreviation pre_getter:=(Yh guestFn_get_pre_state_account).
Import Qdu Qdg QcGs Qb4C Q7L Qav Qlo QaU Q1y QaT Qau QbC Qa0 Qbl Qhx Qdp QcF Q6d QbIc QcQ QbKn.
Import Parameters.
Local Definition pre_read_family:=Eval vm_compute in grow_preparation 16[strlit "get_pre_state_account"].
Local Definition pre_member f:=existsb(fun k=>bool_decide(f=k))pre_read_family.
Local Definition root_read_marker(p:prog 64):=match p with|DecCall _ _ f _(Seq(If _(panLang.Return(Var Global k))_)_)=>bool_decide(f=strlit "ws_get_account_optional") &&bool_decide(k=strlit "empty_trie_root") |_=>false end.
Local Example pre_read_excludes_storage:forallb(YaF root_read_marker pre_member)(functions guestAst)=true/\ excludes_site root_read_marker pre_member pre_getter=true/\root_read_marker(Yh guestFn_ws_storage_root_of)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yhoh {F}(en x z:state 64 F)root site args body ls rt r bs tx msg fence first owns a:YWY root ->mapped en ->reached root en site x ->YN site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->let call:=set_locals ls(dec_clock x)in Y7 call bs tx msg fence first owns ->scratchStart<=w2n a ->evaluate(body,call)=(r,z) ->Yah r ->memory z a=memory x a.
Proof.
intros Source M At Here Enter call(hp&old&fresh&warm&Ptr&Al&Max&_&_&_&_&_&Bs&Ts&Bl&Tx&W&Group&_)High Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(YbD root en site x _ args body ls rt At Here Enter)as Inside.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(YepL root en call Source(proj1 M)Inside)as(field&holder&dst&key&Choice&Fields).
refine(Yd5r call z field holder dst key a r Mx Fields _ High Run Flow).
destruct Choice as[->| ->];cbn[YEW YWn]in Fields;destruct Fields as(G&_&Slot&_).
- rewrite Ts in G;injection G as<-.
destruct(Ybq call tx tx_rows fresh(Build_record_table 8 20 24 32)Tx(or_introl eq_refl))as(pre&it&post&Eq& (_&Field) &_).
change(Yl call tx 8=Word(Yq it))in Field;rewrite Slot in Field;injection Field as EqDst.
exists hp,it;split;[exact Ptr|split;[exact Max|split;[exact(eq_sym EqDst)|]]].
enough(I:List.In it((old++fresh)++warm))by(exact(proj1(proj1 Group it I)));apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt.
- rewrite Bs in G;injection G as<-.
destruct(Ybq call bs _ old YaJ Bl ltac:(apply in_or_app;right;left;reflexivity))as(pre&it&post&Eq& (_&Field) &_).
change(Yl call bs 72=Word(Yq it))in Field;rewrite Slot in Field;injection Field as EqDst.
exists hp,it;split;[exact Ptr|split;[exact Max|split;[exact(eq_sym EqDst)|]]].
enough(I:List.In it((old++fresh)++warm))by(exact(proj1(proj1 Group it I)));apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt.
Qed.
Local Example pre_read_plan:Ye8 Yme(phrase_tree_check YU3 Y9S 7)pre_getter=true.
Proof. vm_compute;reflexivity. Qed.
Theorem creation_pre_read_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns depth en mid val key a cap:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower pre_getter en msg packet ->reached QG.entry_call start Ya1 depth ->reached Ya1 depth pre_getter en ->Yeq cap(globals depth) ->cap<=w2n a ->scratchStart<=w2n a ->evaluate(pre_getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")key ->Yca 20 owns key ->YbE en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->memory mid a=memory en a.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Depth Read Order Cap High Run Time Room Sub Addr Operand Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Depth Read)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me.
set(watch:=fun _:word 64=>False).
pose proof(registered_account_read_updates pre_getter(or_intror eq_refl)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val key D U P Nib Sponge Bl Arr Floor Origin Root Run Time Room ltac:(intros x[])Sub ltac:(intros x[])Addr Operand)as Updates.
set(Q:=fun x:state 64 HostMemory.HostMemory=>memory x a=memory en a).
refine(proj1(Yep7 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch Room(Sub _ _(or_intror(conj eq_refl eq_refl))) (fun x(bad:watch x)=>False_rect _ bad)pre_getter pre_read_plan Q mid val _ _ _ Me Run Time Updates Init eq_refl)).
- intros x z h top Reg Heap[Mem|(Site&v&Empty)]Prior;unfold Q in*;[now rewrite Mem|].
rewrite(YfoX input ctxt s0 k x z v a D(reached_trans _ _ _ _ _ _ Root Site)High Empty);exact Prior.
- intros site f args x body ls rt r z ->Visit Here Enter call Ev Flow Cut Reg Prior;unfold Q in*.
rewrite(Yhoh en x z pre_getter site args body ls rt r bs tx msg fence first owns a(or_intror(or_intror eq_refl))Me Visit Here Enter(proj1 Reg)High Ev Flow);exact Prior.
- intros body x z v[->| ->]Site Ev Cut Reg Prior;unfold Q in*.
+pose proof(reached_trans _ _ _ _ _ _ Read Site)as Rw;destruct(Y5r depth x cap(YJ _ _(proj1 M)_ _ Depth)Order Rw)as(fp&sp&Fp&Sp&Lim).
destruct(proj1 Reg)as(h&os&fs&warm&Ptr&_&Max&_).
destruct(wrapper_path_nibble input ctxt s0 k lower pre_getter en msg packet after_block_read x pl D Origin Site Nib)as(nib&Bound&Gap).
enough(Above:w2n nib+64<=w2n a)by(rewrite(YdyZ input ctxt s0 k x z v nib a h sp lower D(reached_trans _ _ _ _ _ _ Root Site)High Ptr Max Sp ltac:(lia)U P Cut Bound Above Ev);exact Prior).
change(w2n Yy<=w2n a)in High;pose proof(proj1 Init)as(top&_&_&_&_&_&HMax&Bst&Txf&Fenc&Msf&E&_);lia.
+destruct pre_read_excludes_storage as(Closed&Base&Mark);pose proof(YaU _ _ Closed _ _ _ _(proj1 Me)Base Site)as Off;congruence.
Qed.
End QcH4.
Module QcH5.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbIc Qo6 QiP QcQ Ql7 QkC QmR Q0j QJ QN QT Qav QcX Qd2 Qag Qlo.
Open Scope N_scope.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Example getter_scratch_checker:excludes_site YEi neutral getter=true/\check_live false getter=true/\Yq8 getter.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yhoi {F}(en st:state 64 F)cap:code en=Yi ->Yeq cap(globals en) ->reached getter en after_block_read st ->Yeq cap(globals st).
Proof.
intros C Order At;destruct getter_scratch_checker as(Stable&Live&Safe).
exact(Yd9x getter en st cap after_block_read YU3 witness_outside_arena_writers C Stable Live Safe Order At eq_refl).
Qed.
Theorem Yhoj {F}(en st:state 64 F)cap rv:code en=Yi ->Yeq cap(globals en) ->evaluate(getter,en)=(Some(panSem.Return rv),st) ->Yeq cap(globals st).
Proof.
intros C Order Run;destruct getter_scratch_checker as(Stable&Live&Safe).
exact(Y08 getter en st cap _ C Stable Live Safe Order Run Logic.I).
Qed.
Local Definition Yhok:=Eval vm_compute in grow_preparation 16[strlit "get_account"].
Local Definition getter_member name:=existsb(fun k=>bool_decide(k=name))Yhok.
Definition Yhol:=map strlit["ev";"cur_cont";"evm_empty";"frame_mem_ptr"].
Local Example getter_keys_checked:forallb(fun key=>forallb(entry_ok key getter_member)(functions guestAst) &&keeps_key key getter_member getter)Yhol=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yhom {F}(en st:state 64 F)r key:code en=Yi ->List.In key Yhol ->evaluate(getter,en)=(r,st) ->FLOOKUP(globals st)key=FLOOKUP(globals en)key.
Proof.
intros C I Run;pose proof(proj1(forallb_forall _ _)getter_keys_checked key I)as Check.
apply andb_true_iff in Check as(Closed&Base).
exact(Yap key getter_member Closed(getter,en)C Base _ _ Run).
Qed.
End QcH5.
Module QcH6.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QBa Q7L Qj5 QcB QT QG QQ QJ Qaf Qac Qas QaC QbU.
Open Scope N_scope.
Import SourceSemantics.
Import Qb3p QcX Qai Qd3 Qan QY QU Qad.
Import panProps.
Import Qah Qkf.
Import finite_map.
Import string.
Import mlstring.
Import QFk Qd6 Qbs.
Import panLang.
Import Qdu.
Local Abbreviation getter:=(Yh guestFn_get_account).
Import QcGr Q7L.
Local Abbreviation pre_getter:=(Yh guestFn_get_pre_state_account).
Import Qdu QcGs Q7L Qav Qlo QaT Qau Qhx QcF Q6d QcQ QbKn.
Import Parameters.
Import QcH4 QdC.
Local Definition pre_read_family:=Eval vm_compute in grow_preparation 16[strlit "get_account"].
Local Definition pre_member f:=existsb(fun k=>bool_decide(f=k))pre_read_family.
Local Definition root_read_marker(p:prog 64):=match p with|DecCall _ _ f _(Seq(If _(panLang.Return(Var Global k))_)_)=>bool_decide(f=strlit "ws_get_account_optional") &&bool_decide(k=strlit "empty_trie_root") |_=>false end.
Local Example pre_read_excludes_storage:forallb(YaF root_read_marker pre_member)(functions guestAst)=true/\ excludes_site root_read_marker pre_member getter=true/\root_read_marker(Yh guestFn_ws_storage_root_of)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qaqy.
Theorem Yhon input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en -> (forall x,reached getter en after_block_read x ->Yeq(w2n a)(globals x)) ->scratchStart<=w2n a ->evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")key ->Yca 20 owns key ->YbE en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->memory mid a=memory en a.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Order High Run Time Room Sub Addr Operand Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
set(watch:=fun _:word 64=>False).
pose proof(registered_account_read_updates getter(or_introl eq_refl)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val key D U P Nib Sponge Bl Arr Floor Origin Root Run Time Room ltac:(intros x[])Sub ltac:(intros x[])Addr Operand)as Updates.
set(Q:=fun x:state 64 HostMemory.HostMemory=>memory x a=memory en a).
refine(proj1(Yep7 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch Room(Sub _ _(or_intror(conj eq_refl eq_refl))) (fun x(bad:watch x)=>False_rect _ bad)getter nonce_getter_checked Q mid val _ _ _ Me Run Time Updates Init eq_refl)).
- intros x z h top Reg Heap[Mem|(Site&v&Empty)]Prior;unfold Q in*;[now rewrite Mem|].
rewrite(YfoX input ctxt s0 k x z v a D(reached_trans _ _ _ _ _ _ Root Site)High Empty);exact Prior.
- intros site f args x body ls rt r z ->Visit Here Enter call Ev Flow Cut Reg Prior;unfold Q in*.
rewrite(Yhoh en x z getter site args body ls rt r bs tx msg fence first owns a(or_intror(or_introl eq_refl))Me Visit Here Enter(proj1 Reg)High Ev Flow);exact Prior.
- intros body x z v[->| ->]Site Ev Cut Reg Prior;unfold Q in*.
+destruct(Order x Site)as(fp&sp&Fp&Sp&Range).
destruct(proj1 Reg)as(h&os&fs&warm&Ptr&_&Max&BL&TL&MF&Fst&Limit&_).
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet after_block_read x pl D Origin Site Nib)as(nib&Bound&Gap).
enough(Above:w2n nib+64<=w2n a)by(rewrite(YdyZ input ctxt s0 k x z v nib a h sp lower D(reached_trans _ _ _ _ _ _ Root Site)High Ptr Max Sp(proj2 Range)U P Cut Bound Above Ev);exact Prior).
change(w2n Yy<=w2n a)in High;lia.
+destruct pre_read_excludes_storage as(Closed&Base&Mark);pose proof(YaU _ _ Closed _ _ _ _(proj1 Me)Base Site)as Off;congruence.
Qed.
Theorem Yhoo input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns parent en mid val key a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start prologue parent ->reached prologue parent getter en ->Yeq(w2n a)(globals parent) ->scratchStart<=w2n a ->evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")key ->Yca 20 owns key ->YbE en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->memory mid a=memory en a.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Depth Read Order High Run Time Room Sub Addr Operand Init.
exact(Yhon input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key a D U P Nib Sponge Bl Arr Floor Origin(reached_trans _ _ _ _ _ _ Depth Read) (fun x At=>Ydya parent x(w2n a)(YJ _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Depth)Order(reached_trans _ _ _ _ _ _ Read At))High Run Time Room Sub Addr Operand Init).
Qed.
End QcH6.
Module Q35.
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QBa Q7L Qj5 QcB QT QG QJ Qaf Qas QaC QbU.
Open Scope N_scope.
Import SourceSemantics.
Import Qai Qd3 Qan QU.
Import panProps.
Import finite_map.
Import string.
Import mlstring.
Import Qd6 Qbs.
Import panLang.
Import Qdu.
Local Abbreviation getter:=(Yh guestFn_get_account).
Import QcGr Q7L.
Local Abbreviation pre_getter:=(Yh guestFn_get_pre_state_account).
Import Qdu QcGs Q7L QaT Qau Qhx QcF QcQ.
Import Parameters.
Import QcH4 QcH5 QcH6 QR9 Qka Qcn QaG Qab Qao.
Theorem Yhop input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->YH ev ->w2n rec+104<=w2n ev ->Ya7 en ev rec ->evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")key ->Yca 20 owns key ->YbE en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Ya7 mid ev rec.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Fr Gap St Run Time Room Sub Addr Operand Init.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YJ _ _ C _ _ Root)as Ce.
pose proof St as(Ev&Cur&Empty&Stack).
pose proof Stack as(b&h&c&fp&top&_&_&_&_&_&_&_&Top&Fp&Lo&Ord&Hi).
assert(Ord0:Yeq(w2n ev)(globals en))by(exists fp,top;auto).
assert(Keys:=fun key I=>Yhom en mid _ key Ce I Run).
split;[unfold YF in*;rewrite Keys by(now left);exact Ev|split;[rewrite Keys by(right;now left);exact Cur|split]].
- destruct Empty as(w&E);exists w;rewrite Keys by(right;right;now left);exact E.
- apply(Yf9U en mid ev Stack).
+intros a Field;pose proof(proj2(Yetk ev rec a Fr Gap Field))as Above.
assert(Order:Yeq(w2n a)(globals en))by(exists fp,top;split;[exact Fp|split;[exact Top|lia]]).
refine(Yhon input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key a D U P Nib Sponge Bl Arr Floor Origin Root(fun x At=>Yhoi en x _ Ce Order At)_ Run Time Room Sub Addr Operand Init).
exact(N.le_trans _ _ _(proj1 Fr)Above).
+destruct(Yhoj en mid _ val Ce Ord0 Run)as(fp1&sp1&Fp1&Sp1&Range).
rewrite Keys in Fp1 by(right;right;right;now left);rewrite Fp in Fp1;injection Fp1 as<-.
exists fp,sp1;split;[rewrite Keys by(right;right;right;now left);exact Fp|auto].
Qed.
End Q35.
Module QcH7.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QBa Q7L Qj5 QcB QT QG QJ Qat Qas QaC QbU.
Open Scope N_scope.
Import SourceSemantics.
Import Qai Qd3 Qan QY QU.
Import panProps.
Import finite_map.
Import string.
Import mlstring.
Import Qd6 Qbs.
Import panLang.
Import Qdu.
Local Abbreviation getter:=(Yh guestFn_get_account).
Import QcGr Q7L.
Local Abbreviation pre_getter:=(Yh guestFn_get_pre_state_account).
Import Qdu QcGs Q7L Qat QaT Qau Qhx QcF.
Import Parameters.
Import QcH4 QcH5 QcH6 Qab Qao.
Import Q35 RegisteredStackPhrase.
Theorem Yhoq input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word 64->Prop)root site:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower root site msg packet ->reached QG.entry_call start root site ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet) -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (forall a,watch a ->exists b len,owns b len/\YC b len a) ->forall en mid val key ev rec origin,reached root site getter en ->YH ev ->w2n rec+104<=w2n ev ->evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->Ya en(strlit "addr")key ->Yca 20 owns key ->let observed:=YerL origin ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch in observed en ->observed mid.
Proof.
intros D start U P Nib Sponge Bl Arr Floor O Root Room Bounds Includes Cover en mid val key ev rec origin Site Fr Gap Body Time Addr Query observed(R&St&W).
assert(Origin:wrapper_packet_origin start lower getter en msg packet).
{ destruct O as(x&ls&ret&V&E&Ex&C&N&Hp&Earlier);exists x,ls,ret.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Site))))))). }
pose proof(reached_trans _ _ _ _ _ _ Root Site)as At.
destruct(YhoL input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val key D U P Nib Sponge Bl Arr Floor Origin At Body Time Room Bounds Includes Cover Addr Query R)as(R1&W1).
pose proof(Yhop input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key ev rec D U P Nib Sponge Bl Arr Floor Origin At Fr Gap St Body Time Room Includes Addr Query R)as St1.
exact(conj R1(conj St1(fun a A=>eq_trans(W1 a A)(W a A)))).
Qed.
End QcH7.
Module QcH8.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QG QSw Qxz QbJ QJ QQ FrameIterationWork QaH Qao QZ.
Import QaG Qab QT Qac Qah.
Open Scope N_scope.
Local Opaque evaluate.
Theorem Yhor input ctxt s0 k s child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start preparation s ->YF s child ->Yl s child 16=panSem.Word(n2w 0).
Proof.
intros D start Site Active.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yd7l start s(proj1 M)Site)as(op&z&msg&ret&Open&Arg&K&Msg&Run&End&Clock).
pose proof(YeV input ctxt s0 k _ _ op(strlit "cur_cont")D Open ltac:(cbn;auto))as Cur.
destruct(YeV input ctxt s0 k _ _ op(strlit "ev")D Open ltac:(cbn;auto))as(parent&Ev).
pose proof(YeV input ctxt s0 k _ _ op(strlit "evm_empty")D Open ltac:(cbn;auto))as Em.
destruct(YbVX op z parent(n2w 0)msg ret(path_mapped _ _ _ _ M Open)Em Ev Cur K Arg Run)as(fp&sp&fr&rec&base&_&_&_&Named&_&_&_&_&_&_&Height&_).
unfold YF in Active;rewrite(f_equal(@globals _ _)End:globals s=globals z),Named in Active.
injection Active as<-;change(Yl(Yj s)fr 16=panSem.Word(n2w 0));now rewrite End.
Qed.
End QcH8.
Module RegisteredDispatchFrame.
Import QaU Qbd Qwz Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qb5 QcB Q6I QaF FrameIterationWork Qao QQ Qcn QsB Q9N Q9O QQI Qxe Q9Z Qad Qae Qbs QY Qaq QaC QZ Qab.
Import Qb4b Qb4d QG QJ Qac QaQ Qkq QaK Qb2.
Open Scope N_scope.
Import Qb4e QLm Qff QfX QeU Qaa Qbn Qaj.
Import RegisteredStackPhrase Qap Qaz QE8 Qf6 QadH QdM QaF QcR QAp.
Section RegisteredDispatchFrame.
Context {F:Type}(origin:state 64 F)(ev rec bs pl rows n bo arr tx log buf ws dir:word 64) (floor:N)(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation observe:= (YerL origin ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Theorem Yhos s t op:eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) -> (forall z r,evaluate(dispatcher,YaY s op)=(r,z) ->Yah r ->observe z) ->evaluate(Yz,s)=(None,t) ->observe t.
Proof.
intros Fetch M Fr Low Gap Owned Room Before Transfer Call;set(en:=YaY s op)in*.
destruct(YaC YE Yz s)as(k&W).
destruct(Yg2 s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- eapply registered_stack_frame with(s:=z);[reflexivity|exact(Transfer z _ Run Logic.I)].
- destruct(Transfer z _ Run eq_refl)as(R& (Ez&Cz&Bz&Sz) &Words).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof(YYh entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(Yux entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Keys&Wu).
pose proof(proj1 R)as(hp&os&fs&warm&Ptr&Al&Max&_).
change(w2n hp<=scratchStart)in Max.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
destruct(YerJ z u hp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch Mz Ptr Owned Room Before Dom Byte Keys(fun p B=>Wu p ltac:(lia))R)as(R1&W1).
eapply registered_stack_frame with(s:=u);[exact End|].
exact(conj R1(conj Su(fun a A=>eq_trans(W1 a A)(Words a A)))).
Qed.
End RegisteredDispatchFrame.
End RegisteredDispatchFrame.
Module QcH9.
Import panLang.
Import QU QT QgH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcB Q6I QaF FrameIterationWork Qao QQ Qbs QZ Qab.
Import QJ.
Open Scope N_scope.
Import RegisteredStackPhrase QaF.
Import RegisteredDispatchFrame QbT8 QNn QbFW Qact Qbd QJ.
Import Ast.
Section RegisteredBalance.
Context {F:Type}(origin:state 64 F)(ev rec bs pl rows n bo arr tx log buf ws dir:word 64) (floor:N)(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation observe:= (YerL origin ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Theorem Yhot s t current target:mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->eval s Yaq=Some(ValWord(n2w 71)) ->w2n current+40<=scratchStart ->Yl s ev 112=Word current ->Yl s current 32=Word target -> (forall x u v,reached Yz s(Yh guestFn_get_account)x ->Ya x(strlit "addr")target ->observe x ->evaluate(Yh guestFn_get_account,x)=(Some(panSem.Return v),u) ->observe u) ->observe s ->evaluate(Yz,s)=(None,t) ->observe t.
Proof.
intros M Fr Low Gap Owned Room Before Fetch Fit Ptr Target Getter Live Call.
pose proof(YiG Yz s s t(n2w 71) (proj1 M) (reached_root _ _)Fetch Call)as At.
set(en:=YaY s(n2w 71))in*.
eapply Yhos;[exact Fetch|exact M|exact Fr|exact Low|exact Gap|exact Owned|exact Room|exact Before| |exact Call].
intros fin r Run Flow;change(evaluate(dispatcher,en)=(r,fin))in Run.
destruct Yai0 as(cost&Route).
pose proof(Yd8q Yz s en(n2w 71)eq_refl dispatcher cost _ Route At)as Leaf.
eapply(Ye1n en fin(n2w 71)YgEA(Yh guestFn_op_selfbalance)r observe(registered_stack_frame origin ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch) (ex_intro _ cost Route)balance_lookup eq_refl M);[|exact Run|exact Flow].
intros last o Tick Body Good.
assert(Look:lookup_code(code en)YgEA(@nil(panSem.v 64))=Some(Yh guestFn_op_selfbalance,(FEMPTY,One)))by(change(code en)with(code s);rewrite(proj1 M);exact balance_lookup).
assert(Inner:reached Yz s(Yh guestFn_op_selfbalance)(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|].
apply(called_run _ _ _ _ _ _ One);exists[];auto. }
eapply(YfZH _ _ _ _ ev current target _ observe);[exact Inner|exact M|exact Fr|exact Fit|exact Ptr|exact Target| | | |exact Getter| |exact Body|exact Good].
- intros x(_&St&_);exact(proj1 St).
- intros x y E;now apply registered_stack_frame.
- intros;eapply YerM;eassumption.
- eapply registered_stack_frame with(s:=s);[reflexivity|exact Live].
Qed.
End RegisteredBalance.
End QcH9.
Module QcHA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qb5 QcB QaF FrameIterationWork Qao QQ Qbs Qab.
Import Qb4b Qb4d QG QJ Qac.
Open Scope N_scope.
Theorem Yhou {F}(initial a b:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes(owns:word 64->N->Prop)(watch:word 64->Prop):mapped initial ->reached QG.entry_call initial Yz a ->YerH initial(w2n pl) ->owns(n2w 88)(w2n bs+80-88) ->owns packet bytes ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 -> (forall x,watch x ->w2n pl<=w2n x/\w2n x+8<=w2n packet) ->eval a Yaq=Some(ValWord(n2w 74)) ->Ycr a ->evaluate(Yz,a)=(None,b) ->YbE a bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->YbE b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\ (forall x,watch x ->memory b x=memory a x) /\Ycr b.
Proof.
intros M Site Words Prefix Packet Low Floor Arr Watch Fetch(ev&rec&Fr&Small&Gap&Stack)Call Reg.
pose proof(proj1 Reg)as(hp&os&fs&warm&H&Al&Max&BL&TL&MF&Fst&Limit&BG&TG&Block&Tx&Warm&Gr&ND&Bounds).
change(w2n hp<=scratchStart)in Max.
destruct(YerI initial a b ev rec(w2n pl)M Site Words ltac:(lia)Fetch Fr Small Gap Stack Call)as(St&Keys&W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
split.
- refine(YerC a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes(w2n pl) (path_mapped _ _ _ _ M Site)Reg Prefix Low Floor Arr _ Dom Byte W).
intros k I;apply Keys;exact I.
- split;[|exists ev,rec;auto].
intros x X;destruct(Watch x X)as(L&Top);pose proof(Bounds _ _ Packet);apply W;lia.
Qed.
End QcHA.
Module QcHB.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qgj Qb5X QXh Q9o Q6I QQ Qab Qao.
Open Scope N_scope.
Theorem Yhov {F}(s t:state 64 F)exn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes(owns:word 64->N->Prop)(watch:word 64->Prop):mapped s ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall a,watch a ->w2n a+8<=w2n packet) ->YetD s ->FLOOKUP(locals s)(strlit "err2")=Some exn ->evaluate(YxM,s)=(None,t) ->Yer0 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch s t.
Proof.
intros M Owned Room Before(ev&rec&Empty&Ev&Cur&Fr&Low&Gap)Err Call.
destruct(Ydew s t exn(proj1 M)Err Call)as(err&ls&u&rv&_&Arg&Body&End).
destruct(YetM(set_locals ls(dec_clock s))u ev rec err rv M Empty Ev Cur Fr Low Gap Arg Body)as(Keys&Words).
refine(YetN YxM s t None bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch M Owned Room Before _ Call).
split.
- intros k In;rewrite(f_equal(@globals 64 F)End:globals t=globals u);exact(Keys k In).
- intros a Bound;rewrite(f_equal(@memory 64 F)End:memory t=memory u);exact(Words a Bound).
Qed.
End QcHB.
Module QcHC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qao QbK QfG QaG QaH QJ QY Qa4 FrameIterationWork QaR Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao Qac FrameIterationWork Qaj.
Import Parameters.
Import QY Qex Qcu QaU QjJ QcB Qbs Qae QaV QbJ Q90 Q7R Q2I QQ2 Qcs Qjh Qp8 QnA QcF QOP Q6I Q9o Qac Qaq QbD Qbn.
Import QQn Q91 QbRD Q8e Q7Y QCc QdK.
Import extra.
Import Q92 Q8m.
Local Definition Yhow f:=bool_decide(f=strlit "set_retdata") ||bool_decide(f=strlit "state_restore") ||bool_decide(f=strlit "create_finish") ||bool_decide(f=strlit "rollback_child_access") ||bool_decide(f=strlit "incorporate_child_on_success").
Local Example other_names_checked:forallb(fun f=>match YA8 f with finish_other=>Yhow f|_=>true end)finish_names=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma Yhox f:finish_allow f=true ->YA8 f=finish_other ->Yhow f=true.
Proof.
intros P C;unfold finish_allow in P;apply existsb_exists in P as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
pose proof(proj1(forallb_forall _ _)other_names_checked f In)as Name;change(match YA8 f with finish_other=>Yhow f|_=>true end=true)in Name;now rewrite C in Name.
Qed.
Section ChildEffects.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@YbE F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation step:=(Yer0 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Definition Yhoy(root:prog 64)(start:state 64 F)lower:=forall q args s body ls rt r z,reached root start q s ->YN q(strlit "state_restore")args ->QJ.entry_call s(strlit "state_restore")args body ls rt ->let call:=set_locals ls(dec_clock s)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->step call z.
Definition Yhoz(x call:state 64 F)parent:=exists child hp,Ya call(strlit "child")child/\w2n child+280<=w2n parent/\Yn call hp/\ YfBx x call bs tx msg dir hp parent owns watch.
Definition Yhp0(x call z:state 64 F)f(args:list(exp 64))lower(r:option(result 64)) :=if bool_decide(f=strlit "set_retdata")then reg call ->exists ev,YF x ev/\YH ev/\ (args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->Yg6P bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns call ev)else if bool_decide(f=strlit "state_restore")then True else if bool_decide(f=strlit "create_finish")then reg call -> (exists child,YF call child/\YH child) /\ (forall ret,r=Some(panSem.Return ret) ->Yg6s call lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch)else if bool_decide(f=strlit "rollback_child_access")then(~exists child,Ya call(strlit "child")child/\YJx(memory call)child 168 264/\YJx(memory call)child 176 272) ->reg call ->Yg6u call bs tx dir msg fence first owns watch else if bool_decide(f=strlit "incorporate_child_on_success")then reg call ->exists parent,YF call parent/\YH parent/\ (~Yeth call parent ->~Yhoz x call parent ->YfBo bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch call lower)else True.
Definition Yhp1(en:state 64 F)lower:= (forall site f args x body ls rt r z,finish_allow f=true ->reached Qcu.finish_body en site x ->YN site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->YA8 f<>finish_free ->match YA8 f with finish_other=>Yhp0 x call z f args lower r|_=>reg call ->YQv x f args end) /\ (forall de dv x r z,Yebb(panLang.Store de dv)=true ->reached Qcu.finish_body en(panLang.Store de dv)x ->evaluate(panLang.Store de dv,x)=(r,z) ->YaZ r ->lower<=clock z ->reg x ->exists ev,YF x ev/\YH ev).
Theorem Yhp2(initial en z:state 64 F)r lower:mapped initial ->reached QG.entry_call initial Qcu.finish_body en ->mapped en ->empty_word en ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall a,watch a ->w2n a+8<=w2n packet) ->Yhoy Qcu.finish_body en lower ->Yhp1 en lower ->evaluate(Qcu.finish_body,en)=(r,z) ->Yah r ->lower<=clock z ->step en z.
Proof.
intros M0 Root M EmptyAtEntry Owned Room Before Restore(Calls&Stores)Run Flow Cut Init.
set(G:=fun x:state 64 F=>reg x/\forall a,watch a ->memory x a=memory en a).
set(P:=fun x:state 64 F=>exists y,mapped y/\G y/\Yx x=Yx y/\memaddrs x=memaddrs y/\be x=be y).
assert(Intro:forall x,mapped x ->G x ->P x)by(intros x Mx Gx;exists x;auto).
assert(Move:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y A D B(u&Mu&Gu&Ax&Dx&Bx);exists u;exact(conj Mu(conj Gu(conj(eq_trans A Ax)(conj(eq_trans D Dx)(eq_trans B Bx))))). }
assert(Get:forall x,P x ->G x).
{ intros x(y&My& (Ry&W) &E&D&B);injection E as Mem Gl.
pose proof(proj1 Ry)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(H:table_heap_frame y x h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact D|exact B|intros;now rewrite Mem]. }
split;[refine(Yhr y x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h My Ry Owned Room H _ _);now rewrite Gl|intros;now rewrite Mem;apply W]. }
assert(Carry:forall x y,mapped y ->step x y ->P x ->P y).
{ intros x y My S Px;destruct(Get x Px)as(Rx&W);destruct(S Rx)as(Ry&Words);apply(Intro y My);split;[exact Ry|intros a A;exact(eq_trans(Words a A)(W a A))]. }
assert(Time:forall p x o y,reached Qcu.finish_body en p x ->evaluate(p,x)=(o,y) ->lower<=clock y).
{ intros p x o y At E;pose proof(YaP _ _ _ _ At)as T;rewrite Run,E in T;cbn[snd]in T;lia. }
assert(Plan:Yej Qcu.finish_body en P Qcu.finish_body).
{ refine(Yebg Qcu.finish_body en P M Move _ _ _ _).
- intros x y E;apply(Move x y);[exact(f_equal(@Yx F)E)|exact(f_equal(@memaddrs 64 F)E)|exact(f_equal(@be 64 F)E)].
- intros k e K x o y At Px E Out;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y(YI _ _ _ _ E Mx));[|exact Px].
refine(YetN _ x y o _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Owned Room Before _ E).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[v|];[|injection E as<- <-;contradiction].
destruct(is_valid_value _ _ _ _);injection E as<- <-;[|contradiction].
split;[|reflexivity]. intros key In;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE.
destruct(decide(k=key));[subst key|reflexivity]. destruct K as[->| ->];cbn in In;repeat destruct In as[In|In];try contradiction;injection In as In;discriminate In.
- intros de dv H x o y At Px E Out;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y(YI _ _ _ _ E Mx));[|exact Px].
refine(YetN _ x y o _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Owned Room Before _ E).
split.
2:{ destruct(Stores de dv x o y H At E Out(Time _ _ _ _ At E)(proj1(Get x Px)))as(ev&Ev&Fr).
destruct(YrR _ _ _ _ _ At EmptyAtEntry)as(empty&Name).
intros a Low;cbn[Yebb]in H;destruct(Yj6 de)as[k|]eqn:Off in H;[|discriminate H].
destruct(store_step _ _ _ _ _ E)as[(_& ->)|(_&dst&val&m&Dst&Val&Write& ->)];[reflexivity|].
assert(Word:w2n k<280/\exists w,val=ValWord w).
{ destruct dv;cbn[return_value]in H;try discriminate H.
- apply andb_true_iff in H as[O _];apply N.eqb_eq in O;split;[lia|exact(YXL _ _ _ Val)].
- destruct v;cbn in H;try discriminate H;apply andb_true_iff in H as[O K];apply N.eqb_eq in O;apply bool_decide_spec in K;subst.
split;[lia|exact(Ydh2 _ _ _ Name _ Val)]. }
destruct Word as(Offset&w& ->);refine(YDz _ _ _ _ _ _ _ Write).
rewrite(Yd9H x de k ev dst Off Ev Dst);cbn;split;[apply(Yq3 ev(w2n k)a Fr Offset);lia|exact Logic.I]. }
intros key _;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _<-;reflexivity.
- intros site f args Pick Here x body ls rt o y At Px Enter Body End.
pose proof(YbD _ _ _ _ _ _ _ _ _ At Here Enter)as Inside.
apply(Carry(set_locals ls(dec_clock x))y(YI _ _ _ _ Body(path_mapped _ _ _ _ M Inside))).
+pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(Calls site f args x body ls rt o y Pick At Here Enter Body End(Time _ _ _ _ Inside Body))as Site.
intros R;assert(Choice:YQv x f args \/step(set_locals ls(dec_clock x))y).
{ destruct(YA8 f)eqn:Kind.
- left;unfold YQv;rewrite Kind;exact Logic.I.
- left;exact(Site ltac:(discriminate)R).
- left;exact(Site ltac:(discriminate)R).
- left;exact(Site ltac:(discriminate)R).
- left;exact(Site ltac:(discriminate)R).
- right;specialize(Site ltac:(discriminate));unfold Yhp0 in Site.
destruct(bool_decide(f=strlit "set_retdata"))eqn:Rd.
2:{ destruct(bool_decide(f=strlit "state_restore"))eqn:Undo.
- apply bool_decide_spec in Undo;subst f.
exact(Restore site args x body ls rt o y At Here Enter Body End(Time _ _ _ _ Inside Body)).
- destruct(bool_decide(f=strlit "create_finish"))eqn:Create.
+apply bool_decide_spec in Create;subst f.
destruct(Site R)as((child&Active&Placed) &Publish).
assert(B:body=Yh guestFn_create_finish)by(rewrite(YEV _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body;intros AtCall.
exact(Yg6t(set_locals ls(dec_clock x))lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch y child o Mx Owned Room Before Active Placed Publish Body End(Time _ _ _ _ Inside Body)AtCall).
+destruct(bool_decide(f=strlit "rollback_child_access"))eqn:UndoAccess.
2:{ destruct(bool_decide(f=strlit "incorporate_child_on_success"))eqn:Success.
2:{ pose proof(Yhox f Pick Kind)as Name;unfold Yhow in Name;rewrite Rd,Undo,Create,UndoAccess,Success in Name;discriminate. }
apply bool_decide_spec in Success;subst f;destruct(Site R)as(parent&Active&Placed&Writes).
destruct(classic(Yeth(set_locals ls(dec_clock x))parent))as[Empty|Nonempty].
- destruct(YcN x y(strlit "incorporate_child_on_success")args body ls rt o(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body End)as(rv& ->).
assert(B:body=Yh guestFn_incorporate_child_on_success)by(rewrite(YEV _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body;exact(YetN _(set_locals ls(dec_clock x))y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Owned Room Before(proj1(Yeti(set_locals ls(dec_clock x))y parent rv Mx Active Placed Empty Body))Body).
- assert(B:body=Yh guestFn_incorporate_child_on_success)by(rewrite(YEV _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Root Inside)as Reach;rewrite B in Reach.
destruct(classic(Yhoz x(set_locals ls(dec_clock x))parent))as[Live|Remaining].
+destruct Live as(child&hp&Name&Gap&Ptr&Geometry).
destruct(YcN x y(strlit "incorporate_child_on_success")args body ls rt o(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body End)as(rv& ->).
pose proof(YfBw initial x site args body ls rt M0(reached_trans _ _ _ _ _ _ Root At)Here Enter)as Origin.
rewrite B in Origin,Body;intros Present.
destruct(YfBy x(set_locals ls(dec_clock x))bs tx msg dir hp parent owns watch y child rv pl rows n bo arr log buf ws floor fence first packet bytes Mx Origin Placed Gap Active Active Name Ptr Ptr Geometry Present Body)as(Post&Words&Capacity);exact(conj Post Words).
+exact(YfBk bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch x y args body ls rt o parent lower Mx Owned Room Before Active Placed Enter(YfBp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch initial _ lower M0 Reach(Writes Nonempty Remaining))Body End(Time _ _ _ _ Inside Body)). }
apply bool_decide_spec in UndoAccess;subst f.
destruct(YcN x y(strlit "rollback_child_access")args body ls rt o(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body End)as(rv& ->).
assert(B:body=Yh guestFn_rollback_child_access)by(rewrite(YEV _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
lazymatch type of Site with(~?P0 ->_)=>destruct(classic P0)as[Matched|Different]end.
*destruct Matched as(child&Ch&Ac&St).
exact(YetN _(set_locals ls(dec_clock x))y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Owned Room Before(YetY(set_locals ls(dec_clock x))y child rv Mx Ch Ac St Body)Body).
*intros AtCall;exact(Yg6v(set_locals ls(dec_clock x))bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch y rv Mx(Site Different AtCall)Body AtCall). }
apply bool_decide_spec in Rd;subst f.
destruct(Site R)as(ev&Active&Placed&Reuse).
refine(Yg6R bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch x y args body ls rt o ev Mx Owned Room Before Active Placed(YrR _ _ _ _ _ At EmptyAtEntry)Enter _ Body End).
intros len cap Arg Cap NZ Fits.
destruct(decide(args=[Var Local(strlit "empty");panLang.Const(n2w 0)]))as[->|Nonliteral].
+destruct(Qarg.Ye2b x _ body ls rt(proj1 Mx)Enter)as(src&size&Args&_&N).
cbn[extra.OPT_MMAP]in Args;destruct(eval x(Var Local(strlit "empty")))in Args;[|discriminate].
injection Args as _ E;subst size;change(FLOOKUP ls(strlit "n")=Some(ValWord len))in Arg.
exfalso;apply NZ;unfold ValWord in N,Arg;congruence.
+exact(Yg6Q bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns(set_locals ls(dec_clock x))ev len cap Mx Active Placed(Reuse Nonliteral)Cap NZ Fits). }
destruct Choice as[Layout|Keep];[|exact(Keep R)].
exact(YetN body(set_locals ls(dec_clock x))y o _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Owned Room Before(YetR x y f args body ls rt o Mx(YrR _ _ _ _ _ At EmptyAtEntry)Enter Layout Body End)Body R).
+exact(Move x _ eq_refl eq_refl eq_refl Px). }
apply(Get z);refine(Plan _ _ _(reached_root _ _)(Intro en M(conj Init(fun _ _=>eq_refl)))Run _).
destruct r as[[]|];cbn in Flow|-*;auto.
Qed.
End ChildEffects.
End QcHC.
Module QcHD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qb5X Q9o Q6I Qkq QcB QaF FrameIterationWork Qbd Qap Qaz Qf6 QJ Qab QaU Qao QQ QU.
Open Scope N_scope.
Section Dispatch.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@YbE F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation step:=(Yer0 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Definition Yhp3(s:state 64 F)(byte:word 8)lower:=let entry:=YaY s(w2w byte)in forall steps leaf,Yge(w2w byte)dispatcher=Some(steps,Some leaf) ->forall res z,evaluate(leaf,entry)=(res,z) ->Yah res ->lower<=clock z ->reg entry ->reg z/\(forall a,watch a ->memory z a=memory entry a) /\ (forall exn,res=Some(Exception(strlit "EvmErr")exn) ->YetD z).
Theorem Yhp4(s t:state 64 F)(byte:word 8)lower:eval s Yaq=Some(ValWord(w2w byte)) ->mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->Yhp3 s byte lower ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->step s t.
Proof.
intros Fetch M Own Room Before Leaf Call Time Reg;set(en:=YaY s(w2w byte))in*.
assert(In:List.In(N.to_nat(w2n byte))YAT)by(apply List.in_seq;pose proof(w2n_lt byte);change(dimword 8)with 256 in*;lia).
pose proof checked_dispatch_routes as Check;apply List.forallb_forall with(x:=N.to_nat(w2n byte))in Check;[|exact In].
unfold YaEY in Check;rewrite N2Nat.id in Check;change(n2w(w2n byte):word 64)with(w2w byte:word 64)in Check.
destruct(Yge(w2w byte)dispatcher)as[[cost[p|]]|]eqn:R in Check;try discriminate Check.
pose proof(YlD _ _ _ R en(eq_refl:Ya en(strlit "op")(w2w byte)))as(_&Route&_).
assert(Re:reg en)by exact(Ygz s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Reg).
destruct(YaC YE Yz s)as(k&W).
destruct(Yg2 s t(w2w byte)k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- fold en in Run;rewrite Route in Run.
destruct(Leaf cost p R _ z Run Logic.I Time Re)as(End&Words&_).
split;[exact(Ygz z(set_locals(locals s)z)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl End)|exact Words].
- fold en in Run;pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
assert(Cut:lower<=clock z)by(pose proof(evaluate_clock _ _ _ _ Handler)as T;change(clock t<=clock z)in T;lia).
rewrite Route in Run;destruct(Leaf cost p R _ z Run eq_refl Cut Re)as(Rz&Words&Layout).
destruct(Layout exn eq_refl)as(ev&rec&Empty&Ev&Cur&Fr&Low&Gap).
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(e:=set_locals ls(dec_clock caught))in*.
pose proof(YetM e u ev rec err v Mz Empty Ev Cur Fr Low Gap Arg Body)as Foot.
pose proof(Ygz z e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Rz)as RegE.
destruct(YetN _ e u _ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch Mz Own Room Before Foot Body RegE)as(Ru&Older).
split;[exact(Ygz u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Ru)|].
intros a A;exact(eq_trans(f_equal(fun st=>memory st a)End)(eq_trans(Older a A)(Words a A))).
Qed.
End Dispatch.
End QcHD.
Module QcHE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgj QfK QdE QlE QaZ FrameIterationWork QU QaH Qnp QT QN Qex QNB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma done_finish_branches {F}(s t:state 64 F):Ya s(strlit "done")(n2w 1) ->evaluate(Ybo,s)=(None,t) ->exists ep,evaluate(QdE.epilogue_call,s)=(None,ep) /\ (evaluate(YoT,ep)=(None,t) \/ (eval ep YlK=Some(ValWord(n2w 0)) /\evaluate(Ygg,ep)=(None,t))).
Proof.
intros Done Run;change(evaluate(If YAg YHV panLang.Skip,s)=(None,t))in Run.
assert(On:eval s YAg=Some(ValWord(n2w 1)))by(cbn[YAg Ybo YR Yh guestFn_run_frames body eval];rewrite Done;reflexivity).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite On in Run;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite choose_child_shape in Run.
destruct(Ya2 _ _ _ _ Run)as(x&Skip&Tail);rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(Ya2 _ _ _ _ Tail)as(ep&Epi&Choose);exists ep;split;[exact Epi|].
unfold YWQ in Choose;rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose.
destruct(eval ep YlK)as[[[w]| |]|]eqn:Kind;try discriminate Choose.
destruct(bool_decide(w=n2w 0))eqn:Zero;[right;apply bool_decide_spec in Zero;subst w;auto|left;exact Choose].
Qed.
End QcHE.
Module Qjx.
Import RegisteredStackPhrase QcH9 Qd6.
Import QcHA Qb4d QmH Qa3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qao QbK QZ QfG QaG QaH QJ QY Qa4 FrameIterationWork QaR Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaF Qao Qac FrameIterationWork Qaj.
Import Parameters.
Import QJ2 QdE QY Qgj QlE QfK Qex QNB Qnp Qcu QaU QjJ QcB Qkq Qbs QaV Q6I QcHB QcHC QcHD Qb5 Qb4e Qpe Qb9B Q2I QbJ.
Lemma Yhp5 {F}(s:state 64 F):Ya s(strlit "done")(n2w 1) ->reached Ybo s QdE.epilogue_call s.
Proof.
intros Done.
assert(On:eval s YAg=Some(ValWord(n2w 1)))by(cbn[YAg Ybo YR Yh guestFn_run_frames body eval];rewrite Done;reflexivity).
assert(At:reached Ybo s YHV s).
{ apply(reached_child _ _ _ _ _ _(reached_root _ _));change(child_run(If YAg YHV panLang.Skip)s YHV s);exact(branch_run _ _ _ _ _ On). }
rewrite choose_child_shape in At.
eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run].
Qed.
Import QcHE.
Lemma done_finish_branches {F}(s t:state 64 F):Ya s(strlit "done")(n2w 1) ->evaluate(Ybo,s)=(None,t) ->exists ep,evaluate(QdE.epilogue_call,s)=(None,ep) /\ (evaluate(YoT,ep)=(None,t) \/ (eval ep YlK=Some(ValWord(n2w 0)) /\evaluate(Ygg,ep)=(None,t))).
Proof. apply QcHE.done_finish_branches. Qed.
Section DriverBranches.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@YbE F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation step:= (Yer0 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Definition Yhp6(s:state 64 F)lower:= (forall en res z,reached Ybo s Qcu.finish_body en ->Yah res ->evaluate(Qcu.finish_body,en)=(res,z) ->lower<=clock z ->Yhp1 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch en lower) /\ (forall h last exn,reached Ybo s YxM h ->FLOOKUP(locals h)(strlit "err2")=Some exn ->evaluate(YxM,h)=(None,last) ->lower<=clock last ->reg h ->YetP h).
Definition YnF(a:state 64 F):=forall ev,YF a ev ->exists current target,w2n current+40<=scratchStart/\Yl a ev 112=Word current/\ Yl a current 32=Word target/\Yca 20 owns target.
Definition Yhp7(s:state 64 F)lower:=forall en mid val key ev rec origin,reached driver s(Yh guestFn_get_account)en ->YH ev ->w2n rec+104<=w2n ev ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->Ya en(strlit "addr")key ->Yca 20 owns key ->let observed:=YerL origin ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch in observed en ->observed mid.
Definition Yhp8(s:state 64 F)lower:= (forall a b,reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<=clock b ->forall ep,evaluate(QdE.epilogue_call,a)=(None,ep) ->eval ep YlK=Some(ValWord(n2w 0)) ->evaluate(Ygg,ep)=(None,b) ->reg a ->Ycr a ->Yhp6 a lower/\ (Ya b(strlit "go")(n2w 0) \/Ycr b)) /\ (forall a b(op:word 8),reached driver s Yz a ->eval a Yaq=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->lower<=clock b -> ~Yfd a op ->w2n op<>74 ->(w2n op=71 ->~YnF a) ->Yx a<>Yx s ->(forall ev,YF a ev ->YuL(w2w op)<=Ybn a ev 16/\ (Ybn a ev 16=0 ->w2n op=71)) ->reg a ->Ycr a ->Yhp3 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch a op lower/\Ycr b).
Theorem Yhp9(initial s t:state 64 F)rv lower:mapped initial ->reached QG.entry_call initial driver s ->mapped s ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall a,watch a ->w2n a+8<=w2n packet) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YerH initial(w2n pl) ->owns(n2w 88)(w2n bs+80-88) ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 -> (forall a,watch a ->w2n pl<=w2n a) ->Yhp7 s lower ->YnF s ->(forall ev,YF s ev ->Ybn s ev 16=0) ->Ycr s ->Yhoy bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch driver s lower ->Yhp8 s lower ->step s t.
Proof.
intros M0 Root M Owned Room Before Run Cut Blob Prefix PlLow Floor Arr WatchLow Getter TargetAtStart EmptyAtStart Stack Restore(Finish&Dispatch)Init.
set(G:=fun u:state 64 F=>reg u/\forall a,watch a ->memory u a=memory s a).
assert(Pass:forall x y,step x y ->G x ->G y).
{ intros x y Step(R&W);destruct(Step R)as(End&Move);split;[exact End|intros a A;exact(eq_trans(Move a A)(W a A))]. }
change(G t);apply(Yeqz s t rv lower G);[exact M|exact(conj(conj Init(fun _ _=>eq_refl))Stack)| | | | | |exact Run|exact Cut].
- intros x y E(R&W);split;[exact(Ygz x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)).
- intros x(((hp&os&fs&warm&H&Al&Max&_) &_) &_);exists hp;auto.
- intros x y hp At Ex H Keys Words;apply(Pass x y).
exact(YerK x y hp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch(path_mapped _ _ _ _ M At)H Owned Room Before Ex Keys Words).
- intros a b At Done E Time(Ga&Sa);pose proof(path_mapped _ _ _ _ M At)as Ma.
assert(Rollback:forall ep,evaluate(QdE.epilogue_call,a)=(None,ep) ->lower<=clock ep ->step a ep).
{ intros ep Epi TimeEp Ra.
set(Q:=fun y:state 64 F=>reg y/\forall w,watch w ->memory y w=memory a w).
change(Q ep);refine(Yf2M a ep Q lower(proj1 Ma)_ _ Epi TimeEp(conj Ra(fun _ _=>eq_refl))).
+intros x y Same(Rx&W);split;[exact(Ygz x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Same Rx)|].
intros w Ww;exact(eq_trans(f_equal(fun st=>memory st w)Same)(W w Ww)).
+intros q args x body ls rt v z Visit Here Enter call Eval Tz(Rc&W).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _(Yhp5 a Done)Visit))as Hit.
destruct(Restore q args x body ls rt(Some(panSem.Return v))z Hit Here Enter Eval Logic.I Tz Rc)as(Rz&Words).
split;[exact Rz|intros w Ww;exact(eq_trans(Words w Ww)(W w Ww))]. }
destruct(done_finish_branches a b Done E)as(ep&Epi& [Exit|(Kind&Arm)]).
{ split;[|left;exact(YbMr ep b Exit)].
apply(Pass ep b(Yer1 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch ep b(YI _ _ _ _ Epi Ma)Owned Room Exit)).
apply(Pass a ep);[apply(Rollback ep Epi);pose proof(evaluate_clock _ _ _ _ Exit);lia|exact Ga]. }
destruct(Finish a b At Done E Time ep Epi Kind Arm(proj1 Ga)Sa)as((Child&Handler) &Next).
assert(EmptyA:empty_word a)by(destruct Sa as(ev&rec&Fr&Low&Gap&Ev&Cur&Empty&_);exact Empty).
assert(Gb:G b).
{ apply(Pass a b);[|exact Ga].
refine(Yer3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b lower Ma Owned Room Done E Time(conj(fun ep0 E0 _ _=>Rollback ep0 E0)(conj _ _))).
- intros en r z Here Flow Body TimeZ.
exact(Yhp2 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch initial en z r lower M0(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Here)) (path_mapped _ _ _ _ Ma Here) (YrR _ _ _ _ _ Here EmptyA)Owned Room Before(fun q args x body ls rt out fin Hit=>Restore q args x body ls rt out fin(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Here Hit))) (Child en r z Here Flow Body TimeZ)Body Flow TimeZ).
- intros h last exn Here Err Call TimeH Rh.
exact(Yhov h last exn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch(path_mapped _ _ _ _ Ma Here)Owned Room Before(YetQ h(YrR _ _ _ _ _ Here EmptyA)(Handler h last exn Here Err Call TimeH Rh))Err Call Rh). }
split;[exact Gb|destruct Next as[Stop|Next];[now left|right;exact(conj Gb Next)]].
- intros a b op At Fetch No E Time(Ga&Sa).
destruct(N.eq_dec(w2n op)74)as[Fee|Other].
{ change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Fee in Fetch.
destruct(Yhou initial a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch M0(reached_trans _ _ _ _ _ _ Root At)Blob Prefix Owned PlLow Floor Arr(fun x X=>conj(WatchLow x X)(Before x X))Fetch Sa E(proj1 Ga))as(Rb&W&Sb).
exact(conj(conj Rb(fun x X=>eq_trans(W x X)(proj2 Ga x X)))Sb). }
destruct(classic(w2n op=71/\YnF a))as[(Byte&Identified)|Missing].
{ destruct Sa as(ev&rec&Fr&Small&Gap&St).
destruct(Identified ev(proj1 St))as(current&target&Fit&Link&Field&Query).
change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Byte in Fetch.
destruct(Yhot a ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch a b current target(path_mapped _ _ _ _ M At)Fr Small Gap Owned Room Before Fetch Fit Link Field(fun x z v Here Addr Obs Body=>Getter x z v target ev rec a(reached_trans _ _ _ _ _ _ At Here)Fr Gap Body ltac:(pose proof(YaP _ _ _ _ Here)as T;rewrite E,Body in T;exact(N.le_trans _ _ _ Time T))Addr Query Obs) (conj(proj1 Ga)(conj St(fun _ _=>eq_refl)))E)as(Rb&Sb&W).
split;[exact(conj Rb(fun x X=>eq_trans(W x X)(proj2 Ga x X)))|exists ev,rec;auto]. }
assert(Operands:forall ev,YF a ev ->YuL(w2w op)<=Ybn a ev 16/\(Ybn a ev 16=0 ->w2n op=71)).
{ intros ev Active;destruct(Yeqx a op ev No Active)as(Enough&Empty).
split;[exact Enough|intro Zero;destruct(Empty Zero)as[Same|[Bad|[]]];congruence]. }
assert(Changed:Yx a<>Yx s).
{ intro Same;pose proof(f_equal snd Same:globals a=globals s)as Gl;pose proof(f_equal fst Same:memory a=memory s)as Mem.
assert(Active:forall ev,YF a ev ->YF s ev)by(unfold YF;now rewrite Gl).
destruct Sa as(ev&rec&Fr&Small&Gap&St).
pose proof(proj1 St)as Ev;apply Missing;split.
- apply(proj2(Operands ev Ev)).
unfold Ybn,Yl;rewrite Mem;exact(EmptyAtStart ev(Active ev Ev)).
- intros frame Ef;destruct(TargetAtStart frame(Active frame Ef))as(current&target&Fit&Link&Field&Q).
exists current,target;unfold Yl in*;now rewrite Mem. }
destruct(Dispatch a b op At Fetch E Time No Other ltac:(tauto)Changed Operands(proj1 Ga)Sa)as(Leaf&Sb);split;[|exact Sb].
apply(Pass a b);[|exact Ga].
exact(Yhp4 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch a b op lower Fetch(path_mapped _ _ _ _ M At)Owned Room Before Leaf E Time).
Qed.
End DriverBranches.
End Qjx.
Module QcHF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qbs QQ QN QT Qao.
Open Scope N_scope.
Import QcB Qaj QbMg Qab QaV QcF QJ Qaf QfO QdK Qak Qac Qae Qad.
Import panProps.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Example YhpA:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",panLang.One)],(getter,panLang.One)) /\YeY(strlit "get_account")=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi.
Theorem YhpB {F}(en t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes(watch:word 64->Prop) (Q:state 64 F->Prop)lower ret:let reg:=fun s=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes in(forall u v h top,mapped u ->reg u ->table_heap_frame u v h top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->Q u ->Q v) ->mapped en ->Q en ->reg en ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) -> (forall b u v value,(b=getter \/b=commit) ->reached move en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->lower<=clock v ->reg u ->Q u ->reg v/\Q v/\forall a,watch a ->memory v a=memory u a) ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->reg t/\Q t/\forall a,watch a ->memory t a=memory en a.
Proof.
intros reg Preserve M InitialQ Init Owned Room Before Sites Run Cut.
set(P:=fun x:state 64 F=>reg x/\Q x/\forall a,watch a ->memory x a=memory en a).
set(R:=fun x:state 64 F=>exists y,mapped y/\P y/\Yx x=Yx y/\memaddrs x=memaddrs y/\be x=be y).
assert(Intro:forall x,mapped x ->P x ->R x)by(intros x Mx Px;exists x;auto).
assert(Heap:forall x,R x ->exists hp,Yn x hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yy).
{ intros x(y&My& ((Group&_) &_) &Data&_);destruct Group as(h&os&fs&ws0&Ptr&Al&Max&_).
exists h;split;[unfold Yn;rewrite(f_equal snd Data:globals x=globals y);exact Ptr|auto]. }
assert(Carry:forall u v hp top,mapped u ->P u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->P v).
{ intros u v h top Mu(Ru&Qu&Words)Frame High Names Ix;split;[exact(Yhr u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mu Ru Owned Room Frame Names Ix)|].
split;[exact(Preserve u v h top Mu Ru Frame High Qu)|].
pose proof(proj1 Ru)as(h0&os&fs&warm&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(table_heap_before _ _ _ _ Frame)as H;pose proof(eq_trans(eq_sym Ptr)H)as Equal;injection Equal as<-.
intros a A;rewrite(table_older_words _ _ _ _ Frame);[exact(Words a A)|pose proof(Before a A);pose proof(Fits _ _ Owned);lia]. }
assert(Extract:forall x,R x ->P x).
{ intros x(y&My&Py&Data&Dom&Byte).
destruct(Heap y(Intro y My Py))as(h&Ptr&Al&Max).
pose proof(f_equal snd Data:globals x=globals y)as G;pose proof(f_equal fst Data:memory x=memory y)as Mem.
apply(Carry y x h h My Py);[constructor;[exact Ptr|unfold Yn;now rewrite G|exact Al|lia|now rewrite G|now rewrite G|exact Dom|exact Byte|intros;now rewrite Mem]|intros a _;now rewrite Mem|now rewrite G|now rewrite G]. }
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v).
{ intros u v Data Dom Byte(y&My&Py&D&B&E);exists y;exact(conj My(conj Py(conj(eq_trans Data D)(conj(eq_trans Dom B)(eq_trans Byte E))))). }
assert(Act:forall b u v value,(b=getter \/b=commit) ->reached move en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->R u ->R v).
{ intros b u v value Kind At Ex Ru;destruct(Extract u Ru)as(Reg&Q0&W).
pose proof(YaP _ _ _ _ At)as T;rewrite Run,Ex in T;cbn[snd]in T.
destruct(Sites b u v value Kind At Ex ltac:(lia)Reg Q0)as(End&Qend&Move).
apply(Intro v(YI _ _ _ _ Ex(path_mapped _ _ _ _ M At)));exact(conj End(conj Qend(fun a A=>eq_trans(Move a A)(W a A)))). }
apply(Extract t);refine(Yftt en t R ret M(Intro en M(conj Init(conj InitialQ(fun _ _=>eq_refl))))Same Heap _ _ _ Run).
- intros u v h top Mu Mv Ru Frame High A I;exact(Intro v Mv(Carry u v h top Mu(Extract u Ru)Frame High A I)).
- intros site args Here x body ls rt r y At Rx Enter Body Flow;pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(YcN x y _ args body ls rt r C(proj2 YhpA)Enter Body Flow)as(value& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yak x _ _ _ _ _ _ _ _ C(proj1 YhpA)L)as ->.
exact(Act getter _ y value(or_introl eq_refl)(YbD _ _ _ _ _ _ _ _ _ At Here Enter)Body(Same x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)).
- intros u v value At Ru Body;exact(Act commit u v value(or_intror eq_refl)At Body Ru).
Qed.
End QcHF.
Module QcHG.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QZ QT QU QQ Qac QdC Q5M Qaq QJ QN.
Import Qyt QqD.
Local Opaque evaluate Yi.
Local Example prologue_move_decl:exists amount,FLOOKUP Yi(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",amount)], (Yh guestFn_move_ether,One)).
Proof. eexists;vm_compute;reflexivity. Qed.
Local Lemma YhpC {F}(s:state 64 F)msg off value:Ya s(strlit "msg")msg ->eval s(panLang.Load One(increment(strlit "msg")(n2w off)))=Some(ValWord value) ->memaddrs s(msg+n2w off)%w.
Proof.
intros M E;cbn[eval]in E;rewrite(Ybg _ _ _ _ M)in E;cbn[ValWord mem_load mem_load_f is_wf_shape]in E.
destruct(classical_dec _);[assumption|discriminate].
Qed.
Theorem YhpD {F}(p x:state 64 F)q args body ls rt ev msg from dst:mapped p ->reached prologue p q x ->YN q(strlit "move_ether")args ->FLOOKUP(globals p)(strlit "ev")=Some(ValWord ev) ->memaddrs p(ev+n2w 112)%w ->Yl p ev 112=Word msg ->Yl p msg 16=Word from ->Yl p msg 32=Word dst ->entry_call x(strlit "move_ether")args body ls rt ->body=Yh guestFn_move_ether/\Ya(set_locals ls(dec_clock x))(strlit "sender")from/\ Ya(set_locals ls(dec_clock x))(strlit "recipient")dst.
Proof.
intros M At Here Ev Dom Link Src Dst Enter.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(Ydar p x q _ msg(proj1 M)At Here(YYN _ _ _ Ev Dom Link))as Named.
pose proof(Ydam p x q args(proj1 M)At Here)as Eq;subst args.
destruct prologue_move_decl as(amount&Decl).
destruct(Ydv x _ _ _ _ _ _ _ _ 0%nat _ _(proj1 Mx)Enter Decl eq_refl eq_refl)as(w&_&S&_).
destruct(Ydv x _ _ _ _ _ _ _ _ 1%nat _ _(proj1 Mx)Enter Decl eq_refl eq_refl)as(w' &_&T&_).
assert(D:memaddrs p=memaddrs x)by(now rewrite(proj2 M),(proj2 Mx)).
destruct(Y2l p x q _ body ls rt ev msg from dst M At Here Ev Dom Link ltac:(rewrite D;exact(YhpC x msg 16 w Named S))Src ltac:(rewrite D;exact(YhpC x msg 32 w' Named T))Dst Enter)as(B&_&H).
exact(conj B H).
Qed.
End QcHG.
Module QcHH.
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QBa Qb4C Q7L QTc Qj5 QcB QT QG QQ QJ Qaf Qac Qae Qas QaC QbU.
Open Scope N_scope.
Import SourceSemantics.
Import Qb3p Qai Qd3 Qan QaQ Qhp QhG QY QU.
Import panProps.
Import Qb3n Qah Qkf.
Import finite_map.
Import string.
Import mlstring.
Import QbG QFk Qb4E Qd6 Qww Qbs.
Import panLang.
Import QfZ Q0j Qb3q Qdu Qb4D Q5S Q0i Qau Qa8.
Local Opaque evaluate Yi guestAst.
Lemma YV4 {F}(s t:state 64 F)bs tx msg fence first owns h:Y7 s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->Yn s h ->commit_rows s tx fence ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a) ->storage_before t tx fence/\YRr t tx h.
Proof.
intros R Low Ptr(Storage&bound&Hb&Acct)Dom Byte Ts Keep.
pose proof R as(h0&os&fs&ws&H&_&_&Bt&Tf&Fm&Mf&First&_).
unfold Yn in Ptr,H,Hb;rewrite Ptr in H,Hb;injection H as<-;injection Hb as<-.
split.
- refine(YEq s t tx fence Storage Dom Ts _);intros;apply Keep;lia.
- exact(YepP s t bs tx msg fence first owns h R Low ltac:(lia)Acct Dom Byte Keep).
Qed.
Lemma YhpE {F}(s:state 64 F)tx h top:YRr s tx h ->w2n h<=w2n top ->YRr s tx top.
Proof.
intros(r&Slot&L&Wd&Wide&Live)Le;exists r;split;[exact Slot|split;[exact L|split;[exact Wd|split;[exact Wide|]]]].
exact(Yf8 s s h top _ _ _(table_lanes r)_ Live Le Wd eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
Qed.
Lemma YQn {F}(s z:state 64 F)bs tx msg fence first owns h top:Y7 s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->table_heap_frame s z h top ->commit_rows s tx fence ->commit_rows z tx fence.
Proof.
intros R Protect Frame Q.
destruct(YV4 s z bs tx msg fence first owns h R Protect(table_heap_before _ _ _ _ Frame)Q(table_memory_domain _ _ _ _ Frame)(table_byte_order _ _ _ _ Frame)(table_transaction_pointer _ _ _ _ Frame) (fun a _ H=>table_older_words _ _ _ _ Frame a H))as(Storage0&Acct).
split;[exact Storage0|exists top;split;[exact(table_heap_after _ _ _ _ Frame)|exact(YhpE z tx h top Acct(proj1(table_heap_span _ _ _ _ Frame)))] ].
Qed.
Theorem regular_account_read(body:prog 64)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val:YWY body ->Ye8 Yme(phrase_tree_check YU3 Y9S 7)body=true ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let registered:=fun s=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->wrapper_packet_origin start lower body en msg packet ->reached QG.entry_call start body en ->evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (exists key,Ya en(strlit "addr")key/\Yca 20 owns key) ->Yep4 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch body ->registered en ->commit_rows en tx fence ->commit_rows mid tx fence/\registered mid/\forall a,watch a ->memory mid a=memory en a.
Proof.
intros Source Checked D start registered U P Nib Sponge Pl Root At Run Cut Room Before Sub Key Updates Init Storage.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Protect:owns(n2w 88)(w2n bs+80-88)).
{ apply Sub;left;left;left;unfold YbC;right;right;right;right;right;auto. }
refine(Yep8 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch Room(Sub _ _(or_intror(conj eq_refl eq_refl)))Before body Checked(fun s=>commit_rows s tx fence)mid val _ _ _ Me Run Cut Updates Init Storage).
- intros s z h top Reg Frame Q.
exact(YQn s z bs tx msg fence first owns h top(proj1 Reg)Protect Frame Q).
- intros site f args x child ls rt r z ->Visit Here Enter call Ev Flow Cut0 R(S&h&Ptr&A).
destruct(YepR body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns h Source Me Sub Key site args x child ls rt r z Visit Here Enter Ev Flow Cut0 R(conj S A))as(Sz&Az).
pose proof(proj1(proj1 Updates site _ args x child ls rt r z eq_refl Visit Here Enter Ev Flow Cut0 R))as Rz.
pose proof(proj1 Rz)as(top&_&_&_&H&_).
split;[exact Sz|exists top;exact(conj H(YQe z bs tx msg fence first owns h top(proj1 Rz)H Az))].
- intros child x z v Kind To Ev End Reg Q.
destruct(proj2 Updates child x z v Kind To Ev End Reg)as(Rz&_).
pose proof(proj1 Reg)as(h&os&fs&ws0&Ptr&_&Max&TxLo&_&Fm&Ff&Fh&_&Ts&_).
pose proof(proj1 Rz)as(h0&os0&fs0&ws1&Top&_&_&_&_&_&_&_&_&TsZ&_).
pose proof(reached_trans _ _ _ _ _ _ At To)as Visit.
destruct(wrapper_path_nibble input ctxt s0 k lower body en msg packet child x pl D Root To Nib)as(nib&Bound&Gap).
pose proof(YJ _ _(proj1 M)_ _ Visit)as Code.
enough(Pair:storage_before z tx fence/\YRr z tx h).
{ split;[exact(proj1 Pair)|exists h0;exact(conj Top(YQe z bs tx msg fence first owns h h0(proj1 Rz)Top(proj2 Pair)))]. }
refine(YV4 x z bs tx msg fence first owns h(proj1 Reg)Protect Ptr Q(proj1(evaluate_invariants _ _ _ _ Ev))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Ev))))(eq_trans TsZ(eq_sym Ts))_).
intros a L H;destruct Kind as[->| ->].
+apply(YkF x z a v Code);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia)Bound);try assumption;lia.
+apply(YEN x z a v Code);[|exact Ev].
apply(YE0 input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia)Bound);try assumption;lia.
Qed.
End QcHH.
Module QcHI.
Import QbG.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QBa Q7L Qj5 QcB QT QG QQ QJ Qac Qat Qas QaC QbU.
Open Scope N_scope.
Import SourceSemantics Parameters.
Import Qai Qd3 Qan QY QU.
Import panProps.
Import Qah.
Import finite_map.
Import string.
Import mlstring.
Import Qd6 Qbs.
Import panLang.
Import Qdu.
Local Abbreviation getter:=(Yh guestFn_get_account).
Import QcGr Q7L QcHH QNX Q5S QcGs QcHF Q0K QcGy Q2Q QE7 QbMW Qdv QaE QN.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Opaque evaluate Yi guestAst.
Theorem YhpF input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word64->Prop) (high:word64->Prop)en t ret sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let base:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun s=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower move en msg packet ->reached QG.entry_call start move en ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet) -> (forall b len,base b len ->owns b len) ->(forall a,watch a ->exists b len,owns b len/\YC b len a) ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Yca 20 owns sender ->Yca 20 owns recipient -> (forall a,watch a ->~(w2n log<=w2n a<w2n log+YP)) ->YbF en log ->YbX bs tx log bo arr floor -> (forall a,high a ->scratchStart<=w2n a) -> (forall u v value key,reached move en getter u ->wrapper_packet_origin start lower getter u msg packet ->Ya u(strlit "addr")key ->Yca 20 owns key ->reg u ->evaluate(getter,u)=(Some(panSem.Return value),v) ->lower<=clock v ->forall a,high a ->memory v a=memory u a) ->commit_rows en tx fence ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->reg t/\(commit_rows t tx fence/\forall a,high a ->memory t a=memory en a) /\forall a,watch a ->memory t a=memory en a.
Proof.
intros D start base reg U P Nib Sponge Bl Arr Floor Origin Root Room Range Sub Covered Sender Recipient QS QR Away Names Geo High ReadHigh InitialRows Init Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Globals:forall b u,reached move en b u ->forall key,List.In key transfer_table_bindings ->FLOOKUP(globals u)key=FLOOKUP(globals en)key).
{ intros b u At;exact(YnC en u move b(or_intror(or_intror eq_refl))(proj1 Me)At). }
assert(J:forall b u,reached move en b u ->YbF u log).
{ intros b u At;destruct Names as(A&B);split;rewrite(Globals b u At);try assumption;cbn[transfer_table_bindings List.map List.In];tauto. }
assert(Protect:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;left;unfold YbC;right;right;right;right;right;auto).
refine(YhpB en t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet _ watch(fun s=>commit_rows s tx fence/\forall a,high a ->memory s a=memory en a)lower ret ltac:(intros s z h top _ R Frame Upper(C&W);split;[exact(YQn s z bs tx msg fence first owns h top(proj1 R)Protect Frame C)|intros a A;exact(eq_trans(Upper a(High a A))(W a A))])Me(conj InitialRows(fun _ _=>eq_refl))Init(Sub _ _(or_intror(conj eq_refl eq_refl)))Room(fun a W=>proj2(Range a W))_ Run Cut).
intros b u v value[->| ->]At Body Time Reg(Rows&Held).
- assert(O:wrapper_packet_origin start lower getter u msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex&C&N&Hp&Earlier);exists o,ls,ret0.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier At))))))). }
assert(Key:exists key,Ya u(strlit "addr")key/\Yca 20 owns key).
{ destruct(YO5 en u sender recipient(proj1 Me)At Sender Recipient)as[A|A];[exists sender|exists recipient];auto. }
destruct Key as(key&Addr&Operand).
pose proof(registered_account_read_updates getter(or_introl eq_refl)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch u v value key D U P Nib Sponge Bl Arr Floor O(reached_trans _ _ _ _ _ _ Root At)Body Time Room Range Sub Covered Addr Operand)as Updates.
destruct(regular_account_read getter input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch u v value(or_intror(or_introl eq_refl))nonce_getter_checked D U P Nib Sponge Bl O(reached_trans _ _ _ _ _ _ Root At)Body Time Room(fun a W=>proj2(Range a W))Sub(ex_intro _ key(conj Addr Operand))Updates Reg Rows)as(Next&End&W).
exact(conj End(conj(conj Next(fun a A=>eq_trans(ReadHigh u v value key At O Addr Operand Reg Body Time a A)(Held a A)))W)).
- assert(Key:exists key,Ya u(strlit "addr")key/\Yca 20 owns key).
{ destruct(YLr en u sender recipient(proj1 Me)Sender Recipient At)as[A|A];[exists sender|exists recipient];auto. }
destruct Key as(key&Addr&Operand);destruct Geo as(BL&LB&BA&AT&AF);destruct(J _ u At)as(Ju&Cap).
set(keep:=fun a=>watch a \/high a).
assert(Below:w2n tx<=scratchStart).
{ pose proof(proj1 Reg)as(h&os&fs&ws0&Ptr&_&Max&Bt&Tf&Fm&Mf&End&_).
change(w2n h<=scratchStart)in Max;lia. }
destruct(Yfqc u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns keep key value(path_mapped _ _ _ _ Me At)Addr Operand Sub Room(fun a K=>match K with or_introl A=>or_intror(Covered a A)|or_intror A=>or_introl(High a A)end)ltac:(intros a[W|A];[exact(Away a W)|pose proof(High a A);lia])BL ltac:(lia)ltac:(lia)ltac:(lia)Ju Cap Reg Rows Body)as(Next&End&W).
exact(conj End(conj(conj Next(fun a A=>eq_trans(W a(or_intror A))(Held a A)))(fun a A=>W a(or_introl A)))).
Qed.
End QcHI.
Module QcHJ.
Import Base.
Import words.
Import string.
Import Parameters.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QiP Qhh QT Qav QaW QcC QQ QaH QfT Qai Qci Qab Qaq QJ Qc9 Qcd QN QG QlJ Qar.
Open Scope N_scope.
Local Abbreviation Yh3:= (Yh guestFn_frame_start).
Local Definition startup_name(f:funname) :=bool_decide(f=strlit "frame_start").
Local Definition startup_body_mark(p:prog 64) :=match p with Dec k _ _(Dec d _ _(Seq(Call _ f _)_)) =>bool_decide(k=strlit "err")&&bool_decide(d=strlit "done")&&bool_decide(f=strlit "frame_prologue") |_=>false end.
Local Definition startup_call_mark p:=Yb6R(strlit "frame_start")p.
Definition YhpG(p:prog 64) :=match p with|Seq a(panLang.Return(Const w))=>Yb6R(strlit "frame_start")a&&bool_decide(w=n2w 0) |_=>false end.
Local Definition startup_tail_mark p:=Yb6U p||YhpG p.
Local Example startup_origins_checked:YAU startup_body_mark Ymt startup_name/\ YAU startup_call_mark startup_tail_mark Ymt/\ excludes_site(Yip startup_body_mark Ymt)(fun _=>true)QG.entry_call=true/\ excludes_site(Yip startup_call_mark startup_tail_mark)(fun _=>true)QG.entry_call=true/\ startup_body_mark QG.entry_call=false/\startup_call_mark QG.entry_call=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Definition invokes_startup(p:prog 64) :=match p with Call _ f _|DecCall _ _ f _ _=>startup_name f|_=>false end.
Local Example only_startup_call:List.forallb startup_call_mark(YeM invokes_startup QG.entry_call)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example startup_body_checked:startup_body_mark Yh3=true.
Proof. reflexivity. Qed.
Local Lemma child_start_tail_exact p:YhpG p=true ->p=Qhh.YY5.
Proof.
unfold YhpG;intro Mark.
repeat match type of Mark with context[match ?q with _=>_ end]=>destruct q;try discriminate Mark end.
apply andb_true_iff in Mark as(Call&Zero).
apply Yb6V in Call;apply bool_decide_spec in Zero.
subst;reflexivity.
Qed.
Local Opaque Yi evaluate.
Theorem YhpH {F}(start entry:state 64 F):code start=Yi ->reached QG.entry_call start Yh3 entry ->exists caller,Yj entry=Yj caller/\ (reached QG.entry_call start Yce caller \/reached QG.entry_call start Qhh.YY5 caller).
Proof.
intros Code Visit.
destruct startup_origins_checked as((D0&P0) & (D1&P1) &E0&E1&Off0&Off1).
destruct(Ygi _ _ _ D0 P0 _ _ _ _ Code E0 Off0 Visit startup_body_checked)as(p&s&At&Edge& [Impossible|(f&args&ls&rt&Name&Call&Enter& ->)]); [discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
assert(Mark:invokes_startup p=true).
{ destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];reflexivity. }
pose proof(Yc3 invokes_startup _ _ _ _ Code At Mark)as Member.
pose proof(proj1(List.forallb_forall _ _)only_startup_call _ Member)as Exact.
apply Yb6V in Exact.
change(p=start_call)in Exact;subst p.
destruct(Ygi _ _ _ D1 P1 _ _ _ _ Code E1 Off1 At eq_refl)as(parent&pre&Path&InTail& [Tail|(g&a&l&r&Bad&_)]);[|discriminate Bad].
unfold startup_tail_mark in Tail;apply orb_true_iff in Tail as[Root|Child].
- apply Yb6Y in Root;subst parent.
exists s;split;[reflexivity|left].
change(child_run(Seq start_call YpL)pre start_call s)in InTail.
inversion InTail;subst;exact Path.
- apply child_start_tail_exact in Child;subst parent.
exists s;split;[reflexivity|right].
unfold Qhh.YY5 in InTail.
inversion InTail;subst;exact Path.
Qed.
Local Example startup_arena_observed:forallb(YaF startup_body_mark YmW)(functions guestAst)=true/\ forallb(YaF startup_body_mark YjX)(functions guestAst)=true/\ excludes_site startup_body_mark YjX YgB=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YhpI {F}(start entry:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yh3 entry ->lower<=clock entry ->YZ entry.
Proof.
intros Map Base Standalone Saved Visit Low.
destruct startup_arena_observed as(A&I&M).
exact(Yli startup_body_mark start entry Yh3 lower A I eq_refl eq_refl M ltac:(intros tag;destruct tag;reflexivity)ltac:(intros;reflexivity)Map Base Standalone Saved startup_body_checked Visit Low).
Qed.
End QcHJ.
Module QcHK.
Import Base.
Import list.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qcf Qd2 QJ QN SiteTracker.
Open Scope N_scope.
Local Definition mentions mark p:=List.existsb mark(Qcf.callees p).
Local Opaque Yi.
Local Definition prologue_name:=strlit "frame_prologue".
Local Definition dispatch_name:=strlit "run_precompile".
Local Definition named(k f:funname):=bool_decide(f=k).
End QcHK.
Module QcHL.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QaNN Qcx QlV Qhh QT Qag Qao QcHJ Qbo QeE QaX Qp4 QCA Qrv Qaf Qgv QJ Qab Quu QN QG Qak QaA Qn8 Quw QDy.
Open Scope N_scope.
Local Abbreviation child_body:= (Yh guestFn_start_child).
Local Definition child_start_edges:= [declaration_tail]++List.repeat seq_second 6++[binding_tail]++List.repeat seq_second 8.
Local Example child_start_route_checked:unique_route child_start_edges YhpG child_body Qhh.YY5/\ spine_check child_start_edges YhpG Y3C child_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Definition YhpJ:=before_mark Y3C Ynz.
Local Definition YhpK(f:funname):=bool_decide(f=strlit "state_snapshot").
Local Definition YhpL:=List.map strlit["cur_cont";"frame_mem_ptr";"scratch_ptr"].
Local Example child_prep_keeps_order_keys:List.forallb(fun k=>List.forallb(entry_ok k YhpK)(functions guestAst) &&keeps_key k YhpK YhpJ)YhpL=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
Local Lemma YhpM {F}(en caller:state 64 F):code en=Yi ->YcEd caller Ynz en ->forall key,List.In key YhpL ->FLOOKUP(globals caller)key=FLOOKUP(globals en)key.
Proof.
intros Code Path key Member.
destruct(YfM _ _ _ _ _ Path)as(finish&Run&Same).
pose proof(proj1(List.forallb_forall _ _)child_prep_keeps_order_keys key Member)as C.
apply andb_true_iff in C as(Table&Kept).
rewrite<-(f_equal snd Same:globals finish=globals caller).
exact(Yap key YhpK Table(YhpJ,en)Code Kept _ _ Run).
Qed.
Local Lemma YhpN {F}(start caller:state 64 F):code start=Yi ->reached QG.entry_call start Qhh.YY5 caller ->Ybq8(globals caller).
Proof.
intros Code At.
destruct child_start_route_checked as(Route&Stops).
destruct(YeW _ _ _ _ _ _ Route Code At)as(en&Origin&Follow).
pose proof(YJ _ _ Code _ _ Origin)as Ce.
pose proof(YtA _ _ _ _ _ _ _ Route Stops Ce Follow)as Path.
change(YcEd caller(Dec(strlit "csnap")One(Const(n2w 0)) (Seq YgM YcRF))en)in Path.
pose proof(YTB Y3C Yapa caller en(strlit "csnap")One(Const(n2w 0)) (Seq YgM YcRF)(n2w 0)eq_refl eq_refl Path)as Enter.
destruct(Yb4j Y3C Yapa caller _ YgM YcRF eq_refl Enter)as(checked&Prefix&Rest).
destruct(Yb4j Y3C Yapa caller checked YcRD _ eq_refl Rest)as(guarded&Guard&Tail).
pose proof(YcEf caller guarded _ Tail)as Before.
destruct(Yb4j Y3C Yapa caller guarded YcRE Ynz eq_refl Before)as(setup&Open&After).
assert(Cguard:code guarded=Yi).
{ rewrite(evaluate_code_invariant _ _ _ _ Guard),(evaluate_code_invariant _ _ _ _ Prefix);exact Ce. }
destruct(YbM _ _ guarded setup None Open Logic.I)as(vs&body&ls&rt&value&out&Args&Lookup&Run&_& ->).
pose proof(Yak _ _ _ _ _ _ _ _ _ Cguard YaeG Lookup)as ->.
pose proof(Ybq9(set_locals ls(dec_clock guarded))out value Cguard Run)as(_&rec&Current&Order).
set(z:=set_locals(locals guarded)out)in*.
assert(Cz:code z=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)Cguard).
pose proof(YhpM z caller Cz After)as K.
exists rec;split.
- rewrite K;[exact Current|left;reflexivity].
- destruct Order as(fp&sp&Fp&Sp&Le).
exists fp,sp;split;[rewrite K;[exact Fp|right;left;reflexivity]|split].
+rewrite K;[exact Sp|right;right;left;reflexivity].
+exact Le.
Qed.
Local Transparent Yi.
End QcHL.
Module QcHM.
Import Q2C Qaq Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbB1 QiS Qjz QG Qaf QJ SiteTracker Qag QqD QQ QT QN Qao.
Open Scope N_scope.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).
Import QbB7 QBz QbBM Qafd QfI QnA Qab QaA QaD Qlk Qap Qaz QaG QiS QbBN Qav Qpa Qc7 Qch QbI Qfe Qfj QbBO.
Local Definition tail_test(p:prog 64):=match p with Seq(Call _ f _)_=>bool_decide(f=strlit "log_append")|_=>false end.
Local Definition log_args:list(exp 64):=[Var Global(strlit "ev");Var Local(strlit "log")].
Local Definition log_site:prog 64:=Call(Some(None,None))(strlit "log_append")log_args.
Local Definition payload:=match emitter with DecCall _ _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Local Definition test:=match emitter with DecCall _ _ _ _(Seq p _)=>p|_=>panLang.Skip end.
Local Example tail_checked:returned_tail tail_test payload=Some(Seq log_site(panLang.Return(Const(n2w 0)))).
Proof. reflexivity. Qed.
Local Opaque evaluate Yi.
Lemma YhpO {F}(en t:state 64 F)rv:mapped en ->evaluate(emitter,en)=(Some(panSem.Return rv),t) ->memory t=memory en \/exists x body ls rt v z,reached emitter en log_site x/\ QJ.entry_call x(strlit "log_append")log_args body ls rt/\ evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) /\memory t=memory z.
Proof.
intros M Run.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _(reached_root emitter en)Run)as(vs&b&ls&sh&w&z&last&Args&Look&_&Reader&At&Tail& ->).
change(evaluate(Seq test payload,set_var(strlit "z")w(set_locals(locals en)z))=(Some(panSem.Return rv),last))in Tail.
change(lookup_code(code en)(strlit "u256_is_zero")vs=Some(b,(ls,sh)))in Look;rewrite(proj1 M)in Look.
pose proof(@YtZ F 2(strlit "u256_is_zero")eq_refl vs b ls sh Look(set_locals ls(dec_clock en))z _(proj1 M)Reader)as Read.
destruct(YM5 _ _ _ _ _ Tail)as[Zero|(u&Gate&Rest)].
- left;unfold test in Zero;cbn[Yh guestFn_emit_transfer_log body]in Zero.
rewrite evaluate_eqn in Zero;cbn[evaluate_body]in Zero.
lazymatch type of Zero with context[match eval ?s ?e with _=>_ end]=>destruct(eval s e)as[[[k]| |]|]eqn:Cond in Zero end;try discriminate Zero.
destruct(negb _)in Zero;rewrite evaluate_eqn in Zero;cbn[evaluate_body eval]in Zero;injection Zero as<- <- ||discriminate Zero.
exact(f_equal(fun o=>fst o)Read).
- right;pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Gate))as Ru.
destruct(YfDm _ _ _ tail_checked _ en u last rv Ru Rest)as(x&fin&Rx&Split&Back).
destruct(YaE log_site _ _ _ _ eq_refl Split)as(done_&Call&End);apply Yp4 in End;subst fin.
destruct(YaC YE log_site x)as(cost&Work).
destruct(YBE _ _ _ _ _ Call Work)as(lvs&lb&ll&lr&v&z' &_&A&L&B&_& -> &_).
assert(Tick:clock x<>0).
{ intro C;unfold log_site in Call;rewrite evaluate_eqn in Call;cbn[evaluate_body]in Call;rewrite A,L,C in Call;discriminate. }
exists x,lb,ll,lr,v,z';split;[exact(reached_child _ _ _ _ _ _ Rx(seq_left_run _ _ _))|].
split;[exists lvs;auto|split;[exact B|exact(f_equal memory Back)]].
Qed.
Import Qae Qad Qck.
Local Example heap_checks:forallb(YaF YfDq writer_family)(functions guestAst)=true/\ check_marks[]emitter=true/\Yg5 emitter=true/\excludes_site YmH YmR emitter=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example ev_check:keeps_key(strlit "ev")Ynj emitter=true.
Proof. vm_compute;reflexivity. Qed.
Local Example append_decl:FLOOKUP Yi(strlit "log_append")=Some([(strlit "e",One);(strlit "log",One)],(Yh guestFn_log_append,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem YhpP input ctxt s0 k en t parent cursor hp rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start emitter en ->YH parent ->YF en parent ->Yn en hp ->w2n hp<=w2n Yy ->Yhw en parent cursor ->scratchStart<=w2n cursor ->evaluate(emitter,en)=(Some(panSem.Return rv),t) ->Y2G t parent(w2n cursor+1).
Proof.
intros D start M Enter Fr Ev H Hi Fresh Lower Run.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(YhpO en t rv Me Run)as[Same|(x&b&ls&rt&v&z&At&E&Ex&Same)].
- exact(Yf7A en t parent _ Same(YfBz en parent cursor Lower Fresh)).
- pose proof(YJ _ _(proj1 Me)_ _ At)as Cx.
destruct(YfDn input ctxt s0 k en x log_site log_args parent cursor D(proj1 M)Enter Fr Fresh Lower At(conj eq_refl eq_refl))as(l&data&Lo&Bounds&End&Field&Data&Count&Cap).
destruct(heap_checks)as(Table&Marks&Pure&NoInit).
assert(NoReset:forall q y args,reached emitter en q y ->YN q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;pose proof(YaU _ _(proj1 permanent_sponge_checks)_ _ _ _(proj1 Me)NoInit Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
destruct(YnQ emitter en(w2n hp)(proj1 Me)NoReset YfDq Table Marks Pure(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))log_site x At eq_refl)as(h&Ptr&Bound).
pose proof(eq_trans(proj2(Yai _ _(proj1 active_writer_table)_ _ _ _(proj1 Me)ev_check At))Ev)as Owner.
destruct(Ydv x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E append_decl eq_refl eq_refl)as(w& -> &Read&Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as<-.
destruct(Ydv x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E append_decl eq_refl eq_refl)as(entry&_&_&Log).
destruct(YfC1(set_locals ls(dec_clock x))z parent l data 0 4 h entry v(path_mapped _ _ _ _ Me At)Fr Ptr(proj2 Bound)Field(conj Data(conj Count Cap))ltac:(lia)ltac:(lia)Bounds End Name Log Ex)as(_&Scratch).
apply(Yf7A z t parent _ Same);exact(Yf79 z parent(w2n data) (w2n cursor+1)ltac:(lia)Scratch).
Qed.
End QcHM.
Module QcHN.
Import Qag QcF Qam Qab Qak Qao.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QBa Q7L Qj5 QcB QT QG QQ QJ Qaf Qac Qae Qat Qas QaC QbU.
Open Scope N_scope.
Import SourceSemantics.
Import Qai Qd3 Qan QaQ QY Qaq.
Import panProps.
Import Qah Qkf.
Import finite_map.
Import string.
Import mlstring.
Import QFk Qd6 Qbs.
Import panLang.
Import Qdu.
Local Abbreviation getter:=(Yh guestFn_get_account).
Import QcGr Q7L QcGs QcHF Q0K QcGy Q2Q QE7 QbMW Qdv QaE QZ QN.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Import QbG Q5M Qbj QcHG QcHI QcHH Q5S QbBN QiS Qjz QbFp QbFm QfO QaU Qkq Qao QdC QaH Qaa Qae Qbm QdK QaG QbB1 Q8d Q1c QcH6 QcHJ QcHL QcQ Qje Qp4 Qis.
Import Parameters.
Import QbB7 QcHM.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).
Local Abbreviation startup:=(Yh guestFn_frame_start).
Local Opaque Yi evaluate guestAst.
Local Example emitter_decl:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(emitter,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example transfer_quiet:YeY(strlit "move_ether")=true/\YeY(strlit "emit_transfer_log")=true.
Proof. vm_compute;split;reflexivity. Qed.
Import QOF QKR Q3c.
Theorem YhpQ input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word64->Prop)s child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower startup s msg packet ->reached QG.entry_call start startup s ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet) -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (forall a,watch a ->exists b len,owns b len/\YC b len a) -> (exists dst,Yl s msg 32=Word dst/\Yca 20 owns dst) ->YF s child ->YH child ->Yl s child 112=Word msg -> (forall a,watch a ->~(w2n log<=w2n a<w2n log+YP)) ->YbX bs tx log bo arr floor -> (forall en,reached startup s move en ->YbF en log) -> (exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n(rec+n2w 103)%w/\w2n rec+104<=w2n child/\Yhw s child(rec+n2w 103)%w) ->commit_rows s tx fence ->YNM s bs tx msg fence first ->YfZy bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns(fun w=>watch w \/w2n child<=w2n w)s lower.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Room Range Sub Covered(dst&Target&QD)Active Fr Link Away Geo Journal(rec&Cur&Low&Gap&FreshS)RowsStart(from&extra&FromS&FromQuery&GroupS)p To Frame CutP RegP site f args x body ls rt r z Pick Here Visit Enter Run Flow Cut Reg.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root To)as Rp;pose proof(path_mapped _ _ _ _ M Rp)as Mp.
assert(Ap:YF p child)by(change(YF(Yj p)child);now rewrite Frame).
assert(LinkP:Yl p child 112=Word msg)by(exact(eq_trans(f_equal(fun z=>Yl z child 112)Frame)Link)).
assert(Dp:memaddrs p(child+n2w 112)%w)by(exact(Ycn p child 112 Mp Fr ltac:(lia)eq_refl)).
set(decl:=Dec(strlit "msg")One(Ybb(strlit "ev")112)(Seq YvA Yk8):prog 64).
assert(Decl:reached prologue p decl p).
{ change(reached(Seq panLang.Skip decl)p decl p);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue p(Seq YvA Yk8)(YD9 p msg)).
{ eapply reached_child;[exact Decl|apply dec_run;[exact(YYN p child msg Ap Dp LinkP)|reflexivity]]. }
assert(Pre:reached prologue p YvA(YD9 p msg))by(eapply reached_child;[exact Both|constructor]).
set(wide:=fun b len=>owns b len \/extra b len).
assert(Extra:Y7 p bs tx msg fence first extra)by exact(YvF s p bs tx msg fence first extra Frame GroupS).
pose proof(Yrm p bs tx msg fence first owns extra(proj1 RegP)Extra)as Group.
assert(QF:Yca 20 wide from).
{ destruct FromQuery as(Fit&Words);split;[exact Fit|intros a W;destruct(Words a W)as(b&len&R&Cell);exists b,len;exact(conj(or_intror R)Cell)]. }
assert(From:Yl p msg 16=Word from)by(exact(eq_trans(f_equal(fun z=>Yl z msg 16)Frame)FromS)).
assert(Order:forall a:word64,w2n(rec+n2w 103)%w<w2n a ->Yeq(w2n a)(globals p)).
{ intros a Later;rewrite(f_equal(@globals _ _)Frame:globals p=globals s).
destruct(YhpH start s(proj1 M)Root)as(caller&Same&Path).
assert(Ordered:Ybq8(globals s)).
{ change(Ybq8(globals(Yj s)));rewrite Same;destruct Path as[R|Ch].
- exact(YdyH start caller(proj1 M)R).
- exact(QcHL.YhpN start caller(proj1 M)Ch). }
destruct Ordered as(ptr&Name&fp&sp&Fp&Sp&RangeO);rewrite Cur in Name;injection Name as<-.
rewrite Yo in Later by(pose proof(w2n_lt child);lia).
exists fp,sp;repeat split;try assumption;lia. }
assert(Move:forall site args x body ls rt r z,YN site(strlit "move_ether")args ->reached prologue p site x ->QJ.entry_call x(strlit "move_ether")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->lower<=clock z ->YbE z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\ (forall w,w2n(rec+n2w 103)%w<w2n w ->memory z w=memory x w) /\forall w,watch w ->memory z w=memory x w).
{ clear site f args x body ls rt r z Pick Here Visit Enter Run Flow Cut Reg.
intros site args x body ls rt r z Here Caller Enter Run Flow Cut.
pose proof(YbD _ _ _ _ _ _ _ _ _ Caller Here Enter)as At.
pose proof(reached_trans _ _ _ _ _ _ To At)as Nested.
pose proof(YJ _ _(proj1 Mp)_ _ Caller)as Cx.
set(en:=set_locals ls(dec_clock x)).
assert(Rows:commit_rows p tx fence)by(change(commit_rows(Yj p)tx fence);now rewrite Frame).
assert(Dst:Yl p msg 32=Word dst)by(exact(eq_trans(f_equal(fun z=>Yl z msg 32)Frame)Target)).
destruct(YhpD p x site args body ls rt child msg from dst Mp Caller Here Ap Dp LinkP From Dst Enter)as(-> &Sender&Recipient).
destruct(YcN x z _ _ _ _ _ r Cx(proj1 transfer_quiet)Enter Run Flow)as(value& ->).
assert(O:wrapper_packet_origin start lower move en msg packet).
{ destruct Origin as(o&ls0&rt0&V&E&Ex&Cl&N&Hp&Earlier);exists o,ls0,rt0.
exact(conj V(conj E(conj Ex(conj Cl(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Nested))))))). }
pose proof(Journal en Nested)as J.
pose proof Group as(h&old&fresh&warm&Ptr&Al&Max&_).
pose proof(Ydaj p x site args(proj1 Mp)Caller Here)as Data.
pose proof(f_equal snd Data:globals en=globals p)as G.
assert(F:table_heap_frame p en h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite G|exact Al|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|exact(eq_trans(proj2(path_mapped _ _ _ _ Mp At))(eq_sym(proj2 Mp)))|exact(reached_byte_order _ _ _ _ At)|].
intros a _;exact(f_equal(fun m=>m a)(f_equal fst Data:memory en=memory p)). }
assert(Full:YbE en bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet)).
{ refine(Yhr p en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Mp(conj Group(proj2 RegP)) (or_introl(Sub _ _(or_intror(conj eq_refl eq_refl))))Room F _ _);now rewrite G. }
assert(Protect:wide(n2w 88)(w2n bs+80-88))by(left;apply Sub;left;left;left;unfold YbC;right;right;right;right;right;auto).
pose proof(YQn p en bs tx msg fence first wide h h Group Protect F Rows)as RowsEn.
assert(Down:forall st:state 64 HostMemory.HostMemory,YbE st bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) ->YbE st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ intros st(Gr&Cat);split;[exact(Yd3 st bs tx msg fence first wide owns(fun b len O=>or_introl O)Gr)|exact Cat]. }
set(high:=fun w:word64=>w2n(rec+n2w 103)%w<w2n w).
enough(B:YbE z bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\ (commit_rows z tx fence/\forall w,high w ->memory z w=memory en w) /\forall a,watch a ->memory z a=memory en a)by(destruct B as(Rz& (_&Hi) &Wa);exact(conj(Down z Rz)(conj Hi Wa))).
refine(YhpF input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide watch high en z value from dst D U P Nib Sponge Bl Arr Floor O(reached_trans _ _ _ _ _ _ Root Nested)Room Range(fun b len B=>or_introl(Sub b len B))_ Sender Recipient QF _ Away J Geo ltac:(unfold high;intros;lia)_ RowsEn Full Run Cut).
+intros a W;destruct(Covered a W)as(b&len&R&Fit);exists b,len;exact(conj(or_introl R)Fit).
+destruct QD as(Fit&Words);split;[exact Fit|intros a W;destruct(Words a W)as(b&len&R&Cell);exists b,len;exact(conj(or_introl R)Cell)].
+intros u v val key Read Ou Addr Operand Ru Body Time a Later.
exact(Yhoo input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide p u v val key a D U P Nib Sponge Bl Arr Floor Ou Rp(reached_trans _ _ _ _ _ _ At Read)(Order a Later)ltac:(unfold high in Later;lia)Body Time Room(fun b len B=>or_introl(Sub b len B))Addr Operand Ru). }
pose proof(reached_trans _ _ _ _ _ _ Pre Visit)as Caller;pose proof(YbD _ _ _ _ _ _ _ _ _ Caller Here Enter)as At.
pose proof(reached_trans _ _ _ _ _ _ To At)as Nested.
pose proof(YJ _ _(proj1 Mp)_ _ Caller)as Cx.
set(en:=set_locals ls(dec_clock x)).
assert(Re:YbE en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ exact(Ygz x en bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns eq_refl Reg). }
unfold YfZp in Pick;apply orb_true_iff in Pick as[Transfer|Emit].
- apply bool_decide_spec in Transfer;subst f;destruct(Move site args x body ls rt r z Here Caller Enter Run Flow Cut)as(Rz&Above&W);split.
+split;[exact Rz|intros w[Old|High];[exact(W w Old)|apply Above;rewrite Yo by(pose proof(w2n_lt child);lia);lia]].
+intros owner actual A Name;rewrite(f_equal(@globals _ _)Frame:globals p=globals s),Cur in Name;injection Name as<-.
replace(w2n rec+104)with(w2n(rec+n2w 103)%w+1)by(rewrite Yo by(pose proof(w2n_lt child);lia);lia).
unfold YF in Ap,A;rewrite Ap in A;injection A as<-.
apply(YfBz z child(rec+n2w 103)%w Low).
apply(Yuy p z child(rec+n2w 103)%w Fr).
*change(Yhw(Yj p)child(rec+n2w 103)%w);now rewrite Frame.
*intros w Later;rewrite(Above w Later);exact(f_equal(fun m=>m w)(f_equal fst(Ydaj p x site args(proj1 Mp)Caller Here))).
- apply bool_decide_spec in Emit;subst f.
destruct(YcN x z _ _ _ _ _ r Cx(proj2 transfer_quiet)Enter Run Flow)as(value& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yak x _ _ _ _ _ _ _ _ Cx emitter_decl L)as ->.
set(floorA:=(rec+n2w 103)%w).
assert(Fresh:Yhw p child floorA)by(change(Yhw(Yj p)child floorA);now rewrite Frame).
assert(AtEmitter:forall q u actual,reached prologue p q u ->YN q(strlit "emit_transfer_log")actual ->Yhw u child floorA).
{ intros q u actual Path H;apply(Yuy p u child floorA Fr Fresh);intros w Later.
refine(YYW input ctxt s0 k p u q w lower D Rp CutP _ Path(ex_intro _ actual H)).
intros site0 st moveArgs b ls0 sh o t Path0 H0 E Ex Good Time;exact(proj1(proj2(Move site0 moveArgs st b ls0 sh o t H0 Path0 E Ex Good Time))w Later). }
pose proof(YfDp input ctxt s0 k p en z child floorA bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet _ watch value D Rp At Ap Fr(AtEmitter site x args Caller Here)Low Re(Sub _ _(or_intror(conj eq_refl eq_refl)))Room(fun a W=>proj2(Range a W))Run)as(Rz&W).
split.
+split;[exact Rz|intros w[Old|High];[exact(W w Old)|]].
exact(YfRW input ctxt s0 k p site x args _ ls rt child floorA w D(proj1 M)Rp Ap Fr Low High AtEmitter Caller Here Enter _ z Run Logic.I).
+intros owner actual A Name;rewrite(f_equal(@globals _ _)Frame:globals p=globals s),Cur in Name;injection Name as<-.
replace(w2n rec+104)with(w2n(rec+n2w 103)%w+1)by(rewrite Yo by(pose proof(w2n_lt child);lia);lia).
unfold YF in Ap,A;rewrite Ap in A;injection A as<-.
destruct(proj1 Re)as(h&os&fs&warm&Ptr&_&Max&_).
refine(YhpP input ctxt s0 k en z child floorA h value D M(reached_trans _ _ _ _ _ _ Rp At)Fr _ Ptr Max(AtEmitter site x args Caller Here)Low Run).
exact(eq_trans(proj2(Yai _ _(proj1 QjX.closed_active_frame)_ _ _ _(proj1 Mp) (proj1 QjX.prologue_keeps_active)At))Ap).
Qed.
End QcHN.
Module QcHO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Qbi QaQ Qau Qat Qbs Qae Qbh QdB Qaa QaK QbC Qad Qa8 QZ QaC Qdi Qa0 Qbl QaT QaP.
Open Scope N_scope.
Theorem YhpR {F}(s t:state 64 F)bs tx msg fence first owns hp top offset:offset<=168 ->offset<>152 ->offset<>160 ->Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy -> (forall k,k=strlit "bs" \/k=strlit "ts" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->a<>(msg+n2w offset)%w ->memory t a=memory s a) ->Y7 t bs tx msg fence first owns.
Proof.
intros OffBound NotAA NotAK Tables Region H Stop Al Span G Dom Byte Keep.
destruct Tables as(h&old&fresh&ws0&Ptr&A&Max&Bl&Tr&Fence&Msg&Top&Bs&Ts&Block&Tx&Warm&Gr&ND&Fits).
unfold Yn in Ptr;unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
assert(Off:w2n(msg+n2w offset)%w=w2n msg+offset)by(rewrite Yo by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Away:forall b k a,YU b k msg 176 ->YC b k a ->a<>(msg+n2w offset)%w).
{ intros b k a S[L U]E;apply(f_equal w2n)in E;rewrite Off in E;destruct S;lia. }
assert(RowWords:forall r,List.In r((old++fresh)++ws0) ->forall b n a,YV r b n ->YC b n a ->memory t a=memory s a).
{ intros r I b k a Seg C;destruct(proj1 Gr r I)as((Base&W&Wide&Live) &Avoid).
destruct(YcI s hp _ _ _ _ Live Base Wide b k Seg)as(Low&Len&Hi).
specialize(Avoid _ _ _ _ Region Seg);apply Keep;[destruct C;lia|apply(Away b k a);[destruct Avoid;unfold YU;lia|exact C]]. }
assert(Before:forall a,w2n a+8<=w2n msg ->memory t a=memory s a).
{ intros a End;apply Keep;[lia|intros E;apply(f_equal w2n)in E;lia]. }
assert(Bt:List.Forall2(YaV t bs)(block_rows++[YaJ])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Before;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tt:List.Forall2(YaV t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Before;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Wt:List.Forall2(YaV t msg)message_access_rows ws0).
{ assert(Move:forall row item,List.In row message_access_rows ->YaV s msg row item ->YaV t msg row item).
{ intros row item[<-|[<-|[]]] ((D&Word) &Len&Str);split;try exact(conj Len Str);split;try(now rewrite Dom);unfold Yl;rewrite Keep;try exact Word.
all:cbn[record_offset];try(rewrite Yo by(pose proof(w2n_lt hp);lia);lia);intros E;apply(f_equal w2n)in E;rewrite Off,Yo in E by(pose proof(w2n_lt hp);lia);lia. }
clear -Warm Move;induction Warm as[|row item more tail R Rs IH];[constructor|constructor;[apply Move;[now left|exact R]|apply IH;intros;apply Move;[now right|assumption]]]. }
assert(Gt:Ydd t top owns((old++fresh)++ws0)).
{ apply(Ylx s t hp top _ _ Gr(proj1 Span)Dom Byte);intros r b k a I;exact(RowWords r I b k a). }
exists top,old,fresh,ws0;do 15(split;[shelve|]);intros b k O;specialize(Fits b k O);lia.
Unshelve. all:try assumption;try lia;rewrite G by tauto;assumption.
Qed.
End QcHO.
